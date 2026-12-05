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

public import Papers.arxiv_2203_04267.Defs

import PaperLib.Combinatorics.Young.RowLens

/-!
# Step Transformations $\phi_j$ and $\psi_j$ and Branchwise Inverse Bijections

This module formalizes the single-step transformations $\phi_j$ and $\psi_j$ on shifted-staircase
partition pairs $(\Delta_{j, 2k}, \lambda)$, their piecewise row-length and part-multiplicity
characterizations, conservation of total weight, total length, and small parts $r \le j$, and the
branchwise inverse bijections between their active subdomains for Isaac Konan, *A Bijective Proof
of a Generalization of the Non-Negative Crank-Odd Mex Identity* (`arXiv:2203.04267`), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `pairWeight`, `pairLen`: total weight $|\Delta_{j, 2k}| + |\lambda|$ and total length
  $2k + \ell(\lambda)$ of a pair $(k, \lambda)$ representing $(\Delta_{j, 2k}, \lambda)$.
- `phiStep`: single-step forward map $\phi_j$ (acting as the identity on the stopping set
  $\{\Delta_{j, 0}\} \times \mathcal{F}_j$), with case evaluation lemmas, piecewise `rowLen`
  formulas, and conservation laws `pairWeight_phiStep`, `pairLen_phiStep`,
  `rowMult_phiStep_of_le`, `hasPartDiagram_phiStep_iff`.
- `psiStep`: single-step backward map $\psi_j$ (acting as the identity on the stopping set
  $\bigsqcup_{k \ge 0} \{\Delta_{j, 2k}\} \times \mathcal{P}_{1 + j + 2k}$), with case evaluation
  lemmas, piecewise `rowLen` formulas, and conservation laws `pairWeight_psiStep`,
  `pairLen_psiStep`, `rowMult_psiStep_of_le`, `hasPartDiagram_psiStep_iff`.
- `phiPsi_branch1_forward`, `phiPsi_branch1_backward`, `phiPsiBranch1Equiv`: first-branch critical
  index shifts, mutual invertibility, and equivalence between $\overline{\mathcal{F}}_{j + 2k}$
  and $\mathcal{F}_{1 + j + 2k} \cap \overline{\mathcal{P}}_{1 + j + 2k}$.
- `phiPsi_branch2_forward`, `phiPsi_branch2_backward`, `phiPsiBranch2Equiv`: second-branch critical
  index shifts, mutual invertibility, and equivalence between $\mathcal{F}_{j + 2k + 2}$ and
  $\overline{\mathcal{F}}_{1 + j + 2k} \cap \overline{\mathcal{P}}_{1 + j + 2k}$.
- `psiStep_phiStep_of_active`, `phiStep_psiStep_of_active`, `phiPsiActiveEquiv`: combined
  active-domain inverse bijection between $\phi_j$ and $\psi_j$.

## Source correspondence

Source file: `main.tex` (lines 246–270, 339–355, 369–444):
- Lines 248–252: `pairWeight`, `pairLen`.
-  (lines 256–270): `phiCase1Diag`, `phiCase2Diag`, `phiStep`,
  `phiStep_of_not_avoidsFrobeniusTop`, `phiStep_of_pos_of_avoidsFrobeniusTop`,
  `phiStep_succ_of_avoidsFrobeniusTop`, `phiStep_of_stopping`, `pairWeight_phiStep`,
  `pairLen_phiStep`, `rowMult_phiStep_of_le`, `hasPartDiagram_phiStep_iff`.
-  (lines 339–355): `psiCase1Diag`, `psiCase2Diag`, `psiStep`,
  `psiStep_of_not_avoidsFrobeniusTop`, `psiStep_of_avoidsFrobeniusTop`, `psiStep_of_stopping`,
  `pairWeight_psiStep`, `pairLen_psiStep`, `rowMult_psiStep_of_le`, `hasPartDiagram_psiStep_iff`.
-  (lines 373–443): `rowLen_phiCase1Diag`, `rowLen_phiStep_case1`,
  `rowLen_phiCase2Diag`, `rowLen_phiStep_case2`, `rowLen_psiCase1Diag`, `rowLen_psiStep_case1`,
  `rowLen_psiCase2Diag`, `rowLen_psiStep_case2`, `rowMult_psiCase2Diag_target_of_pos`,
  `phiPsi_branch1_forward`, `phiPsi_branch1_backward`, `phiPsiBranch1Equiv`,
  `phiPsi_branch2_forward`, `phiPsi_branch2_backward`, `phiPsiBranch2Equiv`,
  `psiStep_phiStep_of_active`, `phiStep_psiStep_of_active`, `phiPsiActiveEquiv`.
-/

public section

namespace Papers.arxiv_2203_04267

open YoungDiagram
open scoped BigOperators Finset

/-! ### Private Single-Part and Critical-Row Shift Helpers -/

private def singlePart (a : ℕ) : YoungDiagram :=
  shiftedStaircase (a - 1) 1

private theorem colLen_zero_singlePart (a : ℕ) : (singlePart a).colLen 0 = 1 :=
  colLen_zero_shiftedStaircase (a - 1) 1

private theorem card_singlePart {a : ℕ} (ha : 0 < a) : (singlePart a).card = a := by
  rw [singlePart, card_shiftedStaircase_eq]; omega

private theorem rowMult_singlePart {a : ℕ} (ha : 0 < a) (r : ℕ) :
    (singlePart a).rowMult r = if r = a then 1 else 0 := by
  rw [singlePart, rowMult_shiftedStaircase]
  split_ifs with h1 h2 <;> omega

private theorem joinParts_sdiffParts_singlePart {μ : YoungDiagram} {m : ℕ} (hm : 0 < m)
    (hpart : hasPartDiagram μ m) :
    joinParts (sdiffParts μ (singlePart m)) (singlePart m) = μ := by
  rw [joinParts_comm]
  refine joinParts_sdiffParts fun r ↦ ?_
  rw [rowMult_singlePart hm]
  split_ifs with hrm
  · subst hrm; exact (hasPartDiagram_of_pos hm).mp hpart
  · exact Nat.zero_le _

private theorem joinParts_singlePart_rowLen (ν : YoungDiagram) {m : ℕ} (hm : 0 < m) (i : ℕ) :
    (joinParts ν (singlePart m)).rowLen i =
      if i < ν.colLen (m - 1) then ν.rowLen i
      else if i = ν.colLen (m - 1) then m
      else ν.rowLen (i - 1) := by
  set t := ν.colLen (m - 1)
  set g : Fin (ν.colLen 0 + 1) → ℕ := fun u ↦
    if (u : ℕ) < t then ν.rowLen u else if (u : ℕ) = t then m else ν.rowLen ((u : ℕ) - 1)
  have ht_le : t ≤ ν.colLen 0 := ν.colLen_anti 0 (m - 1) (Nat.zero_le _)
  have ht_ge : ∀ u < t, m ≤ ν.rowLen u := fun u hu ↦ by
    have hlt := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hu); omega
  have ht_lt : ∀ u, t ≤ u → ν.rowLen u < m := fun u hu ↦ by
    by_contra! hle
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : m - 1 < ν.rowLen u)); omega
  have hg_anti : Antitone g := Fin.antitone_iff_succ_le.mpr fun u ↦ by
    dsimp only [g, Fin.val_castSucc, Fin.val_succ]
    by_cases h1 : (u : ℕ) + 1 < t
    · have hut : (u : ℕ) < t := by omega
      simp only [h1, hut, ↓reduceIte]
      exact ν.rowLen_anti u (u + 1) (Nat.le_succ _)
    · by_cases h2 : (u : ℕ) + 1 = t
      · have hut : (u : ℕ) < t := by omega
        simp only [h2, lt_irrefl, hut, ↓reduceIte]
        exact ht_ge u hut
      · by_cases h3 : (u : ℕ) = t
        · simp only [h3, lt_irrefl, show ¬ t + 1 < t by omega, show ¬ t + 1 = t by omega,
            ↓reduceIte, Nat.add_sub_cancel]
          exact (ht_lt t le_rfl).le
        · have hnut : ¬ (u : ℕ) < t := by omega
          simp only [h1, h2, h3, hnut, ↓reduceIte, Nat.add_sub_cancel]
          exact ν.rowLen_anti ((u : ℕ) - 1) u (Nat.sub_le _ _)
  set γ := ofRowLensFin g hg_anti
  have hγ_row : ∀ u : ℕ, γ.rowLen u =
      if u < t then ν.rowLen u else if u = t then m else ν.rowLen (u - 1) := fun u ↦ by
    by_cases hu : u < ν.colLen 0 + 1
    · exact rowLen_ofRowLensFin g hg_anti ⟨u, hu⟩
    · rw [rowLen_ofRowLensFin_eq_zero_of_le g hg_anti (by omega)]
      split_ifs
      · omega
      · omega
      · exact (rowLen_eq_zero_of_colLen_le (by omega : ν.colLen 0 ≤ u - 1)).symm
  have hγ_col0 : γ.colLen 0 = ν.colLen 0 + 1 := by
    refine le_antisymm (colLen_zero_ofRowLensFin_le g hg_anti) ?_
    have hpos : 0 < γ.rowLen (ν.colLen 0) := by
      rw [hγ_row]; split_ifs with h1 h2
      · omega
      · exact hm
      · exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega : ν.colLen 0 - 1 < ν.colLen 0))
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hpos); omega
  have heq : joinParts ν (singlePart m) = γ := eq_iff_forall_rowMult.mpr fun r ↦ by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · rw [rowMult_joinParts, rowMult_singlePart hm, rowMult_def γ, hγ_col0, rowMult_def ν]
      have hpart : (Finset.range (ν.colLen 0 + 1)).filter (fun u ↦ γ.rowLen u = r) =
          ((Finset.range t).filter (fun u ↦ ν.rowLen u = r)) ∪
            ((({t} : Finset ℕ).filter (fun _ ↦ m = r)) ∪
              ((Finset.Ico (t + 1) (ν.colLen 0 + 1)).filter
                (fun u ↦ ν.rowLen (u - 1) = r))) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico, hγ_row]
        by_cases h1 : u < t
        · simp only [h1, ↓reduceIte, show u ≠ t by omega, show ¬ t + 1 ≤ u by omega,
            false_and, true_and, or_false]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
        · by_cases h2 : u = t
          · subst h2; simp only [lt_irrefl, ↓reduceIte, false_and, true_and,
              show ¬ t + 1 ≤ t by omega, or_false, false_or]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by omega, h⟩⟩
          · simp only [h1, h2, show t + 1 ≤ u by omega, ↓reduceIte, false_and, true_and, false_or]
      have hd1 : Disjoint ((Finset.range t).filter (fun u ↦ ν.rowLen u = r))
          ((({t} : Finset ℕ).filter (fun _ ↦ m = r)) ∪
            ((Finset.Ico (t + 1) (ν.colLen 0 + 1)).filter (fun u ↦ ν.rowLen (u - 1) = r))) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_Ico] at hu1 hu2
        rcases hu2 with ⟨rfl, _⟩ | ⟨⟨_, _⟩, _⟩ <;> omega
      have hd2 : Disjoint (({t} : Finset ℕ).filter (fun _ ↦ m = r))
          ((Finset.Ico (t + 1) (ν.colLen 0 + 1)).filter (fun u ↦ ν.rowLen (u - 1) = r)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_singleton, Finset.mem_Ico] at hu1 hu2
        rcases hu1 with ⟨rfl, _⟩; omega
      have hbij : ((Finset.Ico (t + 1) (ν.colLen 0 + 1)).filter
          (fun u ↦ ν.rowLen (u - 1) = r)).card =
          ((Finset.Ico t (ν.colLen 0)).filter (fun u ↦ ν.rowLen u = r)).card :=
        Finset.card_bij (fun u _ ↦ u - 1)
          (fun u hu ↦ by
            simp only [Finset.mem_filter, Finset.mem_Ico] at hu ⊢; exact ⟨by omega, hu.2⟩)
          (fun _ hu1 _ hu2 _ ↦ by simp only [Finset.mem_filter, Finset.mem_Ico] at hu1 hu2; omega)
          (fun v hv ↦ by
            simp only [Finset.mem_filter, Finset.mem_Ico] at hv
            exact ⟨v + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hv.2⟩,
              Nat.add_sub_cancel _ _⟩)
      have hsplit : (Finset.range (ν.colLen 0)).filter (fun u ↦ ν.rowLen u = r) =
          (Finset.range t).filter (fun u ↦ ν.rowLen u = r) ∪
            (Finset.Ico t (ν.colLen 0)).filter (fun u ↦ ν.rowLen u = r) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        exact ⟨fun ⟨hu, h⟩ ↦ if hut : u < t then Or.inl ⟨hut, h⟩ else Or.inr ⟨⟨by omega, hu⟩, h⟩,
          fun h ↦ h.elim (fun ⟨hut, hr'⟩ ↦ ⟨by omega, hr'⟩) (fun ⟨⟨_, hu⟩, hr'⟩ ↦ ⟨hu, hr'⟩)⟩
      have hd3 : Disjoint ((Finset.range t).filter (fun u ↦ ν.rowLen u = r))
          ((Finset.Ico t (ν.colLen 0)).filter (fun u ↦ ν.rowLen u = r)) := by
        rw [Finset.disjoint_left]; intro u hu1 hu2
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hu1 hu2; omega
      have hmid : (({t} : Finset ℕ).filter (fun _ ↦ m = r)).card = if r = m then 1 else 0 := by
        by_cases hrm : r = m
        · subst hrm; simp
        · simp [hrm, Ne.symm hrm]
      rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        hbij, hmid, hsplit, Finset.card_union_of_disjoint hd3]; omega
  rw [heq, hγ_row]

private theorem sdiffParts_singlePart_rowLen {μ : YoungDiagram} {m : ℕ} (hm : 0 < m)
    (hpart : hasPartDiagram μ m) (i : ℕ) :
    (sdiffParts μ (singlePart m)).rowLen i =
      if i < μ.colLen (m - 1) - 1 then μ.rowLen i else μ.rowLen (i + 1) := by
  set ν := sdiffParts μ (singlePart m)
  have hμ : joinParts ν (singlePart m) = μ := joinParts_sdiffParts_singlePart hm hpart
  have hcol : μ.colLen (m - 1) = ν.colLen (m - 1) + 1 := by
    rw [← hμ, colLen_joinParts]
    have hmem : (0, m - 1) ∈ singlePart m := by
      rw [singlePart, mem_iff_lt_rowLen, rowLen_shiftedStaircase]; simp
    have hlt : 0 < (singlePart m).colLen (m - 1) := mem_iff_lt_colLen.mp hmem
    have hle : (singlePart m).colLen (m - 1) ≤ 1 :=
      ((singlePart m).colLen_anti 0 (m - 1) (Nat.zero_le _)).trans (by rw [colLen_zero_singlePart])
    omega
  rw [hcol, Nat.add_sub_cancel]
  split_ifs with hi
  · have hr := joinParts_singlePart_rowLen ν hm i
    rw [hμ, ite_eq_left_iff.mpr fun h ↦ absurd hi h] at hr; exact hr.symm
  · have hr := joinParts_singlePart_rowLen ν hm (i + 1)
    rw [hμ, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel] at hr
    exact hr.symm

private theorem frobeniusCritIdx_joinParts_singlePart (ν : YoungDiagram) {m : ℕ} (hm : 0 < m) :
    (joinParts ν (singlePart m)).frobeniusCritIdx m = ν.frobeniusCritIdx m := by
  have hiff : ∀ i : ℕ,
      i < (joinParts ν (singlePart m)).frobeniusCritIdx m ↔ i < ν.frobeniusCritIdx m := fun i ↦ by
    rw [lt_frobeniusCritIdx_iff_le_rowLen, lt_frobeniusCritIdx_iff_le_rowLen,
      joinParts_singlePart_rowLen ν hm i]
    have ht_lt : ∀ u, ν.colLen (m - 1) ≤ u → ν.rowLen u < m := fun u hu ↦ by
      by_contra! hle
      have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega : m - 1 < ν.rowLen u)); omega
    split_ifs with h1 h2
    · rfl
    · have := ht_lt i (by omega); omega
    · have := ht_lt (i - 1) (by omega); have := ht_lt i (by omega); omega
  refine le_antisymm ?_ ?_
  · by_contra! hlt; exact lt_irrefl _ ((hiff _).mp hlt)
  · by_contra! hlt; exact lt_irrefl _ ((hiff _).mpr hlt)

private theorem avoidsFrobeniusTop_joinParts_singlePart (ν : YoungDiagram) {m : ℕ} (hm : 0 < m) :
    (joinParts ν (singlePart m)).AvoidsFrobeniusTop m ↔ ν.AvoidsFrobeniusTop m := by
  rw [← not_iff_not, not_avoidsFrobeniusTop_iff, not_avoidsFrobeniusTop_iff,
    frobeniusCritIdx_joinParts_singlePart ν hm]
  refine and_congr_right fun hpos ↦ ?_
  have hrow := (frobeniusCritIdx_bounds ν m).1 hpos
  have hlt_col : ν.frobeniusCritIdx m - 1 < ν.colLen (m - 1) :=
    mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
  rw [joinParts_singlePart_rowLen ν hm, ite_eq_left_iff.mpr fun h ↦ absurd hlt_col h]

private theorem frobeniusCritIdx_sdiffParts_singlePart {μ : YoungDiagram} {m : ℕ} (hm : 0 < m)
    (hpart : hasPartDiagram μ m) :
    (sdiffParts μ (singlePart m)).frobeniusCritIdx m = μ.frobeniusCritIdx m := by
  have heq := frobeniusCritIdx_joinParts_singlePart (sdiffParts μ (singlePart m)) hm
  rw [joinParts_sdiffParts_singlePart hm hpart] at heq; exact heq.symm

private theorem avoidsFrobeniusTop_sdiffParts_singlePart {μ : YoungDiagram} {m : ℕ} (hm : 0 < m)
    (hpart : hasPartDiagram μ m) :
    (sdiffParts μ (singlePart m)).AvoidsFrobeniusTop m ↔ μ.AvoidsFrobeniusTop m := by
  have hiff := avoidsFrobeniusTop_joinParts_singlePart (sdiffParts μ (singlePart m)) hm
  rw [joinParts_sdiffParts_singlePart hm hpart] at hiff; exact hiff.symm

private def raiseCritRow (s : ℕ) (la : YoungDiagram) (i : ℕ) : ℕ :=
  if i < la.frobeniusCritIdx s - 1 then la.rowLen i + 1 else la.rowLen (i + 1)

private theorem raiseCritRow_anti (s : ℕ) (la : YoungDiagram) :
    Antitone (raiseCritRow s la) := fun i j hij ↦ by
  dsimp only [raiseCritRow]
  by_cases hi : i < la.frobeniusCritIdx s - 1 <;>
    by_cases hj : j < la.frobeniusCritIdx s - 1 <;>
    simp only [hi, hj, ↓reduceIte]
  · exact Nat.add_le_add_right (la.rowLen_anti i j hij) 1
  · exact (la.rowLen_anti i (j + 1) (by omega)).trans (Nat.le_succ _)
  · omega
  · exact la.rowLen_anti (i + 1) (j + 1) (by omega)

private theorem raiseCritRow_fin_anti (s : ℕ) (la : YoungDiagram) :
    Antitone (fun i : Fin (la.colLen 0 - 1) ↦ raiseCritRow s la i) :=
  fun _ _ hij ↦ raiseCritRow_anti s la hij

private def raiseCrit (s : ℕ) (la : YoungDiagram) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (la.colLen 0 - 1) ↦ raiseCritRow s la i) (raiseCritRow_fin_anti s la)

private theorem rowLen_raiseCrit (s : ℕ) (la : YoungDiagram) (i : ℕ) :
    (raiseCrit s la).rowLen i =
      if i < la.frobeniusCritIdx s - 1 then la.rowLen i + 1 else la.rowLen (i + 1) := by
  by_cases hi : i < la.colLen 0 - 1
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [raiseCrit, rowLen_ofRowLensFin_eq_zero_of_le
      (fun u : Fin (la.colLen 0 - 1) ↦ raiseCritRow s la u) (raiseCritRow_fin_anti s la)
      (Nat.not_lt.mp hi)]
    have hle := frobeniusCritIdx_le_colLen_zero la s
    rw [ite_eq_right_iff.mpr fun h ↦ by omega]
    exact (rowLen_eq_zero_of_colLen_le (by omega : la.colLen 0 ≤ i + 1)).symm

private theorem colLen_zero_raiseCrit {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) :
    (raiseCrit s la).colLen 0 = la.colLen 0 - 1 := by
  obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hd_le := frobeniusCritIdx_le_colLen_zero la s
  refine le_antisymm (colLen_zero_ofRowLensFin_le _ _) ?_
  rcases Nat.eq_zero_or_pos (la.colLen 0 - 1) with h0 | hpos
  · omega
  · have hrow_pos : 0 < (raiseCrit s la).rowLen (la.colLen 0 - 2) := by
      rw [rowLen_raiseCrit]; split_ifs with hlt
      · omega
      · exact mem_iff_lt_rowLen.mp
          (mem_iff_lt_colLen.mpr (by omega : la.colLen 0 - 2 + 1 < la.colLen 0))
    have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow_pos); omega

private theorem card_raiseCrit {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) :
    (raiseCrit s la).card + (s + 1) = la.card := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hd_le : la.frobeniusCritIdx s ≤ la.colLen 0 := frobeniusCritIdx_le_colLen_zero la s
  rw [raiseCrit, card_ofRowLensFin (fun u : Fin (la.colLen 0 - 1) ↦ raiseCritRow s la u)
    (raiseCritRow_fin_anti s la),
    Fin.sum_univ_eq_sum_range (raiseCritRow s la) (la.colLen 0 - 1),
    card_eq_sum_range_rowLen la le_rfl]
  set d := la.frobeniusCritIdx s
  have h1 : ∑ x ∈ Finset.range (la.colLen 0 - 1), raiseCritRow s la x =
      ∑ x ∈ Finset.range (d - 1), (la.rowLen x + 1) +
        ∑ x ∈ Finset.Ico (d - 1) (la.colLen 0 - 1), la.rowLen (x + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : d - 1 ≤ la.colLen 0 - 1)]
    congr 1
    · exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_range] at hx
        dsimp only [raiseCritRow]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
    · exact Finset.sum_congr rfl fun x hx ↦ by
        rw [Finset.mem_Ico] at hx
        dsimp only [raiseCritRow]; rw [ite_eq_right_iff.mpr fun h ↦ by omega]
  have h2 : ∑ x ∈ Finset.range (d - 1), (la.rowLen x + 1) =
      (∑ x ∈ Finset.range (d - 1), la.rowLen x) + (d - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h3 : ∑ x ∈ Finset.Ico (d - 1) (la.colLen 0 - 1), la.rowLen (x + 1) =
      ∑ y ∈ Finset.Ico d (la.colLen 0), la.rowLen y :=
    Finset.sum_bij (fun x _ ↦ x + 1)
      (fun x hx ↦ by rw [Finset.mem_Ico] at hx ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun y hy ↦ by
        rw [Finset.mem_Ico] at hy
        exact ⟨y - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun _ _ ↦ rfl)
  have h4 : ∑ x ∈ Finset.range (la.colLen 0), la.rowLen x =
      (∑ x ∈ Finset.range (d - 1), la.rowLen x) + la.rowLen (d - 1) +
        ∑ y ∈ Finset.Ico d (la.colLen 0), la.rowLen y := by
    rw [← Finset.sum_range_add_sum_Ico _ hd_le, show d = (d - 1) + 1 by omega,
      Finset.sum_range_succ, Nat.add_sub_cancel]
  rw [h1, h2, h3, h4, hd_eq]; omega

private theorem rowMult_raiseCrit_of_le {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) {r : ℕ} (hr : r ≤ s) :
    (raiseCrit s la).rowMult r = la.rowMult r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · simp
  · obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
    have hd_le : la.frobeniusCritIdx s ≤ la.colLen 0 := frobeniusCritIdx_le_colLen_zero la s
    rw [rowMult_def, colLen_zero_raiseCrit hla, rowMult_def]
    refine Finset.card_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, rowLen_raiseCrit] at hi ⊢
      obtain ⟨hi_lt, hrow⟩ := hi
      have hni : ¬ i < la.frobeniusCritIdx s - 1 := fun hlt ↦ by
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hrow
        have := la.rowLen_anti i (la.frobeniusCritIdx s - 1) (by omega); omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hni] at hrow
      exact ⟨by omega, hrow⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨hk_lt, hrow⟩ := hk
      have hkd : la.frobeniusCritIdx s ≤ k := by
        by_contra! hlt
        have := la.rowLen_anti k (la.frobeniusCritIdx s - 1) (by omega); omega
      refine ⟨k - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩
      rw [rowLen_raiseCrit, ite_eq_right_iff.mpr fun h ↦ by omega,
        show k - 1 + 1 = k by omega, hrow]

private theorem frobeniusCritIdx_raiseCrit {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) :
    (raiseCrit s la).frobeniusCritIdx (s + 1) = la.frobeniusCritIdx s - 1 ∧
      (raiseCrit s la).AvoidsFrobeniusTop (s + 1) := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hup := (frobeniusCritIdx_bounds la s).2
  have hcrit : (raiseCrit s la).frobeniusCritIdx (s + 1) = la.frobeniusCritIdx s - 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt
      rw [rowLen_raiseCrit, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
        Nat.sub_add_cancel hd_pos] at hle; omega
    · rcases (by omega : la.frobeniusCritIdx s = 1 ∨ 2 ≤ la.frobeniusCritIdx s) with hd1 | hd2
      · omega
      · have hlt : la.frobeniusCritIdx s - 2 < (raiseCrit s la).frobeniusCritIdx (s + 1) := by
          rw [lt_frobeniusCritIdx_iff_le_rowLen, rowLen_raiseCrit,
            ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
          have := la.rowLen_anti (la.frobeniusCritIdx s - 2) (la.frobeniusCritIdx s - 1) (by omega)
          omega
        omega
  refine ⟨hcrit, ?_⟩
  rw [avoidsFrobeniusTop_iff_strict, hcrit]; intro hpos
  rw [rowLen_raiseCrit, ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  have := la.rowLen_anti (la.frobeniusCritIdx s - 1 - 1) (la.frobeniusCritIdx s - 1) (by omega)
  omega

private def lowerCritRow (s : ℕ) (ν : YoungDiagram) (i : ℕ) : ℕ :=
  if i < ν.frobeniusCritIdx (s + 1) then ν.rowLen i - 1
  else if i = ν.frobeniusCritIdx (s + 1) then ν.frobeniusCritIdx (s + 1) + s + 1
  else ν.rowLen (i - 1)

private theorem lowerCritRow_anti {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) :
    Antitone (fun i : Fin (ν.colLen 0 + 1) ↦ lowerCritRow s ν i) := by
  refine Fin.antitone_iff_succ_le.mpr fun u ↦ ?_
  dsimp only [lowerCritRow, Fin.val_castSucc, Fin.val_succ]
  have hstrict := (avoidsFrobeniusTop_iff_strict ν (s + 1)).mp hν
  have hup := (frobeniusCritIdx_bounds ν (s + 1)).2
  split_ifs
  all_goals try omega
  · have := ν.rowLen_anti u (u + 1) (Nat.le_succ _); omega
  · have hd_pos : 0 < ν.frobeniusCritIdx (s + 1) := by omega
    have hgt := hstrict hd_pos
    have hu_eq : (u : ℕ) = ν.frobeniusCritIdx (s + 1) - 1 := by omega
    rw [hu_eq]; omega
  · have hu_eq : (u : ℕ) = ν.frobeniusCritIdx (s + 1) := by omega
    rw [hu_eq, Nat.add_sub_cancel]; omega
  · rw [Nat.add_sub_cancel]
    exact ν.rowLen_anti ((u : ℕ) - 1) u (Nat.sub_le _ _)

private def lowerCrit (s : ℕ) (ν : YoungDiagram) : YoungDiagram :=
  if hν : ν.AvoidsFrobeniusTop (s + 1) then
    ofRowLensFin (fun i : Fin (ν.colLen 0 + 1) ↦ lowerCritRow s ν i) (lowerCritRow_anti hν)
  else ν

private theorem rowLen_lowerCrit {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) (i : ℕ) :
    (lowerCrit s ν).rowLen i =
      if i < ν.frobeniusCritIdx (s + 1) then ν.rowLen i - 1
      else if i = ν.frobeniusCritIdx (s + 1) then ν.frobeniusCritIdx (s + 1) + s + 1
      else ν.rowLen (i - 1) := by
  have hd_le := frobeniusCritIdx_le_colLen_zero ν (s + 1)
  have hdef : lowerCrit s ν =
      ofRowLensFin (fun u : Fin (ν.colLen 0 + 1) ↦ lowerCritRow s ν u) (lowerCritRow_anti hν) := by
    rw [lowerCrit]; split_ifs; rfl
  rw [hdef]
  by_cases hi : i < ν.colLen 0 + 1
  · exact rowLen_ofRowLensFin _ (lowerCritRow_anti hν) ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
    split_ifs
    · omega
    · omega
    · exact (rowLen_eq_zero_of_colLen_le (by omega : ν.colLen 0 ≤ i - 1)).symm

private theorem frobeniusCritIdx_lowerCrit {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) :
    (lowerCrit s ν).frobeniusCritIdx s = ν.frobeniusCritIdx (s + 1) + 1 ∧
      ¬ (lowerCrit s ν).AvoidsFrobeniusTop s := by
  have hup := (frobeniusCritIdx_bounds ν (s + 1)).2
  have hcrit : (lowerCrit s ν).frobeniusCritIdx s = ν.frobeniusCritIdx (s + 1) + 1 := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt
      rw [rowLen_lowerCrit hν,
        ite_eq_right_iff.mpr fun h ↦ by omega,
        ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel] at hle
      omega
    · have hlt : ν.frobeniusCritIdx (s + 1) < (lowerCrit s ν).frobeniusCritIdx s := by
        rw [lt_frobeniusCritIdx_iff_le_rowLen, rowLen_lowerCrit hν,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        omega
      omega
  refine ⟨hcrit, ?_⟩
  rw [not_avoidsFrobeniusTop_iff, hcrit, Nat.add_sub_cancel]
  refine ⟨by omega, ?_⟩
  rw [rowLen_lowerCrit hν,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  omega

private theorem lowerCrit_raiseCrit {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) :
    lowerCrit s (raiseCrit s la) = la := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  obtain ⟨hcrit, hav⟩ := frobeniusCritIdx_raiseCrit hla
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_lowerCrit hav, hcrit]
  split_ifs with h1 h2
  · rw [rowLen_raiseCrit, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Nat.add_sub_cancel]
  · subst h2; omega
  · rw [rowLen_raiseCrit, ite_eq_right_iff.mpr fun h ↦ by omega,
      show i - 1 + 1 = i by omega]

private theorem raiseCrit_lowerCrit {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) :
    raiseCrit s (lowerCrit s ν) = ν := by
  obtain ⟨hcrit, _⟩ := frobeniusCritIdx_lowerCrit hν
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_raiseCrit, hcrit, Nat.add_sub_cancel]
  split_ifs with hi
  · rw [rowLen_lowerCrit hν, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hi; omega
  · rw [rowLen_lowerCrit hν,
      ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel]

private theorem colLen_zero_lowerCrit {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) :
    (lowerCrit s ν).colLen 0 = ν.colLen 0 + 1 := by
  obtain ⟨_, hnot⟩ := frobeniusCritIdx_lowerCrit hν
  have hc := colLen_zero_raiseCrit hnot
  rw [raiseCrit_lowerCrit hν] at hc
  obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff (lowerCrit s ν) s).mp hnot
  have hd_le := frobeniusCritIdx_le_colLen_zero (lowerCrit s ν) s
  omega

private theorem card_lowerCrit {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) :
    (lowerCrit s ν).card = ν.card + (s + 1) := by
  obtain ⟨_, hnot⟩ := frobeniusCritIdx_lowerCrit hν
  have hc := card_raiseCrit hnot
  rwa [raiseCrit_lowerCrit hν, eq_comm] at hc

private theorem rowMult_lowerCrit_of_le {s : ℕ} {ν : YoungDiagram}
    (hν : ν.AvoidsFrobeniusTop (s + 1)) {r : ℕ} (hr : r ≤ s) :
    (lowerCrit s ν).rowMult r = ν.rowMult r := by
  obtain ⟨_, hnot⟩ := frobeniusCritIdx_lowerCrit hν
  have hm := rowMult_raiseCrit_of_le hnot hr
  rwa [raiseCrit_lowerCrit hν, eq_comm] at hm

/-! ### Pair Weight and Length Projections -/

/-- Total weight `(shiftedStaircase j (2 * p.1)).card + p.2.card` of a pair `p = (k, λ)`
representing `(Δ_{j, 2k}, λ)`. -/
def pairWeight (j : ℕ) (p : ℕ × YoungDiagram) : ℕ :=
  (shiftedStaircase j (2 * p.1)).card + p.2.card

/-- Definitional unfolding of `pairWeight`. -/
theorem pairWeight_def (j : ℕ) (p : ℕ × YoungDiagram) :
    pairWeight j p = (shiftedStaircase j (2 * p.1)).card + p.2.card := by rfl

/-- Evaluation of `pairWeight` on an explicit pair `(k, la)`. -/
@[simp, grind =]
theorem pairWeight_mk (j k : ℕ) (la : YoungDiagram) :
    pairWeight j (k, la) = (shiftedStaircase j (2 * k)).card + la.card := by rfl

/-- Total length `2 * p.1 + p.2.colLen 0` of a pair `p = (k, λ)` representing `(Δ_{j, 2k}, λ)`. -/
def pairLen (p : ℕ × YoungDiagram) : ℕ :=
  2 * p.1 + p.2.colLen 0

/-- Definitional unfolding of `pairLen`. -/
theorem pairLen_def (p : ℕ × YoungDiagram) :
    pairLen p = 2 * p.1 + p.2.colLen 0 := by rfl

/-- Evaluation of `pairLen` on an explicit pair `(k, la)`. -/
@[simp, grind =]
theorem pairLen_mk (k : ℕ) (la : YoungDiagram) :
    pairLen (k, la) = 2 * k + la.colLen 0 := by rfl

/-! ### Forward Single-Step Map `phiStep` ($\phi_j$) -/

/-- First-branch diagram transformation of $\phi_j$ at shift `s = j + 2k`: deletes row `d_s^λ - 1`
(equal to `d_s^λ + s`), adds `1` to the `d_s^λ - 1` largest finite parts, and inserts a part
`1 + s`. -/
def phiCase1Diag (s : ℕ) (la : YoungDiagram) : YoungDiagram :=
  joinParts (raiseCrit s la) (singlePart (1 + s))

private theorem phiCase1Diag_def (s : ℕ) (la : YoungDiagram) :
    phiCase1Diag s la = joinParts (raiseCrit s la) (singlePart (1 + s)) := by rfl

/-- Second-branch diagram transformation of $\phi_j$ at shift `s = j + 2(k - 1)`: subtracts `1`
from the `d_{s + 2}^λ` largest finite parts and inserts the two parts `d_{s + 2}^λ + s + 2` and
`1 + s`. -/
def phiCase2Diag (s : ℕ) (la : YoungDiagram) : YoungDiagram :=
  joinParts (lowerCrit (1 + s) la) (singlePart (1 + s))

private theorem phiCase2Diag_def (s : ℕ) (la : YoungDiagram) :
    phiCase2Diag s la = joinParts (lowerCrit (1 + s) la) (singlePart (1 + s)) := by rfl

/-- Single-step forward map $\phi_j$ on pairs `(k, λ)` representing `(Δ_{j, 2k}, λ)`, acting as the
identity on the stopping set `{Δ_{j, 0}} × ℱ_j` (`p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j`). -/
def phiStep (j : ℕ) (p : ℕ × YoungDiagram) : ℕ × YoungDiagram :=
  if ¬ p.2.AvoidsFrobeniusTop (j + 2 * p.1) then
    (p.1, phiCase1Diag (j + 2 * p.1) p.2)
  else if 1 ≤ p.1 then
    (p.1 - 1, phiCase2Diag (j + 2 * (p.1 - 1)) p.2)
  else
    p

/-- Definitional unfolding of `phiStep`. -/
theorem phiStep_def (j : ℕ) (p : ℕ × YoungDiagram) :
    phiStep j p =
      if ¬ p.2.AvoidsFrobeniusTop (j + 2 * p.1) then
        (p.1, phiCase1Diag (j + 2 * p.1) p.2)
      else if 1 ≤ p.1 then
        (p.1 - 1, phiCase2Diag (j + 2 * (p.1 - 1)) p.2)
      else
        p := by rfl

/-- Evaluation of `phiStep` when `¬ la.AvoidsFrobeniusTop (j + 2 * k)`. -/
theorem phiStep_of_not_avoidsFrobeniusTop (j k : ℕ) {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)) :
    phiStep j (k, la) = (k, phiCase1Diag (j + 2 * k) la) := by
  rw [phiStep_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `phiStep` when `1 ≤ k` and `la.AvoidsFrobeniusTop (j + 2 * k)`. -/
theorem phiStep_of_pos_of_avoidsFrobeniusTop (j : ℕ) {k : ℕ} {la : YoungDiagram}
    (hk : 1 ≤ k) (hla : la.AvoidsFrobeniusTop (j + 2 * k)) :
    phiStep j (k, la) = (k - 1, phiCase2Diag (j + 2 * (k - 1)) la) := by
  rw [phiStep_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `phiStep` on `(k + 1, la)` when `la.AvoidsFrobeniusTop (j + 2 * k + 2)`. -/
theorem phiStep_succ_of_avoidsFrobeniusTop (j k : ℕ) {la : YoungDiagram}
    (hla : la.AvoidsFrobeniusTop (j + 2 * k + 2)) :
    phiStep j (k + 1, la) = (k, phiCase2Diag (j + 2 * k) la) := by
  have hla' : la.AvoidsFrobeniusTop (j + 2 * (k + 1)) := by
    rwa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega]
  simpa using phiStep_of_pos_of_avoidsFrobeniusTop j (Nat.succ_pos k) hla'

/-- Stopping-set evaluation of `phiStep` at `k = 0` when `la.AvoidsFrobeniusTop j`. -/
theorem phiStep_zero_of_avoidsFrobeniusTop (j : ℕ) {la : YoungDiagram}
    (hla : la.AvoidsFrobeniusTop j) :
    phiStep j (0, la) = (0, la) := by
  rw [phiStep_def]; dsimp only
  have hla0 : la.AvoidsFrobeniusTop (j + 2 * 0) := by simpa using hla
  split_ifs <;> first | rfl | contradiction

/-- Stopping-set evaluation of `phiStep` when `p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j`. -/
theorem phiStep_of_stopping (j : ℕ) {p : ℕ × YoungDiagram}
    (hp : p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j) :
    phiStep j p = p := by
  rcases p with ⟨k, la⟩
  rcases hp with ⟨rfl, hla⟩
  exact phiStep_zero_of_avoidsFrobeniusTop j hla

private theorem colLen_raiseCrit_self {s : ℕ} {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop s) :
    (raiseCrit s la).colLen s = la.colLen s - 1 := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hd_col : la.frobeniusCritIdx s ≤ la.colLen s := by
    have hmem : (la.frobeniusCritIdx s - 1, s) ∈ la := mem_iff_lt_rowLen.mpr (by omega)
    have hlt := mem_iff_lt_colLen.mp hmem; omega
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hrow := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
    rw [rowLen_raiseCrit, ite_eq_right_iff.mpr fun h ↦ by omega] at hrow
    have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow); omega
  · rcases Nat.eq_zero_or_pos (la.colLen s - 1) with h0 | hpos
    · omega
    · have hrow : s < (raiseCrit s la).rowLen (la.colLen s - 2) := by
        rw [rowLen_raiseCrit]; split_ifs with hlt
        · have := la.rowLen_anti (la.colLen s - 2) (la.frobeniusCritIdx s - 1) (by omega); omega
        · exact mem_iff_lt_rowLen.mp
            (mem_iff_lt_colLen.mpr (by omega : la.colLen s - 2 + 1 < la.colLen s))
      have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow); omega

/-- Piecewise 0-indexed row-length formula for `phiCase1Diag s la` when
`¬ la.AvoidsFrobeniusTop s`: with `d = la.frobeniusCritIdx s` and `t = la.colLen s`
(`1 ≤ d ≤ t ≤ la.colLen 0`), rows `< d - 1` equal `la.rowLen i + 1`, rows `d - 1 ≤ i < t - 1`
equal `la.rowLen (i + 1)`, row `t - 1` equals `1 + s`, and rows `≥ t` equal `la.rowLen i`. -/
theorem rowLen_phiCase1Diag {s : ℕ} {la : YoungDiagram} (hla : ¬ la.AvoidsFrobeniusTop s)
    (i : ℕ) :
    (phiCase1Diag s la).rowLen i =
      if i < la.frobeniusCritIdx s - 1 then la.rowLen i + 1
      else if i < la.colLen s - 1 then la.rowLen (i + 1)
      else if i = la.colLen s - 1 then 1 + s
      else la.rowLen i := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff la s).mp hla
  have hd_col : la.frobeniusCritIdx s ≤ la.colLen s := by
    have hmem : (la.frobeniusCritIdx s - 1, s) ∈ la := mem_iff_lt_rowLen.mpr (by omega)
    have hlt := mem_iff_lt_colLen.mp hmem; omega
  rw [phiCase1Diag_def, joinParts_singlePart_rowLen _ (by omega : 0 < 1 + s),
    show 1 + s - 1 = s by omega, colLen_raiseCrit_self hla, rowLen_raiseCrit, rowLen_raiseCrit]
  split_ifs
  all_goals first | rfl | omega | (congr 1; omega)

/-- Piecewise 0-indexed row-length formula for `(phiStep j (k, la)).2` when
`¬ la.AvoidsFrobeniusTop (j + 2 * k)`. -/
theorem rowLen_phiStep_case1 (j k : ℕ) {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)) (i : ℕ) :
    (phiStep j (k, la)).2.rowLen i =
      if i < la.frobeniusCritIdx (j + 2 * k) - 1 then la.rowLen i + 1
      else if i < la.colLen (j + 2 * k) - 1 then la.rowLen (i + 1)
      else if i = la.colLen (j + 2 * k) - 1 then 1 + j + 2 * k
      else la.rowLen i := by
  rw [phiStep_of_not_avoidsFrobeniusTop j k hla]
  simpa only [Nat.add_assoc] using rowLen_phiCase1Diag hla i

private theorem colLen_lowerCrit_succ {s : ℕ} {la : YoungDiagram}
    (hla : la.AvoidsFrobeniusTop (s + 2)) :
    (lowerCrit (1 + s) la).colLen s = la.colLen s + 1 := by
  have hla' : la.AvoidsFrobeniusTop ((1 + s) + 1) := by
    rwa [show (1 + s) + 1 = s + 2 by omega]
  have hstrict := (avoidsFrobeniusTop_iff_strict la (s + 2)).mp hla
  have hd_col : la.frobeniusCritIdx (s + 2) ≤ la.colLen s := by
    rcases Nat.eq_zero_or_pos (la.frobeniusCritIdx (s + 2)) with h0 | hpos
    · omega
    · have hgt := hstrict hpos
      have hmem : (la.frobeniusCritIdx (s + 2) - 1, s) ∈ la := mem_iff_lt_rowLen.mpr (by omega)
      have hlt := mem_iff_lt_colLen.mp hmem; omega
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    have hrow := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hlt)
    rw [rowLen_lowerCrit hla', show 1 + s + 1 = s + 2 by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel] at hrow
    have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow); omega
  · have hrow : s < (lowerCrit (1 + s) la).rowLen (la.colLen s) := by
      rw [rowLen_lowerCrit hla', show 1 + s + 1 = s + 2 by omega]
      by_cases h1 : la.colLen s = la.frobeniusCritIdx (s + 2)
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_left_iff.mpr fun h ↦ absurd h1 h]; omega
      · rw [ite_eq_right_iff.mpr fun h ↦ by omega,
          ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        exact mem_iff_lt_rowLen.mp
          (mem_iff_lt_colLen.mpr (by omega : la.colLen s - 1 < la.colLen s))
    have hcol := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hrow); omega

/-- Piecewise 0-indexed row-length formula for `phiCase2Diag s la` when
`la.AvoidsFrobeniusTop (s + 2)`. -/
theorem rowLen_phiCase2Diag {s : ℕ} {la : YoungDiagram} (hla : la.AvoidsFrobeniusTop (s + 2))
    (i : ℕ) :
    (phiCase2Diag s la).rowLen i =
      if i < la.frobeniusCritIdx (s + 2) then la.rowLen i - 1
      else if i = la.frobeniusCritIdx (s + 2) then la.frobeniusCritIdx (s + 2) + s + 2
      else if i < la.colLen s + 1 then la.rowLen (i - 1)
      else if i = la.colLen s + 1 then 1 + s
      else la.rowLen (i - 2) := by
  have hla' : la.AvoidsFrobeniusTop ((1 + s) + 1) := by
    rwa [show (1 + s) + 1 = s + 2 by omega]
  have hstrict := (avoidsFrobeniusTop_iff_strict la (s + 2)).mp hla
  have hd_col : la.frobeniusCritIdx (s + 2) ≤ la.colLen s := by
    rcases Nat.eq_zero_or_pos (la.frobeniusCritIdx (s + 2)) with h0 | hpos
    · omega
    · have hgt := hstrict hpos
      have hmem : (la.frobeniusCritIdx (s + 2) - 1, s) ∈ la := mem_iff_lt_rowLen.mpr (by omega)
      have hlt := mem_iff_lt_colLen.mp hmem; omega
  rw [phiCase2Diag_def, joinParts_singlePart_rowLen _ (by omega : 0 < 1 + s),
    show 1 + s - 1 = s by omega, colLen_lowerCrit_succ hla,
    rowLen_lowerCrit hla', rowLen_lowerCrit hla', show 1 + s + 1 = s + 2 by omega]
  split_ifs
  all_goals first | rfl | omega

/-- Piecewise 0-indexed row-length formula for `(phiStep j (k + 1, la)).2` when
`la.AvoidsFrobeniusTop (j + 2 * k + 2)`. -/
theorem rowLen_phiStep_case2 (j k : ℕ) {la : YoungDiagram}
    (hla : la.AvoidsFrobeniusTop (j + 2 * k + 2)) (i : ℕ) :
    (phiStep j (k + 1, la)).2.rowLen i =
      if i < la.frobeniusCritIdx (j + 2 * k + 2) then la.rowLen i - 1
      else if i = la.frobeniusCritIdx (j + 2 * k + 2) then
        la.frobeniusCritIdx (j + 2 * k + 2) + j + 2 * k + 2
      else if i < la.colLen (j + 2 * k) + 1 then la.rowLen (i - 1)
      else if i = la.colLen (j + 2 * k) + 1 then 1 + j + 2 * k
      else la.rowLen (i - 2) := by
  rw [phiStep_succ_of_avoidsFrobeniusTop j k hla]
  have hr := rowLen_phiCase2Diag (s := j + 2 * k) hla i
  dsimp only; rw [hr]; split_ifs <;> omega

/-- Total weight conservation `pairWeight j (phiStep j p) = pairWeight j p` for all `j` and `p`. -/
@[simp]
theorem pairWeight_phiStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairWeight j (phiStep j p) = pairWeight j p := by
  rcases p with ⟨k, la⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · rw [phiStep_of_not_avoidsFrobeniusTop j k hla, pairWeight_mk, pairWeight_mk,
      phiCase1Diag_def, card_joinParts, card_singlePart (by omega)]
    have hc := card_raiseCrit hla; omega
  · push Not at hla
    rcases k with _ | k
    · rw [phiStep_zero_of_avoidsFrobeniusTop j (by simpa using hla)]
    · have hla' : la.AvoidsFrobeniusTop (j + 2 * k + 2) := by
        simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using hla
      have hla'' : la.AvoidsFrobeniusTop ((1 + (j + 2 * k)) + 1) := by
        simpa [show (1 + (j + 2 * k)) + 1 = j + 2 * k + 2 by omega] using hla'
      rw [phiStep_succ_of_avoidsFrobeniusTop j k hla', pairWeight_mk, pairWeight_mk,
        phiCase2Diag_def, card_joinParts, card_lowerCrit hla'', card_singlePart (by omega),
        show 2 * (k + 1) = 2 * k + 1 + 1 by omega, card_shiftedStaircase_succ,
        card_shiftedStaircase_succ]
      omega

/-- Total length conservation `pairLen (phiStep j p) = pairLen p` for all `j` and `p`. -/
@[simp]
theorem pairLen_phiStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairLen (phiStep j p) = pairLen p := by
  rcases p with ⟨k, la⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · obtain ⟨hd_pos, _⟩ := (not_avoidsFrobeniusTop_iff la (j + 2 * k)).mp hla
    have hd_le := frobeniusCritIdx_le_colLen_zero la (j + 2 * k)
    rw [phiStep_of_not_avoidsFrobeniusTop j k hla, pairLen_mk, pairLen_mk, phiCase1Diag_def,
      colLen_joinParts, colLen_zero_raiseCrit hla, colLen_zero_singlePart]
    omega
  · push Not at hla
    rcases k with _ | k
    · rw [phiStep_zero_of_avoidsFrobeniusTop j (by simpa using hla)]
    · have hla' : la.AvoidsFrobeniusTop (j + 2 * k + 2) := by
        simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using hla
      have hla'' : la.AvoidsFrobeniusTop ((1 + (j + 2 * k)) + 1) := by
        simpa [show (1 + (j + 2 * k)) + 1 = j + 2 * k + 2 by omega] using hla'
      rw [phiStep_succ_of_avoidsFrobeniusTop j k hla', pairLen_mk, pairLen_mk, phiCase2Diag_def,
        colLen_joinParts, colLen_zero_lowerCrit hla'', colLen_zero_singlePart]
      omega

/-- Small-part multiplicity conservation `(phiStep j p).2.rowMult r = p.2.rowMult r` for all
`r ≤ j`. -/
theorem rowMult_phiStep_of_le (j : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (phiStep j p).2.rowMult r = p.2.rowMult r := by
  rcases p with ⟨k, la⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · rw [phiStep_of_not_avoidsFrobeniusTop j k hla]; dsimp only
    rw [phiCase1Diag_def, rowMult_joinParts, rowMult_raiseCrit_of_le hla (by omega),
      rowMult_singlePart (by omega), ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  · push Not at hla
    rcases k with _ | k
    · rw [phiStep_zero_of_avoidsFrobeniusTop j (by simpa using hla)]
    · have hla' : la.AvoidsFrobeniusTop (j + 2 * k + 2) := by
        simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using hla
      have hla'' : la.AvoidsFrobeniusTop ((1 + (j + 2 * k)) + 1) := by
        simpa [show (1 + (j + 2 * k)) + 1 = j + 2 * k + 2 by omega] using hla'
      rw [phiStep_succ_of_avoidsFrobeniusTop j k hla']; dsimp only
      rw [phiCase2Diag_def, rowMult_joinParts, rowMult_lowerCrit_of_le hla'' (by omega),
        rowMult_singlePart (by omega), ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]

/-- Part-containment conservation `hasPartDiagram (phiStep j p).2 r ↔ hasPartDiagram p.2 r` for all
`r ≤ j` (in particular at `r = j`). -/
theorem hasPartDiagram_phiStep_of_le_iff (j : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    hasPartDiagram (phiStep j p).2 r ↔ hasPartDiagram p.2 r := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_phiStep_of_le j p hr]

/-- Part-`j` containment conservation under `phiStep j`. -/
theorem hasPartDiagram_phiStep_iff (j : ℕ) (p : ℕ × YoungDiagram) :
    hasPartDiagram (phiStep j p).2 j ↔ hasPartDiagram p.2 j :=
  hasPartDiagram_phiStep_of_le_iff j p le_rfl

/-! ### Backward Single-Step Map `psiStep` ($\psi_j$) -/

/-- First-branch diagram transformation of $\psi_j$ at shift `s = j + 2k`: adds `1` to the
`d_{1 + s}^μ - 1` largest finite parts and deletes the two parts `d_{1 + s}^μ + 1 + s` and
`1 + s`. -/
def psiCase1Diag (s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  raiseCrit (1 + s) (sdiffParts μ (singlePart (1 + s)))

private theorem psiCase1Diag_def (s : ℕ) (μ : YoungDiagram) :
    psiCase1Diag s μ = raiseCrit (1 + s) (sdiffParts μ (singlePart (1 + s))) := by rfl

/-- Second-branch diagram transformation of $\psi_j$ at shift `s = j + 2k`: deletes one part
`1 + s`, subtracts `1` from the `d_{1 + s}^μ` largest finite parts, and inserts
`d_{1 + s}^μ + 1 + s`. -/
def psiCase2Diag (s : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  lowerCrit s (sdiffParts μ (singlePart (1 + s)))

private theorem psiCase2Diag_def (s : ℕ) (μ : YoungDiagram) :
    psiCase2Diag s μ = lowerCrit s (sdiffParts μ (singlePart (1 + s))) := by rfl

/-- Single-step backward map $\psi_j$ on pairs `(k, μ)` representing `(Δ_{j, 2k}, μ)`, acting as
the identity on the stopping set `¬ hasPartDiagram p.2 (1 + j + 2 * p.1)`. -/
def psiStep (j : ℕ) (p : ℕ × YoungDiagram) : ℕ × YoungDiagram :=
  if hasPartDiagram p.2 (1 + j + 2 * p.1) then
    if ¬ p.2.AvoidsFrobeniusTop (1 + j + 2 * p.1) then
      (p.1 + 1, psiCase1Diag (j + 2 * p.1) p.2)
    else
      (p.1, psiCase2Diag (j + 2 * p.1) p.2)
  else
    p

/-- Definitional unfolding of `psiStep`. -/
theorem psiStep_def (j : ℕ) (p : ℕ × YoungDiagram) :
    psiStep j p =
      if hasPartDiagram p.2 (1 + j + 2 * p.1) then
        if ¬ p.2.AvoidsFrobeniusTop (1 + j + 2 * p.1) then
          (p.1 + 1, psiCase1Diag (j + 2 * p.1) p.2)
        else
          (p.1, psiCase2Diag (j + 2 * p.1) p.2)
      else
        p := by rfl

/-- Evaluation of `psiStep` when `¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k)` and
`hasPartDiagram μ (1 + j + 2 * k)`. -/
theorem psiStep_of_not_avoidsFrobeniusTop (j k : ℕ) {μ : YoungDiagram}
    (hμ : ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k))
    (hpart : hasPartDiagram μ (1 + j + 2 * k)) :
    psiStep j (k, μ) = (k + 1, psiCase1Diag (j + 2 * k) μ) := by
  rw [psiStep_def]; dsimp only; split_ifs; rfl

/-- Evaluation of `psiStep` when `μ.AvoidsFrobeniusTop (1 + j + 2 * k)` and
`hasPartDiagram μ (1 + j + 2 * k)`. -/
theorem psiStep_of_avoidsFrobeniusTop (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k))
    (hpart : hasPartDiagram μ (1 + j + 2 * k)) :
    psiStep j (k, μ) = (k, psiCase2Diag (j + 2 * k) μ) := by
  rw [psiStep_def]; dsimp only; split_ifs; rfl

/-- Stopping-set evaluation of `psiStep` on `(k, μ)` when `¬ hasPartDiagram μ (1 + j + 2 * k)`. -/
theorem psiStep_of_not_hasPartDiagram (j k : ℕ) {μ : YoungDiagram}
    (hnot : ¬ hasPartDiagram μ (1 + j + 2 * k)) :
    psiStep j (k, μ) = (k, μ) := by
  rw [psiStep_def]; dsimp only; split_ifs; rfl

/-- Stopping-set evaluation of `psiStep` when `¬ hasPartDiagram p.2 (1 + j + 2 * p.1)`. -/
theorem psiStep_of_stopping (j : ℕ) {p : ℕ × YoungDiagram}
    (hp : ¬ hasPartDiagram p.2 (1 + j + 2 * p.1)) :
    psiStep j p = p := by
  rcases p with ⟨k, μ⟩
  exact psiStep_of_not_hasPartDiagram j k hp

/-- Piecewise 0-indexed row-length formula for `psiCase1Diag s μ` when
`¬ μ.AvoidsFrobeniusTop (1 + s)` and `hasPartDiagram μ (1 + s)`. -/
theorem rowLen_psiCase1Diag {s : ℕ} {μ : YoungDiagram}
    (hμ : ¬ μ.AvoidsFrobeniusTop (1 + s)) (hpart : hasPartDiagram μ (1 + s)) (i : ℕ) :
    (psiCase1Diag s μ).rowLen i =
      if i < μ.frobeniusCritIdx (1 + s) - 1 then μ.rowLen i + 1
      else if i < μ.colLen s - 2 then μ.rowLen (i + 1)
      else μ.rowLen (i + 2) := by
  obtain ⟨hd_pos, hd_eq⟩ := (not_avoidsFrobeniusTop_iff μ (1 + s)).mp hμ
  have hrm : 0 < μ.rowMult (1 + s) := (hasPartDiagram_of_pos (by omega)).mp hpart
  obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (by rwa [rowMult_def] at hrm)
  rw [Finset.mem_filter, Finset.mem_range] at hidx
  have hidx_col : idx < μ.colLen s := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
  have hd_lt_idx : μ.frobeniusCritIdx (1 + s) - 1 < idx := by
    by_contra! hle
    have := μ.rowLen_anti idx (μ.frobeniusCritIdx (1 + s) - 1) hle; omega
  have hcrit := frobeniusCritIdx_sdiffParts_singlePart (by omega : 0 < 1 + s) hpart
  rw [psiCase1Diag_def, rowLen_raiseCrit, hcrit,
    sdiffParts_singlePart_rowLen (by omega : 0 < 1 + s) hpart,
    sdiffParts_singlePart_rowLen (by omega : 0 < 1 + s) hpart,
    show 1 + s - 1 = s by omega]
  split_ifs
  all_goals first | rfl | omega

/-- Piecewise 0-indexed row-length formula for `(psiStep j (k, μ)).2` when
`¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k)` and `hasPartDiagram μ (1 + j + 2 * k)`. -/
theorem rowLen_psiStep_case1 (j k : ℕ) {μ : YoungDiagram}
    (hμ : ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k))
    (hpart : hasPartDiagram μ (1 + j + 2 * k)) (i : ℕ) :
    (psiStep j (k, μ)).2.rowLen i =
      if i < μ.frobeniusCritIdx (1 + j + 2 * k) - 1 then μ.rowLen i + 1
      else if i < μ.colLen (j + 2 * k) - 2 then μ.rowLen (i + 1)
      else μ.rowLen (i + 2) := by
  rw [psiStep_of_not_avoidsFrobeniusTop j k hμ hpart]
  have h1 : ¬ μ.AvoidsFrobeniusTop (1 + (j + 2 * k)) := by simpa [Nat.add_assoc] using hμ
  have h2 : hasPartDiagram μ (1 + (j + 2 * k)) := by simpa [Nat.add_assoc] using hpart
  simpa [Nat.add_assoc] using rowLen_psiCase1Diag h1 h2 i

/-- Piecewise 0-indexed row-length formula for `psiCase2Diag s μ` when
`μ.AvoidsFrobeniusTop (1 + s)` and `hasPartDiagram μ (1 + s)`. -/
theorem rowLen_psiCase2Diag {s : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + s)) (hpart : hasPartDiagram μ (1 + s)) (i : ℕ) :
    (psiCase2Diag s μ).rowLen i =
      if i < μ.frobeniusCritIdx (1 + s) then μ.rowLen i - 1
      else if i = μ.frobeniusCritIdx (1 + s) then μ.frobeniusCritIdx (1 + s) + 1 + s
      else if i < μ.colLen s then μ.rowLen (i - 1)
      else μ.rowLen i := by
  have hμ' : (sdiffParts μ (singlePart (1 + s))).AvoidsFrobeniusTop (s + 1) := by
    rw [show s + 1 = 1 + s by omega]
    exact (avoidsFrobeniusTop_sdiffParts_singlePart (by omega : 0 < 1 + s) hpart).mpr hμ
  have hcrit : (sdiffParts μ (singlePart (1 + s))).frobeniusCritIdx (s + 1) =
      μ.frobeniusCritIdx (1 + s) := by
    rw [show s + 1 = 1 + s by omega]
    exact frobeniusCritIdx_sdiffParts_singlePart (by omega : 0 < 1 + s) hpart
  have hrm : 0 < μ.rowMult (1 + s) := (hasPartDiagram_of_pos (by omega)).mp hpart
  obtain ⟨idx, hidx⟩ := Finset.card_pos.mp (by rwa [rowMult_def] at hrm)
  rw [Finset.mem_filter, Finset.mem_range] at hidx
  have hidx_col : idx < μ.colLen s := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by omega))
  have hd_lt_col : μ.frobeniusCritIdx (1 + s) < μ.colLen s := by
    rcases Nat.eq_zero_or_pos (μ.frobeniusCritIdx (1 + s)) with h0 | hpos
    · omega
    · have hgt := (avoidsFrobeniusTop_iff_strict μ (1 + s)).mp hμ hpos
      have hd_lt_idx : μ.frobeniusCritIdx (1 + s) - 1 < idx := by
        by_contra! hle
        have := μ.rowLen_anti idx (μ.frobeniusCritIdx (1 + s) - 1) hle; omega
      omega
  rw [psiCase2Diag_def, rowLen_lowerCrit hμ', hcrit,
    sdiffParts_singlePart_rowLen (by omega : 0 < 1 + s) hpart,
    sdiffParts_singlePart_rowLen (by omega : 0 < 1 + s) hpart,
    show 1 + s - 1 = s by omega]
  split_ifs
  all_goals first | rfl | omega | (congr 1; omega)

/-- Piecewise 0-indexed row-length formula for `(psiStep j (k, μ)).2` when
`μ.AvoidsFrobeniusTop (1 + j + 2 * k)` and `hasPartDiagram μ (1 + j + 2 * k)`. -/
theorem rowLen_psiStep_case2 (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k))
    (hpart : hasPartDiagram μ (1 + j + 2 * k)) (i : ℕ) :
    (psiStep j (k, μ)).2.rowLen i =
      if i < μ.frobeniusCritIdx (1 + j + 2 * k) then μ.rowLen i - 1
      else if i = μ.frobeniusCritIdx (1 + j + 2 * k) then
        μ.frobeniusCritIdx (1 + j + 2 * k) + 1 + j + 2 * k
      else if i < μ.colLen (j + 2 * k) then μ.rowLen (i - 1)
      else μ.rowLen i := by
  rw [psiStep_of_avoidsFrobeniusTop j k hμ hpart]
  have h1 : μ.AvoidsFrobeniusTop (1 + (j + 2 * k)) := by simpa [Nat.add_assoc] using hμ
  have h2 : hasPartDiagram μ (1 + (j + 2 * k)) := by simpa [Nat.add_assoc] using hpart
  have hr := rowLen_psiCase2Diag h1 h2 i
  dsimp only; rw [show 1 + (j + 2 * k) = 1 + j + 2 * k by omega] at hr
  rw [hr]; split_ifs <;> omega

/-- When `1 ≤ μ.frobeniusCritIdx (1 + s)`, `psiCase2Diag s μ` decreases the multiplicity of
part `1 + s` by `1`. -/
theorem rowMult_psiCase2Diag_target_of_pos {s : ℕ} {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + s)) (hpart : hasPartDiagram μ (1 + s))
    (hd : 1 ≤ μ.frobeniusCritIdx (1 + s)) :
    (psiCase2Diag s μ).rowMult (1 + s) = μ.rowMult (1 + s) - 1 := by
  set ν := sdiffParts μ (singlePart (1 + s))
  have hν_av : ν.AvoidsFrobeniusTop (s + 1) := by
    rw [show s + 1 = 1 + s by omega]
    exact (avoidsFrobeniusTop_sdiffParts_singlePart (by omega : 0 < 1 + s) hpart).mpr hμ
  have hν_crit : ν.frobeniusCritIdx (s + 1) = μ.frobeniusCritIdx (1 + s) := by
    rw [show s + 1 = 1 + s by omega]
    exact frobeniusCritIdx_sdiffParts_singlePart (by omega : 0 < 1 + s) hpart
  have hν_mult : ν.rowMult (1 + s) = μ.rowMult (1 + s) - 1 := by
    rw [rowMult_sdiffParts, rowMult_singlePart (by omega : 0 < 1 + s)]; simp
  change (lowerCrit s ν).rowMult (1 + s) = μ.rowMult (1 + s) - 1
  rw [← hν_mult, rowMult_def, colLen_zero_lowerCrit hν_av, rowMult_def]
  refine Finset.card_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun i1 hi1 i2 hi2 h ↦ ?_)
    (fun u hu ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, rowLen_lowerCrit hν_av] at hi ⊢
    obtain ⟨hi_lt, hrow⟩ := hi
    have hn1 : ¬ i < ν.frobeniusCritIdx (s + 1) := fun hlt ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h] at hrow
      have hgt := (avoidsFrobeniusTop_iff_strict ν (s + 1)).mp hν_av (by omega)
      have := ν.rowLen_anti i (ν.frobeniusCritIdx (s + 1) - 1) (by omega); omega
    have hn2 : ¬ i = ν.frobeniusCritIdx (s + 1) := fun heq ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
        ite_eq_left_iff.mpr fun h ↦ absurd heq h] at hrow
      omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
      ite_eq_right_iff.mpr fun h ↦ absurd h hn2] at hrow
    exact ⟨by omega, hrow⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
    have hgt : ∀ x : ℕ, x < ν.colLen 0 + 1 ∧ (lowerCrit s ν).rowLen x = 1 + s → 0 < x :=
      fun x hx ↦ by
        by_contra! h0
        have hx0 : x = 0 := by omega
        subst hx0
        rw [rowLen_lowerCrit hν_av, ite_eq_left_iff.mpr fun h ↦ by omega] at hx
        have := (avoidsFrobeniusTop_iff_strict ν (s + 1)).mp hν_av (by omega)
        have := ν.rowLen_anti 0 (ν.frobeniusCritIdx (s + 1) - 1) (by omega); omega
    have := hgt i1 hi1; have := hgt i2 hi2; omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hu
    obtain ⟨hu_lt, hrow⟩ := hu
    have hud : ν.frobeniusCritIdx (s + 1) ≤ u := by
      by_contra! hlt
      have hle := lt_frobeniusCritIdx_iff_le_rowLen.mp hlt; omega
    refine ⟨u + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩,
      Nat.add_sub_cancel _ _⟩
    rw [rowLen_lowerCrit hν_av, ite_eq_right_iff.mpr fun h ↦ by omega,
      ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel, hrow]

/-! ### Branchwise and Active-Domain Inverse Bijections -/

/-- First-branch forward step theorem: for `¬ la.AvoidsFrobeniusTop (j + 2 * k)`,
`phiStep j (k, la) = (k, μ)` satisfies `μ.AvoidsFrobeniusTop (1 + j + 2 * k)`,
`hasPartDiagram μ (1 + j + 2 * k)`,
`μ.frobeniusCritIdx (1 + j + 2 * k) = la.frobeniusCritIdx (j + 2 * k) - 1`, and
`psiStep j (phiStep j (k, la)) = (k, la)`. -/
theorem phiPsi_branch1_forward (j k : ℕ) {la : YoungDiagram}
    (hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)) :
    (phiStep j (k, la)).1 = k ∧
      (phiStep j (k, la)).2.AvoidsFrobeniusTop (1 + j + 2 * k) ∧
      hasPartDiagram (phiStep j (k, la)).2 (1 + j + 2 * k) ∧
      (phiStep j (k, la)).2.frobeniusCritIdx (1 + j + 2 * k) =
        la.frobeniusCritIdx (j + 2 * k) - 1 ∧
      psiStep j (phiStep j (k, la)) = (k, la) := by
  set s := j + 2 * k
  have hm : 0 < 1 + s := by omega
  have h1s : 1 + j + 2 * k = 1 + s := by omega
  obtain ⟨hcrit_ν, hav_ν⟩ := frobeniusCritIdx_raiseCrit hla
  have hav_μ : (phiCase1Diag s la).AvoidsFrobeniusTop (1 + s) := by
    rw [phiCase1Diag_def, avoidsFrobeniusTop_joinParts_singlePart _ hm,
      show 1 + s = s + 1 by omega]
    exact hav_ν
  have hpart_μ : hasPartDiagram (phiCase1Diag s la) (1 + s) := by
    rw [hasPartDiagram_of_pos hm, phiCase1Diag_def, rowMult_joinParts, rowMult_singlePart hm]; simp
  have hcrit_μ : (phiCase1Diag s la).frobeniusCritIdx (1 + s) = la.frobeniusCritIdx s - 1 := by
    rw [phiCase1Diag_def, frobeniusCritIdx_joinParts_singlePart _ hm,
      show 1 + s = s + 1 by omega]
    exact hcrit_ν
  rw [phiStep_of_not_avoidsFrobeniusTop j k hla]; dsimp only; rw [h1s]
  refine ⟨rfl, hav_μ, hpart_μ, hcrit_μ, ?_⟩
  have hav_μ' : (phiCase1Diag s la).AvoidsFrobeniusTop (1 + j + 2 * k) := by rwa [h1s]
  have hpart_μ' : hasPartDiagram (phiCase1Diag s la) (1 + j + 2 * k) := by rwa [h1s]
  rw [psiStep_of_avoidsFrobeniusTop j k hav_μ' hpart_μ', Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [psiCase2Diag_def, phiCase1Diag_def, joinParts_comm, sdiffParts_joinParts]
  exact lowerCrit_raiseCrit hla

/-- First-branch backward step theorem: for `μ.AvoidsFrobeniusTop (1 + j + 2 * k)` and
`hasPartDiagram μ (1 + j + 2 * k)`, `psiStep j (k, μ) = (k, la)` satisfies
`¬ la.AvoidsFrobeniusTop (j + 2 * k)`,
`la.frobeniusCritIdx (j + 2 * k) = μ.frobeniusCritIdx (1 + j + 2 * k) + 1`, and
`phiStep j (psiStep j (k, μ)) = (k, μ)`. -/
theorem phiPsi_branch1_backward (j k : ℕ) {μ : YoungDiagram}
    (hμ : μ.AvoidsFrobeniusTop (1 + j + 2 * k))
    (hpart : hasPartDiagram μ (1 + j + 2 * k)) :
    (psiStep j (k, μ)).1 = k ∧
      ¬ (psiStep j (k, μ)).2.AvoidsFrobeniusTop (j + 2 * k) ∧
      (psiStep j (k, μ)).2.frobeniusCritIdx (j + 2 * k) =
        μ.frobeniusCritIdx (1 + j + 2 * k) + 1 ∧
      phiStep j (psiStep j (k, μ)) = (k, μ) := by
  set s := j + 2 * k
  have hm : 0 < 1 + s := by omega
  have h1s : 1 + j + 2 * k = 1 + s := by omega
  have hμ' : μ.AvoidsFrobeniusTop (1 + s) := by rwa [← h1s]
  have hpart' : hasPartDiagram μ (1 + s) := by rwa [← h1s]
  have hav_ν : (sdiffParts μ (singlePart (1 + s))).AvoidsFrobeniusTop (s + 1) := by
    rw [show s + 1 = 1 + s by omega]
    exact (avoidsFrobeniusTop_sdiffParts_singlePart hm hpart').mpr hμ'
  have hcrit_ν : (sdiffParts μ (singlePart (1 + s))).frobeniusCritIdx (s + 1) =
      μ.frobeniusCritIdx (1 + s) := by
    rw [show s + 1 = 1 + s by omega]
    exact frobeniusCritIdx_sdiffParts_singlePart hm hpart'
  obtain ⟨hcrit_la, hnot_la⟩ := frobeniusCritIdx_lowerCrit hav_ν
  have hnot_la' : ¬ (psiCase2Diag (j + 2 * k) μ).AvoidsFrobeniusTop (j + 2 * k) := hnot_la
  rw [psiStep_of_avoidsFrobeniusTop j k hμ hpart]; dsimp only
  refine ⟨rfl, hnot_la', by rw [psiCase2Diag_def, hcrit_la, hcrit_ν, ← h1s], ?_⟩
  rw [phiStep_of_not_avoidsFrobeniusTop j k hnot_la', Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [phiCase1Diag_def, psiCase2Diag_def, raiseCrit_lowerCrit hav_ν]
  exact joinParts_sdiffParts_singlePart hm hpart'

/-- First-branch step equivalence between `ℱ̄_{j + 2k}` and `ℱ_{1 + j + 2k} ∩ 𝒫̄_{1 + j + 2k}`. -/
def phiPsiBranch1Equiv (j k : ℕ) :
    {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop (j + 2 * k)} ≃
      {μ : YoungDiagram //
        μ.AvoidsFrobeniusTop (1 + j + 2 * k) ∧ hasPartDiagram μ (1 + j + 2 * k)} where
  toFun la :=
    let h := phiPsi_branch1_forward j k la.2
    ⟨(phiStep j (k, la.1)).2, ⟨h.2.1, h.2.2.1⟩⟩
  invFun μ :=
    let h := phiPsi_branch1_backward j k μ.2.1 μ.2.2
    ⟨(psiStep j (k, μ.1)).2, h.2.1⟩
  left_inv la := by
    apply Subtype.ext; dsimp only
    have h := phiPsi_branch1_forward j k la.2
    have heq : (k, (phiStep j (k, la.1)).2) = phiStep j (k, la.1) := Prod.ext h.1.symm rfl
    rw [heq, h.2.2.2.2]
  right_inv μ := by
    apply Subtype.ext; dsimp only
    have h := phiPsi_branch1_backward j k μ.2.1 μ.2.2
    have heq : (k, (psiStep j (k, μ.1)).2) = psiStep j (k, μ.1) := Prod.ext h.1.symm rfl
    rw [heq, h.2.2.2]

/-- Forward evaluation of `phiPsiBranch1Equiv`. -/
@[simp]
theorem phiPsiBranch1Equiv_apply_coe (j k : ℕ)
    (la : {la : YoungDiagram // ¬ la.AvoidsFrobeniusTop (j + 2 * k)}) :
    (phiPsiBranch1Equiv j k la : YoungDiagram) = (phiStep j (k, la.1)).2 := by rfl

/-- Inverse evaluation of `phiPsiBranch1Equiv`. -/
@[simp]
theorem phiPsiBranch1Equiv_symm_apply_coe (j k : ℕ)
    (μ : {μ : YoungDiagram //
      μ.AvoidsFrobeniusTop (1 + j + 2 * k) ∧ hasPartDiagram μ (1 + j + 2 * k)}) :
    ((phiPsiBranch1Equiv j k).symm μ : YoungDiagram) = (psiStep j (k, μ.1)).2 := by rfl

/-- Second-branch forward step theorem: for `la.AvoidsFrobeniusTop (j + 2 * k + 2)`,
`phiStep j (k + 1, la) = (k, μ)` satisfies `¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k)`,
`hasPartDiagram μ (1 + j + 2 * k)`,
`μ.frobeniusCritIdx (1 + j + 2 * k) = la.frobeniusCritIdx (j + 2 * k + 2) + 1`, and
`psiStep j (phiStep j (k + 1, la)) = (k + 1, la)`. -/
theorem phiPsi_branch2_forward (j k : ℕ) {la : YoungDiagram}
    (hla : la.AvoidsFrobeniusTop (j + 2 * k + 2)) :
    (phiStep j (k + 1, la)).1 = k ∧
      ¬ (phiStep j (k + 1, la)).2.AvoidsFrobeniusTop (1 + j + 2 * k) ∧
      hasPartDiagram (phiStep j (k + 1, la)).2 (1 + j + 2 * k) ∧
      (phiStep j (k + 1, la)).2.frobeniusCritIdx (1 + j + 2 * k) =
        la.frobeniusCritIdx (j + 2 * k + 2) + 1 ∧
      psiStep j (phiStep j (k + 1, la)) = (k + 1, la) := by
  set s := j + 2 * k
  have hm : 0 < 1 + s := by omega
  have h1s : 1 + j + 2 * k = 1 + s := by omega
  have hs2 : (1 + s) + 1 = j + 2 * k + 2 := by omega
  have hla' : la.AvoidsFrobeniusTop ((1 + s) + 1) := by rwa [hs2]
  obtain ⟨hcrit_ν, hnot_ν⟩ := frobeniusCritIdx_lowerCrit hla'
  have hnot_μ : ¬ (phiCase2Diag s la).AvoidsFrobeniusTop (1 + s) := by
    rw [phiCase2Diag_def, avoidsFrobeniusTop_joinParts_singlePart _ hm]
    exact hnot_ν
  have hpart_μ : hasPartDiagram (phiCase2Diag s la) (1 + s) := by
    rw [hasPartDiagram_of_pos hm, phiCase2Diag_def, rowMult_joinParts, rowMult_singlePart hm]; simp
  have hcrit_μ : (phiCase2Diag s la).frobeniusCritIdx (1 + s) =
      la.frobeniusCritIdx (j + 2 * k + 2) + 1 := by
    rw [phiCase2Diag_def, frobeniusCritIdx_joinParts_singlePart _ hm, hcrit_ν, hs2]
  rw [phiStep_succ_of_avoidsFrobeniusTop j k hla]; dsimp only; rw [h1s]
  refine ⟨rfl, hnot_μ, hpart_μ, hcrit_μ, ?_⟩
  have hnot_μ' : ¬ (phiCase2Diag s la).AvoidsFrobeniusTop (1 + j + 2 * k) := by rwa [h1s]
  have hpart_μ' : hasPartDiagram (phiCase2Diag s la) (1 + j + 2 * k) := by rwa [h1s]
  rw [psiStep_of_not_avoidsFrobeniusTop j k hnot_μ' hpart_μ', Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [psiCase1Diag_def, phiCase2Diag_def, joinParts_comm, sdiffParts_joinParts]
  exact raiseCrit_lowerCrit hla'

/-- Second-branch backward step theorem: for `¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k)` and
`hasPartDiagram μ (1 + j + 2 * k)`, `psiStep j (k, μ) = (k + 1, la)` satisfies
`la.AvoidsFrobeniusTop (j + 2 * k + 2)`,
`la.frobeniusCritIdx (j + 2 * k + 2) = μ.frobeniusCritIdx (1 + j + 2 * k) - 1`, and
`phiStep j (psiStep j (k, μ)) = (k, μ)`. -/
theorem phiPsi_branch2_backward (j k : ℕ) {μ : YoungDiagram}
    (hμ : ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k))
    (hpart : hasPartDiagram μ (1 + j + 2 * k)) :
    (psiStep j (k, μ)).1 = k + 1 ∧
      (psiStep j (k, μ)).2.AvoidsFrobeniusTop (j + 2 * k + 2) ∧
      (psiStep j (k, μ)).2.frobeniusCritIdx (j + 2 * k + 2) =
        μ.frobeniusCritIdx (1 + j + 2 * k) - 1 ∧
      phiStep j (psiStep j (k, μ)) = (k, μ) := by
  set s := j + 2 * k
  have hm : 0 < 1 + s := by omega
  have h1s : 1 + j + 2 * k = 1 + s := by omega
  have hs2 : (1 + s) + 1 = j + 2 * k + 2 := by omega
  have hμ' : ¬ μ.AvoidsFrobeniusTop (1 + s) := by rwa [← h1s]
  have hpart' : hasPartDiagram μ (1 + s) := by rwa [← h1s]
  have hnot_ν : ¬ (sdiffParts μ (singlePart (1 + s))).AvoidsFrobeniusTop (1 + s) :=
    fun h ↦ hμ' ((avoidsFrobeniusTop_sdiffParts_singlePart hm hpart').mp h)
  have hcrit_ν : (sdiffParts μ (singlePart (1 + s))).frobeniusCritIdx (1 + s) =
      μ.frobeniusCritIdx (1 + s) :=
    frobeniusCritIdx_sdiffParts_singlePart hm hpart'
  obtain ⟨hcrit_la, _⟩ := frobeniusCritIdx_raiseCrit hnot_ν
  have hav_la' : (psiCase1Diag s μ).AvoidsFrobeniusTop (j + 2 * k + 2) := by
    rw [psiCase1Diag_def, ← hs2]
    exact (frobeniusCritIdx_raiseCrit hnot_ν).2
  rw [psiStep_of_not_avoidsFrobeniusTop j k hμ hpart]; dsimp only
  refine ⟨rfl, hav_la', by rw [psiCase1Diag_def, ← hs2, hcrit_la, hcrit_ν, ← h1s], ?_⟩
  rw [phiStep_succ_of_avoidsFrobeniusTop j k hav_la', Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  rw [phiCase2Diag_def, psiCase1Diag_def, lowerCrit_raiseCrit hnot_ν]
  exact joinParts_sdiffParts_singlePart hm hpart'

/-- Second-branch step equivalence between `ℱ_{j + 2k + 2}` and
`ℱ̄_{1 + j + 2k} ∩ 𝒫̄_{1 + j + 2k}`. -/
def phiPsiBranch2Equiv (j k : ℕ) :
    {la : YoungDiagram // la.AvoidsFrobeniusTop (j + 2 * k + 2)} ≃
      {μ : YoungDiagram //
        ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k) ∧ hasPartDiagram μ (1 + j + 2 * k)} where
  toFun la :=
    let h := phiPsi_branch2_forward j k la.2
    ⟨(phiStep j (k + 1, la.1)).2, ⟨h.2.1, h.2.2.1⟩⟩
  invFun μ :=
    let h := phiPsi_branch2_backward j k μ.2.1 μ.2.2
    ⟨(psiStep j (k, μ.1)).2, h.2.1⟩
  left_inv la := by
    apply Subtype.ext; dsimp only
    have h := phiPsi_branch2_forward j k la.2
    have heq : (k, (phiStep j (k + 1, la.1)).2) = phiStep j (k + 1, la.1) :=
      Prod.ext h.1.symm rfl
    rw [heq, h.2.2.2.2]
  right_inv μ := by
    apply Subtype.ext; dsimp only
    have h := phiPsi_branch2_backward j k μ.2.1 μ.2.2
    have heq : (k + 1, (psiStep j (k, μ.1)).2) = psiStep j (k, μ.1) := Prod.ext h.1.symm rfl
    rw [heq, h.2.2.2]

/-- Forward evaluation of `phiPsiBranch2Equiv`. -/
@[simp]
theorem phiPsiBranch2Equiv_apply_coe (j k : ℕ)
    (la : {la : YoungDiagram // la.AvoidsFrobeniusTop (j + 2 * k + 2)}) :
    (phiPsiBranch2Equiv j k la : YoungDiagram) = (phiStep j (k + 1, la.1)).2 := by rfl

/-- Inverse evaluation of `phiPsiBranch2Equiv`. -/
@[simp]
theorem phiPsiBranch2Equiv_symm_apply_coe (j k : ℕ)
    (μ : {μ : YoungDiagram //
      ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k) ∧ hasPartDiagram μ (1 + j + 2 * k)}) :
    ((phiPsiBranch2Equiv j k).symm μ : YoungDiagram) = (psiStep j (k, μ.1)).2 := by rfl

/-- Every pair in the active domain of `phiStep j` maps into the active domain of `psiStep j`. -/
theorem hasPartDiagram_phiStep_active (j : ℕ) {p : ℕ × YoungDiagram}
    (hp : ¬ (p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j)) :
    hasPartDiagram (phiStep j p).2 (1 + j + 2 * (phiStep j p).1) := by
  rcases p with ⟨k, la⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · obtain ⟨hfst, _, hpart, _⟩ := phiPsi_branch1_forward j k hla
    rwa [hfst]
  · push Not at hla
    rcases k with _ | k
    · exact absurd ⟨rfl, by simpa using hla⟩ hp
    · have hla' : la.AvoidsFrobeniusTop (j + 2 * k + 2) := by
        simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using hla
      obtain ⟨hfst, _, hpart, _⟩ := phiPsi_branch2_forward j k hla'
      rwa [hfst]

/-- Left-inverse identity `psiStep j (phiStep j p) = p` on the active domain of `phiStep j`. -/
theorem psiStep_phiStep_of_active (j : ℕ) {p : ℕ × YoungDiagram}
    (hp : ¬ (p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j)) :
    psiStep j (phiStep j p) = p := by
  rcases p with ⟨k, la⟩
  by_cases hla : ¬ la.AvoidsFrobeniusTop (j + 2 * k)
  · exact (phiPsi_branch1_forward j k hla).2.2.2.2
  · push Not at hla
    rcases k with _ | k
    · exact absurd ⟨rfl, by simpa using hla⟩ hp
    · have hla' : la.AvoidsFrobeniusTop (j + 2 * k + 2) := by
        simpa [show j + 2 * (k + 1) = j + 2 * k + 2 by omega] using hla
      exact (phiPsi_branch2_forward j k hla').2.2.2.2

/-- Every pair in the active domain of `psiStep j` maps into the active domain of `phiStep j`. -/
theorem not_stopping_psiStep_active (j : ℕ) {q : ℕ × YoungDiagram}
    (hq : hasPartDiagram q.2 (1 + j + 2 * q.1)) :
    ¬ ((psiStep j q).1 = 0 ∧ (psiStep j q).2.AvoidsFrobeniusTop j) := by
  rcases q with ⟨k, μ⟩
  by_cases hμ : ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k)
  · obtain ⟨hfst, _⟩ := phiPsi_branch2_backward j k hμ hq
    intro ⟨h0, _⟩; rw [hfst] at h0; omega
  · push Not at hμ
    obtain ⟨hfst, hnot, _⟩ := phiPsi_branch1_backward j k hμ hq
    rintro ⟨h0, hav⟩
    rw [hfst] at h0; subst h0
    exact hnot (by simpa using hav)

/-- Right-inverse identity `phiStep j (psiStep j q) = q` on the active domain of `psiStep j`. -/
theorem phiStep_psiStep_of_active (j : ℕ) {q : ℕ × YoungDiagram}
    (hq : hasPartDiagram q.2 (1 + j + 2 * q.1)) :
    phiStep j (psiStep j q) = q := by
  rcases q with ⟨k, μ⟩
  by_cases hμ : ¬ μ.AvoidsFrobeniusTop (1 + j + 2 * k)
  · exact (phiPsi_branch2_backward j k hμ hq).2.2.2
  · push Not at hμ
    exact (phiPsi_branch1_backward j k hμ hq).2.2.2

/-- Combined active-domain inverse bijection between `phiStep j` and `psiStep j`. -/
def phiPsiActiveEquiv (j : ℕ) :
    {p : ℕ × YoungDiagram // ¬ (p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j)} ≃
      {q : ℕ × YoungDiagram // hasPartDiagram q.2 (1 + j + 2 * q.1)} where
  toFun p := ⟨phiStep j p.1, hasPartDiagram_phiStep_active j p.2⟩
  invFun q := ⟨psiStep j q.1, not_stopping_psiStep_active j q.2⟩
  left_inv p := Subtype.ext (psiStep_phiStep_of_active j p.2)
  right_inv q := Subtype.ext (phiStep_psiStep_of_active j q.2)

/-- Forward evaluation of `phiPsiActiveEquiv`. -/
@[simp]
theorem phiPsiActiveEquiv_apply_coe (j : ℕ)
    (p : {p : ℕ × YoungDiagram // ¬ (p.1 = 0 ∧ p.2.AvoidsFrobeniusTop j)}) :
    (phiPsiActiveEquiv j p : ℕ × YoungDiagram) = phiStep j p.1 := by rfl

/-- Inverse evaluation of `phiPsiActiveEquiv`. -/
@[simp]
theorem phiPsiActiveEquiv_symm_apply_coe (j : ℕ)
    (q : {q : ℕ × YoungDiagram // hasPartDiagram q.2 (1 + j + 2 * q.1)}) :
    ((phiPsiActiveEquiv j).symm q : ℕ × YoungDiagram) = psiStep j q.1 := by rfl

/-! ### Conservation Laws for `psiStep` -/

/-- Total weight conservation `pairWeight j (psiStep j p) = pairWeight j p` for all `j` and `p`. -/
@[simp]
theorem pairWeight_psiStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairWeight j (psiStep j p) = pairWeight j p := by
  by_cases hp : hasPartDiagram p.2 (1 + j + 2 * p.1)
  · have hinv := phiStep_psiStep_of_active j hp
    have hw := pairWeight_phiStep j (psiStep j p)
    rwa [hinv, eq_comm] at hw
  · rw [psiStep_of_stopping j hp]

/-- Total length conservation `pairLen (psiStep j p) = pairLen p` for all `j` and `p`. -/
@[simp]
theorem pairLen_psiStep (j : ℕ) (p : ℕ × YoungDiagram) :
    pairLen (psiStep j p) = pairLen p := by
  by_cases hp : hasPartDiagram p.2 (1 + j + 2 * p.1)
  · have hinv := phiStep_psiStep_of_active j hp
    have hl := pairLen_phiStep j (psiStep j p)
    rwa [hinv, eq_comm] at hl
  · rw [psiStep_of_stopping j hp]

/-- Small-part multiplicity conservation `(psiStep j p).2.rowMult r = p.2.rowMult r` for all
`r ≤ j`. -/
theorem rowMult_psiStep_of_le (j : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    (psiStep j p).2.rowMult r = p.2.rowMult r := by
  by_cases hp : hasPartDiagram p.2 (1 + j + 2 * p.1)
  · have hinv := phiStep_psiStep_of_active j hp
    have hm := rowMult_phiStep_of_le j (psiStep j p) hr
    rwa [hinv, eq_comm] at hm
  · rw [psiStep_of_stopping j hp]

/-- Part-containment conservation `hasPartDiagram (psiStep j p).2 r ↔ hasPartDiagram p.2 r` for all
`r ≤ j` (in particular at `r = j`). -/
theorem hasPartDiagram_psiStep_of_le_iff (j : ℕ) (p : ℕ × YoungDiagram) {r : ℕ} (hr : r ≤ j) :
    hasPartDiagram (psiStep j p).2 r ↔ hasPartDiagram p.2 r := by
  rw [hasPartDiagram_iff, hasPartDiagram_iff, rowMult_psiStep_of_le j p hr]

/-- Part-`j` containment conservation under `psiStep j`. -/
theorem hasPartDiagram_psiStep_iff (j : ℕ) (p : ℕ × YoungDiagram) :
    hasPartDiagram (psiStep j p).2 j ↔ hasPartDiagram p.2 j :=
  hasPartDiagram_psiStep_of_le_iff j p le_rfl

end Papers.arxiv_2203_04267
