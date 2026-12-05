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
public import Papers.arxiv_2203_04267.CrankFrobenius
public import PaperLib.Combinatorics.Enumerative.PartitionCrank.Involution
import PaperLib.Combinatorics.Young.RowLens

/-!
# Berkovich–Garvan Crank Symmetry, Composite Bijection, and Main Theorems

This module formalizes Sections 7 and 8, Corollary 1.2, Theorems 1.3, 1.4, and 1.6, and the
worked examples of Sections 7 and 8 in Isaac Konan, *A Bijective Proof of a Generalization of the
Non-Negative Crank-Odd Mex Identity* (`arXiv:2203.04267`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `YoungDiagram` and
`Nat.Partition` carriers.

## Main declarations

- `lambdaDiagram`, `lambdaPart`, `lambdaPartEquiv`: specialization of the Berkovich–Garvan
  crank-sign reversing involution $\Lambda$ (`YoungDiagram.crankFlip` /
  `Nat.Partition.crankFlip`), with invariance, involution, and piecewise row-length formulas
  `rowLen_lambdaDiagram_case1a`, `rowLen_lambdaDiagram_case1b`, and `rowLen_lambdaDiagram_case2`.
- `lambdaCrankEquiv`, `cor_cranksym`, `card_filter_le_crank_eq_paper`: graded involution
  between `{p : n.Partition // p.crank ≤ -(j : ℤ)}` and `{p : n.Partition // (j : ℤ) ≤ p.crank}`
  for `1 < n`, Andrews–Garvan crank symmetry $C(m, n) = C(-m, n)$, and tail-count symmetry.
- `mainCompositeEquiv`, `thm_main2`, `thm_main`, `thm_main_sharp_one_one`, `thm_crank_mex`:
  the full composite bijection $\Lambda \circ \Gamma_j \circ \Phi_j$ with inverse
  $\Psi_j \circ \Gamma_j^{-1} \circ \Lambda$, Theorems 1.6, 1.4, and 1.3, and the `n = 1, j = 1`
  sharpness witness.
- `ex_cor`, `ex_conclusion_1`, `ex_conclusion_2`: worked evaluations for Example 7.1, the
  weight-54 examples of Section 8, and the exhaustive 16-partition table at weight `9` in
  $\mathcal{M}_0$.

## Source correspondence

Source file: `main.tex` (lines 127–145, 163–165, and 679–789):
-  (lines 127–129): `cor_cranksym`, `card_filter_le_crank_eq_paper`.
-  (lines 134–136): `thm_crank_mex`.
-  (lines 140–142): `thm_main`, `thm_main_sharp_one_one`.
-  (lines 163–165): `thm_main2`.
-  (lines 679–733): `lambdaDiagram`, `lambdaPart`, `lambdaPartEquiv`,
  `rowLen_lambdaDiagram_case1a`, `rowLen_lambdaDiagram_case1b`, `rowLen_lambdaDiagram_case2`,
  `lambdaCrankEquiv`.
-  (lines 735–748): `ex_cor`.
-  (lines 752–755): `mainCompositeEquiv`,
  `mainCompositeEquiv_apply_coe`, `mainCompositeEquiv_symm_apply_coe`.
- Conclusion examples (lines 756–789): `ex_conclusion_1`, `ex_conclusion_2`.

## Formalization Notes

In Section 8 (`main.tex`, lines 762 and 767), the prose and table header for the weight-9 example
swap the symbols $\Gamma$ and $\Lambda$ (writing "applying $\Phi_0$, $\Lambda_0$ and $\Gamma$" and
header columns $\Lambda_i(\Phi_0(\lambda)) \in \mathcal{C}_{\le 0}$ and
$\Gamma(\Lambda_i(\Phi_0(\lambda))) \in \mathcal{C}_{\ge 0}$). The actual maps evaluated in
columns 3 and 4 of the table are $\Gamma_0(\Phi_0(\lambda)) \in \mathcal{C}_{\le 0}$ and
$\Lambda(\Gamma_0(\Phi_0(\lambda))) \in \mathcal{C}_{\ge 0}$, as verified across all 16 rows in
`ex_conclusion_2`. Minor variable typos also appear in Section 7 (`\mu` for `\lambda` on line 714
and `\rho(\lambda) > \omega(\lambda)` on line 725).
-/

public section

namespace Papers.arxiv_2203_04267

open YoungDiagram Nat.Partition
open scoped BigOperators Finset

/-! ### Berkovich–Garvan Involution $\Lambda$ and Crank Symmetry -/

/-- The Berkovich–Garvan crank-sign reversing involution $\Lambda$ on `YoungDiagram`. -/
def lambdaDiagram : YoungDiagram → YoungDiagram := YoungDiagram.crankFlip

/-- Definitional unfolding of `lambdaDiagram`. -/
theorem lambdaDiagram_def : lambdaDiagram = YoungDiagram.crankFlip := by rfl

/-- Evaluation of `lambdaDiagram` via `YoungDiagram.crankFlip`. -/
@[simp, grind =]
theorem lambdaDiagram_apply (μ : YoungDiagram) : lambdaDiagram μ = μ.crankFlip := by rfl

/-- The Berkovich–Garvan crank-sign reversing involution $\Lambda$ on `n.Partition`. -/
def lambdaPart {n : ℕ} : n.Partition → n.Partition := Nat.Partition.crankFlip

/-- Definitional unfolding of `lambdaPart`. -/
theorem lambdaPart_def {n : ℕ} :
    (lambdaPart : n.Partition → n.Partition) = Nat.Partition.crankFlip := by rfl

/-- Evaluation of `lambdaPart` via `Nat.Partition.crankFlip`. -/
@[simp, grind =]
theorem lambdaPart_apply {n : ℕ} (p : n.Partition) : lambdaPart p = p.crankFlip := by rfl

/-- Graded equivalence induced by `lambdaPart` on `n.Partition`. -/
def lambdaPartEquiv : ∀ n : ℕ, n.Partition ≃ n.Partition := Nat.Partition.crankFlipEquiv

/-- Definitional unfolding of `lambdaPartEquiv`. -/
theorem lambdaPartEquiv_def : lambdaPartEquiv = Nat.Partition.crankFlipEquiv := by rfl

/-- Forward evaluation of `lambdaPartEquiv`. -/
@[simp, grind =]
theorem lambdaPartEquiv_apply {n : ℕ} (p : n.Partition) :
    lambdaPartEquiv n p = lambdaPart p := by rfl

/-- Inverse evaluation of `lambdaPartEquiv`. -/
@[simp, grind =]
theorem lambdaPartEquiv_symm_apply {n : ℕ} (p : n.Partition) :
    (lambdaPartEquiv n).symm p = lambdaPart p := by rfl

/-- Weight preservation `(lambdaDiagram μ).card = μ.card`. -/
theorem card_lambdaDiagram (μ : YoungDiagram) : (lambdaDiagram μ).card = μ.card :=
  YoungDiagram.card_crankFlip μ

/-- Crank sign negation `(lambdaDiagram μ).crank = -μ.crank` for `2 ≤ μ.card`. -/
theorem crank_lambdaDiagram {μ : YoungDiagram} (hcard : 2 ≤ μ.card) :
    (lambdaDiagram μ).crank = -μ.crank :=
  YoungDiagram.crank_crankFlip hcard

/-- Involutivity `lambdaDiagram (lambdaDiagram μ) = μ`. -/
theorem lambdaDiagram_lambdaDiagram (μ : YoungDiagram) : lambdaDiagram (lambdaDiagram μ) = μ :=
  YoungDiagram.crankFlip_crankFlip μ

/-- Compatibility of `lambdaPart` with `YoungDiagram.ofPartition`. -/
theorem ofPartition_lambdaPart {n : ℕ} (p : n.Partition) :
    YoungDiagram.ofPartition (lambdaPart p) = lambdaDiagram (YoungDiagram.ofPartition p) :=
  Nat.Partition.ofPartition_crankFlip p

/-- Crank sign negation `(lambdaPart p).crank = -p.crank` for `2 ≤ n`. -/
theorem crank_lambdaPart {n : ℕ} (hn : 2 ≤ n) (p : n.Partition) :
    (lambdaPart p).crank = -p.crank :=
  Nat.Partition.crank_crankFlip hn p

/-- Involutivity `lambdaPart (lambdaPart p) = p`. -/
theorem lambdaPart_lambdaPart {n : ℕ} (p : n.Partition) : lambdaPart (lambdaPart p) = p :=
  Nat.Partition.crankFlip_crankFlip p

private theorem onesCount_eq_colLen_sub_one (μ : YoungDiagram) :
    μ.onesCount = μ.colLen 0 - μ.colLen 1 := by
  have hsub := μ.colLen_sub_colLen_add_eq_sum_rowMult 0 1
  simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, ← μ.onesCount_def] at hsub
  exact hsub.symm

private theorem two_le_rowLen_zero_of_onesCount_eq_zero {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (h0 : μ.onesCount = 0) : 2 ≤ μ.rowLen 0 := by
  have hcol1 := onesCount_eq_colLen_sub_one μ
  have hc0_pos : 0 < μ.colLen 0 := by
    by_contra! hle
    have h0' : μ.colLen 0 = 0 := by omega
    rw [μ.card_eq_sum_range_rowLen le_rfl, h0', Finset.sum_range_zero] at hcard; omega
  have h1_pos : 0 < μ.colLen 1 := by omega
  exact mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h1_pos)

/-- Piecewise `rowLen` formula for `lambdaDiagram μ` in Case 1(a) (`μ.onesCount = 0`). -/
theorem rowLen_lambdaDiagram_case1a {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (h0 : μ.onesCount = 0) (i : ℕ) :
    (lambdaDiagram μ).rowLen i =
      if i < μ.colLen 0 - 1 then μ.rowLen (i + 1)
      else if i < μ.rowLen 0 + μ.colLen 0 - 1 then 1
      else 0 := by
  rw [lambdaDiagram_apply, YoungDiagram.crankFlip_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hcard h,
    dite_eq_left_of_eq_true (eq_true h0)]
  by_cases hi : i < μ.rowLen 0 + μ.colLen 0 - 1
  · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, crankFlipCase1aRow_def]; dsimp only
    split_ifs <;> omega
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
    have hr0 := two_le_rowLen_zero_of_onesCount_eq_zero hcard h0
    split_ifs <;> omega

/-- Piecewise `rowLen` formula for `lambdaDiagram μ` in Case 1(b)
(`0 < μ.onesCount` and `μ.gtOnesCount = 0`; note `μ.colLen 1 = μ.colLen 0 - μ.onesCount`). -/
theorem rowLen_lambdaDiagram_case1b {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (hw : 0 < μ.onesCount) (he : μ.gtOnesCount = 0) (i : ℕ) :
    (lambdaDiagram μ).rowLen i =
      if i = 0 then μ.onesCount
      else if i < μ.colLen 1 + 1 then μ.rowLen (i - 1)
      else 0 := by
  rw [lambdaDiagram_apply, YoungDiagram.crankFlip_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hcard h,
    dite_eq_right_of_eq_false (eq_false hw.ne'),
    dite_eq_left_of_eq_true (eq_true he)]
  by_cases hi : i < μ.colLen 1 + 1
  · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, crankFlipCase1bRow_def]; dsimp only
    split_ifs <;> omega
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
    split_ifs <;> omega

/-- Piecewise `rowLen` formula for `lambdaDiagram μ` in Case 2
(`0 < μ.onesCount` and `0 < μ.gtOnesCount`, where `μ.colLen k = μ.transpose.rowLen k`). -/
theorem rowLen_lambdaDiagram_case2 {μ : YoungDiagram} (hcard : 2 ≤ μ.card)
    (hw : 0 < μ.onesCount) (he : 0 < μ.gtOnesCount) (i : ℕ) :
    (lambdaDiagram μ).rowLen i =
      if i = 0 then μ.colLen 1 + (μ.rowLen 0 - crankFlipRho μ)
      else if i < μ.onesCount then 1 + μ.colLen i
      else if i < crankFlipRho μ then μ.colLen (i + 1)
      else if i < crankFlipRho μ + μ.gtOnesCount then 1
      else 0 := by
  rw [lambdaDiagram_apply, YoungDiagram.crankFlip_def,
    ite_eq_left_iff.mpr fun h ↦ absurd hcard h,
    dite_eq_right_of_eq_false (eq_false hw.ne'),
    dite_eq_right_of_eq_false (eq_false he.ne')]
  by_cases hi : i < crankFlipRho μ + μ.gtOnesCount
  · rw [rowLen_ofRowLensFin _ _ ⟨i, hi⟩, crankFlipCase2Row_def]; dsimp only
    split_ifs <;> omega
  · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)]
    have hwr : μ.onesCount ≤ crankFlipRho μ := by rw [crankFlipRho_def]; exact le_max_left _ _
    split_ifs <;> omega

/-- Weight-graded Berkovich–Garvan involution between `{p // p.crank ≤ -(j : ℤ)}` and
`{p // (j : ℤ) ≤ p.crank}` for `1 < n`. -/
def lambdaCrankEquiv (j : ℕ) {n : ℕ} (hn : 1 < n) :
    {p : n.Partition // p.crank ≤ -(j : ℤ)} ≃ {p : n.Partition // (j : ℤ) ≤ p.crank} where
  toFun p := ⟨lambdaPart p.1, by rw [crank_lambdaPart (by omega)]; have := p.2; omega⟩
  invFun q := ⟨lambdaPart q.1, by rw [crank_lambdaPart (by omega)]; have := q.2; omega⟩
  left_inv p := Subtype.ext (lambdaPart_lambdaPart p.1)
  right_inv q := Subtype.ext (lambdaPart_lambdaPart q.1)

/-- Forward evaluation of `lambdaCrankEquiv`. -/
@[simp, grind =]
theorem lambdaCrankEquiv_apply_coe (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // p.crank ≤ -(j : ℤ)}) :
    (lambdaCrankEquiv j hn p : n.Partition) = lambdaPart p.1 := by rfl

/-- Inverse evaluation of `lambdaCrankEquiv`. -/
@[simp, grind =]
theorem lambdaCrankEquiv_symm_apply_coe (j : ℕ) {n : ℕ} (hn : 1 < n)
    (q : {p : n.Partition // (j : ℤ) ≤ p.crank}) :
    ((lambdaCrankEquiv j hn).symm q : n.Partition) = lambdaPart q.1 := by rfl

/-- **Andrews–Garvan Crank Symmetry**: $C(m, n) = C(-m, n)$ for all `m : ℤ` and `n : ℕ`. -/
theorem cor_cranksym (m : ℤ) (n : ℕ) :
    Nat.Partition.crankCount m n = Nat.Partition.crankCount (-m) n :=
  Nat.Partition.crankCount_neg m n

/-- Tail-count crank symmetry for `1 < n`: the number of partitions of `n` with crank at least
`j` equals the number of partitions of `n` with crank at most `-j`. -/
theorem card_filter_le_crank_eq_paper (j : ℕ) {n : ℕ} (hn : 1 < n) :
    #{p : n.Partition | (j : ℤ) ≤ p.crank} = #{p : n.Partition | p.crank ≤ -(j : ℤ)} := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact (Fintype.card_congr (lambdaCrankEquiv j hn)).symm

/-! ### Private List-Level Evaluation Infrastructure -/

private theorem ite_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private theorem ite_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

private theorem ofRowLens_congr_sym {w₁ w₂ : List ℕ} {h1 : w₁.SortedGE} {h2 : w₂.SortedGE}
    (heq : w₁ = w₂) : YoungDiagram.ofRowLens w₁ h1 = YoungDiagram.ofRowLens w₂ h2 := by
  subst heq; rfl

private theorem ofPartition_ofSums_list {n : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hsum : (w : Multiset ℕ).sum = n) :
    YoungDiagram.ofPartition (Nat.Partition.ofSums n (w : Multiset ℕ) hsum) =
      YoungDiagram.ofRowLens w hw := by
  refine YoungDiagram.rowLen_injective (funext fun i ↦ ?_)
  rw [YoungDiagram.rowLen_ofPartition, ← (YoungDiagram.ofRowLens w hw).getD_rowLens,
    YoungDiagram.rowLens_ofRowLens_eq_self hpos]
  have hparts : (Nat.Partition.ofSums n (w : Multiset ℕ) hsum).parts = (w : Multiset ℕ) := by
    simp only [Nat.Partition.ofSums_parts, Multiset.filter_eq_self]
    exact fun x hx ↦ (hpos x (Multiset.mem_coe.mp hx)).ne'
  rw [hparts, Multiset.coe_sort, List.mergeSort_eq_self _ hw.pairwise]

private theorem colLen_eq_iff_sym {μ : YoungDiagram} {k c : ℕ} :
    μ.colLen k = c ↔ (0 < c → k < μ.rowLen (c - 1)) ∧ μ.rowLen c ≤ k := by
  constructor
  · rintro rfl
    refine ⟨fun hc ↦ mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.sub_lt hc Nat.one_pos)), ?_⟩
    by_contra! hgt; exact lt_irrefl _ (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hgt))
  · rintro ⟨hlo, hhi⟩; refine le_antisymm ?_ ?_
    · by_contra! hgt; have := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hgt); omega
    · rcases Nat.eq_zero_or_pos c with rfl | hc
      · omega
      · have := mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (hlo hc)); omega

private theorem frobeniusCritIdx_eq_iff_sym {μ : YoungDiagram} {j d : ℕ} :
    μ.frobeniusCritIdx j = d ↔
      (0 < d → d + j ≤ μ.rowLen (d - 1)) ∧ μ.rowLen d ≤ d + j := by
  constructor
  · rintro rfl; have hb := frobeniusCritIdx_bounds μ j; exact ⟨hb.1, by omega⟩
  · rintro ⟨hlo, hhi⟩; refine le_antisymm ?_ ?_
    · by_contra! hgt; have := lt_frobeniusCritIdx_iff_le_rowLen.mp hgt; omega
    · rcases Nat.eq_zero_or_pos d with rfl | hd
      · omega
      · have : d - 1 < μ.frobeniusCritIdx j :=
          lt_frobeniusCritIdx_iff_le_rowLen.mpr (by have := hlo hd; omega)
        omega

private def listColLen (s : ℕ) (w : List ℕ) : ℕ := w.countP (fun x ↦ decide (s < x))

private theorem listColLen_spec (s : ℕ) (w : List ℕ) (hw : w.SortedGE) :
    (0 < listColLen s w → s < w.getD (listColLen s w - 1) 0) ∧
      w.getD (listColLen s w) 0 ≤ s := by
  induction w with
  | nil => simp [listColLen]
  | cons a t ih =>
    have hpt : t.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hw.pairwise).2
    have hrel : ∀ x ∈ t, x ≤ a := (List.pairwise_cons.mp hw.pairwise).1
    obtain ⟨ih1, ih2⟩ := ih hpt.sortedGE
    dsimp only [listColLen] at ih1 ih2 ⊢
    by_cases hsa : s < a
    · have hcnt : (a :: t).countP (fun x ↦ decide (s < x)) =
          t.countP (fun x ↦ decide (s < x)) + 1 := by
        rw [List.countP_cons, decide_eq_true hsa]; rfl
      rw [hcnt, Nat.add_sub_cancel]
      refine ⟨fun _ ↦ ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos (t.countP (fun x ↦ decide (s < x))) with ht0 | htpos
        · rw [ht0]; simpa using hsa
        · have hsub : t.countP (fun x ↦ decide (s < x)) =
              (t.countP (fun x ↦ decide (s < x)) - 1) + 1 := by omega
          rw [hsub, List.getD_cons_succ]; exact ih1 htpos
      · simpa only [List.getD_cons_succ] using ih2
    · have hzero : t.countP (fun x ↦ decide (s < x)) = 0 :=
        List.countP_eq_zero.mpr fun x hx ↦ by
          have := hrel x hx; simp only [decide_eq_true_eq]; omega
      have hcnt : (a :: t).countP (fun x ↦ decide (s < x)) = 0 := by
        rw [List.countP_cons, hzero, decide_eq_false hsa]; rfl
      rw [hcnt]; exact ⟨fun h ↦ by omega, by simpa using Nat.not_lt.mp hsa⟩

private theorem colLen_ofRowLens (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (s : ℕ) : (ofRowLens w hw).colLen s = listColLen s w := by
  rw [colLen_eq_iff_sym]
  have hr : ∀ i, (ofRowLens w hw).rowLen i = w.getD i 0 := fun i ↦ by
    rw [← (ofRowLens w hw).getD_rowLens, rowLens_ofRowLens_eq_self hpos]
  rw [hr, hr]; exact listColLen_spec s w hw

private def listCritAux (s idx : ℕ) : List ℕ → ℕ
  | [] => idx
  | a :: t => if idx + 1 + s ≤ a then listCritAux s (idx + 1) t else idx

private def listCritIdx (s : ℕ) (w : List ℕ) : ℕ := listCritAux s 0 w

private theorem listCritAux_spec (s idx : ℕ) (w : List ℕ) :
    idx ≤ listCritAux s idx w ∧
      w.getD (listCritAux s idx w - idx) 0 ≤ listCritAux s idx w + s ∧
      (listCritAux s idx w = idx ∨
        (idx < listCritAux s idx w ∧
          listCritAux s idx w + s ≤ w.getD (listCritAux s idx w - 1 - idx) 0)) := by
  induction w generalizing idx with
  | nil => simp [listCritAux]
  | cons a t ih =>
    dsimp only [listCritAux]
    split_ifs with ha
    · obtain ⟨h1, h2, h3⟩ := ih (idx + 1)
      refine ⟨by omega, ?_, Or.inr ⟨by omega, ?_⟩⟩
      · have hsub :
            listCritAux s (idx + 1) t - idx = (listCritAux s (idx + 1) t - (idx + 1)) + 1 := by
          omega
        rw [hsub, List.getD_cons_succ]; exact h2
      · rcases h3 with heq | ⟨hlt, hge⟩
        · rw [heq, show idx + 1 - 1 - idx = 0 by omega]; simpa using ha
        · have hsub : listCritAux s (idx + 1) t - 1 - idx =
              (listCritAux s (idx + 1) t - 1 - (idx + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]; exact hge
    · exact ⟨le_rfl, by simpa using (by omega : a ≤ idx + s), Or.inl rfl⟩

private theorem frobeniusCritIdx_ofRowLens (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (s : ℕ) :
    (ofRowLens w hw).frobeniusCritIdx s = listCritIdx s w := by
  rw [frobeniusCritIdx_eq_iff_sym]
  have hr : ∀ i, (ofRowLens w hw).rowLen i = w.getD i 0 := fun i ↦ by
    rw [← (ofRowLens w hw).getD_rowLens, rowLens_ofRowLens_eq_self hpos]
  rw [hr, hr]
  obtain ⟨_, h2, h3⟩ := listCritAux_spec s 0 w
  refine ⟨fun hpos ↦ ?_, by simpa [listCritIdx] using h2⟩
  rcases h3 with heq | ⟨_, hge⟩
  · exfalso; rw [listCritIdx] at hpos; omega
  · simpa [listCritIdx] using hge

private def listAvoidsFrob (j : ℕ) (w : List ℕ) : Bool :=
  let d := listCritIdx j w
  !(decide (0 < d) && decide (w.getD (d - 1) 0 = d + j))

private theorem listAvoidsFrob_eq_true_iff (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (j : ℕ) :
    listAvoidsFrob j w = true ↔ (ofRowLens w hw).AvoidsFrobeniusTop j := by
  have hD_rl : (ofRowLens w hw).rowLens = w := rowLens_ofRowLens_eq_self hpos
  have hD_row : ∀ i, (ofRowLens w hw).rowLen i = w.getD i 0 := fun i ↦ by
    rw [← (ofRowLens w hw).getD_rowLens, hD_rl]
  rw [← not_iff_not, not_avoidsFrobeniusTop_iff, frobeniusCritIdx_ofRowLens w hw hpos j,
    hD_row]
  simp [listAvoidsFrob]

private def listLambda (w : List ℕ) : List ℕ :=
  let o := w.count 1
  let e := listColLen o w
  if o = 0 then
    List.ofFn fun i : Fin (w.getD 0 0 + w.length - 1) ↦
      if (i : ℕ) < w.length - 1 then w.getD ((i : ℕ) + 1) 0 else 1
  else if e = 0 then
    List.ofFn fun i : Fin (listColLen 1 w + 1) ↦
      if (i : ℕ) = 0 then o else w.getD ((i : ℕ) - 1) 0
  else
    let r := max o (w.getD 1 0 - 1)
    List.ofFn fun i : Fin (r + e) ↦
      if (i : ℕ) = 0 then listColLen 1 w + (w.getD 0 0 - r)
      else if (i : ℕ) < o then 1 + listColLen i w
      else if (i : ℕ) < r then listColLen ((i : ℕ) + 1) w
      else 1

private theorem listLambda_eq_rowLens (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (hcard : 2 ≤ w.sum) : listLambda w = (lambdaDiagram (ofRowLens w hw)).rowLens := by
  set D := ofRowLens w hw
  have hD_rl : D.rowLens = w := rowLens_ofRowLens_eq_self hpos
  have hD_card : D.card = w.sum := by rw [← D.sum_rowLens_eq_card, hD_rl]
  have hD_row : ∀ i, D.rowLen i = w.getD i 0 := fun i ↦ by rw [← D.getD_rowLens, hD_rl]
  have hD_col0 : D.colLen 0 = w.length := by rw [← D.length_rowLens, hD_rl]
  have hD_col : ∀ s, D.colLen s = listColLen s w := colLen_ofRowLens w hw hpos
  have hD_ones : D.onesCount = w.count 1 := by rw [D.onesCount_eq_count_rowLens, hD_rl]
  have hD_gt : D.gtOnesCount = listColLen (w.count 1) w := by
    rw [D.gtOnesCount_eq_colLen, hD_ones, hD_col]
  have hD_rho : crankFlipRho D = max (w.count 1) (w.getD 1 0 - 1) := by
    rw [crankFlipRho_def, hD_ones, hD_row]
  have hD_2 : 2 ≤ D.card := by omega
  dsimp only [listLambda]
  by_cases ho : w.count 1 = 0
  · rw [ite_left ho]
    have hD_o : D.onesCount = 0 := by rw [hD_ones, ho]
    have hν_col0 : (lambdaDiagram D).colLen 0 = w.getD 0 0 + w.length - 1 := by
      have hr0 := two_le_rowLen_zero_of_onesCount_eq_zero hD_2 hD_o
      rw [hD_row] at hr0
      refine colLen_eq_iff_sym.mpr ⟨fun _ ↦ ?_, ?_⟩
      · simp only [rowLen_lambdaDiagram_case1a hD_2 hD_o, hD_col0, hD_row]
        split_ifs <;> omega
      · simp only [rowLen_lambdaDiagram_case1a hD_2 hD_o, hD_col0, hD_row]
        split_ifs
        · omega
        · omega
        · omega
    apply List.ext_getElem
    · rw [List.length_ofFn, (lambdaDiagram D).length_rowLens, hν_col0]
    · intro i hi1 hi2
      rw [List.getElem_ofFn, (lambdaDiagram D).get_rowLens]
      simp only [rowLen_lambdaDiagram_case1a hD_2 hD_o, hD_col0, hD_row]
      rw [List.length_ofFn] at hi1
      split_ifs <;> omega
  · rw [ite_right ho]
    have hD_o : 0 < D.onesCount := by rw [hD_ones]; omega
    by_cases he : listColLen (w.count 1) w = 0
    · rw [ite_left he]
      have hD_e : D.gtOnesCount = 0 := by rw [hD_gt, he]
      have hν_col0 : (lambdaDiagram D).colLen 0 = listColLen 1 w + 1 := by
        refine colLen_eq_iff_sym.mpr ⟨fun _ ↦ ?_, ?_⟩
        · rw [Nat.add_sub_cancel]
          simp only [rowLen_lambdaDiagram_case1b hD_2 hD_o hD_e, hD_col, hD_ones, hD_row]
          split_ifs with h0 hlt
          · omega
          · have := (listColLen_spec 1 w hw).1 (by omega); omega
          · omega
        · simp only [rowLen_lambdaDiagram_case1b hD_2 hD_o hD_e, hD_col]
          rw [ite_right (by omega), ite_right (by omega)]
      apply List.ext_getElem
      · rw [List.length_ofFn, (lambdaDiagram D).length_rowLens, hν_col0]
      · intro i hi1 hi2
        rw [List.getElem_ofFn, (lambdaDiagram D).get_rowLens]
        simp only [rowLen_lambdaDiagram_case1b hD_2 hD_o hD_e, hD_ones, hD_col, hD_row]
        rw [List.length_ofFn] at hi1
        split_ifs <;> omega
    · rw [ite_right he]
      have hD_e : 0 < D.gtOnesCount := by rw [hD_gt]; omega
      have hν_col0 : (lambdaDiagram D).colLen 0 = max (w.count 1) (w.getD 1 0 - 1) +
          listColLen (w.count 1) w := by
        have hwr : w.count 1 ≤ max (w.count 1) (w.getD 1 0 - 1) := le_max_left _ _
        refine colLen_eq_iff_sym.mpr ⟨fun _ ↦ ?_, ?_⟩
        · simp only [rowLen_lambdaDiagram_case2 hD_2 hD_o hD_e, hD_rho, hD_gt, hD_ones]
          split_ifs <;> omega
        · simp only [rowLen_lambdaDiagram_case2 hD_2 hD_o hD_e, hD_rho, hD_gt, hD_ones]
          split_ifs <;> omega
      apply List.ext_getElem
      · rw [List.length_ofFn, (lambdaDiagram D).length_rowLens, hν_col0]
      · intro i hi1 hi2
        rw [List.getElem_ofFn, (lambdaDiagram D).get_rowLens]
        simp only [rowLen_lambdaDiagram_case2 hD_2 hD_o hD_e, hD_rho, hD_gt, hD_ones, hD_row,
          hD_col]
        rw [List.length_ofFn] at hi1
        split_ifs <;> omega

private theorem listLambda_eq_crank (w w' : List ℕ) (hw : w.SortedGE) (hw' : w'.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (hcard : 2 ≤ w.sum) (heq : listLambda w = w') :
    lambdaDiagram (ofRowLens w hw) = ofRowLens w' hw' := by
  have hrl : (lambdaDiagram (ofRowLens w hw)).rowLens = w' := by
    rw [← listLambda_eq_rowLens w hw hpos hcard, heq]
  exact (ofRowLens_to_rowLens_eq_self (μ := lambdaDiagram (ofRowLens w hw))).symm.trans
    (ofRowLens_congr_sym hrl)

private theorem eval_crankFlip_case2 (w w' : List ℕ) (o e r : ℕ) (c : ℤ)
    (hw : w.SortedGE) (hw' : w'.SortedGE) (hpos : ∀ x ∈ w, 0 < x) (hpos' : ∀ x ∈ w', 0 < x)
    (hcard : 2 ≤ w.sum) (ho : w.count 1 = o) (he : listColLen o w = e)
    (hr : max o (w.getD 1 0 - 1) = r) (hlam : listLambda w = w')
    (hc : (listColLen (w'.count 1) w' : ℤ) - (w'.count 1 : ℤ) = c) (hw'_o : 0 < w'.count 1) :
    let la := YoungDiagram.ofRowLens w hw
    let ν := YoungDiagram.ofRowLens w' hw'
    la.onesCount = o ∧ la.gtOnesCount = e ∧ crankFlipRho la = r ∧
      lambdaDiagram la = ν ∧ ν.crank = c := by
  have hla_rl : (ofRowLens w hw).rowLens = w := rowLens_ofRowLens_eq_self hpos
  have hν_rl : (ofRowLens w' hw').rowLens = w' := rowLens_ofRowLens_eq_self hpos'
  have h1 : (ofRowLens w hw).onesCount = o := by rw [onesCount_eq_count_rowLens, hla_rl, ho]
  have h2 : (ofRowLens w hw).gtOnesCount = e := by
    rw [gtOnesCount_eq_colLen, h1, ← ho, colLen_ofRowLens w hw hpos, ho, he]
  have h3 : crankFlipRho (ofRowLens w hw) = r := by
    rw [crankFlipRho_def, h1, ← (ofRowLens w hw).getD_rowLens, hla_rl, hr]
  have h4 : lambdaDiagram (ofRowLens w hw) = ofRowLens w' hw' :=
    listLambda_eq_crank w w' hw hw' hpos hcard hlam
  have h5 : (ofRowLens w' hw').crank = c := by
    have hν_o : 0 < (ofRowLens w' hw').onesCount := by
      rwa [onesCount_eq_count_rowLens, hν_rl]
    rw [crank_of_onesCount_pos hν_o, gtOnesCount_eq_colLen, onesCount_eq_count_rowLens, hν_rl,
      colLen_ofRowLens w' hw' hpos', hc]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Concrete Weight-54 Evaluations of $\Lambda$ -/

/-- Concrete evaluations of `onesCount`, `gtOnesCount`, `crankFlipRho`, `lambdaDiagram`, and
`crank` on three weight-`54` Young diagrams. -/
theorem ex_cor :
    let l1 := YoungDiagram.ofRowLens [12, 9, 8, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1] (by decide)
    let r1 := YoungDiagram.ofRowLens [12, 9, 7, 6, 5, 5, 4, 2, 1, 1, 1, 1] (by decide)
    let l2 := YoungDiagram.ofRowLens [11, 8, 8, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1] (by decide)
    let r2 := YoungDiagram.ofRowLens [13, 10, 8, 8, 5, 4, 3, 1, 1, 1] (by decide)
    let l3 := YoungDiagram.ofRowLens [10, 7, 7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1] (by decide)
    let r3 := YoungDiagram.ofRowLens [12, 10, 8, 7, 6, 5, 5, 1] (by decide)
    (l1.onesCount = 6 ∧ l1.gtOnesCount = 4 ∧ crankFlipRho l1 = 8 ∧
      lambdaDiagram l1 = r1 ∧ r1.crank = 2) ∧
    (l2.onesCount = 6 ∧ l2.gtOnesCount = 3 ∧ crankFlipRho l2 = 7 ∧
      lambdaDiagram l2 = r2 ∧ r2.crank = 3) ∧
    (l3.onesCount = 7 ∧ l3.gtOnesCount = 1 ∧ crankFlipRho l3 = 7 ∧
      lambdaDiagram l3 = r3 ∧ r3.crank = 6) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eval_crankFlip_case2 _ _ 6 4 8 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact eval_crankFlip_case2 _ _ 6 3 7 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact eval_crankFlip_case2 _ _ 7 1 7 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Section 8: Composite Bijection $\Lambda \circ \Gamma_j \circ \Phi_j$ and Main Theorems -/

/-- The full composite bijection $\Lambda \circ \Gamma_j \circ \Phi_j$ between
`{p : n.Partition // IsOddMexPart p j ∧ hasPart p j}` and `{p : n.Partition // (j : ℤ) ≤ p.crank}`
for `1 < n`, with inverse $\Psi_j \circ \Gamma_j^{-1} \circ \Lambda$. -/
noncomputable def mainCompositeEquiv (j : ℕ) {n : ℕ} (hn : 1 < n) :
    {p : n.Partition // IsOddMexPart p j ∧ hasPart p j} ≃
      {p : n.Partition // (j : ℤ) ≤ p.crank} :=
  ((phiPartHasPartEquiv j n).trans (gammaPartEquiv j hn)).trans (lambdaCrankEquiv j hn)

/-- Forward evaluation of `mainCompositeEquiv`: `Λ (Γ_j (Φ_j (p)))`. -/
@[simp, grind =]
theorem mainCompositeEquiv_apply_coe (j : ℕ) {n : ℕ} (hn : 1 < n)
    (p : {p : n.Partition // IsOddMexPart p j ∧ hasPart p j}) :
    (mainCompositeEquiv j hn p : n.Partition) =
      (((gammaPartEquiv j hn) ((phiPartHasPartEquiv j n) p)).1).crankFlip := by rfl

/-- Inverse evaluation of `mainCompositeEquiv`: `Ψ_j (Γ_j⁻¹ (Λ (q)))`. -/
@[simp, grind =]
theorem mainCompositeEquiv_symm_apply_coe (j : ℕ) {n : ℕ} (hn : 1 < n)
    (q : {p : n.Partition // (j : ℤ) ≤ p.crank}) :
    ((mainCompositeEquiv j hn).symm q : n.Partition) =
      ((phiPartHasPartEquiv j n).symm
        ((gammaPartEquiv j hn).symm
          ⟨q.1.crankFlip,
            by rw [Nat.Partition.crank_crankFlip (by omega)]; have := q.2; omega⟩)).1 := by
  rfl

/-- **Set-Notation Generalized Odd-$j$-Mex / Crank Identity**: for `j : ℕ` and fixed weight
`n > 1`, the number of partitions of `n` in $\mathcal{M}_j \cap \overline{\mathcal{P}}_j$ equals
the number of partitions of `n` with crank at least `j`. -/
theorem thm_main2 (j : ℕ) {n : ℕ} (hn : 1 < n) :
    #{p : n.Partition | IsOddMexPart p j ∧ hasPart p j} =
      #{p : n.Partition | (j : ℤ) ≤ p.crank} := by
  classical
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (mainCompositeEquiv j hn)

/-- **Generalized Non-Negative Crank–Odd Mex Identity**: for `j : ℕ` and fixed weight `n > 1`,
the number of partitions `p` of `n` containing part `j` (with `0` fictitious) and satisfying
`Odd (p.mexFrom j - j)` equals the number of partitions of `n` with crank at least `j`. -/
theorem thm_main (j : ℕ) {n : ℕ} (hn : 1 < n) :
    #{p : n.Partition | hasPart p j ∧ Odd (p.mexFrom j - j)} =
      #{p : n.Partition | (j : ℤ) ≤ p.crank} := by
  classical
  have hfilter : #{p : n.Partition | hasPart p j ∧ Odd (p.mexFrom j - j)} =
      #{p : n.Partition | IsOddMexPart p j ∧ hasPart p j} := by
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOddMexPart_odd_iff, and_comm]
  rw [hfilter]
  exact thm_main2 j hn

/-- Sharpness of `1 < n` in `thm_main` and `thm_main2`: at `n = 1, j = 1`, the unique partition
`(1)` lies in $\mathcal{M}_1 \cap \overline{\mathcal{P}}_1$ (count `1`) yet has crank `-1 < 1`
(count `0`). -/
theorem thm_main_sharp_one_one :
    #{p : Nat.Partition 1 | IsOddMexPart p 1 ∧ hasPart p 1} = 1 ∧
      #{p : Nat.Partition 1 | (1 : ℤ) ≤ p.crank} = 0 ∧
      #{p : Nat.Partition 1 | IsOddMexPart p 1 ∧ hasPart p 1} ≠
        #{p : Nat.Partition 1 | (1 : ℤ) ≤ p.crank} := by
  classical
  let p1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
  have hp_eq : ∀ p : Nat.Partition 1, p = p1 := fun p ↦ Subsingleton.elim p p1
  have hp1_parts : p1.parts = {1} := Nat.Partition.indiscrete_parts one_ne_zero
  have hp1_has : hasPart p1 1 := hasPart_iff.mpr (Or.inr (by rw [hp1_parts]; simp))
  have hp1_mex : p1.mexFrom 1 = 2 := by
    rw [Nat.Partition.mexFrom_eq_iff]
    exact ⟨by omega, by rw [hp1_parts]; simp, fun _ _ _ ↦ by omega⟩
  have hp1_odd : IsOddMexPart p1 1 := by
    rw [isOddMexPart_odd_iff, hp1_mex]; decide
  have hp1_crank : p1.crank = -1 := by
    rw [show p1 = Nat.Partition.indiscrete 1 from rfl, Nat.Partition.crank_indiscrete]; decide
  have hL : #{p : Nat.Partition 1 | IsOddMexPart p 1 ∧ hasPart p 1} = 1 := by
    rw [Finset.card_eq_one]; refine ⟨p1, ?_⟩; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ hp_eq p, fun h ↦ h ▸ ⟨hp1_odd, hp1_has⟩⟩
  have hR : #{p : Nat.Partition 1 | (1 : ℤ) ≤ p.crank} = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; rw [Finset.mem_filter, hp_eq p, hp1_crank] at hp; omega
  exact ⟨hL, hR, by omega⟩

/-- **Andrews–Newman / Hopkins–Sellers Non-Negative Crank–Odd Mex Identity**: for every weight
`n : ℕ`, the number of partitions of `n` with odd minimal excludant equals the number of
partitions of `n` with non-negative crank. -/
theorem thm_crank_mex (n : ℕ) :
    #{p : n.Partition | Odd p.mex} = #{p : n.Partition | (0 : ℤ) ≤ p.crank} := by
  classical
  rcases (by omega : n = 0 ∨ n = 1 ∨ 1 < n) with rfl | rfl | hn
  · let p0 : Nat.Partition 0 := Nat.Partition.indiscrete 0
    have hp_eq : ∀ p : Nat.Partition 0, p = p0 := fun p ↦ Subsingleton.elim p p0
    have hp0_mex : p0.mex = 1 := by
      rw [Nat.Partition.mex_eq_iff]
      exact ⟨by omega, by simp, fun _ _ _ ↦ by omega⟩
    have hL : #{p : Nat.Partition 0 | Odd p.mex} = 1 := by
      rw [Finset.card_eq_one]; refine ⟨p0, ?_⟩; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ hp_eq p, fun h ↦ h ▸ by rw [hp0_mex]; exact odd_one⟩
    have hR : #{p : Nat.Partition 0 | (0 : ℤ) ≤ p.crank} = 1 := by
      rw [Finset.card_eq_one]; refine ⟨p0, ?_⟩; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ hp_eq p, fun h ↦ h ▸ by rw [Nat.Partition.crank_zero]⟩
    exact hL.trans hR.symm
  · let p1 : Nat.Partition 1 := Nat.Partition.indiscrete 1
    have hp_eq : ∀ p : Nat.Partition 1, p = p1 := fun p ↦ Subsingleton.elim p p1
    have hp1_parts : p1.parts = {1} := Nat.Partition.indiscrete_parts one_ne_zero
    have hp1_mex : p1.mex = 2 := by
      rw [Nat.Partition.mex_eq_iff]
      exact ⟨by omega, by rw [hp1_parts]; simp, fun t ht1 ht2 ↦ by
        rw [show t = 1 by omega, hp1_parts]; simp⟩
    have hp1_crank : p1.crank = -1 := by
      rw [show p1 = Nat.Partition.indiscrete 1 from rfl, Nat.Partition.crank_indiscrete]; decide
    have hL : #{p : Nat.Partition 1 | Odd p.mex} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; rw [Finset.mem_filter, hp_eq p, hp1_mex] at hp
      exact absurd hp.2 (by decide)
    have hR : #{p : Nat.Partition 1 | (0 : ℤ) ≤ p.crank} = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro p hp; rw [Finset.mem_filter, hp_eq p, hp1_crank] at hp; omega
    exact hL.trans hR.symm
  · have hfilter : #{p : n.Partition | Odd p.mex} =
        #{p : n.Partition | IsOddMexPart p 0 ∧ hasPart p 0} := by
      congr 1; ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isOddMexPart_odd_iff,
        Nat.sub_zero, ← Nat.Partition.mex_def, hasPart_zero, and_true]
    rw [hfilter]
    exact thm_main2 0 hn

/-! ### Private Helpers for Section 8 Worked Examples -/

private def listMexAux : ℕ → ℕ → List ℕ → ℕ
  | 0, k, _ => k
  | fuel + 1, k, w => if k ∈ w then listMexAux fuel (k + 1) w else k

private theorem listMexAux_spec (fuel k : ℕ) (w : List ℕ) :
    k ≤ listMexAux fuel k w ∧
      ∀ t, k ≤ t → t < listMexAux fuel k w → t ∈ w := by
  induction fuel generalizing k with
  | zero => dsimp only [listMexAux]; exact ⟨le_rfl, fun _ h1 h2 ↦ by omega⟩
  | succ fuel ih =>
    dsimp only [listMexAux]; split_ifs with hk
    · obtain ⟨h1, h2⟩ := ih (k + 1)
      refine ⟨by omega, fun t ht1 ht2 ↦ ?_⟩
      rcases eq_or_lt_of_le ht1 with rfl | hlt
      · exact hk
      · exact h2 t hlt ht2
    · exact ⟨le_rfl, fun _ h1 h2 ↦ by omega⟩

private theorem mexFrom_ofRowLens_of_listMexAux (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (r fuel : ℕ) (hnot : listMexAux fuel (r + 1) w ∉ w) :
    (ofRowLens w hw).mexFrom r = listMexAux fuel (r + 1) w := by
  obtain ⟨hge, hmem⟩ := listMexAux_spec fuel (r + 1) w
  have hrl : (ofRowLens w hw).rowLens = w := rowLens_ofRowLens_eq_self hpos
  rw [YoungDiagram.mexFrom_eq_iff]
  refine ⟨by omega, ?_, fun t hrt htm ↦ ?_⟩
  · rw [rowMult_eq_count_rowLens, Multiset.coe_count, hrl, List.count_eq_zero]
    exact hnot
  · rw [rowMult_eq_count_rowLens, Multiset.coe_count, hrl, List.count_pos_iff]
    exact hmem t hrt htm

private def enumPartitions : ℕ → ℕ → ℕ → List (List ℕ)
  | _, _, 0 => [[]]
  | 0, _, _ + 1 => []
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, m + 1, n + 1 =>
    (if m + 1 ≤ n + 1 then (enumPartitions fuel (m + 1) (n + 1 - (m + 1))).map ((m + 1) :: ·)
     else []) ++ enumPartitions fuel m (n + 1)

private theorem mem_enumPartitions :
    ∀ (fuel sum maxPart : ℕ) (w : List ℕ),
      maxPart + sum ≤ fuel → w.SortedGE → (∀ x ∈ w, 0 < x) → (∀ x ∈ w, x ≤ maxPart) →
      w.sum = sum → w ∈ enumPartitions fuel maxPart sum := by
  intro fuel
  induction fuel with
  | zero =>
    intro sum maxPart w hfuel _ hpos _ hsum
    have hsum0 : sum = 0 := by omega
    subst hsum0
    cases w with
    | nil => simp [enumPartitions]
    | cons a _ =>
      have := hpos a List.mem_cons_self
      simp only [List.sum_cons] at hsum; omega
  | succ fuel ih =>
    intro sum maxPart w hfuel hw hpos hle hsum
    cases sum with
    | zero =>
      cases w with
      | nil => simp [enumPartitions]
      | cons a _ =>
        have := hpos a List.mem_cons_self
        simp only [List.sum_cons] at hsum; omega
    | succ n =>
      cases maxPart with
      | zero =>
        cases w with
        | nil => simp at hsum
        | cons a _ =>
          have := hpos a List.mem_cons_self
          have := hle a List.mem_cons_self
          omega
      | succ m =>
        cases w with
        | nil => simp at hsum
        | cons a t =>
          have ha_pos := hpos a List.mem_cons_self
          have ha_le := hle a List.mem_cons_self
          have ha_sum : a ≤ n + 1 := by simp only [List.sum_cons] at hsum; omega
          have ht_sorted : t.SortedGE := (List.pairwise_cons.mp hw.pairwise).2.sortedGE
          have ht_pos : ∀ x ∈ t, 0 < x := fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
          have ht_rel : ∀ x ∈ t, x ≤ a := (List.pairwise_cons.mp hw.pairwise).1
          have ht_sum : t.sum = n + 1 - a := by simp only [List.sum_cons] at hsum; omega
          rw [enumPartitions, List.mem_append]
          by_cases ham : a = m + 1
          · subst ham; left
            rw [ite_left ha_sum, List.mem_map]
            refine ⟨t, ih (n + 1 - (m + 1)) (m + 1) t (by omega) ht_sorted ht_pos
              (fun x hx ↦ (ht_rel x hx).trans le_rfl) ht_sum, rfl⟩
          · right
            have hle_m : ∀ x ∈ a :: t, x ≤ m := fun x hx ↦ by
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · exact (ht_rel x hx').trans (by omega)
            exact ih (n + 1) m (a :: t) (by omega) hw hpos hle_m hsum

private def listPhiStep (j k : ℕ) (w : List ℕ) : ℕ × List ℕ :=
  let s := j + 2 * k
  let d := listCritIdx s w
  if 0 < d && decide (w.getD (d - 1) 0 = d + s) then
    let t := listColLen s w
    (k, List.ofFn fun i : Fin w.length ↦
      if (i : ℕ) < d - 1 then w.getD i 0 + 1
      else if (i : ℕ) < t - 1 then w.getD ((i : ℕ) + 1) 0
      else if (i : ℕ) = t - 1 then 1 + s
      else w.getD i 0)
  else if 1 ≤ k then
    let s₂ := j + 2 * (k - 1)
    let t := listColLen s₂ w
    (k - 1, List.ofFn fun i : Fin (w.length + 2) ↦
      if (i : ℕ) < d then w.getD i 0 - 1
      else if (i : ℕ) = d then d + s₂ + 2
      else if (i : ℕ) < t + 1 then w.getD ((i : ℕ) - 1) 0
      else if (i : ℕ) = t + 1 then 1 + s₂
      else w.getD ((i : ℕ) - 2) 0)
  else (k, w)

private theorem listPhiStep_spec (j k : ℕ) (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) :
    (phiStep j (k, ofRowLens w hw)).1 = (listPhiStep j k w).1 ∧
      (phiStep j (k, ofRowLens w hw)).2.rowLens = (listPhiStep j k w).2 := by
  set D := ofRowLens w hw
  have hD_rl : D.rowLens = w := rowLens_ofRowLens_eq_self hpos
  have hD_row : ∀ i, D.rowLen i = w.getD i 0 := fun i ↦ by rw [← D.getD_rowLens, hD_rl]
  have hD_col0 : D.colLen 0 = w.length := by rw [← D.length_rowLens, hD_rl]
  have hD_col : ∀ s, D.colLen s = listColLen s w := colLen_ofRowLens w hw hpos
  have hD_crit : ∀ s, D.frobeniusCritIdx s = listCritIdx s w :=
    frobeniusCritIdx_ofRowLens w hw hpos
  dsimp only [listPhiStep]
  by_cases hhit : 0 < listCritIdx (j + 2 * k) w ∧
      w.getD (listCritIdx (j + 2 * k) w - 1) 0 = listCritIdx (j + 2 * k) w + (j + 2 * k)
  · have hbool : (decide (0 < listCritIdx (j + 2 * k) w) &&
        decide (w.getD (listCritIdx (j + 2 * k) w - 1) 0 =
          listCritIdx (j + 2 * k) w + (j + 2 * k))) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hhit
    rw [ite_left hbool]
    have hnot : ¬ D.AvoidsFrobeniusTop (j + 2 * k) := by
      rw [not_avoidsFrobeniusTop_iff, hD_crit, hD_row]; exact hhit
    have hfst : (phiStep j (k, D)).1 = k := by
      rw [phiStep_of_not_avoidsFrobeniusTop j k hnot]
    have hlen : (phiStep j (k, D)).2.colLen 0 = w.length := by
      have hp := pairLen_phiStep j (k, D)
      rw [pairLen_def, hfst, pairLen_mk, hD_col0] at hp; omega
    refine ⟨hfst, ?_⟩
    apply List.ext_getElem
    · rw [(phiStep j (k, D)).2.length_rowLens, List.length_ofFn, hlen]
    · intro i hi1 hi2
      rw [(phiStep j (k, D)).2.get_rowLens, rowLen_phiStep_case1 j k hnot i, List.getElem_ofFn]
      simp only [hD_crit, hD_col, hD_row]
      split_ifs <;> omega
  · have hnotbool : ¬ ((decide (0 < listCritIdx (j + 2 * k) w) &&
        decide (w.getD (listCritIdx (j + 2 * k) w - 1) 0 =
          listCritIdx (j + 2 * k) w + (j + 2 * k))) = true) := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hhit
    rw [ite_right hnotbool]
    have hav : D.AvoidsFrobeniusTop (j + 2 * k) := by
      rw [← not_not (a := D.AvoidsFrobeniusTop _), not_avoidsFrobeniusTop_iff, hD_crit, hD_row]
      exact hhit
    by_cases hk : 1 ≤ k
    · rw [ite_left hk]
      have hfst : (phiStep j (k, D)).1 = k - 1 := by
        rw [phiStep_of_pos_of_avoidsFrobeniusTop j hk hav]
      have hk_eq : k = (k - 1) + 1 := by omega
      have hav' : D.AvoidsFrobeniusTop (j + 2 * (k - 1) + 2) := by
        rwa [show j + 2 * (k - 1) + 2 = j + 2 * k by omega]
      have hlen : (phiStep j (k, D)).2.colLen 0 = w.length + 2 := by
        have hp := pairLen_phiStep j (k, D)
        rw [pairLen_def, hfst, pairLen_mk, hD_col0] at hp; omega
      refine ⟨hfst, ?_⟩
      apply List.ext_getElem
      · rw [(phiStep j (k, D)).2.length_rowLens, List.length_ofFn, hlen]
      · intro i hi1 hi2
        rw [(phiStep j (k, D)).2.get_rowLens]
        conv_lhs => rw [hk_eq, rowLen_phiStep_case2 j (k - 1) hav' i]
        rw [List.getElem_ofFn, show j + 2 * (k - 1) + 2 = j + 2 * k by omega]
        simp only [hD_crit, hD_col, hD_row]
        split_ifs <;> omega
    · rw [ite_right hk]
      have hk0 : k = 0 := by omega
      subst hk0
      have hav0 : D.AvoidsFrobeniusTop j := by simpa using hav
      rw [phiStep_zero_of_avoidsFrobeniusTop j hav0]
      exact ⟨rfl, hD_rl⟩

private def listPhiFind (j : ℕ) (w_target : List ℕ) : ℕ → ℕ × List ℕ → Bool
  | 0, _ => false
  | fuel + 1, (k', w') =>
    if k' = 0 && listAvoidsFrob j w' then decide (w' = w_target)
    else listPhiFind j w_target fuel (listPhiStep j k' w')

private theorem listPhiFind_spec (j : ℕ) (w_target : List ℕ) (fuel : ℕ)
    (hw_t : w_target.SortedGE) :
    ∀ (k : ℕ) (w : List ℕ) (hw : w.SortedGE), (∀ x ∈ w, 0 < x) →
      listPhiFind j w_target fuel (k, w) = true →
      ∃ N : ℕ, (phiStep j)^[N] (k, ofRowLens w hw) = (0, ofRowLens w_target hw_t) ∧
        (ofRowLens w_target hw_t).AvoidsFrobeniusTop j ∧
        ∀ m < N, ¬ (((phiStep j)^[m] (k, ofRowLens w hw)).1 = 0 ∧
          ((phiStep j)^[m] (k, ofRowLens w hw)).2.AvoidsFrobeniusTop j) := by
  induction fuel with
  | zero => intro _ _ _ _ h; simp [listPhiFind] at h
  | succ fuel ih =>
    intro k w hw hpos hfind
    dsimp only [listPhiFind] at hfind
    by_cases hstop : k = 0 ∧ listAvoidsFrob j w = true
    · have hcond : (decide (k = 0) && listAvoidsFrob j w) = true := by
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact hstop
      rw [ite_left hcond, decide_eq_true_eq] at hfind
      subst hfind
      have hav : (ofRowLens w hw).AvoidsFrobeniusTop j :=
        (listAvoidsFrob_eq_true_iff w hw hpos j).mp hstop.2
      exact ⟨0, by rw [hstop.1]; rfl, hav, fun _ hm ↦ by omega⟩
    · have hnotcond : ¬ ((decide (k = 0) && listAvoidsFrob j w) = true) := by
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact hstop
      rw [ite_right hnotcond] at hfind
      have hact : ¬ (k = 0 ∧ (ofRowLens w hw).AvoidsFrobeniusTop j) := by
        rwa [← listAvoidsFrob_eq_true_iff w hw hpos j]
      obtain ⟨hfst, hrl⟩ := listPhiStep_spec j k w hw hpos
      set nxt := (phiStep j (k, ofRowLens w hw)).2
      set k' := (listPhiStep j k w).1
      set w' := (listPhiStep j k w).2
      have hw' : w'.SortedGE := by rw [← hrl]; exact nxt.rowLens_sorted
      have hpos' : ∀ x ∈ w', 0 < x := fun x hx ↦
        nxt.pos_of_mem_rowLens x (hrl ▸ hx)
      have hdiag' : ofRowLens w' hw' = nxt := by
        rw [ofRowLens_congr_sym (h2 := nxt.rowLens_sorted) hrl.symm, ofRowLens_to_rowLens_eq_self]
      have hpair : phiStep j (k, ofRowLens w hw) = (k', ofRowLens w' hw') :=
        Prod.ext hfst hdiag'.symm
      obtain ⟨N', hN', hav_t, hmin'⟩ := ih k' w' hw' hpos' hfind
      refine ⟨N' + 1, ?_, hav_t, fun m hm ↦ ?_⟩
      · rw [Function.iterate_succ_apply, hpair]; exact hN'
      · cases m with
        | zero => exact hact
        | succ m =>
          rw [Function.iterate_succ_apply, hpair]
          exact hmin' m (by omega)

private def listGamma (j : ℕ) (w : List ℕ) : List ℕ :=
  let d := listCritIdx j w
  let t := listColLen j w
  let L := w.length - (if 1 ≤ j then 1 else 0)
  List.ofFn fun i : Fin (L + d + j) ↦
    if (i : ℕ) < d then w.getD i 0 - 1
    else if (i : ℕ) < t then w.getD i 0
    else if (i : ℕ) < L then w.getD ((i : ℕ) + 1) 0
    else 1

private theorem listGamma_eq (j : ℕ) (w w' : List ℕ) (hw : w.SortedGE) (hw' : w'.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x)
    (hfrob : (ofRowLens w hw).AvoidsFrobeniusTop j)
    (hpart : hasPartDiagram (ofRowLens w hw) j) (heq : listGamma j w = w') :
    gammaDiagram j (ofRowLens w hw) = ofRowLens w' hw' := by
  set D := ofRowLens w hw
  have hD_rl : D.rowLens = w := rowLens_ofRowLens_eq_self hpos
  have hD_row : ∀ i, D.rowLen i = w.getD i 0 := fun i ↦ by rw [← D.getD_rowLens, hD_rl]
  have hD_col0 : D.colLen 0 = w.length := by rw [← D.length_rowLens, hD_rl]
  have hD_col : ∀ s, D.colLen s = listColLen s w := colLen_ofRowLens w hw hpos
  have hD_crit : D.frobeniusCritIdx j = listCritIdx j w := frobeniusCritIdx_ofRowLens w hw hpos j
  have hrl : (gammaDiagram j D).rowLens = w' := by
    rw [← heq]
    dsimp only [listGamma]
    apply List.ext_getElem
    · rw [(gammaDiagram j D).length_rowLens, colLen_zero_gammaDiagram hfrob hpart,
        List.length_ofFn, hD_col0, hD_crit]
      by_cases hj : 1 ≤ j
      · have hle : 1 ≤ w.length := by
          rw [← hD_col0]; exact mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr (by
            have := (hasPartDiagram_of_pos hj).mp hpart
            rw [rowMult_def] at this
            obtain ⟨i, hi⟩ := Finset.card_pos.mp this
            have := (Finset.mem_filter.mp hi).2
            have := D.rowLen_anti 0 i (Nat.zero_le _); omega))
        simp only [hj, ite_true]; omega
      · simp [hj]
    · intro i hi1 hi2
      rw [(gammaDiagram j D).get_rowLens, gammaDiagram_rowLen hfrob hpart i, List.getElem_ofFn]
      dsimp only
      simp only [hD_crit, hD_col0, hD_col, hD_row]
      rw [List.length_ofFn] at hi2
      split_ifs <;> omega
  exact (ofRowLens_to_rowLens_eq_self (μ := gammaDiagram j D)).symm.trans
    (ofRowLens_congr_sym hrl)

private theorem multiset_sub_coe_list (w t : List ℕ) :
    (w : Multiset ℕ) - (t : Multiset ℕ) =
      ((t.foldl (fun acc x ↦ acc.erase x) w : List ℕ) : Multiset ℕ) := by
  induction t generalizing w with
  | nil => simp
  | cons a t ih =>
    dsimp only [List.foldl_cons]
    change (w : Multiset ℕ) - a ::ₘ (t : Multiset ℕ) = _
    rw [Multiset.sub_cons, Multiset.coe_erase]
    exact ih (w.erase a)

private theorem sdiffParts_ofRowLens_eq (w t w_rem : List ℕ) (hw : w.SortedGE)
    (hw_rem : w_rem.SortedGE) (hpos : ∀ x ∈ w, 0 < x)
    (hsub : t.foldl (fun acc x ↦ acc.erase x) w = w_rem)
    {ν : YoungDiagram} (hν : ν.rowLens = t) :
    sdiffParts (ofRowLens w hw) ν = ofRowLens w_rem hw_rem := by
  have hms : ((ofRowLens w hw).rowLens : Multiset ℕ) - (ν.rowLens : Multiset ℕ) =
      (w_rem : Multiset ℕ) := by
    rw [rowLens_ofRowLens_eq_self hpos, hν, multiset_sub_coe_list, hsub]
  rw [sdiffParts_def]
  exact ofRowLens_congr_sym (by
    rw [hms, Multiset.coe_sort]; exact List.mergeSort_eq_self _ hw_rem.pairwise)

private theorem rowLens_shiftedStaircase_two (r : ℕ) :
    (shiftedStaircase r 2).rowLens = [r + 2, r + 1] := by
  apply List.ext_getElem
  · rw [length_rowLens, colLen_zero_shiftedStaircase]; simp
  · intro i hi1 hi2
    simp only [List.length_cons, List.length_nil] at hi2
    rw [get_rowLens, rowLen_shiftedStaircase]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private theorem ofRowLens_eq_ofRowLensFin_decide {m : ℕ} (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) (f : Fin m → ℕ) (hf : Antitone f)
    (hlen : w.length = m) (hget : ∀ i : Fin m, w.getD i 0 = f i) :
    ofRowLens w hw = ofRowLensFin f hf := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [← (ofRowLens w hw).getD_rowLens, rowLens_ofRowLens_eq_self hpos]
  by_cases hi : i < m
  · rw [rowLen_ofRowLensFin f hf ⟨i, hi⟩]; exact hget ⟨i, hi⟩
  · rw [rowLen_ofRowLensFin_eq_zero_of_le f hf (Nat.not_lt.mp hi)]
    exact List.getD_eq_default w 0 (by omega)

private theorem sdiffParts_bot (D : YoungDiagram) : sdiffParts D ⊥ = D :=
  eq_iff_forall_rowMult.mpr fun k ↦ by rw [rowMult_sdiffParts, rowMult_bot, Nat.sub_zero]

private theorem composite_eval_of_diagrams (j k n : ℕ) (hn : 1 < n) (p q : n.Partition)
    (D D_rem D_frob D_neg D_pos : YoungDiagram)
    (hp_diag : ofPartition p = D) (hq_diag : ofPartition q = D_pos)
    (hmex : D.mexFrom j = j + 2 * k + 1) (hhas : hasPart p j)
    (hsdiff : sdiffParts D (shiftedStaircase j (2 * k)) = D_rem)
    (hphi : phiPairMap j k D_rem = D_frob)
    (hgamma : gammaDiagram j D_frob = D_neg)
    (hlam : lambdaDiagram D_neg = D_pos) :
    ∃ (hp : IsOddMexPart p j ∧ hasPart p j) (hq : (j : ℤ) ≤ q.crank),
      ofPartition (phiPartEquiv j n ⟨p, hp.1⟩ : n.Partition) = D_frob ∧
      ofPartition (gammaPartEquiv j hn (phiPartHasPartEquiv j n ⟨p, hp⟩) : n.Partition) =
        D_neg ∧
      (mainCompositeEquiv j hn ⟨p, hp⟩ : n.Partition) = q ∧
      ((mainCompositeEquiv j hn).symm ⟨q, hq⟩ : n.Partition) = p := by
  have hodd : IsOddMexPart p j :=
    isOddMexPart_iff.mpr ⟨k, by rw [Nat.Partition.mexFrom_def, hp_diag]; exact hmex⟩
  have hp : IsOddMexPart p j ∧ hasPart p j := ⟨hodd, hhas⟩
  set la : {la : YoungDiagram // la.IsOddMexFrom j} :=
    ⟨ofPartition p, (isOddMexPart_ofPartition p j).mpr hodd⟩
  have hfst : (oddMexDiagramEquiv j la).1 = k := by
    rw [oddMexDiagramEquiv_fst]; dsimp only [la]; rw [hp_diag, hmex]; omega
  have hsnd : (oddMexDiagramEquiv j la).2.1 = D_rem := by
    rw [oddMexDiagramEquiv_snd_coe, hfst]; dsimp only [la]; rw [hp_diag, hsdiff]
  have hphi_pair : phiPairMap j (oddMexDiagramEquiv j la).1 (oddMexDiagramEquiv j la).2.1 =
      phiPairMap j k D_rem :=
    congrArg (fun x : ℕ × YoungDiagram ↦ phiPairMap j x.1 x.2)
      (Prod.ext hfst hsnd :
        ((oddMexDiagramEquiv j la).1, (oddMexDiagramEquiv j la).2.1) = (k, D_rem))
  have hphi_part : ofPartition (phiPartEquiv j n ⟨p, hodd⟩ : n.Partition) = D_frob := by
    rw [ofPartition_phiPartEquiv_apply, phiDiagramEquiv_apply_coe, hphi_pair, hphi]
  have hgamma_part :
      ofPartition (gammaPartEquiv j hn (phiPartHasPartEquiv j n ⟨p, hp⟩) : n.Partition) =
        D_neg := by
    rw [ofPartition_gammaPartEquiv_apply, phiPartHasPartEquiv_apply_coe, hphi_part, hgamma]
  have hcomp_diag :
      ofPartition (mainCompositeEquiv j hn ⟨p, hp⟩ : n.Partition) = ofPartition q := by
    rw [mainCompositeEquiv_apply_coe, Nat.Partition.ofPartition_crankFlip, ← lambdaDiagram_apply,
      hgamma_part, hlam, ← hq_diag]
  have hcomp : (mainCompositeEquiv j hn ⟨p, hp⟩ : n.Partition) = q :=
    ofPartition_injective hcomp_diag
  have hq : (j : ℤ) ≤ q.crank := hcomp ▸ (mainCompositeEquiv j hn ⟨p, hp⟩).2
  have hsymm : ((mainCompositeEquiv j hn).symm ⟨q, hq⟩ : n.Partition) = p := by
    have hsub : mainCompositeEquiv j hn ⟨p, hp⟩ = ⟨q, hq⟩ := Subtype.ext hcomp
    have hinv := congrArg Subtype.val ((mainCompositeEquiv j hn).symm_apply_apply ⟨p, hp⟩)
    rwa [hsub] at hinv
  exact ⟨hp, hq, hphi_part, hgamma_part, hcomp, hsymm⟩

/-! ### Worked Composite-Bijection Evaluations -/

/-- Composite bijection $\Lambda \circ \Gamma_j \circ \Phi_j$ and its inverse
$\Psi_j \circ \Gamma_j^{-1} \circ \Lambda$ evaluated on `(11, 8, 7, 7, 5, 5, 4, 3, 2, 2)` for
`j = 0, 3, 5`, yielding `(12, 9, 7, 6, 5, 5, 4, 2, 1, 1, 1, 1)` (crank `2`),
`(13, 10, 8, 8, 5, 4, 3, 1, 1, 1)` (crank `3`), and `(12, 10, 8, 7, 6, 5, 5, 1)` (crank `6`). -/
theorem ex_conclusion_1 :
    let p : Nat.Partition 54 :=
      Nat.Partition.ofSums 54 ([11, 8, 7, 7, 5, 5, 4, 3, 2, 2] : Multiset ℕ) rfl
    let q0 : Nat.Partition 54 :=
      Nat.Partition.ofSums 54 ([12, 9, 7, 6, 5, 5, 4, 2, 1, 1, 1, 1] : Multiset ℕ) rfl
    let q3 : Nat.Partition 54 :=
      Nat.Partition.ofSums 54 ([13, 10, 8, 8, 5, 4, 3, 1, 1, 1] : Multiset ℕ) rfl
    let q5 : Nat.Partition 54 :=
      Nat.Partition.ofSums 54 ([12, 10, 8, 7, 6, 5, 5, 1] : Multiset ℕ) rfl
    p.mex = 1 ∧ p.mexFrom 3 = 6 ∧ p.mexFrom 5 = 6 ∧
      q0.crank = 2 ∧ q3.crank = 3 ∧ q5.crank = 6 ∧
      ∃ (hp0 : IsOddMexPart p 0 ∧ hasPart p 0) (hp3 : IsOddMexPart p 3 ∧ hasPart p 3)
        (hp5 : IsOddMexPart p 5 ∧ hasPart p 5)
        (hq0 : (0 : ℤ) ≤ q0.crank) (hq3 : (3 : ℤ) ≤ q3.crank) (hq5 : (5 : ℤ) ≤ q5.crank),
        (mainCompositeEquiv 0 (by decide) ⟨p, hp0⟩ : Nat.Partition 54) = q0 ∧
        (mainCompositeEquiv 3 (by decide) ⟨p, hp3⟩ : Nat.Partition 54) = q3 ∧
        (mainCompositeEquiv 5 (by decide) ⟨p, hp5⟩ : Nat.Partition 54) = q5 ∧
        ((mainCompositeEquiv 0 (by decide)).symm ⟨q0, hq0⟩ : Nat.Partition 54) = p ∧
        ((mainCompositeEquiv 3 (by decide)).symm ⟨q3, hq3⟩ : Nat.Partition 54) = p ∧
        ((mainCompositeEquiv 5 (by decide)).symm ⟨q5, hq5⟩ : Nat.Partition 54) = p := by
  intro p q0 q3 q5
  let w := [11, 8, 7, 7, 5, 5, 4, 3, 2, 2]
  let w_rem3 := [11, 8, 7, 7, 5, 3, 2, 2]
  let w_frob0 := [13, 10, 9, 9, 4, 3, 2, 2, 1, 1]
  let w_frob3 := [12, 9, 9, 5, 4, 4, 4, 3, 2, 2]
  let w_neg0 := [12, 9, 8, 8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1]
  let w_neg3 := [11, 8, 8, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1]
  let w_neg5 := [10, 7, 7, 7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]
  let w_pos0 := [12, 9, 7, 6, 5, 5, 4, 2, 1, 1, 1, 1]
  let w_pos3 := [13, 10, 8, 8, 5, 4, 3, 1, 1, 1]
  let w_pos5 := [12, 10, 8, 7, 6, 5, 5, 1]
  let D := ofRowLens w (by decide)
  let D_rem3 := ofRowLens w_rem3 (by decide)
  let D_frob0 := ofRowLens w_frob0 (by decide)
  let D_frob3 := ofRowLens w_frob3 (by decide)
  let D_neg0 := ofRowLens w_neg0 (by decide)
  let D_neg3 := ofRowLens w_neg3 (by decide)
  let D_neg5 := ofRowLens w_neg5 (by decide)
  let D_pos0 := ofRowLens w_pos0 (by decide)
  let D_pos3 := ofRowLens w_pos3 (by decide)
  let D_pos5 := ofRowLens w_pos5 (by decide)
  have hp_diag : ofPartition p = D := ofPartition_ofSums_list w (by decide) (by decide) rfl
  have hq0_diag : ofPartition q0 = D_pos0 :=
    ofPartition_ofSums_list w_pos0 (by decide) (by decide) rfl
  have hq3_diag : ofPartition q3 = D_pos3 :=
    ofPartition_ofSums_list w_pos3 (by decide) (by decide) rfl
  have hq5_diag : ofPartition q5 = D_pos5 :=
    ofPartition_ofSums_list w_pos5 (by decide) (by decide) rfl
  have hmex0 : D.mexFrom 0 = 1 :=
    mexFrom_ofRowLens_of_listMexAux w (by decide) (by decide) 0 10 (by decide)
  have hmex3 : D.mexFrom 3 = 6 :=
    mexFrom_ofRowLens_of_listMexAux w (by decide) (by decide) 3 10 (by decide)
  have hmex5 : D.mexFrom 5 = 6 :=
    mexFrom_ofRowLens_of_listMexAux w (by decide) (by decide) 5 10 (by decide)
  have hp_mex : p.mex = 1 := by
    rw [Nat.Partition.mex_def, Nat.Partition.mexFrom_def, hp_diag, hmex0]
  have hp_mex3 : p.mexFrom 3 = 6 := by rw [Nat.Partition.mexFrom_def, hp_diag, hmex3]
  have hp_mex5 : p.mexFrom 5 = 6 := by rw [Nat.Partition.mexFrom_def, hp_diag, hmex5]
  have hhas3 : hasPart p 3 := (hasPartDiagram_ofPartition p 3).mp (by
    rw [hp_diag, hasPartDiagram_of_pos (by decide), rowMult_eq_count_rowLens,
      Multiset.coe_count, rowLens_ofRowLens_eq_self (by decide)]
    decide)
  have hhas5 : hasPart p 5 := (hasPartDiagram_ofPartition p 5).mp (by
    rw [hp_diag, hasPartDiagram_of_pos (by decide), rowMult_eq_count_rowLens,
      Multiset.coe_count, rowLens_ofRowLens_eq_self (by decide)]
    decide)
  have hD_fin : D = ofRowLensFin ![11, 8, 7, 7, 5, 5, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide)) :=
    ofRowLens_eq_ofRowLensFin_decide w (by decide) (by decide) _ _ (by decide) (by decide)
  have hrem3_fin : D_rem3 = ofRowLensFin ![11, 8, 7, 7, 5, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide)) :=
    ofRowLens_eq_ofRowLensFin_decide w_rem3 (by decide) (by decide) _ _ (by decide) (by decide)
  have hfrob0_fin : D_frob0 = ofRowLensFin ![13, 10, 9, 9, 4, 3, 2, 2, 1, 1]
      (Fin.antitone_iff_succ_le.mpr (by decide)) :=
    ofRowLens_eq_ofRowLensFin_decide w_frob0 (by decide) (by decide) _ _ (by decide) (by decide)
  have hfrob3_fin : D_frob3 = ofRowLensFin ![12, 9, 9, 5, 4, 4, 4, 3, 2, 2]
      (Fin.antitone_iff_succ_le.mpr (by decide)) :=
    ofRowLens_eq_ofRowLensFin_decide w_frob3 (by decide) (by decide) _ _ (by decide) (by decide)
  have hphi0 : phiPairMap 0 0 D = D_frob0 := by
    rw [hD_fin, hfrob0_fin]; exact ex_main_j0.2.2.2.1
  have hphi3 : phiPairMap 3 1 D_rem3 = D_frob3 := by
    rw [hrem3_fin, hfrob3_fin]; exact ex_main_j3.2.2.2.2.1
  have hphi5 : phiPairMap 5 0 D = D := by
    rw [hD_fin]; exact ex_main_j5.2.2.2.1
  have hgam0 : gammaDiagram 0 D_frob0 = D_neg0 := example_crank_frobenius_row4.2.2.2.1
  have hgam3 : gammaDiagram 3 D_frob3 = D_neg3 := example_crank_frobenius_row5.2.2.2.1
  have hgam5 : gammaDiagram 5 D = D_neg5 := example_crank_frobenius_row6.2.2.2.1
  obtain ⟨⟨_, _, _, hlam0, hcr0⟩, ⟨_, _, _, hlam3, hcr3⟩, ⟨_, _, _, hlam5, hcr5⟩⟩ := ex_cor
  have hq0_cr : q0.crank = 2 := by rw [← q0.crank_ofPartition, hq0_diag]; exact hcr0
  have hq3_cr : q3.crank = 3 := by rw [← q3.crank_ofPartition, hq3_diag]; exact hcr3
  have hq5_cr : q5.crank = 6 := by rw [← q5.crank_ofPartition, hq5_diag]; exact hcr5
  have hsdiff0 : sdiffParts D (shiftedStaircase 0 (2 * 0)) = D := by
    rw [mul_zero, shiftedStaircase_zero, sdiffParts_bot]
  have hsdiff3 : sdiffParts D (shiftedStaircase 3 (2 * 1)) = D_rem3 :=
    sdiffParts_ofRowLens_eq w [5, 4] w_rem3 (by decide) (by decide) (by decide) rfl
      (rowLens_shiftedStaircase_two 3)
  have hsdiff5 : sdiffParts D (shiftedStaircase 5 (2 * 0)) = D := by
    rw [mul_zero, shiftedStaircase_zero, sdiffParts_bot]
  obtain ⟨hp0, hq0, _, _, hf0, hb0⟩ := composite_eval_of_diagrams 0 0 54 (by decide) p q0
    D D D_frob0 D_neg0 D_pos0 hp_diag hq0_diag hmex0 (hasPart_zero p) hsdiff0 hphi0 hgam0 hlam0
  obtain ⟨hp3, hq3, _, _, hf3, hb3⟩ := composite_eval_of_diagrams 3 1 54 (by decide) p q3
    D D_rem3 D_frob3 D_neg3 D_pos3 hp_diag hq3_diag hmex3 hhas3 hsdiff3 hphi3 hgam3 hlam3
  obtain ⟨hp5, hq5, _, _, hf5, hb5⟩ := composite_eval_of_diagrams 5 0 54 (by decide) p q5
    D D D D_neg5 D_pos5 hp_diag hq5_diag hmex5 hhas5 hsdiff5 hphi5 hgam5 hlam5
  exact ⟨hp_mex, hp_mex3, hp_mex5, hq0_cr, hq3_cr, hq5_cr,
    hp0, hp3, hp5, hq0, hq3, hq5, hf0, hf3, hf5, hb0, hb3, hb5⟩

private def isSortedGE : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (b ≤ a) && isSortedGE (b :: t)

private theorem isSortedGE_eq_true_iff (w : List ℕ) : isSortedGE w = true ↔ w.SortedGE := by
  match w with
  | [] => simp [isSortedGE, List.sortedGE_nil]
  | [a] => simp [isSortedGE, List.sortedGE_cons, List.sortedGE_nil]
  | a :: b :: t =>
    dsimp only [isSortedGE]
    rw [Bool.and_eq_true, decide_eq_true_eq, isSortedGE_eq_true_iff (b :: t)]
    refine ⟨fun ⟨hba, hpt⟩ ↦ ?_, fun hpt ↦ ?_⟩
    · have h1 := (List.pairwise_cons.mp hpt.pairwise).1
      exact (List.pairwise_cons.mpr ⟨fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hba
        · exact (h1 x hx').trans hba, hpt.pairwise⟩).sortedGE
    · have h1 := List.pairwise_cons.mp hpt.pairwise
      exact ⟨h1.1 b List.mem_cons_self, h1.2.sortedGE⟩

private theorem listMexAux_not_mem (w : List ℕ) :
    ∀ fuel k : ℕ, (∀ x ∈ w, x < k + fuel) → listMexAux fuel k w ∉ w := by
  intro fuel
  induction fuel with
  | zero =>
    intro k hk hmem
    have := hk _ hmem
    dsimp only [listMexAux] at this; omega
  | succ fuel ih =>
    intro k hk
    dsimp only [listMexAux]
    split_ifs with hmem
    · exact ih (k + 1) fun x hx ↦ by have := hk x hx; omega
    · exact hmem

private theorem mem_foldl_erase_imp (t w : List ℕ) {x : ℕ} :
    x ∈ t.foldl (fun acc y ↦ acc.erase y) w → x ∈ w := by
  induction t generalizing w with
  | nil => exact id
  | cons a t ih => exact fun h ↦ List.mem_of_mem_erase (ih (w.erase a) h)

private def checkEx82Row (w w_frob w_neg w_pos : List ℕ) : Bool :=
  let m := listMexAux 10 1 w
  let k := (m - 1) / 2
  let t := if k = 0 then [] else [2, 1]
  let w_rem := t.foldl (fun acc x ↦ acc.erase x) w
  isSortedGE w && isSortedGE w_frob && isSortedGE w_neg && isSortedGE w_pos &&
  isSortedGE w_rem && w.all (0 < ·) && w_frob.all (0 < ·) && w_neg.all (0 < ·) &&
  w_pos.all (0 < ·) && decide (m % 2 = 1) && decide (m = 1 ∨ m = 3) &&
  listPhiFind 0 w_frob 20 (k, w_rem) && decide (listGamma 0 w_frob = w_neg) &&
  decide (listLambda w_neg = w_pos)

private theorem eval_ex82_row (w w_frob w_neg w_pos : List ℕ)
    (hw_sum : (w : Multiset ℕ).sum = 9) (hf_sum : (w_frob : Multiset ℕ).sum = 9)
    (hn_sum : (w_neg : Multiset ℕ).sum = 9) (hp_sum : (w_pos : Multiset ℕ).sum = 9)
    (hchk : checkEx82Row w w_frob w_neg w_pos = true) :
    let p := Nat.Partition.ofSums 9 (w : Multiset ℕ) hw_sum
    let p_frob := Nat.Partition.ofSums 9 (w_frob : Multiset ℕ) hf_sum
    let p_neg := Nat.Partition.ofSums 9 (w_neg : Multiset ℕ) hn_sum
    let p_pos := Nat.Partition.ofSums 9 (w_pos : Multiset ℕ) hp_sum
    ∃ (hodd : IsOddMexPart p 0) (hfrob : AvoidsFrobPart p_frob 0),
      (phiPartEquiv 0 9 ⟨p, hodd⟩ : Nat.Partition 9) = p_frob ∧
      (gammaPartEquiv 0 (by decide) ⟨p_frob, hfrob, hasPart_zero _⟩ : Nat.Partition 9) =
        p_neg ∧
      (mainCompositeEquiv 0 (by decide) ⟨p, hodd, hasPart_zero _⟩ : Nat.Partition 9) =
        p_pos ∧
      ∃ hpos : (0 : ℤ) ≤ p_pos.crank,
        ((mainCompositeEquiv 0 (by decide)).symm ⟨p_pos, hpos⟩ : Nat.Partition 9) = p := by
  dsimp only [checkEx82Row] at hchk
  simp only [Bool.and_eq_true, isSortedGE_eq_true_iff, List.all_eq_true,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hf⟩, hn⟩, hp⟩, hrem⟩, hw_pos⟩, hf_pos⟩, hn_pos⟩, hp_pos⟩,
    _hm_odd⟩, hm_cases⟩, hphi_b⟩, hgamma_b⟩, hlam_b⟩ := hchk
  have hw_l_sum : w.sum = 9 := by rw [← Multiset.sum_coe]; exact hw_sum
  have hn_l_sum : w_neg.sum = 9 := by rw [← Multiset.sum_coe]; exact hn_sum
  set m := listMexAux 10 1 w
  set k := (m - 1) / 2
  set t := if k = 0 then [] else [2, 1]
  set w_rem := t.foldl (fun acc x ↦ acc.erase x) w
  have hrem_pos : ∀ x ∈ w_rem, 0 < x := fun x hx ↦ hw_pos x (mem_foldl_erase_imp t w hx)
  have hm_not : m ∉ w := listMexAux_not_mem w 10 1 fun x hx ↦ by
    have hle := (List.le_sum_of_mem hx).trans_eq hw_l_sum; omega
  have hmex : (ofRowLens w hw).mexFrom 0 = m :=
    mexFrom_ofRowLens_of_listMexAux w hw hw_pos 0 10 hm_not
  have hm_eq : m = 0 + 2 * k + 1 := by rcases hm_cases with h | h <;> simp [k, h]
  have hsdiff : sdiffParts (ofRowLens w hw) (shiftedStaircase 0 (2 * k)) =
      ofRowLens w_rem hrem := by
    rcases hm_cases with hm1 | hm3
    · have hk0 : k = 0 := by simp [k, hm1]
      have hwrem : w_rem = w := by simp [w_rem, t, hk0]
      rw [hk0, mul_zero, shiftedStaircase_zero, sdiffParts_bot]
      exact ofRowLens_congr_sym hwrem.symm
    · have hk1 : k = 1 := by simp [k, hm3]
      have ht : t = [2, 1] := by simp [t, hk1]
      rw [hk1, mul_one]
      exact sdiffParts_ofRowLens_eq w [2, 1] w_rem hw hrem hw_pos (by simp [w_rem, ht])
        (rowLens_shiftedStaircase_two 0)
  obtain ⟨N, hN, hav_f, hmin⟩ := listPhiFind_spec 0 w_frob 20 hf k w_rem hrem hrem_pos hphi_b
  have hnot_rem : ¬ hasPartDiagram (ofRowLens w_rem hrem) (1 + 0 + 2 * k) := by
    have heqm : 1 + 0 + 2 * k = m := by omega
    rw [heqm, not_hasPartDiagram_of_pos (by omega : 0 < m), ← hsdiff, rowMult_sdiffParts,
      rowMult_eq_count_rowLens, Multiset.coe_count, rowLens_ofRowLens_eq_self hw_pos,
      List.count_eq_zero.mpr hm_not, Nat.zero_sub]
  have hphi : phiPairMap 0 k (ofRowLens w_rem hrem) = ofRowLens w_frob hf :=
    (phiIterCount_eq_of_stopping 0 k hnot_rem hN hav_f hmin).2
  have hgam : gammaDiagram 0 (ofRowLens w_frob hf) = ofRowLens w_neg hn :=
    listGamma_eq 0 w_frob w_neg hf hn hf_pos hav_f (hasPartDiagram_zero _) hgamma_b
  have hlam : lambdaDiagram (ofRowLens w_neg hn) = ofRowLens w_pos hp :=
    listLambda_eq_crank w_neg w_pos hn hp hn_pos (by omega) hlam_b
  have hp_diag : ofPartition (Nat.Partition.ofSums 9 (w : Multiset ℕ) hw_sum) = ofRowLens w hw :=
    ofPartition_ofSums_list w hw hw_pos hw_sum
  have hf_diag : ofPartition (Nat.Partition.ofSums 9 (w_frob : Multiset ℕ) hf_sum) =
      ofRowLens w_frob hf :=
    ofPartition_ofSums_list w_frob hf hf_pos hf_sum
  have hn_diag : ofPartition (Nat.Partition.ofSums 9 (w_neg : Multiset ℕ) hn_sum) =
      ofRowLens w_neg hn :=
    ofPartition_ofSums_list w_neg hn hn_pos hn_sum
  have hp'_diag : ofPartition (Nat.Partition.ofSums 9 (w_pos : Multiset ℕ) hp_sum) =
      ofRowLens w_pos hp :=
    ofPartition_ofSums_list w_pos hp hp_pos hp_sum
  obtain ⟨hp0, hq0, hphi_p, hgam_p, hcomp, hsymm⟩ := composite_eval_of_diagrams 0 k 9 (by decide)
    (Nat.Partition.ofSums 9 (w : Multiset ℕ) hw_sum)
    (Nat.Partition.ofSums 9 (w_pos : Multiset ℕ) hp_sum)
    (ofRowLens w hw) (ofRowLens w_rem hrem) (ofRowLens w_frob hf) (ofRowLens w_neg hn)
    (ofRowLens w_pos hp) hp_diag hp'_diag (hmex.trans hm_eq) (hasPart_zero _) hsdiff hphi hgam
    hlam
  have hphi_eq : (phiPartEquiv 0 9 ⟨_, hp0.1⟩ : Nat.Partition 9) =
      Nat.Partition.ofSums 9 (w_frob : Multiset ℕ) hf_sum :=
    ofPartition_injective (hphi_p.trans hf_diag.symm)
  have hfrob_p : AvoidsFrobPart (Nat.Partition.ofSums 9 (w_frob : Multiset ℕ) hf_sum) 0 := by
    rw [← avoidsFrobPart_ofPartition, hf_diag]; exact hav_f
  have hgam_eq : (gammaPartEquiv 0 (by decide)
      ⟨Nat.Partition.ofSums 9 (w_frob : Multiset ℕ) hf_sum, hfrob_p, hasPart_zero _⟩ :
      Nat.Partition 9) = Nat.Partition.ofSums 9 (w_neg : Multiset ℕ) hn_sum := by
    apply ofPartition_injective
    rw [ofPartition_gammaPartEquiv_apply, hf_diag, hgam, ← hn_diag]
  exact ⟨hp0.1, hfrob_p, hphi_eq, hgam_eq, hcomp, hq0, hsymm⟩

/-- Complete enumeration of the `16` partitions of weight `9` in $\mathcal{M}_0$, together with
their successive images under $\Phi_0$, $\Gamma_0$, and $\Lambda \circ \Gamma_0 \circ \Phi_0$ and
inverse recovery under $\Psi_0 \circ \Gamma_0^{-1} \circ \Lambda$. -/
theorem ex_conclusion_2 :
    let part9 : ∀ w : List ℕ, (w : Multiset ℕ).sum = 9 → Nat.Partition 9 :=
      fun w hw ↦ Nat.Partition.ofSums 9 (w : Multiset ℕ) hw
    let rows : List (Nat.Partition 9 × Nat.Partition 9 × Nat.Partition 9 × Nat.Partition 9) :=
      [ (part9 [9] rfl, part9 [9] rfl, part9 [8, 1] rfl, part9 [8, 1] rfl)
      , (part9 [7, 2] rfl, part9 [8, 1] rfl, part9 [7, 1, 1] rfl, part9 [6, 2, 1] rfl)
      , (part9 [6, 3] rfl, part9 [6, 3] rfl, part9 [5, 2, 1, 1] rfl, part9 [5, 3, 1] rfl)
      , (part9 [5, 4] rfl, part9 [5, 4] rfl, part9 [4, 3, 1, 1] rfl, part9 [4, 3, 1, 1] rfl)
      , (part9 [5, 2, 2] rfl, part9 [7, 1, 1] rfl, part9 [6, 1, 1, 1] rfl, part9 [4, 2, 2, 1] rfl)
      , (part9 [4, 3, 2] rfl, part9 [4, 3, 2] rfl, part9 [3, 2, 2, 1, 1] rfl, part9 [4, 4, 1] rfl)
      , (part9 [3, 3, 3] rfl, part9 [4, 4, 1] rfl, part9 [3, 3, 1, 1, 1] rfl, part9 [3, 3, 3] rfl)
      , (part9 [3, 2, 2, 2] rfl, part9 [6, 1, 1, 1] rfl, part9 [5, 1, 1, 1, 1] rfl,
          part9 [2, 2, 2, 2, 1] rfl)
      , (part9 [6, 2, 1] rfl, part9 [5, 3, 1] rfl, part9 [4, 2, 1, 1, 1] rfl,
          part9 [3, 3, 2, 1] rfl)
      , (part9 [5, 2, 1, 1] rfl, part9 [4, 3, 1, 1] rfl, part9 [3, 2, 1, 1, 1, 1] rfl,
          part9 [4, 3, 2] rfl)
      , (part9 [4, 2, 2, 1] rfl, part9 [3, 3, 2, 1] rfl, part9 [2, 2, 2, 1, 1, 1] rfl,
          part9 [3, 2, 2, 2] rfl)
      , (part9 [4, 2, 1, 1, 1] rfl, part9 [3, 3, 1, 1, 1] rfl, part9 [2, 2, 1, 1, 1, 1, 1] rfl,
          part9 [5, 2, 2] rfl)
      , (part9 [2, 2, 2, 2, 1] rfl, part9 [5, 1, 1, 1, 1] rfl, part9 [4, 1, 1, 1, 1, 1] rfl,
          part9 [5, 4] rfl)
      , (part9 [2, 2, 2, 1, 1, 1] rfl, part9 [4, 1, 1, 1, 1, 1] rfl,
          part9 [3, 1, 1, 1, 1, 1, 1] rfl, part9 [6, 3] rfl)
      , (part9 [2, 2, 1, 1, 1, 1, 1] rfl, part9 [3, 1, 1, 1, 1, 1, 1] rfl,
          part9 [2, 1, 1, 1, 1, 1, 1, 1] rfl, part9 [7, 2] rfl)
      , (part9 [2, 1, 1, 1, 1, 1, 1, 1] rfl, part9 [2, 1, 1, 1, 1, 1, 1, 1] rfl,
          part9 [1, 1, 1, 1, 1, 1, 1, 1, 1] rfl, part9 [9] rfl) ]
    (rows.map Prod.fst).Nodup ∧
      (∀ p : Nat.Partition 9, IsOddMexPart p 0 ↔ p ∈ rows.map Prod.fst) ∧
      #{p : Nat.Partition 9 | IsOddMexPart p 0} = 16 ∧
      #{p : Nat.Partition 9 | (0 : ℤ) ≤ p.crank} = 16 ∧
      ∀ r ∈ rows,
        ∃ (hodd : IsOddMexPart r.1 0) (hfrob : AvoidsFrobPart r.2.1 0),
          (phiPartEquiv 0 9 ⟨r.1, hodd⟩ : Nat.Partition 9) = r.2.1 ∧
          (gammaPartEquiv 0 (by decide) ⟨r.2.1, hfrob, hasPart_zero _⟩ : Nat.Partition 9) =
            r.2.2.1 ∧
          (mainCompositeEquiv 0 (by decide) ⟨r.1, hodd, hasPart_zero _⟩ : Nat.Partition 9) =
            r.2.2.2 ∧
          ∃ hpos : (0 : ℤ) ≤ r.2.2.2.crank,
            ((mainCompositeEquiv 0 (by decide)).symm ⟨r.2.2.2, hpos⟩ : Nat.Partition 9) =
              r.1 := by
  intro part9 rows
  have hrows_all : ∀ r ∈ rows,
      ∃ (hodd : IsOddMexPart r.1 0) (hfrob : AvoidsFrobPart r.2.1 0),
        (phiPartEquiv 0 9 ⟨r.1, hodd⟩ : Nat.Partition 9) = r.2.1 ∧
        (gammaPartEquiv 0 (by decide) ⟨r.2.1, hfrob, hasPart_zero _⟩ : Nat.Partition 9) =
          r.2.2.1 ∧
        (mainCompositeEquiv 0 (by decide) ⟨r.1, hodd, hasPart_zero _⟩ : Nat.Partition 9) =
          r.2.2.2 ∧
        ∃ hpos : (0 : ℤ) ≤ r.2.2.2.crank,
          ((mainCompositeEquiv 0 (by decide)).symm ⟨r.2.2.2, hpos⟩ : Nat.Partition 9) = r.1 := by
    intro r hr
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      exact eval_ex82_row _ _ _ _ rfl rfl rfl rfl (by decide)
  let l16 : List (List ℕ) :=
    [ [9], [7, 2], [6, 3], [5, 4], [5, 2, 2], [4, 3, 2], [3, 3, 3], [3, 2, 2, 2],
      [6, 2, 1], [5, 2, 1, 1], [4, 2, 2, 1], [4, 2, 1, 1, 1], [2, 2, 2, 2, 1],
      [2, 2, 2, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1, 1] ]
  have hl16_nodup : l16.Nodup := by decide
  have hl16_ok :
      l16.all (fun w ↦ isSortedGE w && w.all (0 < ·) && decide (w.sum = 9)) = true := by
    decide
  have hl16_spec : ∀ w ∈ l16, w.SortedGE ∧ (∀ x ∈ w, 0 < x) ∧ (w : Multiset ℕ).sum = 9 := by
    intro w hw
    have h := List.all_eq_true.mp hl16_ok w hw
    simp only [Bool.and_eq_true, isSortedGE_eq_true_iff, List.all_eq_true,
      decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, by rw [Multiset.sum_coe]; exact h.2⟩
  have hpart_inj : ∀ {w₁ w₂ : List ℕ} (h1 : w₁ ∈ l16) (h2 : w₂ ∈ l16),
      part9 w₁ (hl16_spec w₁ h1).2.2 = part9 w₂ (hl16_spec w₂ h2).2.2 → w₁ = w₂ := by
    intro w₁ w₂ h1 h2 heq
    have hd := congrArg YoungDiagram.ofPartition heq
    rw [ofPartition_ofSums_list w₁ (hl16_spec w₁ h1).1 (hl16_spec w₁ h1).2.1
          (hl16_spec w₁ h1).2.2,
        ofPartition_ofSums_list w₂ (hl16_spec w₂ h2).1 (hl16_spec w₂ h2).2.1
          (hl16_spec w₂ h2).2.2] at hd
    have hrl := congrArg YoungDiagram.rowLens hd
    rwa [rowLens_ofRowLens_eq_self (hl16_spec w₁ h1).2.1,
      rowLens_ofRowLens_eq_self (hl16_spec w₂ h2).2.1] at hrl
  have hmap_eq : rows.map Prod.fst =
      l16.attach.map (fun x ↦ part9 x.1 (hl16_spec x.1 x.2).2.2) := by
    rfl
  have hnodup : (rows.map Prod.fst).Nodup := by
    rw [hmap_eq]
    refine (List.nodup_attach.mpr hl16_nodup).map_on fun x _ y _ heq ↦ ?_
    exact Subtype.ext (hpart_inj x.2 y.2 heq)
  have hmem_of_l16 : ∀ w (hw : w ∈ l16),
      part9 w (hl16_spec w hw).2.2 ∈ rows.map Prod.fst := fun w hw ↦ by
    rw [hmap_eq]; exact List.mem_map.mpr ⟨⟨w, hw⟩, List.mem_attach _ _, rfl⟩
  have henum : (enumPartitions 18 9 9).all
      (fun w ↦ !(decide (listMexAux 10 1 w % 2 = 1)) || decide (w ∈ l16)) = true := by
    decide
  have hiff : ∀ p : Nat.Partition 9, IsOddMexPart p 0 ↔ p ∈ rows.map Prod.fst := by
    intro p
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · let w := p.parts.sort (· ≥ ·)
      have hw : w.SortedGE := (Multiset.pairwise_sort _ (· ≥ ·)).sortedGE
      have hw_pos : ∀ x ∈ w, 0 < x := fun x hx ↦ p.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hx)
      have hw_le : ∀ x ∈ w, x ≤ 9 := fun x hx ↦
        (Multiset.le_sum_of_mem ((Multiset.mem_sort (· ≥ ·)).mp hx)).trans_eq p.parts_sum
      have hw_sum : w.sum = 9 := by rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
      have hw_enum : w ∈ enumPartitions 18 9 9 :=
        mem_enumPartitions 18 9 9 w (by omega) hw hw_pos hw_le hw_sum
      have hp_diag : ofPartition p = ofRowLens w hw := rowLen_injective (funext fun i ↦ by
        rw [rowLen_ofPartition, ← (ofRowLens w hw).getD_rowLens,
          rowLens_ofRowLens_eq_self hw_pos])
      have hm_not : listMexAux 10 1 w ∉ w :=
        listMexAux_not_mem w 10 1 fun x hx ↦ by have := hw_le x hx; omega
      have hmex : p.mexFrom 0 = listMexAux 10 1 w := by
        rw [Nat.Partition.mexFrom_def, hp_diag]
        exact mexFrom_ofRowLens_of_listMexAux w hw hw_pos 0 10 hm_not
      have hodd_m : listMexAux 10 1 w % 2 = 1 := by
        have hpar := (isOddMexPart_parity_iff p 0).mp hp
        rw [hmex] at hpar; omega
      have hw_l16 : w ∈ l16 := by
        have hb := List.all_eq_true.mp henum w hw_enum
        simpa [hodd_m] using hb
      have hp_eq : p = part9 w (hl16_spec w hw_l16).2.2 := by
        apply ofPartition_injective
        rw [hp_diag, ofPartition_ofSums_list w (hl16_spec w hw_l16).1
          (hl16_spec w hw_l16).2.1 (hl16_spec w hw_l16).2.2]
      rw [hp_eq]
      exact hmem_of_l16 w hw_l16
    · obtain ⟨r, hr, hpeq⟩ := List.mem_map.mp hp
      exact hpeq ▸ (hrows_all r hr).1
  have hcard_mex : #{p : Nat.Partition 9 | IsOddMexPart p 0} = 16 := by
    have hset : (Finset.univ.filter fun p : Nat.Partition 9 ↦ IsOddMexPart p 0) =
        (rows.map Prod.fst).toFinset := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
      exact hiff p
    rw [hset, List.toFinset_card_of_nodup hnodup, List.length_map]; decide
  have hcard_crank : #{p : Nat.Partition 9 | (0 : ℤ) ≤ p.crank} = 16 := by
    have h2 := thm_main2 0 (n := 9) (by decide)
    simp only [Nat.cast_zero] at h2
    have hfilt : #{p : Nat.Partition 9 | IsOddMexPart p 0 ∧ hasPart p 0} =
        #{p : Nat.Partition 9 | IsOddMexPart p 0} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, p.2.1⟩
          invFun := fun p ↦ ⟨p.1, p.2, hasPart_zero p.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [← h2, hfilt, hcard_mex]
  exact ⟨hnodup, hiff, hcard_mex, hcard_crank, hrows_all⟩

end Papers.arxiv_2203_04267
