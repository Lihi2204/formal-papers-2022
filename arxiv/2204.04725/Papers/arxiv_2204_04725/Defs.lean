module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ingebretson, "The Hausdorff and
   packing measure of some digital expansions", arXiv:2204.04725,
   https://arxiv.org/abs/2204.04725, DOI: https://doi.org/10.4064/aa220124-25-11. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords

/-!
# Base-$l$ Iterated Function System, Level-$k$ Unions, and Restricted-Digit Cantor Sets

Foundational iterated function system, scaling geometry, level-$k$ approximations $O_k$, and
radix/symbolic/attractor characterizations for the restricted-digit Cantor sets
$C(n, l) \subseteq [0, 1]$ studied in Daniel Ingebretson, *The Hausdorff and packing measure of
some digital expansions* (`arXiv:2204.04725`), verified under standard Lean axioms.

## Main declarations

* **Base-$l$ IFS, similarity dimension, and right endpoint**:
  `Papers.arxiv_2204_04725.digitIFSMap`, `Papers.arxiv_2204_04725.digitIFS`,
  `Papers.arxiv_2204_04725.isContractingSimilarity_digitIFS`,
  `Papers.arxiv_2204_04725.mapsTo_digitIFS_Icc`,
  `Papers.arxiv_2204_04725.satisfiesOSC_digitIFS`,
  `Papers.arxiv_2204_04725.digitDim`, `Papers.arxiv_2204_04725.digitDim_pos`,
  `Papers.arxiv_2204_04725.digitDim_lt_one`, `Papers.arxiv_2204_04725.rpow_digitDim`,
  `Papers.arxiv_2204_04725.inv_rpow_digitDim`,
  `Papers.arxiv_2204_04725.sum_rpow_digitDim_eq_one`,
  `Papers.arxiv_2204_04725.digitDim_eq_similarityDim`,
  `Papers.arxiv_2204_04725.digitSup`, `Papers.arxiv_2204_04725.digitSup_pos`,
  `Papers.arxiv_2204_04725.digitSup_lt_one`, `Papers.arxiv_2204_04725.inv_lt_digitSup`,
  `Papers.arxiv_2204_04725.digitSup_lt_div`, `Papers.arxiv_2204_04725.digitIFSMap_digitSup`,
  `Papers.arxiv_2204_04725.digitSup_sub_digitIFSMap`.
* **Basic intervals and level-$k$ unions $O_k$**:
  `Papers.arxiv_2204_04725.basicInterval`, `Papers.arxiv_2204_04725.digitWordVal`,
  `Papers.arxiv_2204_04725.wordMap_digitIFS_eq`, `Papers.arxiv_2204_04725.basicInterval_eq_Icc`,
  `Papers.arxiv_2204_04725.diam_basicInterval`,
  `Papers.arxiv_2204_04725.basicInterval_subset_Icc`,
  `Papers.arxiv_2204_04725.levelUnion`, `Papers.arxiv_2204_04725.levelUnion_one`,
  `Papers.arxiv_2204_04725.levelUnion_succ_eq_iUnion`,
  `Papers.arxiv_2204_04725.antitone_levelUnion`, `Papers.arxiv_2204_04725.isCompact_levelUnion`,
  `Papers.arxiv_2204_04725.isClosed_levelUnion`, `Papers.arxiv_2204_04725.zero_mem_levelUnion`,
  `Papers.arxiv_2204_04725.sSup_levelUnion`, `Papers.arxiv_2204_04725.diam_levelUnion`,
  `Papers.arxiv_2204_04725.diam_levelUnion_strictAnti`,
  `Papers.arxiv_2204_04725.tendsto_diam_levelUnion`.
* **Restricted-digit set $C(n, l)$**:
  `Papers.arxiv_2204_04725.digitCantorSet`, `Papers.arxiv_2204_04725.digitCantorSet_eq_digits`,
  `Papers.arxiv_2204_04725.digitCantorSet_eq_range_affineSimCodingMap`,
  `Papers.arxiv_2204_04725.digitCantorSet_eq_range_simCodingMap`,
  `Papers.arxiv_2204_04725.digitCantorSet_eq_attractor`,
  `Papers.arxiv_2204_04725.isCompact_digitCantorSet`,
  `Papers.arxiv_2204_04725.isClosed_digitCantorSet`,
  `Papers.arxiv_2204_04725.zero_mem_digitCantorSet`,
  `Papers.arxiv_2204_04725.digitSup_mem_digitCantorSet`,
  `Papers.arxiv_2204_04725.digitCantorSet_subset_Icc_zero_digitSup`,
  `Papers.arxiv_2204_04725.sSup_digitCantorSet`,
  `Papers.arxiv_2204_04725.diam_digitCantorSet`,
  `Papers.arxiv_2204_04725.digitCantorSet_reflection_iff`,
  `Papers.arxiv_2204_04725.digitCantorSet_subset_levelUnion`,
  `Papers.arxiv_2204_04725.digitCantorSet_eq_iInter_levelUnion`.

## Source correspondence

* `main.tex` (`arXiv:2204.04725`):
  *  (Section 1, lines 78–86): `digitDim`, `digitCantorSet`,
    `digitCantorSet_eq_digits`.
  * ,  (Section 3, lines 218–252): `digitIFSMap`, `digitIFS`,
    `basicInterval`, `levelUnion`, `digitCantorSet_eq_iInter_levelUnion`, `digitSup`,
    `sSup_digitCantorSet`, `diam_digitCantorSet`, `sSup_levelUnion`, `diam_levelUnion`,
    `diam_levelUnion_strictAnti`, `tendsto_diam_levelUnion`.
  *  (Section 4, lines 503–574): `digitSup_sub_digitIFSMap`,
    `digitCantorSet_reflection_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_04725

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-! ### Section 1: Base-$l$ IFS, Similarity Dimension, and Right Endpoint -/

section BaseIFSAndDimension

/-- The $i$-th inverse branch $\phi_i(x) = (x + i) / l$ of the base-$l$ shift map. -/
noncomputable def digitIFSMap (l : ℕ) (i : ℕ) (x : ℝ) : ℝ := (x + i) / l

lemma digitIFSMap_def (l i : ℕ) : digitIFSMap l i = fun x : ℝ ↦ (x + i) / l := by rfl

@[simp, grind =]
lemma digitIFSMap_apply (l i : ℕ) (x : ℝ) : digitIFSMap l i x = (x + i) / l := by rfl

/-- The `Fin n`-indexed base-$l$ affine similarity iterated function system
$\{\phi_i(x) = (x + i) / l : i \in \mathrm{Fin}\,n\}$. -/
noncomputable def digitIFS (n l : ℕ) : Fin n → ℝ → ℝ :=
  Dynamics.affineSimIFS (fun _ : Fin n ↦ (l : ℝ)⁻¹) (fun i : Fin n ↦ (i : ℝ) / l)

lemma digitIFS_def (n l : ℕ) :
    digitIFS n l =
      Dynamics.affineSimIFS (fun _ : Fin n ↦ (l : ℝ)⁻¹) (fun i : Fin n ↦ (i : ℝ) / l) := by rfl

@[simp, grind =]
theorem digitIFS_apply (n l : ℕ) (i : Fin n) (x : ℝ) :
    digitIFS n l i x = (x + i) / l := by
  rw [digitIFS_def, Dynamics.affineSimIFS_apply, div_eq_mul_inv, div_eq_mul_inv]; ring

lemma digitIFS_eq_digitIFSMap (n l : ℕ) (i : Fin n) (x : ℝ) :
    digitIFS n l i x = digitIFSMap l i x := by simp

/-- For $1 < l$, each branch `digitIFS n l i` is a contracting similarity of ratio $l^{-1}$. -/
theorem isContractingSimilarity_digitIFS {n l : ℕ} (hl : 1 < l) (i : Fin n) :
    Dynamics.IsContractingSimilarity (l : ℝ)⁻¹ (digitIFS n l i) :=
  Dynamics.isContractingSimilarity_affineSimIFS
    (fun _ ↦ inv_pos.mpr (by exact_mod_cast zero_lt_one.trans hl))
    (fun _ ↦ inv_lt_one_of_one_lt₀ (by exact_mod_cast hl)) i

/-- For $n \le l$, every branch `digitIFS n l i` maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_digitIFS_Icc {n l : ℕ} (hl : n ≤ l) (i : Fin n) :
    Set.MapsTo (digitIFS n l i) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro x hx
  have hil : (i : ℕ) + 1 ≤ l := Nat.le_trans i.isLt hl
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hil
  have hil_real : (i : ℝ) + 1 ≤ l := by exact_mod_cast hil
  rw [Set.mem_Icc, digitIFS_apply]
  exact ⟨div_nonneg (add_nonneg hx.1 (Nat.cast_nonneg _)) hl_pos.le,
    (div_le_one hl_pos).mpr (by linarith [hx.2])⟩

/-- For $n \le l$, `digitIFS n l` satisfies the Open Set Condition on $\mathbb{R}$, witnessed by
$(0, 1)$. -/
theorem satisfiesOSC_digitIFS {n l : ℕ} (hl : n ≤ l) : Dynamics.SatisfiesOSC (digitIFS n l) := by
  refine ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo, Metric.isBounded_Ioo 0 1,
    nonempty_Ioo.mpr zero_lt_one, ?_, ?_⟩
  · rintro i y ⟨x, hx, rfl⟩
    have hil : (i : ℕ) + 1 ≤ l := Nat.le_trans i.isLt hl
    have hl_pos : (0 : ℝ) < l := by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) hil
    have hil_real : (i : ℝ) + 1 ≤ l := by exact_mod_cast hil
    rw [Set.mem_Ioo, digitIFS_apply]
    exact ⟨div_pos (add_pos_of_pos_of_nonneg hx.1 (Nat.cast_nonneg _)) hl_pos,
      (div_lt_one hl_pos).mpr (by linarith [hx.2])⟩
  · intro i j hij; rw [Set.disjoint_left]; rintro y ⟨x, hx, hxy1⟩ ⟨z, hz, hxy2⟩
    have hl_pos : (0 : ℝ) < l :=
      by exact_mod_cast lt_of_lt_of_le (Nat.succ_pos _) (Nat.le_trans i.isLt hl)
    have hxy := hxy1.trans hxy2.symm
    rw [digitIFS_apply, digitIFS_apply, div_eq_div_iff hl_pos.ne' hl_pos.ne'] at hxy
    have hsum : x + i = z + j := mul_right_cancel₀ hl_pos.ne' hxy
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · linarith [hx.2, hz.1, show (i : ℝ) + 1 ≤ j by exact_mod_cast Nat.succ_le_of_lt hlt]
    · linarith [hx.1, hz.2, show (j : ℝ) + 1 ≤ i by exact_mod_cast Nat.succ_le_of_lt hgt]

/-- The similarity, Hausdorff, and packing dimension $s(n, l) = \log n / \log l$ of $C(n, l)$. -/
noncomputable def digitDim (n l : ℕ) : ℝ := Real.log n / Real.log l

lemma digitDim_def (n l : ℕ) : digitDim n l = Real.log n / Real.log l := by rfl

/-- Strict positivity $0 < s(n, l)$ for $n \ge 2$ and $l > 1$. -/
theorem digitDim_pos {n l : ℕ} (hn : 2 ≤ n) (hl : 1 < l) : 0 < digitDim n l :=
  div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
    (Real.log_pos (by exact_mod_cast hl))

/-- Sub-unit bound $s(n, l) < 1$ for $l > 1$ and $n < l$. -/
theorem digitDim_lt_one {n l : ℕ} (hl1 : 1 < l) (hl : n < l) : digitDim n l < 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [digitDim_def]
  · rw [digitDim_def, div_lt_one (Real.log_pos (by exact_mod_cast hl1))]
    exact Real.log_lt_log (by exact_mod_cast hn) (by exact_mod_cast hl)

/-- Power identity $l^{s(n, l)} = n$ for $n > 0$ and $l > 1$. -/
theorem rpow_digitDim {n l : ℕ} (hn : 0 < n) (hl : 1 < l) : (l : ℝ) ^ digitDim n l = n := by
  rw [digitDim_def, Real.rpow_def_of_pos (by exact_mod_cast zero_lt_one.trans hl),
    mul_div_cancel₀ _ (Real.log_pos (by exact_mod_cast hl)).ne',
    Real.exp_log (by exact_mod_cast hn)]

/-- Reciprocal power identity $(l^{-1})^{s(n, l)} = n^{-1}$ for $n > 0$ and $l > 1$. -/
theorem inv_rpow_digitDim {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    ((l : ℝ)⁻¹) ^ digitDim n l = (n : ℝ)⁻¹ := by
  rw [Real.inv_rpow (Nat.cast_nonneg l), rpow_digitDim hn hl]

/-- Moran's equation $\sum_{i \in \mathrm{Fin}\,n} (l^{-1})^{s(n, l)} = 1$ for $n > 0$, $l > 1$. -/
theorem sum_rpow_digitDim_eq_one {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    ∑ _ : Fin n, ((l : ℝ)⁻¹) ^ digitDim n l = 1 := by
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_rpow_digitDim hn hl]
  exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')

/-- Agreement between `digitDim n l` and `Dynamics.similarityDim`. -/
theorem digitDim_eq_similarityDim {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    digitDim n l = Dynamics.similarityDim (fun _ : Fin n ↦ (l : ℝ)⁻¹) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Dynamics.similarityDim_const (inv_pos.mpr (by exact_mod_cast zero_lt_one.trans hl))
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hl)), Fintype.card_fin, Real.log_inv, neg_neg,
    digitDim_def]

/-- The right endpoint $r(n, l) = \sup C(n, l) = (n - 1) / (l - 1)$ of $C(n, l)$. -/
noncomputable def digitSup (n l : ℕ) : ℝ := ((n : ℝ) - 1) / ((l : ℝ) - 1)

lemma digitSup_def (n l : ℕ) : digitSup n l = ((n : ℝ) - 1) / ((l : ℝ) - 1) := by rfl

/-- Strict positivity $0 < r(n, l)$ for $n \ge 2$ and $l > 1$. -/
theorem digitSup_pos {n l : ℕ} (hn : 2 ≤ n) (hl : 1 < l) : 0 < digitSup n l :=
  div_pos (sub_pos.mpr (by exact_mod_cast (show 1 < n by omega)))
    (sub_pos.mpr (by exact_mod_cast hl))

/-- Strict upper bound $r(n, l) < 1$ for $l > 1$ and $n < l$. -/
theorem digitSup_lt_one {n l : ℕ} (hl1 : 1 < l) (hl : n < l) : digitSup n l < 1 := by
  have hnl : (n : ℝ) < l := by exact_mod_cast hl
  rw [digitSup_def, div_lt_one (sub_pos.mpr (by exact_mod_cast hl1))]; linarith

/-- Lower bound $l^{-1} < r(n, l)$ for $n \ge 2$ and $l > 1$. -/
theorem inv_lt_digitSup {n l : ℕ} (hn : 2 ≤ n) (hl : 1 < l) : (l : ℝ)⁻¹ < digitSup n l := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [digitSup_def, inv_eq_one_div, div_lt_div_iff₀ hl_pos (sub_pos.mpr hl1)]; nlinarith

/-- Upper bound $r(n, l) < n / l$ for $l > 1$ and $n < l$. -/
theorem digitSup_lt_div {n l : ℕ} (hl1 : 1 < l) (hl : n < l) : digitSup n l < (n : ℝ) / l := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hnl : (n : ℝ) < l := by exact_mod_cast hl
  rw [digitSup_def, div_lt_div_iff₀ (sub_pos.mpr (by exact_mod_cast hl1)) hl_pos]; linarith

/-- Fixed-point identity $\phi_{n - 1}(r(n, l)) = r(n, l)$ for $n > 0$ and $l > 1$. -/
theorem digitIFSMap_digitSup {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    digitIFSMap l (n - 1) (digitSup n l) = digitSup n l := by
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
  have hl1 : (l : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  rw [digitIFSMap_apply, digitSup_def, Nat.cast_sub hn, Nat.cast_one]
  field_simp [hl0, hl1]; ring

/-- Exact reflection $r(n, l) - \phi_i(x) = \phi_{n - 1 - i}(r(n, l) - x)$ for $i < n$, $l > 1$. -/
theorem digitSup_sub_digitIFSMap {n l : ℕ} (hl : 1 < l) {i : ℕ} (hi : i < n) (x : ℝ) :
    digitSup n l - digitIFSMap l i x = digitIFSMap l (n - 1 - i) (digitSup n l - x) := by
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
  have hl1 : (l : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  rw [digitIFSMap_apply, digitIFSMap_apply, digitSup_def,
    Nat.cast_sub (Nat.le_sub_one_of_lt hi), Nat.cast_sub (lt_of_le_of_lt (Nat.zero_le i) hi),
    Nat.cast_one]
  field_simp [hl0, hl1]; ring

end BaseIFSAndDimension

/-! ### Section 2: Basic Intervals and Level-$k$ Unions $O_k$ -/

section BasicIntervalsAndLevels

/-- Basic interval $\phi_w([0, 1])$ associated with a word $w \in (\mathrm{Fin}\,n)^*$. -/
noncomputable def basicInterval (n l : ℕ) (w : Dynamics.Word (Fin n)) : Set ℝ :=
  Dynamics.wordMap (digitIFS n l) w '' Set.Icc (0 : ℝ) 1

lemma basicInterval_def (n l : ℕ) (w : Dynamics.Word (Fin n)) :
    basicInterval n l w = Dynamics.wordMap (digitIFS n l) w '' Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
lemma basicInterval_nil (n l : ℕ) : basicInterval n l [] = Set.Icc (0 : ℝ) 1 := by
  simp [basicInterval_def]

@[simp, grind =]
lemma basicInterval_cons (n l : ℕ) (i : Fin n) (w : Dynamics.Word (Fin n)) :
    basicInterval n l (i :: w) = digitIFS n l i '' basicInterval n l w := by
  simp [basicInterval_def, Set.image_comp]

/-- Left endpoint / base-$l$ value $\phi_w(0)$ of the basic interval associated with $w$. -/
noncomputable def digitWordVal {n : ℕ} (l : ℕ) (w : Dynamics.Word (Fin n)) : ℝ :=
  Dynamics.wordMap (digitIFS n l) w 0

lemma digitWordVal_def {n : ℕ} (l : ℕ) (w : Dynamics.Word (Fin n)) :
    digitWordVal l w = Dynamics.wordMap (digitIFS n l) w 0 := by rfl

@[simp, grind =]
lemma digitWordVal_nil {n : ℕ} (l : ℕ) : digitWordVal l ([] : Dynamics.Word (Fin n)) = 0 := by
  rfl

@[simp, grind =]
lemma digitWordVal_cons {n : ℕ} (l : ℕ) (i : Fin n) (w : Dynamics.Word (Fin n)) :
    digitWordVal l (i :: w) = (digitWordVal l w + i) / l := by simp [digitWordVal_def]

/-- Nonnegativity $0 \le \phi_w(0)$ of `digitWordVal`. -/
lemma digitWordVal_nonneg {n : ℕ} (l : ℕ) (w : Dynamics.Word (Fin n)) :
    0 ≤ digitWordVal l w := by
  induction w with
  | nil => simp
  | cons i u ih =>
    rw [digitWordVal_cons]
    exact div_nonneg (add_nonneg ih (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Exact affine formula $\phi_w(x) = l^{-|w|} x + \phi_w(0)$ for finite-word compositions. -/
theorem wordMap_digitIFS_eq (n l : ℕ) (w : Dynamics.Word (Fin n)) (x : ℝ) :
    Dynamics.wordMap (digitIFS n l) w x = (l : ℝ)⁻¹ ^ w.length * x + digitWordVal l w := by
  rw [digitIFS_def, Dynamics.wordMap_affineSimIFS, Dynamics.wordProd_const, digitWordVal_def,
    digitIFS_def]

/-- Exact closed-interval formula for `basicInterval`. -/
theorem basicInterval_eq_Icc (n l : ℕ) (w : Dynamics.Word (Fin n)) :
    basicInterval n l w =
      Set.Icc (digitWordVal l w) (digitWordVal l w + (l : ℝ)⁻¹ ^ w.length) := by
  ext y; simp only [basicInterval_def, Set.mem_image, Set.mem_Icc, wordMap_digitIFS_eq]
  have hpow : 0 ≤ (l : ℝ)⁻¹ ^ w.length := by positivity
  constructor
  · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨hy0, hy1⟩
    rcases eq_or_lt_of_le hpow with h0 | hpos
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; rw [← h0]; linarith
    · refine ⟨(y - digitWordVal l w) / (l : ℝ)⁻¹ ^ w.length,
        ⟨div_nonneg (sub_nonneg.mpr hy0) hpos.le, (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      rw [mul_div_cancel₀ _ hpos.ne']; ring

/-- Diameter of a basic interval: $|\phi_w([0, 1])| = l^{-|w|}$. -/
theorem diam_basicInterval (n l : ℕ) (w : Dynamics.Word (Fin n)) :
    Metric.diam (basicInterval n l w) = (l : ℝ)⁻¹ ^ w.length := by
  have hpow : 0 ≤ (l : ℝ)⁻¹ ^ w.length := by positivity
  rw [basicInterval_eq_Icc, Real.diam_Icc (by linarith)]; ring

/-- For $n \le l$, every basic interval lies in $[0, 1]$. -/
theorem basicInterval_subset_Icc {n l : ℕ} (hl : n ≤ l) (w : Dynamics.Word (Fin n)) :
    basicInterval n l w ⊆ Set.Icc (0 : ℝ) 1 := by
  rw [basicInterval_def]
  exact Dynamics.wordMap_image_subset_of_maps (fun i ↦ (mapsTo_digitIFS_Icc hl i).image_subset) w

/-- The level-$k$ approximation union $O_k = \bigcup_{w \in (\mathrm{Fin}\,n)^k} \phi_w([0, 1])$. -/
noncomputable def levelUnion (n l k : ℕ) : Set ℝ :=
  ⋃ w ∈ Dynamics.wordsOfLengthFinset (Fin n) k, basicInterval n l w

lemma levelUnion_def (n l k : ℕ) :
    levelUnion n l k =
      ⋃ w ∈ Dynamics.wordsOfLengthFinset (Fin n) k, basicInterval n l w := by rfl

@[simp, grind =]
lemma mem_levelUnion_iff {n l k : ℕ} {x : ℝ} :
    x ∈ levelUnion n l k ↔
      ∃ w : Dynamics.Word (Fin n), w.length = k ∧ x ∈ basicInterval n l w := by
  simp [levelUnion_def]

@[simp, grind =]
theorem levelUnion_zero (n l : ℕ) : levelUnion n l 0 = Set.Icc (0 : ℝ) 1 := by
  ext x; simp [List.length_eq_zero_iff]

/-- At level $1$, `levelUnion n l 1` is $[0, n / l]$ for $n > 0$. -/
theorem levelUnion_one {n l : ℕ} (hn : 0 < n) :
    levelUnion n l 1 = Set.Icc (0 : ℝ) ((n : ℝ) / l) := by
  ext x
  simp only [mem_levelUnion_iff, List.length_eq_one_iff, basicInterval_eq_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨w, ⟨i, rfl⟩, hx0, hx1⟩
    simp only [digitWordVal_cons, digitWordVal_nil, zero_add, List.length_cons, List.length_nil,
      pow_one] at hx0 hx1
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hl_nn) hx0, hx1.trans ?_⟩
    rw [← one_div, ← add_div]; exact div_le_div_of_nonneg_right hi hl_nn
  · rintro ⟨hx0, hx1⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · simp only [Nat.cast_zero, div_zero] at hx1
      exact ⟨[⟨0, hn⟩], ⟨⟨0, hn⟩, rfl⟩, by simp [le_antisymm hx1 hx0]⟩
    · have hl_pos : (0 : ℝ) < l := by exact_mod_cast hl0
      let m : ℕ := min ⌊x * l⌋₊ (n - 1)
      have hm_lt : m < n := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hn zero_lt_one)
      refine ⟨[⟨m, hm_lt⟩], ⟨⟨m, hm_lt⟩, rfl⟩, ?_⟩
      simp only [digitWordVal_cons, digitWordVal_nil, zero_add, List.length_cons, List.length_nil,
        pow_one]
      have hm_le : (m : ℝ) ≤ ⌊x * l⌋₊ := by exact_mod_cast min_le_left _ _
      have hfl : (⌊x * l⌋₊ : ℝ) ≤ x * l := Nat.floor_le (mul_nonneg hx0 hl_pos.le)
      refine ⟨(div_le_iff₀ hl_pos).mpr (hm_le.trans hfl), ?_⟩
      rw [← one_div, ← add_div, le_div_iff₀ hl_pos]
      by_cases hcase : ⌊x * l⌋₊ ≤ n - 1
      · rw [show m = ⌊x * l⌋₊ from min_eq_left hcase]; exact (Nat.lt_floor_add_one (x * l)).le
      · rw [show m = n - 1 from min_eq_right (le_of_not_ge hcase),
          show ((n - 1 : ℕ) : ℝ) + 1 = n by exact_mod_cast Nat.sub_add_cancel hn]
        exact (le_div_iff₀ hl_pos).mp hx1

/-- Recursive union identity $O_{k + 1} = \bigcup_{i \in \mathrm{Fin}\,n} \phi_i(O_k)$. -/
theorem levelUnion_succ_eq_iUnion (n l k : ℕ) :
    levelUnion n l (k + 1) = ⋃ i : Fin n, digitIFS n l i '' levelUnion n l k := by
  ext x; simp only [mem_levelUnion_iff, Set.mem_iUnion, Set.mem_image, basicInterval_def]
  constructor
  · rintro ⟨w, hw, y, hy, rfl⟩; cases w with
    | nil => simp at hw
    | cons i u =>
      exact ⟨i, Dynamics.wordMap (digitIFS n l) u y, ⟨u, Nat.succ.inj hw, y, hy, rfl⟩, rfl⟩
  · rintro ⟨i, _, ⟨u, hu, y, hy, rfl⟩, rfl⟩; exact ⟨i :: u, by simp [hu], y, hy, rfl⟩

/-- For $n \le l$, the sequence $k \mapsto O_k$ is antitone ($O_{k + 1} \subseteq O_k$). -/
theorem antitone_levelUnion {n l : ℕ} (hl : n ≤ l) : Antitone (levelUnion n l) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  induction k with
  | zero =>
    rw [levelUnion_zero]; rintro x hx; obtain ⟨w, _, hw⟩ := mem_levelUnion_iff.mp hx
    exact basicInterval_subset_Icc hl w hw
  | succ k ih =>
    nth_rw 1 [levelUnion_succ_eq_iUnion]; nth_rw 2 [levelUnion_succ_eq_iUnion]
    exact Set.iUnion_mono fun i ↦ Set.image_mono ih

/-- Every level-$k$ union $O_k$ is compact. -/
theorem isCompact_levelUnion (n l k : ℕ) : IsCompact (levelUnion n l k) := by
  rw [levelUnion_def]
  refine (Dynamics.wordsOfLengthFinset (Fin n) k).isCompact_biUnion fun w _ ↦ ?_
  rw [basicInterval_eq_Icc]; exact isCompact_Icc

/-- Every level-$k$ union $O_k$ is closed. -/
theorem isClosed_levelUnion (n l k : ℕ) : IsClosed (levelUnion n l k) :=
  (isCompact_levelUnion n l k).isClosed

/-- For $n > 0$, $0 \in O_k$ for all $k \in \mathbb{N}$. -/
theorem zero_mem_levelUnion {n l : ℕ} (hn : 0 < n) (k : ℕ) : (0 : ℝ) ∈ levelUnion n l k := by
  refine mem_levelUnion_iff.mpr ⟨List.replicate k ⟨0, hn⟩, List.length_replicate, ?_⟩
  rw [basicInterval_eq_Icc]
  have hval : digitWordVal l (List.replicate k ⟨0, hn⟩) = 0 := by
    induction k with | zero => simp | succ k ih => simp [List.replicate_succ, ih]
  rw [hval, zero_add]; exact ⟨le_rfl, by positivity⟩

private lemma digitIFS_last_digitSup_add {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (δ : ℝ) :
    digitIFS n l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ (digitSup n l + δ) =
      digitSup n l + δ / l := by
  have hfix := digitIFSMap_digitSup hn hl
  rw [digitIFSMap_apply] at hfix; rw [digitIFS_apply, Fin.val_mk]
  linarith [show (digitSup n l + δ + ↑(n - 1)) / l =
    (digitSup n l + ↑(n - 1)) / l + δ / l by ring]

private lemma sSup_levelUnion_mem_and_le {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (k : ℕ) :
    (digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ k * ((l : ℝ) - 1))) ∈ levelUnion n l k ∧
      ∀ x ∈ levelUnion n l k,
        x ≤ digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ k * ((l : ℝ) - 1)) := by
  have hl1 : (l : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  induction k with
  | zero =>
    have heq : digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ 0 * ((l : ℝ) - 1)) = 1 := by
      rw [digitSup_def, pow_zero, one_mul]; field_simp [hl1]; ring
    rw [heq, levelUnion_zero]
    exact ⟨Set.right_mem_Icc.mpr zero_le_one, fun _ hx ↦ hx.2⟩
  | succ k ih =>
    have hstep : digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ (k + 1) * ((l : ℝ) - 1)) =
        digitIFS n l ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
          (digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ k * ((l : ℝ) - 1))) := by
      rw [digitIFS_last_digitSup_add hn hl, div_div]; congr 2; rw [pow_succ']; ring
    rw [levelUnion_succ_eq_iUnion]
    refine ⟨hstep ▸ Set.mem_iUnion.mpr ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩,
      Set.mem_image_of_mem _ ih.1⟩, fun x hx ↦ ?_⟩
    rcases Set.mem_iUnion.mp hx with ⟨i, y, hy, rfl⟩
    rw [hstep, digitIFS_apply, digitIFS_apply, Fin.val_mk]
    exact div_le_div_of_nonneg_right
      (add_le_add (ih.2 y hy) (by exact_mod_cast Nat.le_sub_one_of_lt i.isLt)) (Nat.cast_nonneg l)

/-- Exact supremum of the level-$k$ union $O_k$ for $n > 0$ and $l > 1$. -/
theorem sSup_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (k : ℕ) :
    sSup (levelUnion n l k) =
      digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ k * ((l : ℝ) - 1)) :=
  have hml := sSup_levelUnion_mem_and_le hn hl k
  le_antisymm (csSup_le ⟨_, hml.1⟩ hml.2) (le_csSup (isCompact_levelUnion n l k).bddAbove hml.1)

/-- Exact diameter of the level-$k$ union $O_k$ for $n > 0$ and $l > 1$. -/
theorem diam_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) (k : ℕ) :
    Metric.diam (levelUnion n l k) =
      digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ k * ((l : ℝ) - 1)) := by
  let r_k := digitSup n l + ((l : ℝ) - n) / ((l : ℝ) ^ k * ((l : ℝ) - 1))
  have hml := sSup_levelUnion_mem_and_le hn hl k
  have h0 := zero_mem_levelUnion (l := l) hn k
  have hrk_nn : 0 ≤ r_k := hml.2 0 h0
  have hsub : levelUnion n l k ⊆ Set.Icc 0 r_k := fun x hx ↦ by
    obtain ⟨w, _, hw⟩ := mem_levelUnion_iff.mp hx; rw [basicInterval_eq_Icc] at hw
    exact ⟨(digitWordVal_nonneg l w).trans hw.1, hml.2 x hx⟩
  refine le_antisymm ?_ ?_
  · exact (Metric.diam_mono hsub (Metric.isBounded_Icc 0 r_k)).trans_eq
      (by rw [Real.diam_Icc hrk_nn, sub_zero])
  · calc r_k = dist (0 : ℝ) r_k := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hrk_nn]
      _ ≤ Metric.diam (levelUnion n l k) :=
          Metric.dist_le_diam_of_mem (isCompact_levelUnion n l k).isBounded h0 hml.1

/-- For $n > 0$ and $n < l$, the diameter $|O_k|$ is strictly decreasing in $k$. -/
theorem diam_levelUnion_strictAnti {n l : ℕ} (hn : 0 < n) (hl : n < l) :
    StrictAnti (fun k ↦ Metric.diam (levelUnion n l k)) := by
  have hl1 : 1 < l := lt_of_le_of_lt hn hl
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [diam_levelUnion hn hl1 (k + 1), diam_levelUnion hn hl1 k]
  have hnum : (0 : ℝ) < (l : ℝ) - n := sub_pos.mpr (by exact_mod_cast hl)
  have hl_gt : (1 : ℝ) < l := by exact_mod_cast hl1
  have hpow : (l : ℝ) ^ k < (l : ℝ) ^ (k + 1) := by
    rw [pow_succ']; exact lt_mul_of_one_lt_left (pow_pos (by linarith) k) hl_gt
  have hden_pos : 0 < (l : ℝ) ^ k * ((l : ℝ) - 1) :=
    mul_pos (pow_pos (by linarith) k) (sub_pos.mpr hl_gt)
  linarith [div_lt_div_of_pos_left hnum hden_pos
    (mul_lt_mul_of_pos_right hpow (sub_pos.mpr hl_gt))]

/-- Convergence $|O_k| \to r(n, l)$ as $k \to \infty$ for $n > 0$ and $l > 1$. -/
theorem tendsto_diam_levelUnion {n l : ℕ} (hn : 0 < n) (hl : 1 < l) :
    Tendsto (fun k ↦ Metric.diam (levelUnion n l k)) atTop (𝓝 (digitSup n l)) := by
  simp_rw [diam_levelUnion hn hl]
  have hinv : Tendsto (fun k : ℕ ↦ ((l : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hl))
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hl).ne'
  have hl1 : (l : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hl.ne')
  have heq : Tendsto
      (fun k : ℕ ↦ digitSup n l + (((l : ℝ) - n) / ((l : ℝ) - 1)) * ((l : ℝ)⁻¹) ^ k)
      atTop (𝓝 (digitSup n l)) := by
    simpa using tendsto_const_nhds.add (hinv.const_mul (((l : ℝ) - n) / ((l : ℝ) - 1)))
  exact heq.congr fun k ↦ by rw [inv_pow]; field_simp [hl0, hl1]

end BasicIntervalsAndLevels

/-! ### Section 3: Restricted-Digit Set $C(n, l)$ -/

section RestrictedDigitSet

/-- The restricted-digit Cantor set $C(n, l)$ of real numbers in $[0, 1]$ admitting a base-$l$
expansion with all digits in $\{0, \dots, n - 1\}$. -/
def digitCantorSet (n l : ℕ) : Set ℝ :=
  {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ d : ℕ → Fin l, Real.ofDigits d = x ∧ ∀ k, (d k : ℕ) < n}

lemma digitCantorSet_def (n l : ℕ) :
    digitCantorSet n l =
      {x : ℝ | x ∈ Set.Icc (0 : ℝ) 1 ∧
        ∃ d : ℕ → Fin l, Real.ofDigits d = x ∧ ∀ k, (d k : ℕ) < n} := by rfl

@[simp, grind =]
lemma mem_digitCantorSet_iff {n l : ℕ} {x : ℝ} :
    x ∈ digitCantorSet n l ↔
      x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ d : ℕ → Fin l, Real.ofDigits d = x ∧ ∀ k, (d k : ℕ) < n := by
  rfl

lemma digitCantorSet_subset_Icc (n l : ℕ) : digitCantorSet n l ⊆ Set.Icc (0 : ℝ) 1 := by
  intro _ hx; exact (mem_digitCantorSet_iff.mp hx).1

/-- Greedy base-$l$ digit characterization of $C(n, l)$ for $n < l$. -/
theorem digitCantorSet_eq_digits {n l : ℕ} [NeZero l] (hl : n < l) :
    digitCantorSet n l = {x ∈ Set.Ico (0 : ℝ) 1 | ∀ k, (Real.digits x l k : ℕ) < n} := by
  ext x; simp only [mem_digitCantorSet_iff, Set.mem_sep_iff]
  constructor
  · rintro ⟨_, d, rfl, hd⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (hd 0) (Nat.not_lt_zero _)
    · have hl1 : 1 < l := lt_of_le_of_lt hn hl
      have hprop : Real.IsProperDigits d :=
        Real.isProperDigits_iff.mpr fun N ↦ ⟨N, le_rfl, Nat.lt_of_le_of_lt (hd N) hl⟩
      refine ⟨hprop.ofDigits_mem_Ico hl1, fun k ↦ ?_⟩
      rw [Real.digits_ofDigits_of_isProperDigits hl1 hprop]; exact hd k
  · rintro ⟨hx, hdig⟩; rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact absurd (hdig 0) (Nat.not_lt_zero _)
    · exact ⟨Set.Ico_subset_Icc_self hx, Real.digits x l,
        Real.ofDigits_digits (lt_of_le_of_lt hn hl) hx, hdig⟩

private lemma ofDigits_embed_eq_affineSimCodingMap {n l : ℕ} (hl : n ≤ l) (ω : ℕ → Fin n) :
    Real.ofDigits (fun k : ℕ ↦ (⟨(ω k : ℕ), lt_of_lt_of_le (ω k).isLt hl⟩ : Fin l)) =
      Dynamics.affineSimCodingMap (fun _ : Fin n ↦ (l : ℝ)⁻¹) (fun i : Fin n ↦ (i : ℝ) / l) ω := by
  rw [Real.ofDigits, Dynamics.affineSimCodingMap_def]; congr 1; ext k
  rw [Real.ofDigitsTerm, Finset.prod_const, Finset.card_range, div_eq_mul_inv, inv_pow,
    mul_assoc, ← mul_inv, ← pow_succ']

/-- Characterization of $C(n, l)$ as the range of `Dynamics.affineSimCodingMap` for $n \le l$. -/
theorem digitCantorSet_eq_range_affineSimCodingMap {n l : ℕ} (hl : n ≤ l) :
    digitCantorSet n l =
      Set.range (Dynamics.affineSimCodingMap
        (fun _ : Fin n ↦ (l : ℝ)⁻¹) (fun i : Fin n ↦ (i : ℝ) / l)) := by
  ext x; simp only [mem_digitCantorSet_iff, Set.mem_range]
  constructor
  · rintro ⟨_, d, rfl, hd⟩
    refine ⟨fun k ↦ ⟨(d k : ℕ), hd k⟩, ?_⟩; rw [← ofDigits_embed_eq_affineSimCodingMap hl]
  · rintro ⟨ω, rfl⟩
    let d : ℕ → Fin l := fun k ↦ ⟨(ω k : ℕ), lt_of_lt_of_le (ω k).isLt hl⟩
    refine ⟨⟨?_, ?_⟩, d, ofDigits_embed_eq_affineSimCodingMap hl ω, fun k ↦ (ω k).isLt⟩
    · rw [← ofDigits_embed_eq_affineSimCodingMap hl]; exact Real.ofDigits_nonneg _
    · rw [← ofDigits_embed_eq_affineSimCodingMap hl]; exact Real.ofDigits_le_one _

/-- Characterization of $C(n, l)$ as the range of `Dynamics.simCodingMap (digitIFS n l)` for
$1 < l$ and $n \le l$. -/
theorem digitCantorSet_eq_range_simCodingMap {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l) :
    digitCantorSet n l = Set.range (Dynamics.simCodingMap (digitIFS n l)) := by
  rw [digitCantorSet_eq_range_affineSimCodingMap hl]; congr 1; ext ω
  exact (Dynamics.simCodingMap_affineSimIFS
    (fun _ ↦ inv_pos.mpr (by exact_mod_cast zero_lt_one.trans hl1))
    (fun _ ↦ inv_lt_one_of_one_lt₀ (by exact_mod_cast hl1)) ω).symm

/-- Characterization of $C(n, l)$ as the attractor of `digitIFS n l`. -/
theorem digitCantorSet_eq_attractor {n l : ℕ} [NeZero n] (hl1 : 1 < l) (hl : n ≤ l) :
    digitCantorSet n l = ((Dynamics.isHyperbolicIFSWith_of_isContractingSimilarity
        (isContractingSimilarity_digitIFS (n := n) hl1)).attractor : Set ℝ) := by
  rw [digitCantorSet_eq_range_simCodingMap hl1 hl,
    Dynamics.range_simCodingMap_eq_attractor (isContractingSimilarity_digitIFS (n := n) hl1)]

/-- Compactness of $C(n, l)$ for $1 < l$ and $n \le l$. -/
theorem isCompact_digitCantorSet {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l) :
    IsCompact (digitCantorSet n l) := by
  rw [digitCantorSet_eq_range_affineSimCodingMap hl]
  exact Dynamics.isCompact_range_affineSimCodingMap
    (fun _ ↦ inv_pos.mpr (by exact_mod_cast zero_lt_one.trans hl1))
    (fun _ ↦ inv_lt_one_of_one_lt₀ (by exact_mod_cast hl1))

/-- Closedness of $C(n, l)$ for $1 < l$ and $n \le l$. -/
theorem isClosed_digitCantorSet {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l) :
    IsClosed (digitCantorSet n l) := (isCompact_digitCantorSet hl1 hl).isClosed

/-- $0 \in C(n, l)$ for $n > 0$ and $l > 0$. -/
theorem zero_mem_digitCantorSet {n l : ℕ} (hn : 0 < n) (hl : 0 < l) :
    (0 : ℝ) ∈ digitCantorSet n l := by
  have : NeZero l := ⟨hl.ne'⟩
  exact ⟨Set.left_mem_Icc.mpr zero_le_one, fun _ ↦ ⟨0, hl⟩, Real.ofDigits_const_zero, fun _ ↦ hn⟩

private lemma ofDigits_const_last_eq_digitSup {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    Real.ofDigits (fun _ : ℕ ↦
      (⟨n - 1, lt_of_lt_of_le (Nat.sub_lt hn zero_lt_one) hl⟩ : Fin l)) =
      digitSup n l := by
  have hl_pos : (0 : ℝ) < l := by exact_mod_cast zero_lt_one.trans hl1
  have hl_gt : (1 : ℝ) < l := by exact_mod_cast hl1
  have hterm : (fun k : ℕ ↦ Real.ofDigitsTerm (fun _ : ℕ ↦
      (⟨n - 1, lt_of_lt_of_le (Nat.sub_lt hn zero_lt_one) hl⟩ : Fin l)) k) =
      fun k : ℕ ↦ (((n : ℝ) - 1) / l) * ((l : ℝ)⁻¹) ^ k := by
    ext k; dsimp only [Real.ofDigitsTerm]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, pow_succ', mul_inv, ← inv_pow]; ring
  rw [Real.ofDigits, hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hl_gt), digitSup_def]
  field_simp [hl_pos.ne', (sub_pos.mpr hl_gt).ne']

/-- The right endpoint $r(n, l)$ belongs to $C(n, l)$ for $n > 0$, $1 < l$, and $n \le l$. -/
theorem digitSup_mem_digitCantorSet {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitSup n l ∈ digitCantorSet n l := by
  let d : ℕ → Fin l := fun _ ↦ ⟨n - 1, lt_of_lt_of_le (Nat.sub_lt hn zero_lt_one) hl⟩
  have hval := ofDigits_const_last_eq_digitSup hn hl1 hl
  exact ⟨⟨hval ▸ Real.ofDigits_nonneg d, hval ▸ Real.ofDigits_le_one d⟩, d, hval,
    fun _ ↦ Nat.sub_lt hn zero_lt_one⟩

/-- Upper bound containment $C(n, l) \subseteq [0, r(n, l)]$ for $n > 0$, $1 < l$, $n \le l$. -/
theorem digitCantorSet_subset_Icc_zero_digitSup {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    digitCantorSet n l ⊆ Set.Icc (0 : ℝ) (digitSup n l) := by
  rintro x ⟨hx, d, rfl, hd⟩; refine ⟨hx.1, ?_⟩
  rw [← ofDigits_const_last_eq_digitSup hn hl1 hl, Real.ofDigits, Real.ofDigits]
  refine Real.summable_ofDigitsTerm.tsum_le_tsum (fun k ↦ ?_) Real.summable_ofDigitsTerm
  rw [Real.ofDigitsTerm, Real.ofDigitsTerm]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.le_sub_one_of_lt (hd k)) (by positivity)

/-- Exact supremum $\sup C(n, l) = r(n, l)$ for $n > 0$, $1 < l$, and $n \le l$. -/
theorem sSup_digitCantorSet {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    sSup (digitCantorSet n l) = digitSup n l :=
  le_antisymm
    (csSup_le ⟨0, zero_mem_digitCantorSet hn (zero_lt_one.trans hl1)⟩
      fun _ hx ↦ (digitCantorSet_subset_Icc_zero_digitSup hn hl1 hl hx).2)
    (le_csSup (isCompact_digitCantorSet hl1 hl).bddAbove
      (digitSup_mem_digitCantorSet hn hl1 hl))

/-- Exact diameter $|C(n, l)| = r(n, l)$ for $n > 0$, $1 < l$, and $n \le l$. -/
theorem diam_digitCantorSet {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l) :
    Metric.diam (digitCantorSet n l) = digitSup n l := by
  have h0 := zero_mem_digitCantorSet hn (zero_lt_one.trans hl1)
  have hr := digitSup_mem_digitCantorSet hn hl1 hl
  have hr0 : 0 ≤ digitSup n l := (digitCantorSet_subset_Icc_zero_digitSup hn hl1 hl hr).1
  refine le_antisymm
    ((Metric.diam_mono (digitCantorSet_subset_Icc_zero_digitSup hn hl1 hl)
      (Metric.isBounded_Icc 0 (digitSup n l))).trans_eq (by rw [Real.diam_Icc hr0, sub_zero])) ?_
  calc digitSup n l = dist (0 : ℝ) (digitSup n l) := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hr0]
    _ ≤ Metric.diam (digitCantorSet n l) :=
        Metric.dist_le_diam_of_mem (isCompact_digitCantorSet hl1 hl).isBounded h0 hr

/-- Reflection symmetry $x \in C(n, l) \iff r(n, l) - x \in C(n, l)$ for $n > 0$, $1 < l$, and
$n \le l$. -/
theorem digitCantorSet_reflection_iff {n l : ℕ} (hn : 0 < n) (hl1 : 1 < l) (hl : n ≤ l)
    {x : ℝ} :
    x ∈ digitCantorSet n l ↔ digitSup n l - x ∈ digitCantorSet n l := by
  have fwd : ∀ y ∈ digitCantorSet n l, digitSup n l - y ∈ digitCantorSet n l := by
    rintro y ⟨_, d, rfl, hd⟩
    let d' : ℕ → Fin l := fun k ↦
      ⟨n - 1 - (d k : ℕ), lt_of_lt_of_le (lt_of_le_of_lt (Nat.sub_le _ _)
        (Nat.sub_lt hn zero_lt_one)) hl⟩
    have hsum : Real.ofDigits d + Real.ofDigits d' = digitSup n l := by
      rw [← ofDigits_const_last_eq_digitSup hn hl1 hl, Real.ofDigits, Real.ofDigits, Real.ofDigits,
        ← Real.summable_ofDigitsTerm.tsum_add Real.summable_ofDigitsTerm]
      congr 1; ext k; rw [Real.ofDigitsTerm, Real.ofDigitsTerm, Real.ofDigitsTerm]
      have hcast : ((d k : ℕ) : ℝ) + ((n - 1 - (d k : ℕ) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_sub_cancel' (Nat.le_sub_one_of_lt (hd k))
      rw [Fin.val_mk, Fin.val_mk, ← add_mul, hcast]
    have hval : Real.ofDigits d' = digitSup n l - Real.ofDigits d := eq_sub_of_add_eq' hsum
    exact ⟨⟨hval ▸ Real.ofDigits_nonneg d', hval ▸ Real.ofDigits_le_one d'⟩, d', hval,
      fun k ↦ lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn zero_lt_one)⟩
  exact ⟨fwd x, fun hx ↦ by simpa using fwd (digitSup n l - x) hx⟩

/-- Every level-$k$ union $O_k$ contains $C(n, l)$ for $1 < l$ and $n \le l$. -/
lemma digitCantorSet_subset_levelUnion {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l) (k : ℕ) :
    digitCantorSet n l ⊆ levelUnion n l k := by
  intro x hx; rw [digitCantorSet_eq_range_simCodingMap hl1 hl] at hx
  obtain ⟨ω, rfl⟩ := hx; have : Nonempty (Fin n) := ⟨ω 0⟩
  refine mem_levelUnion_iff.mpr ⟨Dynamics.seqRestrict ω k, Dynamics.length_seqRestrict ω k, ?_⟩
  rw [basicInterval_def]
  refine ⟨Dynamics.simCodingMap (digitIFS n l) (Dynamics.seqShift^[k] ω),
    digitCantorSet_subset_Icc n l
      ((digitCantorSet_eq_range_simCodingMap hl1 hl).symm ▸ Set.mem_range_self _), ?_⟩
  rw [← Dynamics.simCodingMap_seqAppendWord (isContractingSimilarity_digitIFS hl1),
    Dynamics.seqAppendWord_seqRestrict_seqShift]

/-- Level-set intersection characterization $C(n, l) = \bigcap_{k \in \mathbb{N}} O_{k + 1}$ for
$1 < l$ and $n \le l$. -/
theorem digitCantorSet_eq_iInter_levelUnion {n l : ℕ} (hl1 : 1 < l) (hl : n ≤ l) :
    digitCantorSet n l = ⋂ k : ℕ, levelUnion n l (k + 1) := by
  refine Set.Subset.antisymm
    (Set.subset_iInter fun k ↦ digitCantorSet_subset_levelUnion hl1 hl (k + 1)) fun x hx ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨w, hw, _⟩ := mem_levelUnion_iff.mp (Set.mem_iInter.mp hx 0)
    exact absurd (w[0]'(by omega)).isLt (Nat.not_lt_zero _)
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; have : NeZero l := ⟨(zero_lt_one.trans hl1).ne'⟩
    have hx_mem : ∀ k : ℕ, ∃ y ∈ digitCantorSet n l, dist x y ≤ (l : ℝ)⁻¹ ^ (k + 1) := fun k ↦ by
      obtain ⟨w, hw, hx_w⟩ := mem_levelUnion_iff.mp (Set.mem_iInter.mp hx k)
      have hy_mem : digitWordVal l w ∈ digitCantorSet n l := by
        rw [digitWordVal_def, digitCantorSet_eq_range_simCodingMap hl1 hl]
        refine ⟨Dynamics.seqAppendWord w (fun _ ↦ ⟨0, hn⟩), ?_⟩
        rw [Dynamics.simCodingMap_seqAppendWord (isContractingSimilarity_digitIFS hl1)]; congr 1
        rw [digitIFS_def, Dynamics.simCodingMap_affineSimIFS
          (fun _ ↦ inv_pos.mpr (by exact_mod_cast zero_lt_one.trans hl1))
          (fun _ ↦ inv_lt_one_of_one_lt₀ (by exact_mod_cast hl1)),
          ← ofDigits_embed_eq_affineSimCodingMap hl]
        exact Real.ofDigits_const_zero
      have h0_w : digitWordVal l w ∈ basicInterval n l w := by
        rw [basicInterval_eq_Icc]
        exact Set.left_mem_Icc.mpr
          (by linarith [show (0 : ℝ) ≤ (l : ℝ)⁻¹ ^ w.length by positivity])
      exact ⟨digitWordVal l w, hy_mem, (Metric.dist_le_diam_of_mem
        (by rw [basicInterval_eq_Icc]; exact Metric.isBounded_Icc _ _) hx_w h0_w).trans_eq
        (by rw [diam_basicInterval, hw])⟩
    choose y hy_mem hy_dist using hx_mem
    have htend0 : Tendsto (fun k : ℕ ↦ (l : ℝ)⁻¹ ^ (k + 1)) atTop (𝓝 (0 : ℝ)) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (l : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hl1 : (1 : ℝ) < l))).const_mul (l : ℝ)⁻¹
      rw [mul_zero] at h0; exact h0.congr fun k ↦ by rw [pow_succ', mul_comm]
    exact (isClosed_digitCantorSet hl1 hl).mem_of_tendsto (tendsto_iff_dist_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0 (fun _ ↦ dist_nonneg)
        fun k ↦ by rw [dist_comm]; exact hy_dist k) (Filter.Eventually.of_forall hy_mem)

end RestrictedDigitSet

end Papers.arxiv_2204_04725

end
