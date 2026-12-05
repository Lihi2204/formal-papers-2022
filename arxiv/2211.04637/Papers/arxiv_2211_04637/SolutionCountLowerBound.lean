module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kein Yukiyoshi, Naoki Ishikawa, "Quantum
   Search Algorithm for Binary Constant Weight Codes", arXiv:2211.04637 (v1),
   https://arxiv.org/abs/2211.04637. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04637.ConstantWeightCodes

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith

/-!
# Solution Count Lower Bounds for Binary Constant Weight Codes

Formalization of Section III-C-2 (`\label{THM:LOWER_BOUNDS_SOLUTION}`) and Appendix A of
Kein Yukiyoshi and Naoki Ishikawa, *Quantum Search Algorithm for Binary Constant Weight Codes*
(`arXiv:2211.04637v1`), with repairs and counterexamples for the $w = d$ boundary case:

1. **Canonical first codeword and solution code set**:
   - `Papers.«arxiv-2211.04637».canonicalFirstCodeword`,
     `Papers.«arxiv-2211.04637».solutionCodeSet`, `Papers.«arxiv-2211.04637».solutionCount`.
2. **Column density and prefix/suffix structure (Lemmas 1–4 and Corollary 1)**:
   - `Papers.«arxiv-2211.04637».col_exists_one_of_maxCard_lt` (Lemma 1),
     `Papers.«arxiv-2211.04637».two_le_col_ones_of_maxCard_lt_sub` (Lemma 2),
     `Papers.«arxiv-2211.04637».prefix_ones_le_of_mem_code` (Lemma 3),
     `Papers.«arxiv-2211.04637».suffix_ones_ge_of_mem_code` (Corollary 1),
     `Papers.«arxiv-2211.04637».eq_of_suffix_eq_of_lt` (repaired Lemma 4).
3. **Solution count lower bounds (repaired Lemma 5 and Theorem 4) and $w = d$ counterexamples**:
   - `Papers.«arxiv-2211.04637».factorial_le_solutionCount_of_sub_eq_one` (repaired Lemma 5),
     `Papers.«arxiv-2211.04637».solutionCountLowerBound_le_solutionCount` (repaired Theorem 4),
     `Papers.«arxiv-2211.04637».erratum_lemma4_and_thm4_branch1_counterexample`,
     `Papers.«arxiv-2211.04637».erratum_thm4_branch2_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Section III-C-2 (`\label{THM:LOWER_BOUNDS_SOLUTION}`, eq. `(50)` / `\label{eq:tlower}`):
    `solutionCountLowerBound`, `solutionCountLowerBound_le_solutionCount`.
  - Appendix A (Lemmas 1–5 / `\label{lem:two_1}`, `\label{lem:lowerbound_of_1}`,
    `\label{lem:unexist}`, `\label{lem:special_case}`, Corollary 1 / `\label{cor:upperbound_of_1}`,
    eqs. `(64)`–`(65)`): `col_exists_one_of_maxCard_lt`, `two_le_col_ones_of_maxCard_lt_sub`,
    `prefix_ones_le_of_mem_code`, `suffix_ones_ge_of_mem_code`, `eq_of_suffix_eq_of_lt`,
    `factorial_le_solutionCount_of_sub_eq_one`, `erratum_lemma4_and_thm4_branch1_counterexample`,
    `erratum_thm4_branch2_counterexample`.

## Formalization notes

- In `main.tex` (`arXiv:2211.04637v1`), Appendix A Lemma 4
  (`\label{lem:unexist}`) and Section III-C-2 / Appendix A Theorem 4
  (`\label{THM:LOWER_BOUNDS_SOLUTION}`, eq. `(50)`) assume $w \le d$ instead of $w < d$. When
  $w = d$ with $d$ even, distinct codewords other than $\mathbf{p}_0$ can share their last
  $n - w$ coordinates, falsifying both suffix uniqueness and the solution-count lower bound
  (`erratum_lemma4_and_thm4_branch1_counterexample` at $(4, 2, 6, 2)$ and
  `erratum_thm4_branch2_counterexample` at $(6, 4, 3, 4)$). Both hold under $w < d$
  (`eq_of_suffix_eq_of_lt` and `solutionCountLowerBound_le_solutionCount`).
-/

@[expose] public section

namespace Papers.arxiv_2211_04637

open Finset

/-! ### Canonical First Codeword and Solution Code Set -/

section SolutionSetDefs

/-- Canonical first row $\mathbf{p}_0 = [1, \dots, 1, 0, \dots, 0] \in \mathbb{F}_2^n$ of
$\mathbf{P}(n, w)$, having `1` in the first `w` coordinates and `0` in the remaining `n - w`. -/
def canonicalFirstCodeword (n w : ℕ) : Fin n → ZMod 2 := fun i ↦ if i.val < w then 1 else 0

lemma canonicalFirstCodeword_def (n w : ℕ) :
    canonicalFirstCodeword n w = fun i ↦ if i.val < w then 1 else 0 := rfl

@[simp, grind =]
lemma canonicalFirstCodeword_apply (n w : ℕ) (i : Fin n) :
    canonicalFirstCodeword n w i = if i.val < w then 1 else 0 := rfl

/-- Identification of `canonicalFirstCodeword n w` with the first row of $\mathbf{P}(n, w)$. -/
theorem canonicalFirstCodeword_eq_combRow_zero (n w : ℕ) (hwn : w ≤ n) :
    canonicalFirstCodeword n w = combRow n w (firstCombRow n w hwn) :=
  (combRow_zero hwn).symm

/-- For `w ≤ n`, `canonicalFirstCodeword n w` has Hamming weight `w`. -/
theorem hammingNorm_canonicalFirstCodeword {n w : ℕ} (hwn : w ≤ n) :
    hammingNorm (canonicalFirstCodeword n w) = w := by
  rw [canonicalFirstCodeword_eq_combRow_zero n w hwn]
  exact hammingNorm_combRow hwn (firstCombRow n w hwn)

/-- The finite set of all binary constant-weight codes $\mathcal{C} \subseteq \mathbb{F}_2^n$
satisfying condition $(n, w, M, d)$ and containing `canonicalFirstCodeword n w`. -/
noncomputable def solutionCodeSet (n w M d : ℕ) : Finset (Finset (Fin n → ZMod 2)) := by
  classical
  exact Finset.univ.filter fun C ↦ IsConstantWeightCode n w M d C ∧ canonicalFirstCodeword n w ∈ C

lemma solutionCodeSet_def (n w M d : ℕ)
    [DecidablePred fun C : Finset (Fin n → ZMod 2) ↦
      IsConstantWeightCode n w M d C ∧ canonicalFirstCodeword n w ∈ C] :
    solutionCodeSet n w M d = Finset.univ.filter fun C ↦
      IsConstantWeightCode n w M d C ∧ canonicalFirstCodeword n w ∈ C := by
  classical unfold solutionCodeSet; congr!

/-- Membership characterization for `solutionCodeSet`. -/
@[simp, grind =]
theorem mem_solutionCodeSet {n w M d : ℕ} {C : Finset (Fin n → ZMod 2)} :
    C ∈ solutionCodeSet n w M d ↔
      IsConstantWeightCode n w M d C ∧ canonicalFirstCodeword n w ∈ C := by
  classical simp [solutionCodeSet]

/-- Exact number $t$ of binary constant-weight codes satisfying condition $(n, w, M, d)$ that
contain `canonicalFirstCodeword n w`. -/
noncomputable def solutionCount (n w M d : ℕ) : ℕ := (solutionCodeSet n w M d).card

lemma solutionCount_def (n w M d : ℕ) :
    solutionCount n w M d = (solutionCodeSet n w M d).card := rfl

@[simp, grind =]
lemma solutionCount_eq_card (n w M d : ℕ) :
    solutionCount n w M d = (solutionCodeSet n w M d).card := rfl

end SolutionSetDefs

/-! ### Column Deletion and Column-Weight Lower Bounds (Lemmas 1–2) -/

section ColumnWeightBounds

private def dropCoord {m : ℕ} (j : Fin (m + 1)) (c : Fin (m + 1) → ZMod 2) : Fin m → ZMod 2 :=
  fun k ↦ c (j.succAbove k)

private lemma dropCoord_inj {m : ℕ} (j : Fin (m + 1)) {x y : Fin (m + 1) → ZMod 2}
    (hx : x j = 0) (hy : y j = 0) (hxy : dropCoord j x = dropCoord j y) : x = y := by
  ext i; rcases eq_or_ne i j with rfl | hij
  · exact hx.trans hy.symm
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; exact congrFun hxy k

private lemma sum_univ_succAbove_eq_of_zero {m : ℕ} (j : Fin (m + 1))
    (f : Fin (m + 1) → ℕ) (hf : f j = 0) :
    (∑ k : Fin m, f (j.succAbove k)) = ∑ i : Fin (m + 1), f i := by
  have h := Fin.sum_univ_succAbove f j; rw [hf, zero_add] at h; exact h.symm

private lemma card_le_maxCard_of_col_zero {m w d : ℕ} (j : Fin (m + 1))
    {C₀ : Finset (Fin (m + 1) → ZMod 2)} (hzero : ∀ c ∈ C₀, c j = 0)
    (hwt : ∀ c ∈ C₀, hammingNorm c = w)
    (hdist : ∀ x ∈ C₀, ∀ y ∈ C₀, x ≠ y → d ≤ hammingDist x y) :
    C₀.card ≤ TauCeti.maxHammingConstWeightCodeCard 2 m d w := by
  have hcard : (C₀.image (dropCoord j)).card = C₀.card := Finset.card_image_of_injOn
    (fun x hx y hy hxy ↦ dropCoord_inj j (hzero x hx) (hzero y hy) hxy)
  have hwt' : ∀ c' ∈ C₀.image (dropCoord j), hammingNorm c' = w := by
    rintro c' hc'; rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    simp only [hammingNorm, Finset.card_filter]
    have hsum := sum_univ_succAbove_eq_of_zero j
      (fun i : Fin (m + 1) ↦ if c i ≠ 0 then 1 else 0) (by simp [hzero c hc])
    change (∑ k : Fin m, if ¬ c (j.succAbove k) = 0 then 1 else 0) = w; rw [hsum]
    have hc_wt := hwt c hc; simp only [hammingNorm, Finset.card_filter] at hc_wt; exact hc_wt
  have hdist' : ∀ x' ∈ C₀.image (dropCoord j), ∀ y' ∈ C₀.image (dropCoord j),
      x' ≠ y' → d ≤ hammingDist x' y' := by
    rintro x' hx' y' hy' hne
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    simp only [hammingDist, Finset.card_filter]
    have hsum := sum_univ_succAbove_eq_of_zero j
      (fun i : Fin (m + 1) ↦ if x i ≠ y i then 1 else 0) (by simp [hzero x hx, hzero y hy])
    change d ≤ ∑ k : Fin m, if ¬ x (j.succAbove k) = y (j.succAbove k) then 1 else 0; rw [hsum]
    have hxy_dist := hdist x hx y hy (fun h ↦ hne (congrArg (dropCoord j) h))
    simp only [hammingDist, Finset.card_filter] at hxy_dist; exact hxy_dist
  have hle := TauCeti.card_le_maxHammingConstWeightCodeCard
    (q := 2) (n := m) (d := d) (w := w) hwt' hdist' (Fintype.card_fin m) (ZMod.card 2)
  omega

/-- If $A(n - 1, d, w) < M$, then every column of a binary code satisfying condition $(n, w, M, d)$
contains at least one `1`. -/
theorem col_exists_one_of_maxCard_lt {n w M d : ℕ}
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M d C) (j : Fin n) :
    ∃ c ∈ C, c j ≠ 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one] at hmax; rw [isConstantWeightCode_iff] at hC
    by_contra hnot; push Not at hnot
    have hle := card_le_maxCard_of_col_zero j hnot hC.2.1 hC.2.2; omega

/-- If $A(n - 1, d, w) < M - 1$, then every column of a binary code satisfying condition
$(n, w, M, d)$ contains at least two `1`s. -/
theorem two_le_col_ones_of_maxCard_lt_sub {n w M d : ℕ}
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M d C) (j : Fin n) :
    2 ≤ (C.filter fun c ↦ c j ≠ 0).card := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 j
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one] at hmax
    obtain ⟨c₀, hc₀, hc₀j⟩ := col_exists_one_of_maxCard_lt
      (by simp only [Nat.succ_sub_one]; omega) hC j
    rw [isConstantWeightCode_iff] at hC; rcases hC with ⟨hcard, hwt, hdist⟩
    by_contra hlt
    have hmem_filt : c₀ ∈ C.filter fun c ↦ c j ≠ 0 := Finset.mem_filter.mpr ⟨hc₀, hc₀j⟩
    have hfilt_pos : 0 < (C.filter fun c ↦ c j ≠ 0).card := Finset.card_pos.mpr ⟨c₀, hmem_filt⟩
    obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp (by omega : (C.filter fun c ↦ c j ≠ 0).card = 1)
    have hc₀_eq : c₀ = c₁ := Finset.mem_singleton.mp (hc₁_eq ▸ hmem_filt); subst hc₀_eq
    have hzero : ∀ c ∈ C.erase c₀, c j = 0 := fun c hc ↦ by
      rcases Finset.mem_erase.mp hc with ⟨hc_ne, hc_mem⟩; by_contra hcj
      exact hc_ne (Finset.mem_singleton.mp (hc₁_eq ▸ Finset.mem_filter.mpr ⟨hc_mem, hcj⟩))
    have hle := card_le_maxCard_of_col_zero j hzero
      (fun c hc ↦ hwt c (Finset.mem_of_mem_erase hc))
      (fun x hx y hy ↦ hdist x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [Finset.card_erase_of_mem hc₀, hcard] at hle; omega

end ColumnWeightBounds

/-! ### Prefix/Suffix Weight Bounds and Suffix Uniqueness (Lemmas 3–4, Corollary 1) -/

section PrefixSuffixStructure

private def splitFinEquiv {n w : ℕ} (hwn : w ≤ n) : Fin w ⊕ Fin (n - w) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega : w + (n - w) = n))

private lemma splitFinEquiv_inl {n w : ℕ} (hwn : w ≤ n) (j : Fin w) :
    splitFinEquiv hwn (Sum.inl j) = Fin.castLE hwn j := by ext; simp [splitFinEquiv]

private lemma splitFinEquiv_inr {n w : ℕ} (hwn : w ≤ n) (j : Fin (n - w)) :
    splitFinEquiv hwn (Sum.inr j) = ⟨w + j.val, by omega⟩ := by ext; simp [splitFinEquiv]

private lemma sum_fin_eq_sum_prefix_add_suffix {n w : ℕ} (hwn : w ≤ n) (f : Fin n → ℕ) :
    ∑ i : Fin n, f i =
      (∑ j : Fin w, f (Fin.castLE hwn j)) + ∑ j : Fin (n - w), f ⟨w + j.val, by omega⟩ := by
  rw [← Equiv.sum_comp (splitFinEquiv hwn) f, Fintype.sum_sum_type]
  simp only [splitFinEquiv_inl, splitFinEquiv_inr]

private lemma hammingNorm_eq_prefix_add_suffix {n w : ℕ} (hwn : w ≤ n) (c : Fin n → ZMod 2) :
    hammingNorm c =
      (Finset.univ.filter fun j : Fin w ↦ c (Fin.castLE hwn j) ≠ 0).card +
        (Finset.univ.filter fun j : Fin (n - w) ↦ c ⟨w + j.val, by omega⟩ ≠ 0).card := by
  simp only [hammingNorm, Finset.card_filter]
  exact sum_fin_eq_sum_prefix_add_suffix hwn (fun i ↦ if c i ≠ 0 then 1 else 0)

private lemma zmod2_val_eq_ite (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  fin_cases a <;> decide

private lemma binaryDot_canonicalFirstCodeword {n w : ℕ} (hwn : w ≤ n) (c : Fin n → ZMod 2) :
    binaryDot (canonicalFirstCodeword n w) c =
      (Finset.univ.filter fun j : Fin w ↦ c (Fin.castLE hwn j) ≠ 0).card := by
  rw [binaryDot_def, sum_fin_eq_sum_prefix_add_suffix hwn]
  have hpref : ∑ j : Fin w,
      (canonicalFirstCodeword n w (Fin.castLE hwn j)).val * (c (Fin.castLE hwn j)).val =
      (Finset.univ.filter fun j : Fin w ↦ c (Fin.castLE hwn j) ≠ 0).card := by
    rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [canonicalFirstCodeword_apply, Fin.val_castLE, j.isLt, ↓reduceIte]
    have hv : (1 : ZMod 2).val = 1 := rfl; rw [hv, one_mul, zmod2_val_eq_ite]
  have hsuff : ∑ j : Fin (n - w), (canonicalFirstCodeword n w ⟨w + j.val, by omega⟩).val *
      (c ⟨w + j.val, by omega⟩).val = 0 := Finset.sum_eq_zero fun j _ ↦ by
    have hnot : ¬ (w + j.val < w) := by omega
    simp [canonicalFirstCodeword_apply, hnot]
  rw [hpref, hsuff, add_zero]

/-- In any constant-weight code containing `canonicalFirstCodeword n w`, every other codeword has
at most `w - (d + 1) / 2` ones in the first `w` columns. -/
theorem prefix_ones_le_of_mem_code {n w M d : ℕ} (hwn : w ≤ n)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M d C)
    (hp₀ : canonicalFirstCodeword n w ∈ C) {c : Fin n → ZMod 2} (hc : c ∈ C)
    (hne : c ≠ canonicalFirstCodeword n w) :
    (Finset.univ.filter fun j : Fin w ↦ c (Fin.castLE hwn j) ≠ 0).card ≤ w - (d + 1) / 2 := by
  rw [isConstantWeightCode_iff] at hC; rcases hC with ⟨_, hwt, hdist⟩
  have hd_le := hdist (canonicalFirstCodeword n w) hp₀ c hc hne.symm
  have hsum := hammingDist_add_two_mul_binaryDot (hwt _ hp₀) (hwt c hc)
  have hdot := (le_hammingDist_iff_binaryDot_le (by omega) (hwt _ hp₀) (hwt c hc)).mp hd_le
  rwa [binaryDot_canonicalFirstCodeword hwn c] at hdot

/-- In any constant-weight code containing `canonicalFirstCodeword n w`, every other codeword has
at least `(d + 1) / 2` ones in the last `n - w` columns. -/
theorem suffix_ones_ge_of_mem_code {n w M d : ℕ} (hwn : w ≤ n)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M d C)
    (hp₀ : canonicalFirstCodeword n w ∈ C) {c : Fin n → ZMod 2} (hc : c ∈ C)
    (hne : c ≠ canonicalFirstCodeword n w) :
    (d + 1) / 2 ≤
      (Finset.univ.filter fun j : Fin (n - w) ↦ c ⟨w + j.val, by omega⟩ ≠ 0).card := by
  have hpref := prefix_ones_le_of_mem_code hwn hC hp₀ hc hne
  rw [isConstantWeightCode_iff] at hC; rcases hC with ⟨_, hwt, hdist⟩
  have hc_wt := hwt c hc; have hd_le := hdist (canonicalFirstCodeword n w) hp₀ c hc hne.symm
  have hsum := hammingDist_add_two_mul_binaryDot (hwt _ hp₀) hc_wt
  have hdw : d ≤ 2 * w := by omega
  have hk_le : (d + 1) / 2 ≤ w := by omega
  have hsplit := hammingNorm_eq_prefix_add_suffix hwn c; omega

/-- Suffix uniqueness for constant-weight codes: when `w < d`, no two distinct codewords in a
constant-weight code can agree on all last `n - w` columns. -/
theorem eq_of_suffix_eq_of_lt {n w M d : ℕ} (hwd : w < d) (hwn : w ≤ n)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M d C)
    {c₁ c₂ : Fin n → ZMod 2} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hsuff : ∀ j : Fin (n - w), c₁ ⟨w + j.val, by omega⟩ = c₂ ⟨w + j.val, by omega⟩) :
    c₁ = c₂ := by
  rw [isConstantWeightCode_iff] at hC; by_contra hne
  have hd_le := hC.2.2 c₁ hc₁ c₂ hc₂ hne
  have hle_w : hammingDist c₁ c₂ ≤ w := by
    rw [hammingDist, Finset.card_filter,
      sum_fin_eq_sum_prefix_add_suffix hwn (fun i ↦ if c₁ i ≠ c₂ i then 1 else 0)]
    have hsuff_zero : (∑ j : Fin (n - w),
        if c₁ ⟨w + j.val, by omega⟩ ≠ c₂ ⟨w + j.val, by omega⟩ then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hsuff j]
    have hpref_le : (∑ j : Fin w,
        if c₁ (Fin.castLE hwn j) ≠ c₂ (Fin.castLE hwn j) then 1 else 0) ≤ w := by
      rw [← Finset.card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin w)
    omega
  omega

end PrefixSuffixStructure

/-! ### Prefix Column Permutations and Orbit-Stabilizer Lower Bounds (Lemma 5 & Theorem 4) -/

section OrbitStabilizerLowerBounds

private def permEquiv {n w : ℕ} (hwn : w ≤ n) (σ : Equiv.Perm (Fin w)) : Equiv.Perm (Fin n) :=
  (splitFinEquiv hwn).symm.trans
    ((Equiv.sumCongr σ (Equiv.refl (Fin (n - w)))).trans (splitFinEquiv hwn))

private def permWord {n w : ℕ} (hwn : w ≤ n) (σ : Equiv.Perm (Fin w))
    (c : Fin n → ZMod 2) : Fin n → ZMod 2 := c ∘ permEquiv hwn σ⁻¹

private def permCode {n w : ℕ} (hwn : w ≤ n) (σ : Equiv.Perm (Fin w))
    (C : Finset (Fin n → ZMod 2)) : Finset (Fin n → ZMod 2) := C.image (permWord hwn σ)

private lemma permWord_prefix {n w : ℕ} (hwn : w ≤ n) (σ : Equiv.Perm (Fin w))
    (c : Fin n → ZMod 2) (j : Fin w) :
    permWord hwn σ c (Fin.castLE hwn j) = c (Fin.castLE hwn (σ⁻¹ j)) := by
  have hsymm : (splitFinEquiv hwn).symm (Fin.castLE hwn j) = Sum.inl j :=
    (splitFinEquiv hwn).symm_apply_eq.mpr (splitFinEquiv_inl hwn j).symm
  simp only [permWord, Function.comp_apply, permEquiv, Equiv.trans_apply]
  rw [hsymm]; simp [splitFinEquiv_inl]

private lemma permWord_suffix {n w : ℕ} (hwn : w ≤ n) (σ : Equiv.Perm (Fin w))
    (c : Fin n → ZMod 2) (j : Fin (n - w)) :
    permWord hwn σ c ⟨w + j.val, by omega⟩ = c ⟨w + j.val, by omega⟩ := by
  have hsymm : (splitFinEquiv hwn).symm ⟨w + j.val, by omega⟩ = Sum.inr j :=
    (splitFinEquiv hwn).symm_apply_eq.mpr (splitFinEquiv_inr hwn j).symm
  simp only [permWord, Function.comp_apply, permEquiv, Equiv.trans_apply]
  rw [hsymm]; simp [splitFinEquiv_inr]

private lemma permWord_canonicalFirstCodeword {n w : ℕ} (hwn : w ≤ n) (σ : Equiv.Perm (Fin w)) :
    permWord hwn σ (canonicalFirstCodeword n w) = canonicalFirstCodeword n w := by
  ext i; by_cases hi : i.val < w
  · have hij : i = Fin.castLE hwn ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hij, permWord_prefix]
    simp only [canonicalFirstCodeword_apply, Fin.val_castLE, hi, ↓reduceIte]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (σ⁻¹ ⟨i.val, hi⟩).isLt hnot
  · have hij : i = ⟨w + (⟨i.val - w, by omega⟩ : Fin (n - w)).val, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hij, permWord_suffix]

private lemma permWord_one {n w : ℕ} (hwn : w ≤ n) (c : Fin n → ZMod 2) :
    permWord hwn 1 c = c := by
  ext i; simp [permWord, permEquiv]

private lemma permWord_mul {n w : ℕ} (hwn : w ≤ n) (σ τ : Equiv.Perm (Fin w))
    (c : Fin n → ZMod 2) : permWord hwn (σ * τ) c = permWord hwn σ (permWord hwn τ c) := by
  ext i; simp only [permWord, Function.comp_apply, permEquiv, Equiv.trans_apply,
    Equiv.symm_apply_apply, mul_inv_rev]
  cases (splitFinEquiv hwn).symm i <;> rfl

private lemma permCode_mul {n w : ℕ} (hwn : w ≤ n) (σ τ : Equiv.Perm (Fin w))
    (C : Finset (Fin n → ZMod 2)) :
    permCode hwn (σ * τ) C = permCode hwn σ (permCode hwn τ C) := by
  ext c; simp [permCode, permWord_mul]

private lemma permCode_mem_solutionCodeSet {n w M d : ℕ} (hwn : w ≤ n)
    (σ : Equiv.Perm (Fin w)) {C : Finset (Fin n → ZMod 2)}
    (hC : C ∈ solutionCodeSet n w M d) : permCode hwn σ C ∈ solutionCodeSet n w M d := by
  rw [mem_solutionCodeSet] at hC ⊢; rcases hC with ⟨hcode, hp₀⟩
  rw [isConstantWeightCode_iff] at hcode ⊢; rcases hcode with ⟨hcard, hwt, hdist⟩
  have hinj : Function.Injective (permWord hwn σ) := fun x y h ↦ by
    simpa [← permWord_mul, permWord_one] using congrArg (permWord hwn σ⁻¹) h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [permCode, Finset.card_image_of_injective C hinj, hcard]
  · intro c hc; rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    rw [permWord, Equiv.hammingNorm_comp, hwt x hx]
  · intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
    rw [permWord, permWord, Equiv.hammingDist_comp]
    exact hdist x' hx' y' hy' (fun h ↦ hne (congrArg (permWord hwn σ) h))
  · rw [← permWord_canonicalFirstCodeword hwn σ]
    exact Finset.mem_image_of_mem (permWord hwn σ) hp₀

private def prefixSupp {n w : ℕ} (hwn : w ≤ n) (c : Fin n → ZMod 2) : Finset (Fin w) :=
  Finset.univ.filter fun j : Fin w ↦ c (Fin.castLE hwn j) ≠ 0

private lemma stabilizer_preserves_prefixSupp {n w M d : ℕ} (hwd : w < d) (hwn : w ≤ n)
    {C : Finset (Fin n → ZMod 2)} (hC : IsConstantWeightCode n w M d C)
    {τ : Equiv.Perm (Fin w)} (hstab : permCode hwn τ C = C)
    {c : Fin n → ZMod 2} (hc : c ∈ C) :
    ∀ j ∈ prefixSupp hwn c, τ j ∈ prefixSupp hwn c := by
  have heq := eq_of_suffix_eq_of_lt hwd hwn hC
    (hstab ▸ Finset.mem_image_of_mem (permWord hwn τ) hc) hc
    (fun j ↦ permWord_suffix hwn τ c j)
  intro j hj; rw [prefixSupp, Finset.mem_filter] at hj ⊢; refine ⟨Finset.mem_univ _, ?_⟩
  have hinv : τ⁻¹ (τ j) = j := Equiv.Perm.inv_def τ ▸ τ.symm_apply_apply j
  have hval : permWord hwn τ c (Fin.castLE hwn (τ j)) = c (Fin.castLE hwn j) := by
    rw [permWord_prefix, hinv]
  rw [heq] at hval; rw [hval]; exact hj.2

private lemma card_perm_stabilizing_subset_le {w : ℕ} (S : Finset (Fin w)) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦ ∀ j ∈ S, τ j ∈ S).card ≤
      Nat.factorial S.card * Nat.factorial (w - S.card) := by
  let F := Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦ ∀ j ∈ S, τ j ∈ S
  have himg : ∀ τ ∈ F, S.image τ = S := fun τ hτ ↦ Finset.eq_of_subset_of_card_le
    (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩; exact (Finset.mem_filter.mp hτ).2 j hj)
    (by rw [Finset.card_image_of_injective S τ.injective])
  have hiff : ∀ τ ∈ F, ∀ j : Fin w, τ j ∈ S ↔ j ∈ S := fun τ hτ j ↦ ⟨fun hj ↦ by
    rcases Finset.mem_image.mp ((himg τ hτ).symm ▸ hj) with ⟨j', hj', heq⟩
    exact τ.injective heq ▸ hj', (Finset.mem_filter.mp hτ).2 j⟩
  let φ : {τ : Equiv.Perm (Fin w) // τ ∈ F} →
      Equiv.Perm {j : Fin w // j ∈ S} × Equiv.Perm {j : Fin w // j ∉ S} :=
    fun ⟨τ, hτ⟩ ↦ (τ.subtypePerm (hiff τ hτ), τ.subtypePerm fun j ↦ not_congr (hiff τ hτ j))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨τ₁, h₁⟩ ⟨τ₂, h₂⟩ heq; obtain ⟨heq1, heq2⟩ := Prod.ext_iff.mp heq
    refine Subtype.ext (Equiv.Perm.ext fun j ↦ ?_)
    by_cases hj : j ∈ S
    · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq1 ⟨j, hj⟩)
    · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq2 ⟨j, hj⟩)
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rwa [Fintype.card_coe, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at hle

private lemma card_le_solutionCount_of_stabilizer_le {n w M d k : ℕ} (hwn : w ≤ n)
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ solutionCodeSet n w M d)
    (hstab : (Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦
      permCode hwn τ C = C).card * k ≤ Nat.factorial w) :
    k ≤ solutionCount n w M d := by
  let Orbit := (Finset.univ : Finset (Equiv.Perm (Fin w))).image (fun σ ↦ permCode hwn σ C)
  let Stab := Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦ permCode hwn τ C = C
  have hone : permCode hwn 1 C = C := by ext c; simp [permCode, permWord_one]
  have hfiber : ∀ D ∈ Orbit,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin w) ↦ permCode hwn σ C = D).card = Stab.card := by
    intro D hD; obtain ⟨σ₀, -, rfl⟩ := Finset.mem_image.mp hD
    refine (Finset.card_bij (fun τ _ ↦ σ₀ * τ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_).symm
    · intro τ hτ; simp only [Stab, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      rw [permCode_mul, hτ]
    · intro σ hσ
      refine ⟨σ₀⁻¹ * σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left σ₀ σ⟩
      rw [permCode_mul, (Finset.mem_filter.mp hσ).2, ← permCode_mul, inv_mul_cancel, hone]
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin w) ↦ permCode hwn σ C)
    (s := (Finset.univ : Finset (Equiv.Perm (Fin w)))) (t := Orbit)
    (fun σ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ σ))
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hfib
  have horb_eq : Nat.factorial w = Orbit.card * Stab.card := by
    refine hfib.trans ?_; rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl hfiber
  have hstab_pos : 0 < Stab.card := by
    by_contra h0; have h0' : Stab.card = 0 := by omega
    rw [h0', mul_zero] at horb_eq; exact Nat.ne_of_gt (Nat.factorial_pos w) horb_eq
  have hmul : Stab.card * k ≤ Stab.card * Orbit.card := by
    rw [mul_comm Stab.card Orbit.card, ← horb_eq]; exact hstab
  refine (Nat.le_of_mul_le_mul_left hmul hstab_pos).trans (Finset.card_le_card fun D hD ↦ ?_)
  rcases Finset.mem_image.mp hD with ⟨σ, _, rfl⟩; exact permCode_mem_solutionCodeSet hwn σ hC

private lemma exists_mem_solutionCodeSet_of_maxCard_lt_sub {n w M d : ℕ} (hwn : w ≤ n)
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    ∃ C, C ∈ solutionCodeSet n w M d := by
  obtain ⟨C, hC, hp₀⟩ := exists_isConstantWeightCode_mem_of_exists
    (by omega : 1 ≤ M) hex (hammingNorm_canonicalFirstCodeword hwn)
  exact ⟨C, mem_solutionCodeSet.mpr ⟨hC, hp₀⟩⟩

private lemma exists_ne_first_with_col_one {n w M d : ℕ} (hwn : w ≤ n)
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    {C : Finset (Fin n → ZMod 2)} (hcode : IsConstantWeightCode n w M d C) (j : Fin w) :
    ∃ c ∈ C, c ≠ canonicalFirstCodeword n w ∧ c (Fin.castLE hwn j) ≠ 0 := by
  have hcol := two_le_col_ones_of_maxCard_lt_sub hmax hcode (Fin.castLE hwn j)
  have hle := Finset.pred_card_le_card_erase
    (s := C.filter fun c ↦ c (Fin.castLE hwn j) ≠ 0) (a := canonicalFirstCodeword n w)
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega :
    0 < ((C.filter fun c ↦ c (Fin.castLE hwn j) ≠ 0).erase (canonicalFirstCodeword n w)).card)
  rcases Finset.mem_erase.mp hc with ⟨hc_ne, hc_col⟩
  rcases Finset.mem_filter.mp hc_col with ⟨hc_mem, hc_j⟩; exact ⟨c, hc_mem, hc_ne, hc_j⟩

private lemma factorial_le_solutionCount_of_all_prefix_le_one {n w M d : ℕ}
    (hwd : w < d) (hwn : w ≤ n)
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    {C : Finset (Fin n → ZMod 2)} (hC : C ∈ solutionCodeSet n w M d)
    (hle1 : ∀ c ∈ C, c ≠ canonicalFirstCodeword n w → (prefixSupp hwn c).card ≤ 1) :
    Nat.factorial w ≤ solutionCount n w M d := by
  have hcode := (mem_solutionCodeSet.mp hC).1
  let Stab := Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦ permCode hwn τ C = C
  have hStab_sub : Stab ⊆ {(1 : Equiv.Perm (Fin w))} := fun τ hτ ↦ Finset.mem_singleton.mpr (by
    refine Equiv.Perm.ext fun j ↦ ?_
    obtain ⟨c, hc_mem, hc_ne, hc_j⟩ := exists_ne_first_with_col_one hwn hmax hcode j
    have hj_supp : j ∈ prefixSupp hwn c := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc_j⟩
    have hτj_supp := stabilizer_preserves_prefixSupp hwd hwn hcode
      (Finset.mem_filter.mp hτ).2 hc_mem j hj_supp
    have hsupp_eq : prefixSupp hwn c = {j} := by
      obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp
        (le_antisymm (hle1 c hc_mem hc_ne) (Finset.card_pos.mpr ⟨j, hj_supp⟩))
      exact (Finset.mem_singleton.mp (hj₀ ▸ hj_supp)) ▸ hj₀
    exact Finset.mem_singleton.mp (hsupp_eq ▸ hτj_supp))
  have hStab_le : Stab.card ≤ 1 :=
    (Finset.card_le_card hStab_sub).trans_eq (Finset.card_singleton 1)
  exact card_le_solutionCount_of_stabilizer_le hwn hC (by nlinarith)

/-- Factorial solution-count lower bound: when $w < d$, $w \le n$, $A(n - 1, d, w) < M - 1$,
and $w - \lceil d / 2 \rceil = 1$, there are at least $w!$ solution codes containing
`canonicalFirstCodeword n w`. -/
theorem factorial_le_solutionCount_of_sub_eq_one {n w M d : ℕ} (hwd : w < d) (hwn : w ≤ n)
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    (hsub : w - (d + 1) / 2 = 1)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    Nat.factorial w ≤ solutionCount n w M d := by
  obtain ⟨C, hC⟩ := exists_mem_solutionCodeSet_of_maxCard_lt_sub hwn hmax hex
  rcases mem_solutionCodeSet.mp hC with ⟨hcode, hp₀⟩
  refine factorial_le_solutionCount_of_all_prefix_le_one hwd hwn hmax hC fun c hc hne ↦ ?_
  have hle := prefix_ones_le_of_mem_code hwn hcode hp₀ hc hne; rw [hsub] at hle; exact hle

/-- Lower bound $\underline{t}$ on the solution count, equal to $w!$ when
$w - \lceil d / 2 \rceil = 1$ and $\min_{2 \le i \le w - \lceil d / 2 \rceil} \binom{w}{i}$
otherwise, using $\lceil d / 2 \rceil = (d + 1) / 2$. -/
def solutionCountLowerBound (w d : ℕ) : ℕ :=
  if w - (d + 1) / 2 = 1 then Nat.factorial w
  else if h : 2 ≤ w - (d + 1) / 2 then
    (Finset.Icc 2 (w - (d + 1) / 2)).inf' (Finset.nonempty_Icc.mpr h) (fun i ↦ Nat.choose w i)
  else 0

lemma solutionCountLowerBound_def (w d : ℕ) :
    solutionCountLowerBound w d =
      if w - (d + 1) / 2 = 1 then Nat.factorial w
      else if h : 2 ≤ w - (d + 1) / 2 then
        (Finset.Icc 2 (w - (d + 1) / 2)).inf' (Finset.nonempty_Icc.mpr h) (fun i ↦ Nat.choose w i)
      else 0 := rfl

@[simp, grind =]
lemma solutionCountLowerBound_of_sub_eq_one {w d : ℕ} (h : w - (d + 1) / 2 = 1) :
    solutionCountLowerBound w d = Nat.factorial w := by simp [solutionCountLowerBound, h]

@[simp, grind =]
lemma solutionCountLowerBound_of_two_le_sub {w d : ℕ} (h : 2 ≤ w - (d + 1) / 2) :
    solutionCountLowerBound w d =
      (Finset.Icc 2 (w - (d + 1) / 2)).inf' (Finset.nonempty_Icc.mpr h)
        (fun i ↦ Nat.choose w i) := by
  have hne : w - (d + 1) / 2 ≠ 1 := by omega
  simp [solutionCountLowerBound, hne, h]

@[simp, grind =]
lemma solutionCountLowerBound_of_sub_eq_zero {w d : ℕ} (h : w - (d + 1) / 2 = 0) :
    solutionCountLowerBound w d = 0 := by simp [solutionCountLowerBound, h]

/-- Under $w < d$, $w \le n$, $A(n - 1, d, w) < M - 1$, and feasibility of $(n, w, M, d)$,
the quantity $w - \lceil d / 2 \rceil$ is at least `1`. -/
theorem one_le_sub_of_maxCard_lt_sub {n w M d : ℕ} (hwd : w < d) (hwn : w ≤ n)
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    1 ≤ w - (d + 1) / 2 := by
  have hw_pos : 1 ≤ w := by
    by_contra hw0
    have hw_eq : w = 0 := by omega
    subst hw_eq
    obtain ⟨C₀, hC₀⟩ := hex; rw [isConstantWeightCode_iff] at hC₀
    have hsub : C₀ ⊆ {(0 : Fin n → ZMod 2)} := fun c hc ↦ Finset.mem_singleton.mpr (by
      ext i; by_contra hci
      have hpos : 0 < hammingNorm c :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
      have h0 := hC₀.2.1 c hc; omega)
    have hle1 : C₀.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    omega
  obtain ⟨C, hC⟩ := exists_mem_solutionCodeSet_of_maxCard_lt_sub hwn hmax hex
  rcases mem_solutionCodeSet.mp hC with ⟨hcode, hp₀⟩
  let j₀ : Fin w := ⟨0, by omega⟩
  obtain ⟨c, hc_mem, hc_ne, hc_j⟩ := exists_ne_first_with_col_one hwn hmax hcode j₀
  have hpref := prefix_ones_le_of_mem_code hwn hcode hp₀ hc_mem hc_ne
  have hcard_pos : 0 < (Finset.univ.filter fun j : Fin w ↦ c (Fin.castLE hwn j) ≠ 0).card :=
    Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hc_j⟩⟩
  omega

/-- Orbit-stabilizer lower bound on the solution count: under the strict inequality $w < d$
together with $w \le n$, $A(n - 1, d, w) < M - 1$, and feasibility of $(n, w, M, d)$, the exact
solution count `solutionCount n w M d` is at least `solutionCountLowerBound w d`. -/
theorem solutionCountLowerBound_le_solutionCount {n w M d : ℕ} (hwd : w < d) (hwn : w ≤ n)
    (hmax : TauCeti.maxHammingConstWeightCodeCard 2 (n - 1) d w < M - 1)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    solutionCountLowerBound w d ≤ solutionCount n w M d := by
  have hk1 : 1 ≤ w - (d + 1) / 2 := one_le_sub_of_maxCard_lt_sub hwd hwn hmax hex
  rcases eq_or_lt_of_le hk1 with hk_eq1 | hk_gt1
  · rw [solutionCountLowerBound_of_sub_eq_one hk_eq1.symm]
    exact factorial_le_solutionCount_of_sub_eq_one hwd hwn hmax hk_eq1.symm hex
  · have hk2 : 2 ≤ w - (d + 1) / 2 := hk_gt1
    rw [solutionCountLowerBound_of_two_le_sub hk2]
    obtain ⟨C, hC⟩ := exists_mem_solutionCodeSet_of_maxCard_lt_sub hwn hmax hex
    rcases mem_solutionCodeSet.mp hC with ⟨hcode, hp₀⟩
    by_cases hex_ge2 : ∃ c ∈ C, c ≠ canonicalFirstCodeword n w ∧ 2 ≤ (prefixSupp hwn c).card
    · rcases hex_ge2 with ⟨c, hc_mem, hc_ne, hi_ge2⟩
      set i : ℕ := (prefixSupp hwn c).card
      have hi_le_k := prefix_ones_le_of_mem_code hwn hcode hp₀ hc_mem hc_ne
      have hi_le_w : i ≤ w := (Finset.card_le_univ _).trans_eq (Fintype.card_fin w)
      have hStab_sub :
          (Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦ permCode hwn τ C = C) ⊆
          (Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦
            ∀ j ∈ prefixSupp hwn c, τ j ∈ prefixSupp hwn c) := fun τ hτ ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          stabilizer_preserves_prefixSupp hwd hwn hcode (Finset.mem_filter.mp hτ).2 hc_mem⟩
      have hStab_le := (Finset.card_le_card hStab_sub).trans
        (card_perm_stabilizing_subset_le (prefixSupp hwn c))
      have hstab_mul : (Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦
          permCode hwn τ C = C).card * Nat.choose w i ≤ Nat.factorial w := by
        calc (Finset.univ.filter fun τ : Equiv.Perm (Fin w) ↦ permCode hwn τ C = C).card *
              Nat.choose w i
            ≤ (Nat.factorial i * Nat.factorial (w - i)) * Nat.choose w i :=
              Nat.mul_le_mul_right _ hStab_le
          _ = Nat.choose w i * Nat.factorial i * Nat.factorial (w - i) := by
              rw [mul_comm _ (Nat.choose w i), ← mul_assoc]
          _ = Nat.factorial w := Nat.choose_mul_factorial_mul_factorial hi_le_w
      exact (Finset.inf'_le (fun m ↦ Nat.choose w m)
        (Finset.mem_Icc.mpr ⟨hi_ge2, hi_le_k⟩)).trans
        (card_le_solutionCount_of_stabilizer_le hwn hC hstab_mul)
    · push Not at hex_ge2
      have hfac := factorial_le_solutionCount_of_all_prefix_le_one hwd hwn hmax hC
        fun c hc hne ↦ Nat.le_of_lt_succ (hex_ge2 c hc hne)
      have h2w : 2 ≤ w := by omega
      have hchoose_le_fac : Nat.choose w 2 ≤ Nat.factorial w := by
        have hmul := Nat.choose_mul_factorial_mul_factorial h2w
        have hpos : 0 < Nat.factorial 2 * Nat.factorial (w - 2) :=
          Nat.mul_pos (Nat.factorial_pos 2) (Nat.factorial_pos (w - 2))
        nlinarith
      exact (Finset.inf'_le (fun m ↦ Nat.choose w m)
        (Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩)).trans (hchoose_le_fac.trans hfac)

end OrbitStabilizerLowerBounds

/-! ### Counterexamples at the $w = d$ Boundary (Erratum 3) -/

section BoundaryCounterexamples

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma fin5_wt4_dist4_false :
    ∀ x y : Fin 5 → Fin 2, hammingNorm x = 4 → hammingNorm y = 4 →
      x ≠ y → 4 ≤ hammingDist x y → False := by
  decide

private lemma fin4_prefix_compl_of_dot_zero {u v : Fin 4 → ZMod 2}
    (hu : (Finset.univ.filter fun j : Fin 4 ↦ u j ≠ 0).card = 2)
    (hv : (Finset.univ.filter fun j : Fin 4 ↦ v j ≠ 0).card = 2)
    (hdot : ∀ j : Fin 4, (u j).val * (v j).val = 0) :
    ∀ j : Fin 4, v j = 1 + u j := by
  let Su := Finset.univ.filter fun j : Fin 4 ↦ u j ≠ 0
  let Sv := Finset.univ.filter fun j : Fin 4 ↦ v j ≠ 0
  have hdisj : Disjoint Su Sv := Finset.disjoint_left.mpr fun j hju hjv ↦ by
    have hmul := hdot j
    rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hju).2,
      zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hjv).2] at hmul
    exact absurd hmul (by decide)
  have hunion : Su ∪ Sv = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_union_of_disjoint hdisj, hu, hv, Fintype.card_fin])
  intro j
  have hmem : j ∈ Su ∪ Sv := hunion ▸ Finset.mem_univ j
  have hmul := hdot j
  rcases Finset.mem_union.mp hmem with hju | hjv
  · rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hju).2] at hmul ⊢
    by_cases hv0 : v j = 0
    · rw [hv0]; decide
    · rw [zmod2_eq_one_of_ne_zero hv0] at hmul; exact absurd hmul (by decide)
  · rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hjv).2] at hmul ⊢
    by_cases hu0 : u j = 0
    · rw [hu0]; decide
    · rw [zmod2_eq_one_of_ne_zero hu0] at hmul; exact absurd hmul (by decide)

private def makeWord6 (u : Fin 4 → ZMod 2) : Fin 6 → ZMod 2 :=
  fun i ↦ if h : i.val < 4 then u ⟨i.val, h⟩ else 1

private def codeOfPair (u : Fin 4 → ZMod 2) : Finset (Fin 6 → ZMod 2) :=
  {canonicalFirstCodeword 6 4, makeWord6 u, makeWord6 (fun j ↦ 1 + u j)}

private lemma codeOfPair_compl (u : Fin 4 → ZMod 2) :
    codeOfPair (fun j ↦ 1 + u j) = codeOfPair u := by
  have hinv : ∀ x : Fin 4 → ZMod 2, (fun j ↦ 1 + (1 + x j)) = x := by decide
  dsimp only [codeOfPair]; rw [hinv u]; congr 1
  exact Finset.insert_comm _ _ (∅ : Finset (Fin 6 → ZMod 2))

private lemma fin4_weight_two_or_compl :
    ∀ u : Fin 4 → ZMod 2, (Finset.univ.filter fun j : Fin 4 ↦ u j ≠ 0).card = 2 →
      (u = ![1, 1, 0, 0] ∨ u = ![1, 0, 1, 0] ∨ u = ![1, 0, 0, 1]) ∨
      ((fun j ↦ 1 + u j) = ![1, 1, 0, 0] ∨ (fun j ↦ 1 + u j) = ![1, 0, 1, 0] ∨
        (fun j ↦ 1 + u j) = ![1, 0, 0, 1]) := by
  decide

private lemma mem_triple_iff {α : Type*} [DecidableEq α] {a b c x : α} :
    x ∈ ({a, b, c} : Finset α) ↔ x = a ∨ x = b ∨ x = c := by
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma codeOfPair_mem_sol {u : Fin 4 → ZMod 2}
    (hpu : canonicalFirstCodeword 6 4 ≠ makeWord6 u)
    (hpv : canonicalFirstCodeword 6 4 ≠ makeWord6 (fun j ↦ 1 + u j))
    (huv : makeWord6 u ≠ makeWord6 (fun j ↦ 1 + u j))
    (hu : hammingNorm (makeWord6 u) = 4)
    (hv : hammingNorm (makeWord6 (fun j ↦ 1 + u j)) = 4)
    (d1 : 4 ≤ hammingDist (canonicalFirstCodeword 6 4) (makeWord6 u))
    (d2 : 4 ≤ hammingDist (canonicalFirstCodeword 6 4) (makeWord6 (fun j ↦ 1 + u j)))
    (d3 : 4 ≤ hammingDist (makeWord6 u) (makeWord6 (fun j ↦ 1 + u j))) :
    codeOfPair u ∈ solutionCodeSet 6 4 3 4 := by
  rw [mem_solutionCodeSet, isConstantWeightCode_iff]
  refine ⟨⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
  · rw [codeOfPair, Finset.card_insert_of_notMem (by simp [hpu, hpv]), Finset.card_pair huv]
  · intro c hc; rcases mem_triple_iff.mp hc with rfl | rfl | rfl
    · exact hammingNorm_canonicalFirstCodeword (by omega)
    · exact hu
    · exact hv
  · intro x hx y hy hne
    rcases mem_triple_iff.mp hx with rfl | rfl | rfl <;>
      rcases mem_triple_iff.mp hy with rfl | rfl | rfl <;>
      (first
        | exact absurd rfl hne
        | exact d1
        | exact d2
        | exact d3
        | (rw [hammingDist_comm]; first | exact d1 | exact d2 | exact d3))

private lemma codeword64_prefix_suffix {C : Finset (Fin 6 → ZMod 2)}
    (hC : IsConstantWeightCode 6 4 3 4 C) (hp₀ : canonicalFirstCodeword 6 4 ∈ C)
    {z : Fin 6 → ZMod 2} (hz : z ∈ C) (hzp₀ : z ≠ canonicalFirstCodeword 6 4) :
    (prefixSupp (by omega : 4 ≤ 6) z).card = 2 ∧ z 4 = 1 ∧ z 5 = 1 := by
  have hpref_le : (prefixSupp (by omega : 4 ≤ 6) z).card ≤ 2 :=
    prefix_ones_le_of_mem_code (by omega : 4 ≤ 6) hC hp₀ hz hzp₀
  rw [isConstantWeightCode_iff] at hC
  have hsplit := hammingNorm_eq_prefix_add_suffix (by omega : 4 ≤ 6) z
  have hwt_z : hammingNorm z = 4 := hC.2.1 z hz
  let S_suff := Finset.univ.filter fun j : Fin 2 ↦ z ⟨4 + j.val, by omega⟩ ≠ 0
  have hS_suff_le : S_suff.card ≤ 2 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
  change hammingNorm z = (prefixSupp (by omega : 4 ≤ 6) z).card + S_suff.card at hsplit
  have hsuff_eq : S_suff.card = 2 := by omega
  have hS_univ : S_suff = Finset.univ :=
    Finset.eq_univ_of_card S_suff (by rw [hsuff_eq, Fintype.card_fin])
  have h0 : (0 : Fin 2) ∈ S_suff := hS_univ ▸ Finset.mem_univ (0 : Fin 2)
  have h1 : (1 : Fin 2) ∈ S_suff := hS_univ ▸ Finset.mem_univ (1 : Fin 2)
  exact ⟨by omega, zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp h0).2,
    zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp h1).2⟩

private lemma eq_makeWord6_of_prefix_suffix {z : Fin 6 → ZMod 2} {u : Fin 4 → ZMod 2}
    (hpref : ∀ j : Fin 4, z (Fin.castLE (by omega) j) = u j)
    (h4 : z 4 = 1) (h5 : z 5 = 1) : z = makeWord6 u := by
  ext i; fin_cases i <;>
    first | exact hpref 0 | exact hpref 1 | exact hpref 2 | exact hpref 3 | exact h4 | exact h5

/-- Boundary counterexample at $w = d$ (first branch): at $(n, w, M, d) = (4, 2, 6, 2)$ where
$w = d = 2$ (violating $w < d$), we have $w \le d$, $A(3, 2, 2) < 5$, and $w - d/2 = 1$, yet the
unique $(4, 2, 6, 2)$ code contains distinct codewords with identical length-$2$ suffixes and
`solutionCount 4 2 6 2 = 1 < 2!`. -/
theorem erratum_lemma4_and_thm4_branch1_counterexample :
    (2 : ℕ) ≤ 2 ∧
      TauCeti.maxHammingConstWeightCodeCard 2 3 2 2 < 6 - 1 ∧
      2 - 2 / 2 = 1 ∧
      (∃ C : Finset (Fin 4 → ZMod 2), IsConstantWeightCode 4 2 6 2 C ∧
        ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧
          ∀ j : Fin 2, c₁ ⟨2 + j.val, by omega⟩ = c₂ ⟨2 + j.val, by omega⟩) ∧
      solutionCount 4 2 6 2 = 1 ∧ solutionCount 4 2 6 2 < Nat.factorial 2 := by
  have hmax3 : TauCeti.maxHammingConstWeightCodeCard 2 3 2 2 ≤ 3 := by
    obtain ⟨C, hwt, -, hcard⟩ := TauCeti.exists_hammingConstWeightCode_card_eq (q := 2) 3 2 2
    have hsub : C ⊆ TauCeti.hammingSphere (0 : Fin 3 → Fin 2) 2 := fun c hc ↦ by
      rw [TauCeti.mem_hammingSphere, hammingDist_zero_left]; exact hwt c hc
    have hsph : (TauCeti.hammingSphere (0 : Fin 3 → Fin 2) 2).card = 3 := by
      rw [TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]; decide
    rw [← hcard]; exact (Finset.card_le_card hsub).trans_eq hsph
  let C_all4 : Finset (Fin 4 → ZMod 2) := Finset.univ.filter fun c ↦ hammingNorm c = 2
  have hC_all4_card : C_all4.card = 6 := by
    have hfilter : C_all4 = TauCeti.hammingSphere (0 : Fin 4 → ZMod 2) 2 := by
      ext c; simp [C_all4, TauCeti.mem_hammingSphere]
    rw [hfilter, TauCeti.card_hammingSphere, TauCeti.hammingSphereVolume_def]; decide
  have hC_all4_code : IsConstantWeightCode 4 2 6 2 C_all4 := by
    rw [isConstantWeightCode_iff]
    refine ⟨hC_all4_card, fun c hc ↦ (Finset.mem_filter.mp hc).2, fun x hx y hy hxy ↦ ?_⟩
    rcases even_hammingDist_of_hammingNorm_eq
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) with ⟨k, hk⟩
    have hpos : 0 < hammingDist x y := hammingDist_pos.mpr hxy; omega
  have hp₀_mem : canonicalFirstCodeword 4 2 ∈ C_all4 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hammingNorm_canonicalFirstCodeword (by omega)⟩
  have hsol_eq : solutionCodeSet 4 2 6 2 = {C_all4} := by
    ext C; rw [mem_solutionCodeSet, Finset.mem_singleton]
    refine ⟨fun ⟨hC, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨hC_all4_code, hp₀_mem⟩⟩
    rw [isConstantWeightCode_iff] at hC
    exact Finset.eq_of_subset_of_card_le
      (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ c, hC.2.1 c hc⟩) (by omega)
  have hsol_count : solutionCount 4 2 6 2 = 1 := by
    rw [solutionCount_eq_card, hsol_eq, Finset.card_singleton]
  refine ⟨le_rfl, by omega, rfl, ?_, hsol_count, by rw [hsol_count]; decide⟩
  exact ⟨C_all4, hC_all4_code, ![1, 0, 1, 0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩,
    ![0, 1, 1, 0], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩, by decide,
    fun j ↦ by fin_cases j <;> rfl⟩

/-- Boundary counterexample at $w = d$ (second branch): at $(n, w, M, d) = (6, 4, 3, 4)$ where
$w = d = 4$ (violating $w < d$), we have $w \le d$, $A(5, 4, 4) \le 1 < 3 - 1$, $w - d/2 = 2$,
and feasible codes exist, yet `solutionCount 6 4 3 4 = 3 < Nat.choose 4 2`. -/
theorem erratum_thm4_branch2_counterexample :
    (4 : ℕ) ≤ 4 ∧
      TauCeti.maxHammingConstWeightCodeCard 2 5 4 4 < 3 - 1 ∧
      4 - 4 / 2 = 2 ∧
      (∃ C : Finset (Fin 6 → ZMod 2), IsConstantWeightCode 6 4 3 4 C) ∧
      solutionCount 6 4 3 4 = 3 ∧ solutionCount 6 4 3 4 < Nat.choose 4 2 := by
  have hmax5 : TauCeti.maxHammingConstWeightCodeCard 2 5 4 4 ≤ 1 := by
    obtain ⟨C, hwt, hdist, hcard⟩ := TauCeti.exists_hammingConstWeightCode_card_eq (q := 2) 5 4 4
    by_contra hlt; obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    exact fin5_wt4_dist4_false x y (hwt x hx) (hwt y hy) hxy (hdist x hx y hy hxy)
  let ex1 := codeOfPair ![1, 1, 0, 0]
  let ex2 := codeOfPair ![1, 0, 1, 0]
  let ex3 := codeOfPair ![1, 0, 0, 1]
  have hex1 : ex1 ∈ solutionCodeSet 6 4 3 4 := codeOfPair_mem_sol
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hex2 : ex2 ∈ solutionCodeSet 6 4 3 4 := codeOfPair_mem_sol
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hex3 : ex3 ∈ solutionCodeSet 6 4 3 4 := codeOfPair_mem_sol
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hsol_eq : solutionCodeSet 6 4 3 4 = {ex1, ex2, ex3} := by
    ext C; constructor
    · intro hC; rcases mem_solutionCodeSet.mp hC with ⟨hcode, hp₀⟩
      have hcode' := hcode; rw [isConstantWeightCode_iff] at hcode'
      rcases hcode' with ⟨hcard, hwt, hdist⟩
      obtain ⟨x, y, hxy, herase⟩ := Finset.card_eq_two.mp (by
        rw [Finset.card_erase_of_mem hp₀, hcard] :
        (C.erase (canonicalFirstCodeword 6 4)).card = 2)
      have hC_eq : C = {canonicalFirstCodeword 6 4, x, y} := by
        rw [← herase, Finset.insert_erase hp₀]
      have hx : x ∈ C := hC_eq ▸ by simp
      have hy : y ∈ C := hC_eq ▸ by simp
      have hxp₀ : x ≠ canonicalFirstCodeword 6 4 :=
        (Finset.mem_erase.mp (herase ▸ Finset.mem_insert_self x {y})).1
      have hyp₀ : y ≠ canonicalFirstCodeword 6 4 :=
        (Finset.mem_erase.mp (herase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))).1
      obtain ⟨hx_pref, hx4, hx5⟩ := codeword64_prefix_suffix hcode hp₀ hx hxp₀
      obtain ⟨hy_pref, hy4, hy5⟩ := codeword64_prefix_suffix hcode hp₀ hy hyp₀
      have hdot : binaryDot x y ≤ 2 :=
        (le_hammingDist_iff_binaryDot_le (by omega : 4 ≤ 2 * 4) (hwt x hx) (hwt y hy)).mp
          (hdist x hx y hy hxy)
      rw [binaryDot_def, sum_fin_eq_sum_prefix_add_suffix (by omega : 4 ≤ 6)] at hdot
      have hsuff_dot :
          (∑ j : Fin 2, (x ⟨4 + j.val, by omega⟩).val * (y ⟨4 + j.val, by omega⟩).val) = 2 := by
        rw [Fin.sum_univ_two]; change (x 4).val * (y 4).val + (x 5).val * (y 5).val = 2
        rw [hx4, hx5, hy4, hy5]; rfl
      rw [hsuff_dot] at hdot
      have hpref_dot_zero : ∀ j : Fin 4,
          (x (Fin.castLE (by omega) j)).val * (y (Fin.castLE (by omega) j)).val = 0 := by
        have hsum0 : (∑ j : Fin 4,
            (x (Fin.castLE (by omega) j)).val * (y (Fin.castLE (by omega) j)).val) = 0 := by
          omega
        exact fun j ↦ Finset.sum_eq_zero_iff.mp hsum0 j (Finset.mem_univ j)
      let u : Fin 4 → ZMod 2 := fun j ↦ x (Fin.castLE (by omega) j)
      have hv_eq : ∀ j : Fin 4, y (Fin.castLE (by omega) j) = 1 + u j :=
        fin4_prefix_compl_of_dot_zero hx_pref hy_pref hpref_dot_zero
      have hC_pair : C = codeOfPair u := by
        rw [hC_eq, eq_makeWord6_of_prefix_suffix (fun _ ↦ rfl) hx4 hx5,
          eq_makeWord6_of_prefix_suffix hv_eq hy4 hy5]; rfl
      rw [hC_pair]
      have hmem3 : ∀ w : Fin 4 → ZMod 2,
          w = ![1, 1, 0, 0] ∨ w = ![1, 0, 1, 0] ∨ w = ![1, 0, 0, 1] →
          codeOfPair w ∈ ({ex1, ex2, ex3} : Finset (Finset (Fin 6 → ZMod 2))) := by
        rintro w (rfl | rfl | rfl) <;> first
          | exact Finset.mem_insert_self _ _
          | exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          | exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases fin4_weight_two_or_compl u hx_pref with hu | hc
      · exact hmem3 u hu
      · rw [← codeOfPair_compl u]; exact hmem3 _ hc
    · intro hC
      rcases mem_triple_iff.mp hC with rfl | rfl | rfl
      · exact hex1
      · exact hex2
      · exact hex3
  have h12 : ex1 ≠ ex2 := by decide
  have h13 : ex1 ≠ ex3 := by decide
  have h23 : ex2 ≠ ex3 := by decide
  have hsol_count : solutionCount 6 4 3 4 = 3 := by
    rw [solutionCount_eq_card, hsol_eq,
      Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  exact ⟨le_rfl, by omega, rfl, ⟨ex1, (mem_solutionCodeSet.mp hex1).1⟩,
    hsol_count, by rw [hsol_count]; decide⟩

end BoundaryCounterexamples

end Papers.arxiv_2211_04637
