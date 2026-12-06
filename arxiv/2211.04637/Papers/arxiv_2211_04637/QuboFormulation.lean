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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2211_04637.ConstantWeightCodes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# QUBO Formulations, Variable Reduction, and Initial Threshold Bounds

Formalization of the minimum-distance formula, full and reduced QUBO formulations, initial threshold
bounds, qubit-count reduction bounds, search-space comparisons, and logarithmic exponent
counterexamples from Kein Yukiyoshi and Naoki Ishikawa,
*Quantum Search Algorithm for Binary Constant Weight Codes* (`arXiv:2211.04637v1`):

1. **Minimum Hamming distance (`hammingMinDist_eq_two_mul_sub_max_binaryDot`)**.
2. **Full QUBO (`quboCostFull`, `quboPenaltyFull`, `quboPenaltyCoeffFull`, `quboObjFull`,
   `codeOfFullVec`, `quboCostFull_eq_half_powSumObj`, `quboCostFull_le_of_card_eq`,
   `isConstantWeightCode_of_minimizes_quboObjFull`)**.
3. **Reduced matrix $\mathbf{P}'(n, w)$ & reduced QUBO (`firstRowWord`, `reducedCombIndices`,
   `reducedCombNumVars`, `reducedCombRow`, `reducedCombNumVars_eq_sum_choose`,
   `reducedCombNumVars_eq_sum_choose_of_even`, `quboCostRed`, `quboPenaltyRed`,
   `quboPenaltyCoeffRed`, `quboObjRed`, `codeOfRedVec`,
   `isConstantWeightCode_of_minimizes_quboObjRed`, `quboMaxUpperBoundRed`,
   `quboObjRed_le_maxUpperBound`, `quboBitsRed`, `quboObjRed_le_two_pow`,
   `quboObjRed_lt_two_pow`)**.
4. **Initial threshold & fast QUBO (`objMinUpperBound`, `quboPenaltyCoeffFast`, `quboObjFast`,
   `exists_quboObjRed_le_objMinUpperBound`, `exists_quboObjFast_le_objMinUpperBound`,
   `isConstantWeightCode_of_quboObjFast_lt`, `isConstantWeightCode_of_quboObjRed_lt`,
   `quboMaxUpperBoundFast`, `quboObjFast_le_maxUpperBound`, `quboBitsFast`,
   `quboObjFast_le_two_pow`, `quboObjFast_lt_two_pow`, `quboPenaltyCoeffFast_lt_red`,
   `qubit_reduction_log_bound`)**.
5. **Search-space comparisons & eq. `(39)` counterexample (`choose_reduced_le_choose_full`,
   `choose_lt_two_pow`, `erratum_eq_l_upper_counterexample`)**.

## Source correspondence

- `main.tex` (`arXiv:2211.04637v1`):
  - Section III-A (eqs. `(17)`, `(27)`–`(31)`):
    `hammingMinDist_eq_two_mul_sub_max_binaryDot`, `quboCostFull`,
    `quboPenaltyFull`, `quboPenaltyCoeffFull`, `quboObjFull`, `codeOfFullVec`,
    `quboCostFull_eq_half_powSumObj`, `quboCostFull_le_of_card_eq`,
    `isConstantWeightCode_of_minimizes_quboObjFull`.
  - Section III-B (eqs. `(32)`–`(38)`): `firstRowWord`, `reducedCombIndices`, `reducedCombNumVars`,
    `reducedCombRow`, `reducedCombNumVars_eq_sum_choose`,
    `reducedCombNumVars_eq_sum_choose_of_even`, `quboCostRed`, `quboPenaltyRed`,
    `quboPenaltyCoeffRed`, `quboObjRed`, `codeOfRedVec`,
    `isConstantWeightCode_of_minimizes_quboObjRed`, `quboMaxUpperBoundRed`,
    `quboObjRed_le_maxUpperBound`, `quboBitsRed`, `quboObjRed_lt_two_pow`.
  - Section III-C-1 (eqs. `(43)`–`(49)`):
    `objMinUpperBound`, `quboPenaltyCoeffFast`, `quboObjFast`,
    `exists_quboObjRed_le_objMinUpperBound`, `exists_quboObjFast_le_objMinUpperBound`,
    `isConstantWeightCode_of_quboObjFast_lt`, `isConstantWeightCode_of_quboObjRed_lt`,
    `quboMaxUpperBoundFast`, `quboObjFast_le_maxUpperBound`, `quboBitsFast`,
    `quboObjFast_lt_two_pow`, `quboPenaltyCoeffFast_lt_red`, `qubit_reduction_log_bound`.
  - Section IV: `choose_reduced_le_choose_full`, `choose_lt_two_pow`.

## Formalization notes

- In `main.tex` (`arXiv:2211.04637v1`), eq. `(39)` claims
  $l \le \lfloor \frac{1}{2} \log \binom{M}{2} + 1 \rfloor$ for
  $w \ne 2d$; this fails whenever $\log(1 + \frac{2}{2w - d}) < 2$, as verified in
  `erratum_eq_l_upper_counterexample` at $(w, d, M) = (2, 2, 3)$ and $(w, d, M) = (3, 4, 7)$.
- Throughout Sections III-B and III-C-1, removing $\mathbf{p}_0$ when forming $\mathbf{P}'(n, w)$
  requires $d \ge 1$, threshold sufficiency using $w - d/2$ requires `Even d`, and strict
  $E(\mathbf{x}) < 2^{q_2 - 1}$ with $q_2 = \lceil \log_2 \overline{E}_{\max} \rceil + 1$ holds
  with $\le$ unconditionally and with strict $<$ when $\overline{E}_{\max}$ is not a power of $2$.
-/

public section

namespace Papers.arxiv_2211_04637

open Finset

/-! ### Minimum Hamming Distance via Maximum Inner Product -/

section MinDistFormula

/-- **Minimum Hamming distance formula**: for any constant-weight-`w` binary code `C` with
`2 ≤ C.card`, the minimum pairwise Hamming distance equals
$2(w - \max_{x \ne y \in C} \langle x, y \rangle)$. -/
theorem hammingMinDist_eq_two_mul_sub_max_binaryDot {n w : ℕ}
    {C : Finset (Fin n → ZMod 2)} (hC : 2 ≤ C.card) (hw : ∀ c ∈ C, hammingNorm c = w) :
    sInf { d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ d = hammingDist x y } =
      2 * (w - sSup { k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ k = binaryDot x y }) := by
  let Sdist : Set ℕ := { d : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ d = hammingDist x y }
  let Sdot : Set ℕ := { k : ℕ | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ k = binaryDot x y }
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hC
  have hne_dist : Sdist.Nonempty := ⟨hammingDist a b, a, ha, b, hb, hab, rfl⟩
  have hne_dot : Sdot.Nonempty := ⟨binaryDot a b, a, ha, b, hb, hab, rfl⟩
  have hbdd_dot : BddAbove Sdot := by
    refine ⟨w, ?_⟩
    rintro k ⟨x, hx, y, hy, _, rfl⟩
    exact binaryDot_le_of_hammingNorm_eq (hw x hx) (hw y hy)
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀, hk₀⟩ := Nat.sSup_mem hne_dot hbdd_dot
  obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, hd₁⟩ := Nat.sInf_mem hne_dist
  have hle₁ : sInf Sdist ≤ 2 * (w - sSup Sdot) := by
    have h1 : sInf Sdist ≤ hammingDist x₀ y₀ := Nat.sInf_le ⟨x₀, hx₀, y₀, hy₀, hxy₀, rfl⟩
    rw [hammingDist_eq_two_mul_sub_binaryDot (hw x₀ hx₀) (hw y₀ hy₀), ← hk₀] at h1
    exact h1
  have hle₂ : 2 * (w - sSup Sdot) ≤ sInf Sdist := by
    have h1 : binaryDot x₁ y₁ ≤ sSup Sdot := le_csSup hbdd_dot ⟨x₁, hx₁, y₁, hy₁, hxy₁, rfl⟩
    have h2 : 2 * (w - sSup Sdot) ≤ 2 * (w - binaryDot x₁ y₁) :=
      Nat.mul_le_mul_left 2 (Nat.sub_le_sub_left h1 w)
    rw [← hammingDist_eq_two_mul_sub_binaryDot (hw x₁ hx₁) (hw y₁ hy₁), ← hd₁] at h2
    exact h2
  exact le_antisymm hle₁ hle₂

end MinDistFormula

/-! ### Shared QUBO Cost and Penalty Helpers -/

section SharedQuboHelpers

private def genQuboCost {N n : ℕ} (row : Fin N → Fin n → ZMod 2) (l : ℕ)
    (x : Fin N → ZMod 2) : ℝ :=
  ∑ r : Fin N, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
    (binaryDot (row r) (row r') : ℝ) ^ l * ((x r).val : ℝ) * ((x r').val : ℝ)

private def genQuboPenalty {N : ℕ} (target : ℕ) (x : Fin N → ZMod 2) : ℝ :=
  (((∑ r : Fin N, (x r).val : ℕ) : ℝ) - (target : ℝ)) ^ 2

private lemma zmod2_val_eq_ite (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  revert a; decide

private lemma zmod2_val_cast_real (a : ZMod 2) : ((a.val : ℕ) : ℝ) = if a ≠ 0 then 1 else 0 := by
  rw [zmod2_val_eq_ite]; split_ifs <;> simp

private lemma sum_zmod2_val_eq_card_filter {N : ℕ} (x : Fin N → ZMod 2) :
    (∑ r : Fin N, (x r).val) = (Finset.univ.filter fun r ↦ x r ≠ 0).card := by
  rw [Finset.card_filter]; exact Finset.sum_congr rfl fun r _ ↦ zmod2_val_eq_ite (x r)

private lemma genQuboCost_nonneg {N n : ℕ} (row : Fin N → Fin n → ZMod 2) (l : ℕ)
    (x : Fin N → ZMod 2) : 0 ≤ genQuboCost row l x :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma genQuboCost_eq_natCast {N n : ℕ} (row : Fin N → Fin n → ZMod 2) (l : ℕ)
    (x : Fin N → ZMod 2) :
    genQuboCost row l x = ((∑ r : Fin N, ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      binaryDot (row r) (row r') ^ l * (x r).val * (x r').val : ℕ) : ℝ) := by
  simp only [genQuboCost, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]

private lemma genQuboPenalty_eq_zero_iff {N : ℕ} (target : ℕ) (x : Fin N → ZMod 2) :
    genQuboPenalty target x = 0 ↔ (Finset.univ.filter fun r ↦ x r ≠ 0).card = target := by
  rw [genQuboPenalty, sum_zmod2_val_eq_card_filter, sq_eq_zero_iff, sub_eq_zero, Nat.cast_inj]

private lemma one_le_genQuboPenalty_of_ne {N : ℕ} {target : ℕ} {x : Fin N → ZMod 2}
    (hne : (Finset.univ.filter fun r ↦ x r ≠ 0).card ≠ target) : 1 ≤ genQuboPenalty target x := by
  rw [genQuboPenalty, sum_zmod2_val_eq_card_filter]
  set s := (Finset.univ.filter fun r ↦ x r ≠ 0).card
  have h1 : (1 : ℝ) ≤ |((s : ℝ) - (target : ℝ))| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt' : (s : ℝ) + 1 ≤ (target : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have hgt' : (target : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  calc (1 : ℝ) = (1 : ℝ) ^ 2 := by ring
    _ ≤ |((s : ℝ) - (target : ℝ))| ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    _ = ((s : ℝ) - (target : ℝ)) ^ 2 := sq_abs _

private lemma card_eq_of_genQuboObj_lt {N n : ℕ} {row : Fin N → Fin n → ZMod 2}
    {l target : ℕ} {ρ B : ℝ} (hρ : 0 ≤ ρ) (hB : B ≤ ρ) {x : Fin N → ZMod 2}
    (hlt : genQuboCost row l x + ρ * genQuboPenalty target x < B) :
    (Finset.univ.filter fun r ↦ x r ≠ 0).card = target := by
  by_contra hne
  have hpen := one_le_genQuboPenalty_of_ne hne
  have hcost := genQuboCost_nonneg row l x
  have h1 : ρ ≤ ρ * genQuboPenalty target x := by simpa using mul_le_mul_of_nonneg_left hpen hρ
  linarith

private lemma genQuboPenalty_le_max {N : ℕ} {target : ℕ} (ht : target ≤ N)
    (x : Fin N → ZMod 2) :
    genQuboPenalty target x ≤
      if 2 * target < N then ((N - target : ℕ) : ℝ) ^ 2 else (target : ℝ) ^ 2 := by
  rw [genQuboPenalty, sum_zmod2_val_eq_card_filter]
  set s := (Finset.univ.filter fun r ↦ x r ≠ 0).card
  have hs_le : s ≤ N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N)
  have habs_le : |((s : ℝ) - (target : ℝ))| ≤
      if 2 * target < N then ((N - target : ℕ) : ℝ) else (target : ℝ) := by
    split_ifs with hlt
    · rw [Nat.cast_sub ht]
      have hs' : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs_le
      have hlt' : (2 : ℝ) * (target : ℝ) < (N : ℝ) := by exact_mod_cast hlt
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s], by linarith⟩
    · have hs' : (s : ℝ) ≤ 2 * (target : ℝ) := by exact_mod_cast hs_le.trans (by omega)
      exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) s], by linarith⟩
  calc ((s : ℝ) - (target : ℝ)) ^ 2 = |((s : ℝ) - (target : ℝ))| ^ 2 := (sq_abs _).symm
    _ ≤ (if 2 * target < N then ((N - target : ℕ) : ℝ) else (target : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    _ = if 2 * target < N then ((N - target : ℕ) : ℝ) ^ 2 else (target : ℝ) ^ 2 := by
        split_ifs <;> rfl

private lemma sum_offDiag_image_eq_two_mul_genQuboCost {N n : ℕ}
    {row : Fin N → Fin n → ZMod 2} (hrow : Function.Injective row) (l : ℕ)
    (x : Fin N → ZMod 2) :
    ∑ p ∈ ((Finset.univ.filter fun r ↦ x r ≠ 0).image row).offDiag,
        (binaryDot p.1 p.2 : ℝ) ^ l =
      2 * genQuboCost row l x := by
  classical
  set S : Finset (Fin N) := Finset.univ.filter fun r ↦ x r ≠ 0
  let f : Fin N × Fin N → ℝ := fun p ↦ (binaryDot (row p.1) (row p.2) : ℝ) ^ l
  let pairMap : Fin N × Fin N ↪ (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    ⟨fun p ↦ (row p.1, row p.2), fun p q h ↦
      Prod.ext (hrow (Prod.ext_iff.mp h).1) (hrow (Prod.ext_iff.mp h).2)⟩
  have hoff_img : (S.image row).offDiag = S.offDiag.image pairMap := by
    ext ⟨u, v⟩
    simp only [pairMap, Finset.mem_offDiag, Finset.mem_image]
    constructor
    · rintro ⟨⟨r₁, hr₁, rfl⟩, ⟨r₂, hr₂, rfl⟩, huv⟩
      exact ⟨(r₁, r₂), ⟨hr₁, hr₂, fun h ↦ huv (congrArg row h)⟩, rfl⟩
    · rintro ⟨⟨r₁, r₂⟩, ⟨hr₁, hr₂, hr₁₂⟩, heq⟩
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      exact ⟨⟨r₁, hr₁, rfl⟩, ⟨r₂, hr₂, rfl⟩, hrow.ne hr₁₂⟩
  rw [hoff_img, Finset.sum_image (fun p _ q _ h ↦ pairMap.injective h)]
  let P := (S ×ˢ S).filter fun p : Fin N × Fin N ↦ p.1 < p.2
  have hdisj : Disjoint P (P.image Prod.swap) := by
    rw [Finset.disjoint_left]; rintro ⟨a, b⟩ h1 h2
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.ext_iff] at h1 h2
    rcases h2 with ⟨c, d, ⟨_, hcd⟩, rfl, rfl⟩; exact lt_asymm h1.2 hcd
  have hunion : P ∪ P.image Prod.swap = S.offDiag := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Prod.exists, Prod.swap_prod_mk, Prod.ext_iff, Finset.mem_offDiag]
    constructor
    · rintro (⟨⟨ha, hb⟩, hab⟩ | ⟨c, d, ⟨⟨hc, hd⟩, hcd⟩, rfl, rfl⟩)
      · exact ⟨ha, hb, ne_of_lt hab⟩
      · exact ⟨hd, hc, ne_of_gt hcd⟩
    · rintro ⟨ha, hb, hab⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hgt⟩, rfl, rfl⟩
  have hsum_swap : ∑ p ∈ P.image Prod.swap, f p = ∑ p ∈ P, f p := by
    rw [Finset.sum_image (fun p _ q _ h ↦ Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (binaryDot (row p.2) (row p.1) : ℝ) ^ l = (binaryDot (row p.1) (row p.2) : ℝ) ^ l
    rw [binaryDot_comm]
  have hsum_P : ∑ p ∈ P, f p = genQuboCost row l x := by
    rw [Finset.sum_filter, Finset.sum_product]
    have h1 : (∑ r ∈ S, ∑ r' ∈ S, if r < r' then f (r, r') else 0) =
        ∑ r ∈ S, ∑ r' ∈ S.filter (fun r' ↦ r < r'), f (r, r') :=
      Finset.sum_congr rfl fun r _ ↦ (Finset.sum_filter (fun r' ↦ r < r') (fun r' ↦ f (r, r'))).symm
    rw [h1, genQuboCost]
    have hinner : ∀ r : Fin N,
        (∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
          (binaryDot (row r) (row r') : ℝ) ^ l * ((x r).val : ℝ) * ((x r').val : ℝ)) =
        if r ∈ S then ∑ r' ∈ S.filter (fun r' ↦ r < r'), f (r, r') else 0 := by
      intro r
      by_cases hr : r ∈ S
      · have hxr : ((x r).val : ℝ) = 1 := by
          rw [zmod2_val_cast_real]; split_ifs with h <;> simp_all [S]
        have hsub : ∀ r' : Fin N,
            (binaryDot (row r) (row r') : ℝ) ^ l * ((x r).val : ℝ) * ((x r').val : ℝ) =
            if r' ∈ S then f (r, r') else 0 := by
          intro r'; rw [hxr, mul_one, zmod2_val_cast_real]
          by_cases hr' : r' ∈ S <;> split_ifs with h <;> simp_all [S, f]
        simp_rw [hsub, ← Finset.sum_filter, ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
        congr 1; ext r'; simp [and_comm]
      · have hxr : ((x r).val : ℝ) = 0 := by
          rw [zmod2_val_cast_real]; split_ifs with h <;> simp_all [S]
        simp [hr, hxr]
    simp_rw [hinner, ← Finset.sum_filter]
    simp
  change ∑ p ∈ S.offDiag, f p = 2 * genQuboCost row l x
  rw [← hunion, Finset.sum_union hdisj, hsum_swap, hsum_P, two_mul]

private lemma two_mul_genQuboCost_eq_powSumObj {N n w M d : ℕ}
    {row : Fin N → Fin n → ZMod 2} (hrow : Function.Injective row) (x : Fin N → ZMod 2) :
    2 * genQuboCost row (quboExp w M d) x =
      powSumObj w M d ((Finset.univ.filter fun r ↦ x r ≠ 0).image row) := by
  rw [powSumObj_def, sum_offDiag_image_eq_two_mul_genQuboCost hrow]

private lemma genQuboCost_le_of_forall_binaryDot_le {N n w M d : ℕ}
    {row : Fin N → Fin n → ZMod 2} (hrow : Function.Injective row)
    (x : Fin N → ZMod 2) {B : ℝ} (hB : 0 ≤ B)
    (hdot : ∀ u ∈ (Finset.univ.filter fun r ↦ x r ≠ 0).image row,
      ∀ v ∈ (Finset.univ.filter fun r ↦ x r ≠ 0).image row, u ≠ v →
        (binaryDot u v : ℝ) ≤ B) :
    genQuboCost row (quboExp w M d) x ≤
      (Nat.choose (Finset.univ.filter fun r ↦ x r ≠ 0).card 2 : ℝ) * B ^ quboExp w M d := by
  set C := (Finset.univ.filter fun r ↦ x r ≠ 0).image row
  have hpow := two_mul_genQuboCost_eq_powSumObj (w := w) (M := M) (d := d) hrow x
  rw [powSumObj_def] at hpow
  have hB_pow : 0 ≤ B ^ quboExp w M d := pow_nonneg hB _
  have hsum : ∑ p ∈ C.offDiag, (binaryDot p.1 p.2 : ℝ) ^ quboExp w M d ≤
      (C.offDiag.card : ℝ) * B ^ quboExp w M d := by
    calc ∑ p ∈ C.offDiag, (binaryDot p.1 p.2 : ℝ) ^ quboExp w M d
        ≤ ∑ _p ∈ C.offDiag, B ^ quboExp w M d := Finset.sum_le_sum fun ⟨u, v⟩ huv ↦ by
          rcases Finset.mem_offDiag.mp huv with ⟨hu, hv, huv_ne⟩
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hdot u hu v hv huv_ne) _
      _ = (C.offDiag.card : ℝ) * B ^ quboExp w M d := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_off : C.offDiag.card = 2 * Nat.choose C.card 2 := by
    rw [Finset.offDiag_card, Nat.choose_two_right,
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self C.card),
      Nat.mul_sub_left_distrib, mul_one]
  rw [hcard_off, Finset.card_image_of_injective _ hrow, Nat.cast_mul, Nat.cast_ofNat] at hsum
  nlinarith

private lemma genQuboCost_le_of_hammingNorm_eq {N n w M d : ℕ}
    {row : Fin N → Fin n → ZMod 2} (hrow : Function.Injective row)
    (hwt : ∀ r : Fin N, hammingNorm (row r) = w) (x : Fin N → ZMod 2) :
    genQuboCost row (quboExp w M d) x ≤
      (Nat.choose (Finset.univ.filter fun r ↦ x r ≠ 0).card 2 : ℝ) *
        ((w - 1 : ℕ) : ℝ) ^ quboExp w M d := by
  refine genQuboCost_le_of_forall_binaryDot_le hrow x (Nat.cast_nonneg _) fun u hu v hv huv ↦ ?_
  rcases Finset.mem_image.mp hu with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp hv with ⟨r₂, _, rfl⟩
  have hdist_pos : 0 < hammingDist (row r₁) (row r₂) := hammingDist_pos.mpr huv
  have hsum := hammingDist_add_two_mul_binaryDot (hwt r₁) (hwt r₂)
  exact_mod_cast (by omega : binaryDot (row r₁) (row r₂) ≤ w - 1)

private lemma genQuboObj_le_max {N n w M d : ℕ} {row : Fin N → Fin n → ZMod 2}
    (hrow : Function.Injective row) (hwt : ∀ r : Fin N, hammingNorm (row r) = w)
    {target : ℕ} (ht : target ≤ N) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : Fin N → ZMod 2) :
    genQuboCost row (quboExp w M d) x + ρ * genQuboPenalty target x ≤
      (Nat.choose N 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
        ρ * if 2 * target < N then ((N - target : ℕ) : ℝ) ^ 2 else (target : ℝ) ^ 2 := by
  have h1 := genQuboCost_le_of_hammingNorm_eq (M := M) (d := d) hrow hwt x
  have hch : (Nat.choose (Finset.univ.filter fun r ↦ x r ≠ 0).card 2 : ℝ) ≤
      (Nat.choose N 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2
      ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin N))
  exact add_le_add
    (h1.trans (mul_le_mul_of_nonneg_right hch (pow_nonneg (Nat.cast_nonneg _) _)))
    (mul_le_mul_of_nonneg_left (genQuboPenalty_le_max ht x) hρ)

private lemma forall_le_hammingDist_of_genQuboCost_le {N n w M d : ℕ}
    (hdw : d < 2 * w) (hM : 2 ≤ M)
    {row : Fin N → Fin n → ZMod 2} (hrow : Function.Injective row)
    (hwt : ∀ r : Fin N, hammingNorm (row r) = w) {x : Fin N → ZMod 2}
    (hcost : genQuboCost row (quboExp w M d) x ≤
      (Nat.choose M 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d) :
    ∀ u ∈ (Finset.univ.filter fun r ↦ x r ≠ 0).image row,
      ∀ v ∈ (Finset.univ.filter fun r ↦ x r ≠ 0).image row, u ≠ v → d ≤ hammingDist u v := by
  set C := (Finset.univ.filter fun r ↦ x r ≠ 0).image row
  intro u₀ hu₀ v₀ hv₀ huv₀
  by_contra hnot; push Not at hnot
  have hC_wt : ∀ c ∈ C, hammingNorm c = w := fun c hc ↦ by
    rcases Finset.mem_image.mp hc with ⟨r, _, rfl⟩; exact hwt r
  set k : ℕ := (d + 1) / 2
  set l : ℕ := quboExp w M d
  have hdot_ge : w - k + 1 ≤ binaryDot u₀ v₀ := by
    have h1 := hammingDist_add_two_mul_binaryDot (hC_wt u₀ hu₀) (hC_wt v₀ hv₀); omega
  have hpow := two_mul_genQuboCost_eq_powSumObj (w := w) (M := M) (d := d) hrow x
  rw [powSumObj_def] at hpow
  let p₁ : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (u₀, v₀)
  let p₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (v₀, u₀)
  have hp_ne : p₁ ≠ p₂ := fun h ↦ huv₀ (Prod.ext_iff.mp h).1
  have hsub : ({p₁, p₂} : Finset _) ⊆ C.offDiag := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_offDiag.mpr ⟨hu₀, hv₀, huv₀⟩
    · rw [Finset.mem_singleton.mp hp']; exact Finset.mem_offDiag.mpr ⟨hv₀, hu₀, huv₀.symm⟩
  have hpair_le : (binaryDot p₁.1 p₁.2 : ℝ) ^ l + (binaryDot p₂.1 p₂.2 : ℝ) ^ l ≤
      ∑ p ∈ C.offDiag, (binaryDot p.1 p.2 : ℝ) ^ l := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦
      (by positivity : (0 : ℝ) ≤ (binaryDot q.1 q.2 : ℝ) ^ l)
    rwa [Finset.sum_pair hp_ne] at h1
  have hterm₁ : (((w - k : ℕ) : ℝ) + 1) ^ l ≤ (binaryDot p₁.1 p₁.2 : ℝ) ^ l :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hdot_ge) l
  have hterm₂ : (((w - k : ℕ) : ℝ) + 1) ^ l ≤ (binaryDot p₂.1 p₂.2 : ℝ) ^ l := by
    change (((w - k : ℕ) : ℝ) + 1) ^ l ≤ (binaryDot v₀ u₀ : ℝ) ^ l
    rw [binaryDot_comm]; exact hterm₁
  have hstrict := choose_mul_pow_quboExp_lt hdw hM
  linarith

private lemma exists_indicator_of_subset_range {N n : ℕ} {row : Fin N → Fin n → ZMod 2}
    {C : Finset (Fin n → ZMod 2)} (hsub : ∀ c ∈ C, ∃ r : Fin N, row r = c) :
    ∃ x : Fin N → ZMod 2,
      (Finset.univ.filter fun r ↦ x r ≠ 0).card = C.card ∧
        (Finset.univ.filter fun r ↦ x r ≠ 0).image row = C := by
  classical
  choose rOf hrOf using fun c : C ↦ hsub c.1 c.2
  let S : Finset (Fin N) := Finset.univ.image rOf
  have hrOf_inj : Function.Injective rOf := fun a b h ↦
    Subtype.ext ((hrOf a).symm.trans ((congrArg row h).trans (hrOf b)))
  let x : Fin N → ZMod 2 := fun r ↦ if r ∈ S then 1 else 0
  have hx_supp : (Finset.univ.filter fun r ↦ x r ≠ 0) = S := by
    ext r; simp only [x, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
  refine ⟨x, ?_, ?_⟩
  · rw [hx_supp, Finset.card_image_of_injective _ hrOf_inj, Finset.card_univ, Fintype.card_coe]
  · rw [hx_supp]; ext u; simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨r, ⟨⟨c, hc⟩, rfl⟩, rfl⟩; rwa [hrOf ⟨c, hc⟩],
      fun hu ↦ ⟨rOf ⟨u, hu⟩, ⟨⟨u, hu⟩, rfl⟩, hrOf ⟨u, hu⟩⟩⟩

end SharedQuboHelpers

/-! ### Section III-A: Full QUBO Formulation -/

section FullQubo

/-- Quadratic cost term $f(\mathbf{x}) = \sum_{0 \le r < r' < \binom{n}{w}}
\langle \mathbf{p}_r, \mathbf{p}_{r'} \rangle^l x_r x_{r'}$ of the full QUBO formulation. -/
noncomputable def quboCostFull (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) : ℝ :=
  ∑ r : Fin (Nat.choose n w), ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
    (binaryDot (combRow n w r) (combRow n w r') : ℝ) ^ quboExp w M d *
      ((x r).val : ℝ) * ((x r').val : ℝ)

lemma quboCostFull_def (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboCostFull n w M d x = ∑ r : Fin (Nat.choose n w),
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        (binaryDot (combRow n w r) (combRow n w r') : ℝ) ^ quboExp w M d *
          ((x r).val : ℝ) * ((x r').val : ℝ) := by rfl

@[simp, grind =] lemma quboCostFull_apply (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboCostFull n w M d x = ∑ r : Fin (Nat.choose n w),
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        (binaryDot (combRow n w r) (combRow n w r') : ℝ) ^ quboExp w M d *
          ((x r).val : ℝ) * ((x r').val : ℝ) := by rfl

/-- Cardinality penalty $g(\mathbf{x}) = \bigl(\sum_{r=0}^{\binom{n}{w}-1} x_r - M\bigr)^2$. -/
def quboPenaltyFull (n w M : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) : ℝ :=
  (((∑ r : Fin (Nat.choose n w), (x r).val : ℕ) : ℝ) - (M : ℝ)) ^ 2

lemma quboPenaltyFull_def (n w M : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboPenaltyFull n w M x =
      (((∑ r : Fin (Nat.choose n w), (x r).val : ℕ) : ℝ) - (M : ℝ)) ^ 2 := by rfl

@[simp, grind =] lemma quboPenaltyFull_apply (n w M : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboPenaltyFull n w M x =
      (((∑ r : Fin (Nat.choose n w), (x r).val : ℕ) : ℝ) - (M : ℝ)) ^ 2 := by rfl

/-- Penalty coefficient $\rho = \binom{M}{2}(w - 1)^l + 1$ for the full QUBO. -/
noncomputable def quboPenaltyCoeffFull (w M d : ℕ) : ℝ :=
  (Nat.choose M 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d + 1

lemma quboPenaltyCoeffFull_def (w M d : ℕ) : quboPenaltyCoeffFull w M d =
    (Nat.choose M 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d + 1 := by rfl

@[simp, grind =] lemma quboPenaltyCoeffFull_apply (w M d : ℕ) : quboPenaltyCoeffFull w M d =
    (Nat.choose M 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d + 1 := by rfl

/-- Full QUBO objective $E(\mathbf{x}) = f(\mathbf{x}) + \rho \cdot g(\mathbf{x})$. -/
noncomputable def quboObjFull (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) : ℝ :=
  quboCostFull n w M d x + quboPenaltyCoeffFull w M d * quboPenaltyFull n w M x

lemma quboObjFull_def (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboObjFull n w M d x =
      quboCostFull n w M d x + quboPenaltyCoeffFull w M d * quboPenaltyFull n w M x := by rfl

@[simp, grind =] lemma quboObjFull_apply (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboObjFull n w M d x =
      quboCostFull n w M d x + quboPenaltyCoeffFull w M d * quboPenaltyFull n w M x := by rfl

private lemma quboObjFull_eq_gen (n w M d : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    quboObjFull n w M d x = genQuboCost (combRow n w) (quboExp w M d) x +
      quboPenaltyCoeffFull w M d * genQuboPenalty M x := by rfl

/-- Binary constant-weight code $\mathcal{C} = \{\mathbf{p}_r \mid x_r = 1\}$ decoded from a full
QUBO assignment `x`. -/
def codeOfFullVec (n w : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) : Finset (Fin n → ZMod 2) :=
  (Finset.univ.filter fun r ↦ x r ≠ 0).image (combRow n w)

lemma codeOfFullVec_def (n w : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    codeOfFullVec n w x = (Finset.univ.filter fun r ↦ x r ≠ 0).image (combRow n w) := by rfl

@[simp, grind =]
lemma codeOfFullVec_apply (n w : ℕ) (x : Fin (Nat.choose n w) → ZMod 2) :
    codeOfFullVec n w x = (Finset.univ.filter fun r ↦ x r ≠ 0).image (combRow n w) := by rfl

/-- Exact identity $2 f(\mathbf{x}) = s(\mathcal{C}(\mathbf{x}))$ relating the full QUBO cost to
the power-sum objective `powSumObj`. -/
theorem quboCostFull_eq_half_powSumObj {n w M d : ℕ} (x : Fin (Nat.choose n w) → ZMod 2) :
    2 * quboCostFull n w M d x = powSumObj w M d (codeOfFullVec n w x) :=
  two_mul_genQuboCost_eq_powSumObj (combRow_injective n w) x

/-- Upper bound $f(\mathbf{x}) \le \binom{M}{2}(w - 1)^l$ on the full QUBO cost when `w ≤ n`
and `x` selects `M` rows. -/
theorem quboCostFull_le_of_card_eq {n w M d : ℕ} (hwn : w ≤ n)
    {x : Fin (Nat.choose n w) → ZMod 2}
    (hx : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M) :
    quboCostFull n w M d x ≤ (Nat.choose M 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d := by
  have h := genQuboCost_le_of_hammingNorm_eq (M := M) (d := d)
    (combRow_injective n w) (hammingNorm_combRow hwn) x
  rwa [hx] at h

/-- **Full QUBO optimality guarantee**: if `d < 2 * w`, `2 ≤ M`, and a code satisfying condition
$(n, w, M, d)$ exists, then every global minimizer `x*` of `quboObjFull n w M d` selects `M` rows
and decodes to a code satisfying condition $(n, w, M, d)$. -/
theorem isConstantWeightCode_of_minimizes_quboObjFull {n w M d : ℕ}
    (hdw : d < 2 * w) (hM : 2 ≤ M)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀)
    {x : Fin (Nat.choose n w) → ZMod 2}
    (hmin : ∀ y : Fin (Nat.choose n w) → ZMod 2,
      quboObjFull n w M d x ≤ quboObjFull n w M d y) :
    (Finset.univ.filter fun r ↦ x r ≠ 0).card = M ∧
      IsConstantWeightCode n w M d (codeOfFullVec n w x) := by
  obtain ⟨C₀, hC₀⟩ := hex
  rcases (isConstantWeightCode_iff n w M d C₀).mp hC₀ with ⟨hC₀_card, hC₀_wt, hC₀_dist⟩
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C₀.card)
  have hwn : w ≤ n := by
    rw [← hC₀_wt c₀ hc₀]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n)
  obtain ⟨x₀, hx₀_card, hx₀_img⟩ := exists_indicator_of_subset_range
    fun c hc ↦ exists_combRow_eq_of_hammingNorm_eq hwn (hC₀_wt c hc)
  rw [hC₀_card] at hx₀_card
  have hx₀_pen : quboPenaltyFull n w M x₀ = 0 :=
    (genQuboPenalty_eq_zero_iff M x₀).mpr hx₀_card
  have hx₀_lt : quboObjFull n w M d x₀ < quboPenaltyCoeffFull w M d := by
    rw [quboObjFull_def, hx₀_pen, mul_zero, add_zero, quboPenaltyCoeffFull_def]
    linarith [quboCostFull_le_of_card_eq (d := d) hwn hx₀_card]
  have hρ_nn : 0 ≤ quboPenaltyCoeffFull w M d := by rw [quboPenaltyCoeffFull_def]; positivity
  have hx_lt : genQuboCost (combRow n w) (quboExp w M d) x +
      quboPenaltyCoeffFull w M d * genQuboPenalty M x < quboPenaltyCoeffFull w M d := by
    rw [← quboObjFull_eq_gen]; exact lt_of_le_of_lt (hmin x₀) hx₀_lt
  have hx_card : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M :=
    card_eq_of_genQuboObj_lt hρ_nn (le_refl _) hx_lt
  refine ⟨hx_card, ?_⟩
  have hx_pen : quboPenaltyFull n w M x = 0 := (genQuboPenalty_eq_zero_iff M x).mpr hx_card
  have hx_le_x₀ : quboCostFull n w M d x ≤ quboCostFull n w M d x₀ := by
    have h := hmin x₀
    rwa [quboObjFull_def, quboObjFull_def, hx_pen, hx₀_pen, mul_zero, add_zero, add_zero] at h
  have hx₀_dist_le : quboCostFull n w M d x₀ ≤
      (Nat.choose M 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d := by
    have hdot : ∀ u ∈ (Finset.univ.filter fun r ↦ x₀ r ≠ 0).image (combRow n w),
        ∀ v ∈ (Finset.univ.filter fun r ↦ x₀ r ≠ 0).image (combRow n w), u ≠ v →
          (binaryDot u v : ℝ) ≤ ((w - (d + 1) / 2 : ℕ) : ℝ) := by
      rw [hx₀_img]; intro u hu v hv huv
      exact_mod_cast (le_hammingDist_iff_binaryDot_le (by omega : d ≤ 2 * w)
        (hC₀_wt u hu) (hC₀_wt v hv)).mp (hC₀_dist u hu v hv huv)
    have h := genQuboCost_le_of_forall_binaryDot_le (w := w) (M := M) (d := d)
      (combRow_injective n w) x₀ (Nat.cast_nonneg _) hdot
    rwa [hx₀_card] at h
  rw [isConstantWeightCode_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [codeOfFullVec_def, Finset.card_image_of_injective _ (combRow_injective n w), hx_card]
  · intro c hc
    rcases Finset.mem_image.mp (codeOfFullVec_def n w x ▸ hc) with ⟨r, _, rfl⟩
    exact hammingNorm_combRow hwn r
  · exact forall_le_hammingDist_of_genQuboCost_le hdw hM
      (combRow_injective n w) (hammingNorm_combRow hwn) (hx_le_x₀.trans hx₀_dist_le)

end FullQubo

/-! ### Section III-B: Reduced Combinatorial Matrix $\mathbf{P}'(n, w)$ and Reduced QUBO -/

section ReducedQubo

/-- Fixed first codeword $\mathbf{p}_0 = [1, \dots, 1, 0, \dots, 0]$ of length `n` and
weight `w`. -/
@[expose] def firstRowWord (n w : ℕ) : Fin n → ZMod 2 := fun i ↦ if i.val < w then 1 else 0

lemma firstRowWord_def (n w : ℕ) :
    firstRowWord n w = fun i : Fin n ↦ if i.val < w then 1 else 0 := by rfl

@[simp, grind =] lemma firstRowWord_apply (n w : ℕ) (i : Fin n) :
    firstRowWord n w i = if i.val < w then 1 else 0 := by rfl

private lemma hammingNorm_firstRowWord {n w : ℕ} (hwn : w ≤ n) :
    hammingNorm (firstRowWord n w) = w := by
  have hfilter : (Finset.univ.filter fun i : Fin n ↦ firstRowWord n w i ≠ 0) =
      Finset.univ.image (Fin.castLE hwn) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff,
      Fin.val_castLE]
    exact ⟨fun hi ↦ ⟨⟨i.val, by by_contra h; simp [firstRowWord_apply, h] at hi⟩, rfl⟩,
      fun ⟨j, hj⟩ ↦ by simp [firstRowWord_apply, ← hj, j.isLt]⟩
  rw [hammingNorm, hfilter, Finset.card_image_of_injective _ (Fin.castLE_injective hwn),
    Finset.card_univ, Fintype.card_fin]

/-- Indices of rows of $\mathbf{P}(n, w)$ at Hamming distance at least `d` from
`firstRowWord n w`. -/
def reducedCombIndices (n w d : ℕ) : Finset (Fin (Nat.choose n w)) :=
  Finset.univ.filter fun r ↦ d ≤ hammingDist (combRow n w r) (firstRowWord n w)

lemma reducedCombIndices_def (n w d : ℕ) : reducedCombIndices n w d =
    Finset.univ.filter fun r ↦ d ≤ hammingDist (combRow n w r) (firstRowWord n w) := by rfl

@[simp, grind =] lemma mem_reducedCombIndices {n w d : ℕ} {r : Fin (Nat.choose n w)} :
    r ∈ reducedCombIndices n w d ↔ d ≤ hammingDist (combRow n w r) (firstRowWord n w) := by
  rw [reducedCombIndices_def, Finset.mem_filter]; simp

/-- Number of binary variables $q_1$ in the reduced QUBO formulation. -/
@[expose] def reducedCombNumVars (n w d : ℕ) : ℕ := (reducedCombIndices n w d).card

lemma reducedCombNumVars_def (n w d : ℕ) :
    reducedCombNumVars n w d = (reducedCombIndices n w d).card := by rfl

@[simp, grind =] lemma reducedCombNumVars_apply (n w d : ℕ) :
    reducedCombNumVars n w d = (reducedCombIndices n w d).card := by rfl

/-- Row $\mathbf{p}'_r$ of the reduced combinatorial matrix $\mathbf{P}'(n, w)$. -/
def reducedCombRow (n w d : ℕ) (r : Fin (reducedCombNumVars n w d)) : Fin n → ZMod 2 :=
  combRow n w ((reducedCombIndices n w d).orderEmbOfFin rfl r)

lemma reducedCombRow_def (n w d : ℕ) (r : Fin (reducedCombNumVars n w d)) :
    reducedCombRow n w d r = combRow n w ((reducedCombIndices n w d).orderEmbOfFin rfl r) := by rfl

@[simp, grind =] lemma reducedCombRow_apply (n w d : ℕ) (r : Fin (reducedCombNumVars n w d)) :
    reducedCombRow n w d r = combRow n w ((reducedCombIndices n w d).orderEmbOfFin rfl r) := by rfl

private lemma reducedCombRow_injective (n w d : ℕ) : Function.Injective (reducedCombRow n w d) :=
  (combRow_injective n w).comp ((reducedCombIndices n w d).orderEmbOfFin rfl).injective

private lemma hammingNorm_reducedCombRow {n w d : ℕ} (hwn : w ≤ n)
    (r : Fin (reducedCombNumVars n w d)) : hammingNorm (reducedCombRow n w d r) = w :=
  hammingNorm_combRow hwn _

private lemma dist_reducedCombRow_firstRowWord {n w d : ℕ}
    (r : Fin (reducedCombNumVars n w d)) :
    d ≤ hammingDist (reducedCombRow n w d r) (firstRowWord n w) :=
  mem_reducedCombIndices.mp (Finset.orderEmbOfFin_mem (reducedCombIndices n w d) rfl r)

/-- **Reduced variable count formula**: for `w ≤ n` and `d ≤ 2 * w`, the number of rows $q_1$
of $\mathbf{P}'(n, w)$ equals
$\sum_{i=0}^{w - \lceil d/2 \rceil} \binom{w}{i}\binom{n - w}{w - i}$. -/
theorem reducedCombNumVars_eq_sum_choose {n w d : ℕ} (hwn : w ≤ n) (hdw : d ≤ 2 * w) :
    reducedCombNumVars n w d =
      ∑ i ∈ Finset.range (w - (d + 1) / 2 + 1),
        Nat.choose w i * Nat.choose (n - w) (w - i) := by
  classical
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < w
  let B : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ w ≤ j.val
  have hA_card : A.card = w := by
    have hA_img : A = Finset.univ.image (Fin.castLE hwn) := by
      ext j; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.val_castLE]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [hA_img, Finset.card_image_of_injective _ (Fin.castLE_injective hwn),
      Finset.card_univ, Fintype.card_fin]
  have hB_card : B.card = n - w := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j ↦ j.val < w)
    have hB_eq : B = Finset.univ.filter fun j : Fin n ↦ ¬ (j.val < w) := by ext j; simp [B]
    have hA_eq : A = Finset.univ.filter fun j : Fin n ↦ j.val < w := rfl
    rw [← hA_eq, ← hB_eq, hA_card, Finset.card_univ, Fintype.card_fin] at hpart; omega
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro j hjA hjB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjA hjB; omega
  have hAB_univ : A ∪ B = Finset.univ := by
    ext j
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  let K : ℕ := w - (d + 1) / 2
  let T : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S : Finset (Fin n) ↦ S.card = w ∧ (S ∩ A).card ≤ K
  have hbij_T : reducedCombNumVars n w d = T.card := by
    rw [reducedCombNumVars_def, reducedCombIndices_def]
    refine Finset.card_bij
      (fun r _ ↦ Finset.univ.filter fun j : Fin n ↦ combRow n w r j ≠ 0) ?_ ?_ ?_
    · intro r hr
      have hwt_r := hammingNorm_combRow hwn r
      have hdot_le := (le_hammingDist_iff_binaryDot_le hdw hwt_r (hammingNorm_firstRowWord hwn)).mp
        (Finset.mem_filter.mp hr).2
      have hinter_eq : (Finset.univ.filter fun j : Fin n ↦ combRow n w r j ≠ 0) ∩ A =
          Finset.univ.filter fun j : Fin n ↦ combRow n w r j ≠ 0 ∧ firstRowWord n w j ≠ 0 := by
        ext j; by_cases hj : j.val < w <;> simp [A, firstRowWord_apply, hj]
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hwt_r, by rwa [hinter_eq, ← binaryDot_eq_card_filter]⟩
    · intro r₁ _ r₂ _ heq; apply combRow_injective n w; ext j
      have hj : (combRow n w r₁ j ≠ 0) ↔ (combRow n w r₂ j ≠ 0) := by
        simpa using Finset.ext_iff.mp heq j
      by_cases h1 : combRow n w r₁ j = 0
      · have h2 : combRow n w r₂ j = 0 := by tauto
        rw [h1, h2]
      · have h2 : combRow n w r₂ j ≠ 0 := hj.mp h1
        have hv1 : (combRow n w r₁ j).val = 1 := by rw [zmod2_val_eq_ite]; simp [h1]
        have hv2 : (combRow n w r₂ j).val = 1 := by rw [zmod2_val_eq_ite]; simp [h2]
        exact ZMod.val_injective 2 (hv1.trans hv2.symm)
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨_, hS_wt, hSA_le⟩
      let c : Fin n → ZMod 2 := fun j ↦ if j ∈ S then 1 else 0
      have hc_supp : (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0) = S := by
        ext j; simp only [c, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all
      have hc_wt : hammingNorm c = w := by rw [hammingNorm, hc_supp, hS_wt]
      obtain ⟨r, hr_eq⟩ := exists_combRow_eq_of_hammingNorm_eq hwn hc_wt
      refine ⟨r, ?_, by rw [hr_eq, hc_supp]⟩
      rw [Finset.mem_filter, hr_eq,
        le_hammingDist_iff_binaryDot_le hdw hc_wt (hammingNorm_firstRowWord hwn),
        binaryDot_eq_card_filter]
      have hinter_eq : (Finset.univ.filter fun j : Fin n ↦ c j ≠ 0 ∧ firstRowWord n w j ≠ 0) =
          S ∩ A := by
        ext j; by_cases hjS : j ∈ S <;> by_cases hjw : j.val < w <;>
          simp [c, A, firstRowWord_apply, hjS, hjw]
      exact ⟨Finset.mem_univ _, by rw [hinter_eq]; exact hSA_le⟩
  have hT_part : T = (Finset.range (K + 1)).biUnion
      (fun i ↦ T.filter fun S ↦ (S ∩ A).card = i) := by
    ext S; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, T, Finset.mem_univ,
      true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(S ∩ A).card, Nat.lt_succ_of_le h2, ⟨h1, h2⟩, rfl⟩,
      fun ⟨_, _, hS, _⟩ ↦ hS⟩
  have hT_disj : ((Finset.range (K + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i ↦ T.filter fun S ↦ (S ∩ A).card = i) := by
    intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro S hi hj
    exact hij ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  rw [hbij_T, hT_part, Finset.card_biUnion hT_disj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le_w : i ≤ w := by have := Finset.mem_range.mp hi; omega
  have hfiber_bij : (T.filter fun S ↦ (S ∩ A).card = i).card =
      (A.powersetCard i ×ˢ B.powersetCard (w - i)).card := by
    refine Finset.card_bij (fun S _ ↦ (S ∩ A, S ∩ B)) ?_ ?_ ?_
    · intro S hS
      rcases Finset.mem_filter.mp hS with ⟨hS_T, hSA_eq⟩
      have hSw : S.card = w := (Finset.mem_filter.mp hS_T).2.1
      have hS_split : S = (S ∩ A) ∪ (S ∩ B) := by
        rw [← Finset.inter_union_distrib_left, hAB_univ, Finset.inter_univ]
      have hSB_card : (S ∩ B).card = w - i := by
        have hc := Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
          (Finset.inter_subset_right (s₁ := S) (s₂ := A))
          (Finset.disjoint_of_subset_right
            (Finset.inter_subset_right (s₁ := S) (s₂ := B)) hAB_disj))
        rw [← hS_split, hSw, hSA_eq] at hc; omega
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSA_eq⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hSB_card⟩⟩
    · intro S₁ _ S₂ _ heq
      rcases Prod.ext_iff.mp heq with ⟨hA_eq, hB_eq⟩; dsimp only at hA_eq hB_eq
      rw [← Finset.inter_univ S₁, ← Finset.inter_univ S₂, ← hAB_univ,
        Finset.inter_union_distrib_left, Finset.inter_union_distrib_left, hA_eq, hB_eq]
    · rintro ⟨U, V⟩ hUV
      rcases Finset.mem_product.mp hUV with ⟨hU, hV⟩
      rcases Finset.mem_powersetCard.mp hU with ⟨hUA, hU_card⟩
      rcases Finset.mem_powersetCard.mp hV with ⟨hVB, hV_card⟩
      have hUV_card : (U ∪ V).card = w := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hUA
          (Finset.disjoint_of_subset_right hVB hAB_disj)), hU_card, hV_card]; omega
      have hUVA : (U ∪ V) ∩ A = U := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hUA,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hVB hAB_disj.symm),
          Finset.union_empty]
      have hUVB : (U ∪ V) ∩ B = V := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hVB,
          Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hUA hAB_disj),
          Finset.empty_union]
      refine ⟨U ∪ V, ?_, Prod.ext hUVA hUVB⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hUV_card,
        by rw [hUVA, hU_card]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)⟩,
        by rw [hUVA, hU_card]⟩
  rw [hfiber_bij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    hA_card, hB_card]

/-- Even-distance specialization of `reducedCombNumVars_eq_sum_choose`: when `Even d`,
`reducedCombNumVars n w d` sums `Nat.choose w i * Nat.choose (n - w) (w - i)` up to
`w - d / 2`. -/
theorem reducedCombNumVars_eq_sum_choose_of_even {n w d : ℕ} (hwn : w ≤ n)
    (hdw : d ≤ 2 * w) (hdeven : Even d) :
    reducedCombNumVars n w d =
      ∑ i ∈ Finset.range (w - d / 2 + 1), Nat.choose w i * Nat.choose (n - w) (w - i) := by
  rcases hdeven with ⟨m, rfl⟩
  have h1 : (m + m + 1) / 2 = m := by omega
  have h2 : (m + m) / 2 = m := by omega
  rw [reducedCombNumVars_eq_sum_choose hwn hdw, h1, h2]

/-- Quadratic cost term $f'(\mathbf{x}) = \sum_{0 \le r < r' < q_1}
\langle \mathbf{p}'_r, \mathbf{p}'_{r'} \rangle^l x_r x_{r'}$ of the reduced QUBO. -/
noncomputable def quboCostRed (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : ℝ :=
  ∑ r : Fin (reducedCombNumVars n w d),
    ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
        ((x r).val : ℝ) * ((x r').val : ℝ)

lemma quboCostRed_def (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboCostRed n w M d x = ∑ r : Fin (reducedCombNumVars n w d),
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
          ((x r).val : ℝ) * ((x r').val : ℝ) := by rfl

@[simp, grind =] lemma quboCostRed_apply (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : quboCostRed n w M d x =
    ∑ r : Fin (reducedCombNumVars n w d), ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      (binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') : ℝ) ^ quboExp w M d *
        ((x r).val : ℝ) * ((x r').val : ℝ) := by rfl

/-- Cardinality penalty $g'(\mathbf{x}) = \bigl(\sum_{r=0}^{q_1 - 1} x_r - (M - 1)\bigr)^2$
of the reduced QUBO. -/
def quboPenaltyRed (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) : ℝ :=
  (((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℝ) - ((M - 1 : ℕ) : ℝ)) ^ 2

lemma quboPenaltyRed_def (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboPenaltyRed n w M d x = (((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℝ) -
      ((M - 1 : ℕ) : ℝ)) ^ 2 := by rfl

@[simp, grind =] lemma quboPenaltyRed_apply (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : quboPenaltyRed n w M d x =
    (((∑ r : Fin (reducedCombNumVars n w d), (x r).val : ℕ) : ℝ) -
      ((M - 1 : ℕ) : ℝ)) ^ 2 := by rfl

/-- Penalty coefficient $\rho' = \binom{q_1}{2}(w - 1)^l + 1$ of the reduced QUBO. -/
noncomputable def quboPenaltyCoeffRed (n w M d : ℕ) : ℝ :=
  (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d + 1

lemma quboPenaltyCoeffRed_def (n w M d : ℕ) : quboPenaltyCoeffRed n w M d =
    (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) *
      ((w - 1 : ℕ) : ℝ) ^ quboExp w M d + 1 := by rfl

@[simp, grind =] lemma quboPenaltyCoeffRed_apply (n w M d : ℕ) : quboPenaltyCoeffRed n w M d =
    (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) *
      ((w - 1 : ℕ) : ℝ) ^ quboExp w M d + 1 := by rfl

/-- Reduced QUBO objective $E'(\mathbf{x}) = f'(\mathbf{x}) + \rho' \cdot g'(\mathbf{x})$. -/
noncomputable def quboObjRed (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : ℝ :=
  quboCostRed n w M d x + quboPenaltyCoeffRed n w M d * quboPenaltyRed n w M d x

lemma quboObjRed_def (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjRed n w M d x =
      quboCostRed n w M d x + quboPenaltyCoeffRed n w M d * quboPenaltyRed n w M d x := by rfl

@[simp, grind =] lemma quboObjRed_apply (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : quboObjRed n w M d x =
    quboCostRed n w M d x + quboPenaltyCoeffRed n w M d * quboPenaltyRed n w M d x := by rfl

private lemma quboObjRed_eq_gen (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjRed n w M d x = genQuboCost (reducedCombRow n w d) (quboExp w M d) x +
      quboPenaltyCoeffRed n w M d * genQuboPenalty (M - 1) x := by rfl

/-- Binary constant-weight code $\{\mathbf{p}_0\} \cup \{\mathbf{p}'_r \mid x_r = 1\}$ decoded
from a reduced QUBO assignment `x`. -/
def codeOfRedVec (n w d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    Finset (Fin n → ZMod 2) :=
  insert (firstRowWord n w) ((Finset.univ.filter fun r ↦ x r ≠ 0).image (reducedCombRow n w d))

lemma codeOfRedVec_def (n w d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    codeOfRedVec n w d x = insert (firstRowWord n w)
      ((Finset.univ.filter fun r ↦ x r ≠ 0).image (reducedCombRow n w d)) := by rfl

@[simp, grind =]
lemma codeOfRedVec_apply (n w d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    codeOfRedVec n w d x = insert (firstRowWord n w)
      ((Finset.univ.filter fun r ↦ x r ≠ 0).image (reducedCombRow n w d)) := by rfl

private lemma isConstantWeightCode_codeOfRedVec_of_cost_le {n w M d : ℕ}
    (hd : 1 ≤ d) (hdw : d < 2 * w) (hM : 2 ≤ M) (hwn : w ≤ n)
    {x : Fin (reducedCombNumVars n w d) → ZMod 2}
    (hx_card : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1)
    (hcost : quboCostRed n w M d x ≤
      (Nat.choose M 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d) :
    IsConstantWeightCode n w M d (codeOfRedVec n w d x) := by
  set C' := (Finset.univ.filter fun r ↦ x r ≠ 0).image (reducedCombRow n w d)
  have hp₀_not_mem : firstRowWord n w ∉ C' := by
    intro hmem; rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
    have hdist := dist_reducedCombRow_firstRowWord r; rw [hr, hammingDist_self] at hdist; omega
  rw [codeOfRedVec_def, isConstantWeightCode_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hp₀_not_mem,
      Finset.card_image_of_injective _ (reducedCombRow_injective n w d), hx_card]; omega
  · intro c hc; rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact hammingNorm_firstRowWord hwn
    · rcases Finset.mem_image.mp hc' with ⟨r, _, rfl⟩; exact hammingNorm_reducedCombRow hwn r
  · have hC'_dist := forall_le_hammingDist_of_genQuboCost_le hdw hM
      (reducedCombRow_injective n w d) (hammingNorm_reducedCombRow hwn) hcost
    intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
      rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact absurd rfl huv
    · rcases Finset.mem_image.mp hv' with ⟨r, _, rfl⟩
      rw [hammingDist_comm]; exact dist_reducedCombRow_firstRowWord r
    · rcases Finset.mem_image.mp hu' with ⟨r, _, rfl⟩; exact dist_reducedCombRow_firstRowWord r
    · exact hC'_dist u hu' v hv' huv

private lemma exists_redVec_of_code {n w M d : ℕ} (hM : 1 ≤ M) (hwn : w ≤ n)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    ∃ x₀ : Fin (reducedCombNumVars n w d) → ZMod 2,
      (Finset.univ.filter fun r ↦ x₀ r ≠ 0).card = M - 1 ∧
        ∀ u ∈ (Finset.univ.filter fun r ↦ x₀ r ≠ 0).image (reducedCombRow n w d),
          ∀ v ∈ (Finset.univ.filter fun r ↦ x₀ r ≠ 0).image (reducedCombRow n w d),
            u ≠ v → d ≤ hammingDist u v := by
  obtain ⟨C, hC, hp₀_mem⟩ :=
    exists_isConstantWeightCode_mem_of_exists hM hex (hammingNorm_firstRowWord hwn)
  rcases (isConstantWeightCode_iff n w M d C).mp hC with ⟨hC_card, hC_wt, hC_dist⟩
  set C' := C.erase (firstRowWord n w)
  have hmem_range : ∀ c ∈ C',
      ∃ r : Fin (reducedCombNumVars n w d), reducedCombRow n w d r = c := by
    intro c hc
    obtain ⟨r₀, hr₀⟩ := exists_combRow_eq_of_hammingNorm_eq hwn (hC_wt c (Finset.mem_erase.mp hc).2)
    have hr₀_mem : r₀ ∈ reducedCombIndices n w d := by
      rw [mem_reducedCombIndices, hr₀]
      exact hC_dist c (Finset.mem_erase.mp hc).2 (firstRowWord n w) hp₀_mem
        (Finset.mem_erase.mp hc).1
    have hr₀_img : r₀ ∈ Finset.univ.image ((reducedCombIndices n w d).orderEmbOfFin rfl) := by
      simpa using hr₀_mem
    rcases Finset.mem_image.mp hr₀_img with ⟨r, _, rfl⟩; exact ⟨r, hr₀⟩
  obtain ⟨x₀, hx₀_card, hx₀_img⟩ := exists_indicator_of_subset_range hmem_range
  rw [Finset.card_erase_of_mem hp₀_mem, hC_card] at hx₀_card
  refine ⟨x₀, hx₀_card, ?_⟩
  rw [hx₀_img]; intro u hu v hv huv
  exact hC_dist u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2 huv

/-- **Reduced QUBO optimality guarantee**: if `1 ≤ d`, `d < 2 * w`, `2 ≤ M`, `w ≤ n`, and a code
satisfying condition $(n, w, M, d)$ exists, then every global minimizer `x*` of
`quboObjRed n w M d` selects `M - 1` rows and decodes to a code satisfying condition
$(n, w, M, d)$. -/
theorem isConstantWeightCode_of_minimizes_quboObjRed {n w M d : ℕ}
    (hd : 1 ≤ d) (hdw : d < 2 * w) (hM : 2 ≤ M) (hwn : w ≤ n)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀)
    {x : Fin (reducedCombNumVars n w d) → ZMod 2}
    (hmin : ∀ y : Fin (reducedCombNumVars n w d) → ZMod 2,
      quboObjRed n w M d x ≤ quboObjRed n w M d y) :
    (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 ∧
      IsConstantWeightCode n w M d (codeOfRedVec n w d x) := by
  obtain ⟨x₀, hx₀_card, hx₀_dist⟩ := exists_redVec_of_code (d := d) (by omega : 1 ≤ M) hwn hex
  have hx₀_pen : quboPenaltyRed n w M d x₀ = 0 := by
    rw [quboPenaltyRed_def]; exact (genQuboPenalty_eq_zero_iff (M - 1) x₀).mpr hx₀_card
  have hx₀_cost_dist : quboCostRed n w M d x₀ ≤
      (Nat.choose (M - 1) 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d := by
    have hdot : ∀ u ∈ (Finset.univ.filter fun r ↦ x₀ r ≠ 0).image (reducedCombRow n w d),
        ∀ v ∈ (Finset.univ.filter fun r ↦ x₀ r ≠ 0).image (reducedCombRow n w d), u ≠ v →
          (binaryDot u v : ℝ) ≤ ((w - (d + 1) / 2 : ℕ) : ℝ) := by
      intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨r₂, _, rfl⟩
      exact_mod_cast (le_hammingDist_iff_binaryDot_le (by omega : d ≤ 2 * w)
        (hammingNorm_reducedCombRow hwn r₁) (hammingNorm_reducedCombRow hwn r₂)).mp
        (hx₀_dist _ hu _ hv huv)
    have h := genQuboCost_le_of_forall_binaryDot_le (w := w) (M := M) (d := d)
      (reducedCombRow_injective n w d) x₀ (Nat.cast_nonneg _) hdot
    rwa [hx₀_card] at h
  have hM1_le_q1 : M - 1 ≤ reducedCombNumVars n w d := by
    rw [← hx₀_card]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin _)
  have hx₀_lt_coeff : quboObjRed n w M d x₀ < quboPenaltyCoeffRed n w M d := by
    rw [quboObjRed_def, hx₀_pen, mul_zero, add_zero, quboPenaltyCoeffRed_def]
    have hch : (Nat.choose (M - 1) 2 : ℝ) ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 hM1_le_q1
    have hpow : ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d ≤
        ((w - 1 : ℕ) : ℝ) ^ quboExp w M d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : w - (d + 1) / 2 ≤ w - 1)) _
    have hmul := mul_le_mul hch hpow (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    linarith
  have hρ_nn : 0 ≤ quboPenaltyCoeffRed n w M d := by rw [quboPenaltyCoeffRed_def]; positivity
  have hx_card : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 :=
    card_eq_of_genQuboObj_lt hρ_nn (le_refl _)
      (by rw [← quboObjRed_eq_gen]; exact lt_of_le_of_lt (hmin x₀) hx₀_lt_coeff)
  refine ⟨hx_card, ?_⟩
  have hx_pen : quboPenaltyRed n w M d x = 0 := by
    rw [quboPenaltyRed_def]; exact (genQuboPenalty_eq_zero_iff (M - 1) x).mpr hx_card
  have hx_le_x₀ : quboCostRed n w M d x ≤ quboCostRed n w M d x₀ := by
    have h := hmin x₀
    rwa [quboObjRed_def, quboObjRed_def, hx_pen, hx₀_pen, mul_zero, add_zero, add_zero] at h
  have hchoose_M : (Nat.choose (M - 1) 2 : ℝ) ≤ (Nat.choose M 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le M 1)
  have hmul_M := mul_le_mul_of_nonneg_right hchoose_M
    (pow_nonneg (Nat.cast_nonneg (w - (d + 1) / 2)) (quboExp w M d))
  exact isConstantWeightCode_codeOfRedVec_of_cost_le hd hdw hM hwn hx_card (by linarith)

/-- Upper bound $\overline{E}'_{\mathrm{max}}$ on the reduced QUBO objective. -/
noncomputable def quboMaxUpperBoundRed (n w M d : ℕ) : ℝ :=
  let q₁ := reducedCombNumVars n w d
  (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
    quboPenaltyCoeffRed n w M d *
      if 2 * (M - 1) < q₁ then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2

lemma quboMaxUpperBoundRed_def (n w M d : ℕ) : quboMaxUpperBoundRed n w M d =
    let q₁ := reducedCombNumVars n w d
    (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
      quboPenaltyCoeffRed n w M d *
        if 2 * (M - 1) < q₁ then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2 := by rfl

@[simp, grind =]
lemma quboMaxUpperBoundRed_apply (n w M d : ℕ) : quboMaxUpperBoundRed n w M d =
    let q₁ := reducedCombNumVars n w d
    (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
      quboPenaltyCoeffRed n w M d *
        if 2 * (M - 1) < q₁ then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2 := by rfl

/-- Number of objective qubits
$q_2' = \lceil \log_2(\overline{E}'_{\mathrm{max}}) \rceil + 1$ for the reduced QUBO. -/
noncomputable def quboBitsRed (n w M d : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (quboMaxUpperBoundRed n w M d)) + 1

lemma quboBitsRed_def (n w M d : ℕ) :
    quboBitsRed n w M d = Nat.ceil (Real.logb 2 (quboMaxUpperBoundRed n w M d)) + 1 := by rfl

@[simp, grind =]
lemma quboBitsRed_apply (n w M d : ℕ) :
    quboBitsRed n w M d = Nat.ceil (Real.logb 2 (quboMaxUpperBoundRed n w M d)) + 1 := by rfl

/-- Upper bound $E'(\mathbf{x}) \le \overline{E}'_{\mathrm{max}}$ on the reduced QUBO
objective. -/
theorem quboObjRed_le_maxUpperBound {n w M d : ℕ}
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjRed n w M d x ≤ quboMaxUpperBoundRed n w M d :=
  genQuboObj_le_max (reducedCombRow_injective n w d) (hammingNorm_reducedCombRow hwn) hq₁
    (by rw [quboPenaltyCoeffRed_def]; positivity) x

private lemma real_le_two_pow_ceil_logb {U : ℝ} (hU : 1 ≤ U) :
    U ≤ (2 : ℝ) ^ Nat.ceil (Real.logb 2 U) := by
  have hU_pos : 0 < U := by linarith
  calc U = (2 : ℝ) ^ Real.logb 2 U := (Real.rpow_logb (by norm_num) (by norm_num) hU_pos).symm
    _ ≤ (2 : ℝ) ^ (Nat.ceil (Real.logb 2 U) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = (2 : ℝ) ^ Nat.ceil (Real.logb 2 U) := Real.rpow_natCast 2 _

private lemma real_lt_two_pow_ceil_logb {U : ℝ} (hU : 1 ≤ U)
    (hpow : ∀ k : ℕ, U ≠ (2 : ℝ) ^ k) : U < (2 : ℝ) ^ Nat.ceil (Real.logb 2 U) := by
  rcases eq_or_lt_of_le (real_le_two_pow_ceil_logb hU) with heq | hlt
  · exact absurd heq (hpow (Nat.ceil (Real.logb 2 U)))
  · exact hlt

/-- Non-strict two's-complement bit-width bound $E'(\mathbf{x}) \le 2^{q_2' - 1}$ for the
reduced QUBO objective. -/
theorem quboObjRed_le_two_pow {n w M d : ℕ}
    (hU : 1 ≤ quboMaxUpperBoundRed n w M d)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjRed n w M d x ≤ (2 : ℝ) ^ (quboBitsRed n w M d - 1) := by
  rw [quboBitsRed_def, Nat.add_sub_cancel]
  exact (quboObjRed_le_maxUpperBound hq₁ hwn x).trans (real_le_two_pow_ceil_logb hU)

/-- Strict two's-complement bit-width bound $E'(\mathbf{x}) < 2^{q_2' - 1}$ when
$\overline{E}'_{\mathrm{max}}$ is not an exact power of $2$. -/
theorem quboObjRed_lt_two_pow {n w M d : ℕ}
    (hU : 1 ≤ quboMaxUpperBoundRed n w M d)
    (hpow : ∀ k : ℕ, quboMaxUpperBoundRed n w M d ≠ (2 : ℝ) ^ k)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjRed n w M d x < (2 : ℝ) ^ (quboBitsRed n w M d - 1) := by
  rw [quboBitsRed_def, Nat.add_sub_cancel]
  exact lt_of_le_of_lt (quboObjRed_le_maxUpperBound hq₁ hwn x)
    (real_lt_two_pow_ceil_logb hU hpow)

end ReducedQubo

/-! ### Section III-C-1: Initial Threshold and Fast QUBO Formulation -/

section FastQubo

/-- Upper bound $\overline{E}'_{\mathrm{min}} = \binom{M - 1}{2}(w - d/2)^l$ on the minimum
objective value. -/
noncomputable def objMinUpperBound (w M d : ℕ) : ℝ :=
  (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d

lemma objMinUpperBound_def (w M d : ℕ) : objMinUpperBound w M d =
    (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by rfl

@[simp, grind =] lemma objMinUpperBound_apply (w M d : ℕ) : objMinUpperBound w M d =
    (Nat.choose (M - 1) 2 : ℝ) * ((w : ℝ) - (d : ℝ) / 2) ^ quboExp w M d := by rfl

private lemma objMinUpperBound_nonneg {w M d : ℕ} (hdw : d ≤ 2 * w) :
    0 ≤ objMinUpperBound w M d := by
  rw [objMinUpperBound_def]
  have hsub : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have h : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  positivity

private lemma objMinUpperBound_eq_of_even {w M d : ℕ} (hdw : d ≤ 2 * w) (hdeven : Even d) :
    objMinUpperBound w M d =
      (Nat.choose (M - 1) 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d := by
  rw [objMinUpperBound_def]; congr 2
  rcases hdeven with ⟨m, rfl⟩
  have hdiv : (m + m + 1) / 2 = m := by omega
  rw [hdiv, Nat.cast_sub (by omega : m ≤ w)]; push_cast; ring

/-- Reduced penalty coefficient $\rho'' = \overline{E}'_{\mathrm{min}} + 1$ for the fast QUBO
formulation. -/
noncomputable def quboPenaltyCoeffFast (w M d : ℕ) : ℝ := objMinUpperBound w M d + 1

lemma quboPenaltyCoeffFast_def (w M d : ℕ) :
    quboPenaltyCoeffFast w M d = objMinUpperBound w M d + 1 := by rfl

@[simp, grind =] lemma quboPenaltyCoeffFast_apply (w M d : ℕ) :
    quboPenaltyCoeffFast w M d = objMinUpperBound w M d + 1 := by rfl

/-- Fast QUBO objective $E''(\mathbf{x}) = f'(\mathbf{x}) + \rho'' \cdot g'(\mathbf{x})$. -/
noncomputable def quboObjFast (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : ℝ :=
  quboCostRed n w M d x + quboPenaltyCoeffFast w M d * quboPenaltyRed n w M d x

lemma quboObjFast_def (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFast n w M d x =
      quboCostRed n w M d x + quboPenaltyCoeffFast w M d * quboPenaltyRed n w M d x := by rfl

@[simp, grind =] lemma quboObjFast_apply (n w M d : ℕ)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) : quboObjFast n w M d x =
    quboCostRed n w M d x + quboPenaltyCoeffFast w M d * quboPenaltyRed n w M d x := by rfl

private lemma quboObjFast_eq_gen (n w M d : ℕ) (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFast n w M d x = genQuboCost (reducedCombRow n w d) (quboExp w M d) x +
      quboPenaltyCoeffFast w M d * genQuboPenalty (M - 1) x := by rfl

private lemma exists_redVec_cost_le_objMinUpperBound {n w M d : ℕ}
    (hdw : d ≤ 2 * w) (hM : 1 ≤ M) (hwn : w ≤ n)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    ∃ x : Fin (reducedCombNumVars n w d) → ZMod 2,
      (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 ∧
        quboCostRed n w M d x ≤ objMinUpperBound w M d := by
  obtain ⟨x, hx_card, hx_dist⟩ := exists_redVec_of_code (d := d) hM hwn hex
  have hsub : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have h : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hdot : ∀ u ∈ (Finset.univ.filter fun r ↦ x r ≠ 0).image (reducedCombRow n w d),
      ∀ v ∈ (Finset.univ.filter fun r ↦ x r ≠ 0).image (reducedCombRow n w d), u ≠ v →
        (binaryDot u v : ℝ) ≤ (w : ℝ) - (d : ℝ) / 2 := by
    intro u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨r₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨r₂, _, rfl⟩
    exact (le_hammingDist_iff_binaryDot_le_real
      (hammingNorm_reducedCombRow hwn r₁) (hammingNorm_reducedCombRow hwn r₂)).mp
      (hx_dist _ hu _ hv huv)
  have hcost := genQuboCost_le_of_forall_binaryDot_le (w := w) (M := M) (d := d)
    (reducedCombRow_injective n w d) x hsub hdot
  rw [hx_card, ← objMinUpperBound_def] at hcost
  exact ⟨x, hx_card, hcost⟩

private lemma quboPenaltyRed_eq_zero_of_card {n w M d : ℕ}
    {x : Fin (reducedCombNumVars n w d) → ZMod 2}
    (hx : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1) :
    quboPenaltyRed n w M d x = 0 := by
  rw [quboPenaltyRed_def]; exact (genQuboPenalty_eq_zero_iff (M - 1) x).mpr hx

/-- **Minimum-value upper bound for $E'$**: if `d ≤ 2 * w`, `1 ≤ M`, `w ≤ n`, and a code
satisfying condition $(n, w, M, d)$ exists, then there exists `x` with
$E'(\mathbf{x}) \le \overline{E}'_{\mathrm{min}}$. -/
theorem exists_quboObjRed_le_objMinUpperBound {n w M d : ℕ}
    (hdw : d ≤ 2 * w) (hM : 1 ≤ M) (hwn : w ≤ n)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    ∃ x : Fin (reducedCombNumVars n w d) → ZMod 2,
      quboObjRed n w M d x ≤ objMinUpperBound w M d := by
  obtain ⟨x, hx_card, hcost⟩ := exists_redVec_cost_le_objMinUpperBound hdw hM hwn hex
  refine ⟨x, ?_⟩
  rw [quboObjRed_def, quboPenaltyRed_eq_zero_of_card hx_card, mul_zero, add_zero]
  exact hcost

/-- **Minimum-value upper bound for $E''$**: if `d ≤ 2 * w`, `1 ≤ M`, `w ≤ n`, and a code
satisfying condition $(n, w, M, d)$ exists, then there exists `x` with
$E''(\mathbf{x}) \le \overline{E}'_{\mathrm{min}}$. -/
theorem exists_quboObjFast_le_objMinUpperBound {n w M d : ℕ}
    (hdw : d ≤ 2 * w) (hM : 1 ≤ M) (hwn : w ≤ n)
    (hex : ∃ C₀ : Finset (Fin n → ZMod 2), IsConstantWeightCode n w M d C₀) :
    ∃ x : Fin (reducedCombNumVars n w d) → ZMod 2,
      quboObjFast n w M d x ≤ objMinUpperBound w M d := by
  obtain ⟨x, hx_card, hcost⟩ := exists_redVec_cost_le_objMinUpperBound hdw hM hwn hex
  refine ⟨x, ?_⟩
  rw [quboObjFast_def, quboPenaltyRed_eq_zero_of_card hx_card, mul_zero, add_zero]
  exact hcost

private lemma quboCostRed_le_of_lt_objMinUpperBound_add_one {n w M d : ℕ}
    (hdeven : Even d) (hdw : d ≤ 2 * w)
    {x : Fin (reducedCombNumVars n w d) → ZMod 2}
    (hlt : quboCostRed n w M d x < objMinUpperBound w M d + 1) :
    quboCostRed n w M d x ≤
      (Nat.choose M 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d := by
  have heq_ub := objMinUpperBound_eq_of_even (w := w) (M := M) (d := d) hdw hdeven
  have hnat_cost : quboCostRed n w M d x = ((∑ r : Fin (reducedCombNumVars n w d),
      ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
        binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') ^ quboExp w M d *
          (x r).val * (x r').val : ℕ) : ℝ) :=
    genQuboCost_eq_natCast (reducedCombRow n w d) (quboExp w M d) x
  set A : ℕ := ∑ r : Fin (reducedCombNumVars n w d),
    ∑ r' ∈ Finset.univ.filter (fun r' ↦ r < r'),
      binaryDot (reducedCombRow n w d r) (reducedCombRow n w d r') ^ quboExp w M d *
        (x r).val * (x r').val
  set B : ℕ := Nat.choose (M - 1) 2 * (w - (d + 1) / 2) ^ quboExp w M d
  have hB_cast : (B : ℝ) = objMinUpperBound w M d := by rw [heq_ub]; dsimp [B]; push_cast; rfl
  have hlt_nat : A < B + 1 := by
    exact_mod_cast (show (A : ℝ) < (B : ℝ) + 1 by rw [← hnat_cost, hB_cast]; exact hlt)
  have hle_ub : quboCostRed n w M d x ≤
      (Nat.choose (M - 1) 2 : ℝ) * ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d := by
    rw [← heq_ub, ← hB_cast, hnat_cost]; exact_mod_cast (by omega : A ≤ B)
  have hchoose_M : (Nat.choose (M - 1) 2 : ℝ) ≤ (Nat.choose M 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 (Nat.sub_le M 1)
  exact hle_ub.trans (mul_le_mul_of_nonneg_right hchoose_M (pow_nonneg (Nat.cast_nonneg _) _))

/-- **Threshold sufficiency for $E''$**: if `1 ≤ d`, `Even d`, `d < 2 * w`, `2 ≤ M`, `w ≤ n`, and
$E''(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$, then `x` selects `M - 1` rows and decodes
to a code satisfying condition $(n, w, M, d)$. -/
theorem isConstantWeightCode_of_quboObjFast_lt {n w M d : ℕ}
    (hd : 1 ≤ d) (hdeven : Even d) (hdw : d < 2 * w) (hM : 2 ≤ M) (hwn : w ≤ n)
    {x : Fin (reducedCombNumVars n w d) → ZMod 2}
    (hlt : quboObjFast n w M d x < objMinUpperBound w M d + 1) :
    (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 ∧
      IsConstantWeightCode n w M d (codeOfRedVec n w d x) := by
  have hρ_nn : 0 ≤ quboPenaltyCoeffFast w M d := by
    rw [quboPenaltyCoeffFast_def]
    linarith [objMinUpperBound_nonneg (w := w) (M := M) (by omega : d ≤ 2 * w)]
  have hx_card : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 :=
    card_eq_of_genQuboObj_lt hρ_nn (le_refl _) (by rw [← quboObjFast_eq_gen]; exact hlt)
  refine ⟨hx_card, ?_⟩
  rw [quboObjFast_def, quboPenaltyRed_eq_zero_of_card hx_card, mul_zero, add_zero] at hlt
  exact isConstantWeightCode_codeOfRedVec_of_cost_le hd hdw hM hwn hx_card
    (quboCostRed_le_of_lt_objMinUpperBound_add_one hdeven (by omega) hlt)

/-- **Threshold sufficiency for $E'$**: if `2 ≤ d`, `Even d`, `d < 2 * w`, `2 ≤ M`,
`M - 1 ≤ reducedCombNumVars n w d`, `w ≤ n`, and
$E'(\mathbf{x}) < \overline{E}'_{\mathrm{min}} + 1$, then `x` selects `M - 1` rows and decodes to
a code satisfying condition $(n, w, M, d)$. -/
theorem isConstantWeightCode_of_quboObjRed_lt {n w M d : ℕ}
    (hd : 2 ≤ d) (hdeven : Even d) (hdw : d < 2 * w) (hM : 2 ≤ M)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    {x : Fin (reducedCombNumVars n w d) → ZMod 2}
    (hlt : quboObjRed n w M d x < objMinUpperBound w M d + 1) :
    (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 ∧
      IsConstantWeightCode n w M d (codeOfRedVec n w d x) := by
  have hub_le_coeff : objMinUpperBound w M d + 1 ≤ quboPenaltyCoeffRed n w M d := by
    rw [objMinUpperBound_eq_of_even (w := w) (M := M) (by omega) hdeven, quboPenaltyCoeffRed_def]
    have hch : (Nat.choose (M - 1) 2 : ℝ) ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 hq₁
    have hpow : ((w - (d + 1) / 2 : ℕ) : ℝ) ^ quboExp w M d ≤
        ((w - 1 : ℕ) : ℝ) ^ quboExp w M d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast (by omega : w - (d + 1) / 2 ≤ w - 1)) _
    have hmul := mul_le_mul hch hpow (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    linarith
  have hρ_nn : 0 ≤ quboPenaltyCoeffRed n w M d := by rw [quboPenaltyCoeffRed_def]; positivity
  have hx_card : (Finset.univ.filter fun r ↦ x r ≠ 0).card = M - 1 :=
    card_eq_of_genQuboObj_lt hρ_nn hub_le_coeff (by rw [← quboObjRed_eq_gen]; exact hlt)
  refine ⟨hx_card, ?_⟩
  rw [quboObjRed_def, quboPenaltyRed_eq_zero_of_card hx_card, mul_zero, add_zero] at hlt
  exact isConstantWeightCode_codeOfRedVec_of_cost_le (by omega) hdw hM hwn hx_card
    (quboCostRed_le_of_lt_objMinUpperBound_add_one hdeven (by omega) hlt)

/-- Upper bound $\overline{E}''_{\mathrm{max}}$ on the fast QUBO objective. -/
noncomputable def quboMaxUpperBoundFast (n w M d : ℕ) : ℝ :=
  let q₁ := reducedCombNumVars n w d
  (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
    quboPenaltyCoeffFast w M d *
      if 2 * (M - 1) < q₁ then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2

lemma quboMaxUpperBoundFast_def (n w M d : ℕ) : quboMaxUpperBoundFast n w M d =
    let q₁ := reducedCombNumVars n w d
    (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
      quboPenaltyCoeffFast w M d *
        if 2 * (M - 1) < q₁ then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2 := by rfl

@[simp, grind =]
lemma quboMaxUpperBoundFast_apply (n w M d : ℕ) : quboMaxUpperBoundFast n w M d =
    let q₁ := reducedCombNumVars n w d
    (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d +
      quboPenaltyCoeffFast w M d *
        if 2 * (M - 1) < q₁ then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2 := by rfl

/-- Number of objective qubits
$q_2'' = \lceil \log_2(\overline{E}''_{\mathrm{max}}) \rceil + 1$ for the fast QUBO. -/
noncomputable def quboBitsFast (n w M d : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (quboMaxUpperBoundFast n w M d)) + 1

lemma quboBitsFast_def (n w M d : ℕ) :
    quboBitsFast n w M d = Nat.ceil (Real.logb 2 (quboMaxUpperBoundFast n w M d)) + 1 := by rfl

@[simp, grind =]
lemma quboBitsFast_apply (n w M d : ℕ) :
    quboBitsFast n w M d = Nat.ceil (Real.logb 2 (quboMaxUpperBoundFast n w M d)) + 1 := by rfl

/-- Upper bound $E''(\mathbf{x}) \le \overline{E}''_{\mathrm{max}}$ on the fast QUBO objective. -/
theorem quboObjFast_le_maxUpperBound {n w M d : ℕ} (hdw : d ≤ 2 * w)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFast n w M d x ≤ quboMaxUpperBoundFast n w M d :=
  genQuboObj_le_max (reducedCombRow_injective n w d) (hammingNorm_reducedCombRow hwn) hq₁
    (by rw [quboPenaltyCoeffFast_def]; linarith [objMinUpperBound_nonneg (w := w) (M := M) hdw]) x

/-- Non-strict two's-complement bit-width bound $E''(\mathbf{x}) \le 2^{q_2'' - 1}$ for the fast
QUBO objective. -/
theorem quboObjFast_le_two_pow {n w M d : ℕ}
    (hU : 1 ≤ quboMaxUpperBoundFast n w M d) (hdw : d ≤ 2 * w)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFast n w M d x ≤ (2 : ℝ) ^ (quboBitsFast n w M d - 1) := by
  rw [quboBitsFast_def, Nat.add_sub_cancel]
  exact (quboObjFast_le_maxUpperBound hdw hq₁ hwn x).trans (real_le_two_pow_ceil_logb hU)

/-- Strict two's-complement bit-width bound $E''(\mathbf{x}) < 2^{q_2'' - 1}$ when
$\overline{E}''_{\mathrm{max}}$ is not an exact power of $2$. -/
theorem quboObjFast_lt_two_pow {n w M d : ℕ}
    (hU : 1 ≤ quboMaxUpperBoundFast n w M d)
    (hpow : ∀ k : ℕ, quboMaxUpperBoundFast n w M d ≠ (2 : ℝ) ^ k)
    (hdw : d ≤ 2 * w) (hq₁ : M - 1 ≤ reducedCombNumVars n w d) (hwn : w ≤ n)
    (x : Fin (reducedCombNumVars n w d) → ZMod 2) :
    quboObjFast n w M d x < (2 : ℝ) ^ (quboBitsFast n w M d - 1) := by
  rw [quboBitsFast_def, Nat.add_sub_cancel]
  exact lt_of_le_of_lt (quboObjFast_le_maxUpperBound hdw hq₁ hwn x)
    (real_lt_two_pow_ceil_logb hU hpow)

private lemma quboPenaltyCoeffFast_le_red {n w M d : ℕ} (hd : 2 ≤ d) (hdw : d ≤ 2 * w)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) :
    quboPenaltyCoeffFast w M d ≤ quboPenaltyCoeffRed n w M d := by
  rw [quboPenaltyCoeffFast_def, objMinUpperBound_def, quboPenaltyCoeffRed_def]
  have hsub_nn : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
    have h : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
    linarith
  have hbase_le : (w : ℝ) - (d : ℝ) / 2 ≤ ((w - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ w)]; have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    push_cast; linarith
  have hch : (Nat.choose (M - 1) 2 : ℝ) ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hq₁
  have hmul := mul_le_mul hch (pow_le_pow_left₀ hsub_nn hbase_le (quboExp w M d))
    (pow_nonneg hsub_nn _) (Nat.cast_nonneg _)
  linarith

/-- Strict penalty coefficient reduction $\rho'' < \rho'$ whenever `2 < d`, `d ≤ 2 * w`, `1 ≤ M`,
and `M < reducedCombNumVars n w d`. -/
theorem quboPenaltyCoeffFast_lt_red {n w M d : ℕ} (hd : 2 < d) (hdw : d ≤ 2 * w)
    (hM : 1 ≤ M) (hq₁ : M < reducedCombNumVars n w d) :
    quboPenaltyCoeffFast w M d < quboPenaltyCoeffRed n w M d := by
  rw [quboPenaltyCoeffFast_def, objMinUpperBound_def, quboPenaltyCoeffRed_def]
  have hw1_ge_1 : (1 : ℝ) ≤ ((w - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ w - 1)
  rcases le_or_gt M 2 with hM2 | hM3
  · have hch0 : Nat.choose (M - 1) 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hpos : 1 ≤ Nat.choose (reducedCombNumVars n w d) 2 := Nat.choose_pos (by omega)
    have hch1 : (1 : ℝ) ≤ (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) := by exact_mod_cast hpos
    have hpow1 : (1 : ℝ) ≤ ((w - 1 : ℕ) : ℝ) ^ quboExp w M d := one_le_pow₀ hw1_ge_1
    rw [hch0, Nat.cast_zero, zero_mul]; nlinarith
  · have hsub_nn : 0 ≤ (w : ℝ) - (d : ℝ) / 2 := by
      have h : (d : ℝ) ≤ 2 * (w : ℝ) := by exact_mod_cast hdw
      linarith
    have hbase_lt : (w : ℝ) - (d : ℝ) / 2 < ((w - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ w)]; have hd' : (2 : ℝ) < (d : ℝ) := by exact_mod_cast hd
      push_cast; linarith
    have hl_pos : quboExp w M d ≠ 0 := by
      rcases eq_or_lt_of_le hdw with rfl | hdw_lt
      · rw [quboExp_def]; simp
      · exact Nat.pos_iff_ne_zero.mp (one_le_quboExp (by omega) hdw_lt)
    have hpow_lt := pow_lt_pow_left₀ hbase_lt hsub_nn hl_pos
    have hch_pos : (0 : ℝ) < (Nat.choose (M - 1) 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ M - 1)
    have hch_le : (Nat.choose (M - 1) 2 : ℝ) ≤
        (Nat.choose (reducedCombNumVars n w d) 2 : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.le_trans (Nat.sub_le M 1) hq₁.le)
    have h1 := mul_lt_mul_of_pos_left hpow_lt hch_pos
    have h2 := mul_le_mul_of_nonneg_right hch_le
      (pow_nonneg (Nat.cast_nonneg (w - 1)) (quboExp w M d))
    linarith

/-- **Qubit-count reduction logarithmic lower bound**: relates the objective-qubit savings
$q_2' - q_2''$ to the penalty ratio $\rho'' / \rho'$. -/
theorem qubit_reduction_log_bound {n w M d : ℕ}
    (hU : 1 ≤ quboMaxUpperBoundFast n w M d) (hd : 2 ≤ d) (hdw : d ≤ 2 * w)
    (hq₁ : M - 1 ≤ reducedCombNumVars n w d) :
    let q₁ := reducedCombNumVars n w d
    let gBar : ℝ := if 2 * (M - 1) < q₁
      then ((q₁ - (M - 1) : ℕ) : ℝ) ^ 2 else ((M - 1 : ℕ) : ℝ) ^ 2
    Real.logb 2 ((1 + gBar) /
      (1 + (quboPenaltyCoeffFast w M d / quboPenaltyCoeffRed n w M d) * gBar)) - 2 <
      (quboBitsRed n w M d : ℝ) - (quboBitsFast n w M d : ℝ) := by
  intro q₁ gBar
  set fBar : ℝ := (Nat.choose q₁ 2 : ℝ) * ((w - 1 : ℕ) : ℝ) ^ quboExp w M d
  set ρ' : ℝ := quboPenaltyCoeffRed n w M d
  set ρ'' : ℝ := quboPenaltyCoeffFast w M d
  set U' : ℝ := quboMaxUpperBoundRed n w M d
  set U'' : ℝ := quboMaxUpperBoundFast n w M d
  have hρ'_eq : ρ' = fBar + 1 := rfl
  have hρ'_pos : 0 < ρ' := by rw [hρ'_eq]; positivity
  have hρ''_le : ρ'' ≤ ρ' := quboPenaltyCoeffFast_le_red hd hdw hq₁
  have hgBar_nn : 0 ≤ gBar := by dsimp [gBar]; split_ifs <;> positivity
  have hU''_le_U' : U'' ≤ U' :=
    add_le_add_right (mul_le_mul_of_nonneg_right hρ''_le hgBar_nn) fBar
  have hU''_pos : 0 < U'' := by linarith
  have hU'_pos : 0 < U' := by linarith
  have hratio_eq : (1 + gBar) / (1 + (ρ'' / ρ') * gBar) = (U' + 1) / (U'' + 1) := by
    have hne : ρ' ≠ 0 := ne_of_gt hρ'_pos
    have h1 : ρ' * (1 + gBar) = U' + 1 := by
      change ρ' * (1 + gBar) = fBar + ρ' * gBar + 1; rw [hρ'_eq]; ring
    have h2 : ρ' * (1 + (ρ'' / ρ') * gBar) = U'' + 1 := by
      change ρ' * (1 + (ρ'' / ρ') * gBar) = fBar + ρ'' * gBar + 1
      field_simp [hne]; rw [hρ'_eq]; ring
    rw [← mul_div_mul_left (1 + gBar) (1 + (ρ'' / ρ') * gBar) hne, h1, h2]
  have hratio_le : (U' + 1) / (U'' + 1) ≤ U' / U'' := by
    rw [div_le_div_iff₀ (by linarith) hU''_pos]; nlinarith
  have hlog_le : Real.logb 2 ((U' + 1) / (U'' + 1)) ≤ Real.logb 2 (U' / U'') :=
    (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr hratio_le
  have hlog_div : Real.logb 2 (U' / U'') = Real.logb 2 U' - Real.logb 2 U'' :=
    Real.logb_div (ne_of_gt hU'_pos) (ne_of_gt hU''_pos)
  have hceil' : Real.logb 2 U' ≤ (Nat.ceil (Real.logb 2 U') : ℝ) := Nat.le_ceil _
  have hceil'' : (Nat.ceil (Real.logb 2 U'') : ℝ) < Real.logb 2 U'' + 1 :=
    Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) hU)
  have hbits_eq : (quboBitsRed n w M d : ℝ) - (quboBitsFast n w M d : ℝ) =
      (Nat.ceil (Real.logb 2 U') : ℝ) - (Nat.ceil (Real.logb 2 U'') : ℝ) := by
    rw [quboBitsRed_def, quboBitsFast_def]; push_cast; ring
  rw [hratio_eq, hbits_eq]; linarith

end FastQubo

/-! ### Section IV: Search-Space Comparisons and Eq. (39) Counterexample -/

section SearchSpaceAndErrata

/-- **Search-space size reduction**: for `1 ≤ d`, `w ≤ n`, and `1 ≤ M`, the reduced search-space
cardinality $\binom{q_1}{M - 1}$ is at most the full search-space cardinality
$\binom{\binom{n}{w}}{M}$. -/
theorem choose_reduced_le_choose_full {n w M d : ℕ} (hd : 1 ≤ d) (hwn : w ≤ n) (hM : 1 ≤ M) :
    Nat.choose (reducedCombNumVars n w d) (M - 1) ≤ Nat.choose (Nat.choose n w) M := by
  have hp₀_not_mem : firstCombRow n w hwn ∉ reducedCombIndices n w d := by
    rw [mem_reducedCombIndices, combRow_zero hwn, firstRowWord_def, hammingDist_self]; omega
  have hsub : reducedCombIndices n w d ⊆ Finset.univ.erase (firstCombRow n w hwn) :=
    fun r hr ↦ Finset.mem_erase.mpr ⟨fun h ↦ hp₀_not_mem (h ▸ hr), Finset.mem_univ r⟩
  have hq₁_le : reducedCombNumVars n w d ≤ Nat.choose n w - 1 := by
    rw [reducedCombNumVars_def]
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.choose_pos hwn))
  rw [Nat.succ_sub_one, hN, Nat.choose_succ_succ]
  have hle1 : Nat.choose (reducedCombNumVars n w d) k ≤ Nat.choose N k :=
    Nat.choose_le_choose k (by omega)
  omega

/-- **Exponential search-space expansion**: for `1 ≤ q₁` and any `k : ℕ`,
$\binom{q_1}{k} < 2^{q_1}$. -/
theorem choose_lt_two_pow {q₁ : ℕ} (hq₁ : 1 ≤ q₁) (k : ℕ) :
    Nat.choose q₁ k < 2 ^ q₁ := by
  rcases lt_or_ge q₁ k with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk]; exact Nat.two_pow_pos q₁
  · let k' : ℕ := if k = 0 then 1 else 0
    have hkk' : k ≠ k' := by dsimp [k']; split_ifs with h0 <;> simp [h0]
    have hk'_le : k' ≤ q₁ := by dsimp [k']; split_ifs <;> [exact hq₁; exact Nat.zero_le _]
    have hsub : ({k, k'} : Finset ℕ) ⊆ Finset.range (q₁ + 1) := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
      · rw [Finset.mem_singleton.mp hm']; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk'_le)
    have hsum_le : ∑ m ∈ ({k, k'} : Finset ℕ), Nat.choose q₁ m ≤
        ∑ m ∈ Finset.range (q₁ + 1), Nat.choose q₁ m :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair hkk', Nat.sum_range_choose] at hsum_le
    have hk'_pos : 1 ≤ Nat.choose q₁ k' := by
      dsimp [k']; split_ifs
      · rw [Nat.choose_one_right]; exact hq₁
      · rw [Nat.choose_zero_right]
    omega

/-- **Logarithmic exponent upper-bound counterexample**: the bound
$l \le \lfloor \frac{1}{2} \log \binom{M}{2} + 1 \rfloor$ fails at `(w, d, M) = (2, 2, 3)` and at
`(w, d, M) = (3, 4, 7)` (where $w \ne 2d$ and $d < 2w$ hold). -/
theorem erratum_eq_l_upper_counterexample :
    Nat.floor (Real.log (Nat.choose 3 2 : ℝ) / 2 + 1) < quboExp 2 3 2 ∧
      Nat.floor (Real.log (Nat.choose 7 2 : ℝ) / 2 + 1) < quboExp 3 7 4 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have hch3 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num [Nat.choose_two_right]
    have harg3 : 1 + 2 / (2 * ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) = 2 := by norm_num
    have hfl_le : Nat.floor (Real.log (Nat.choose 3 2 : ℝ) / 2 + 1) ≤ 1 := by
      rw [hch3]
      have hlt2 : Real.log 3 / 2 + 1 < ((1 + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Real.log_three_lt_d9]
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr hlt2)
    have hexp_ge : 2 ≤ quboExp 2 3 2 := by
      rw [quboExp_def, hch3, harg3]
      have hdiv : 1 < Real.log 3 / Real.log 2 :=
        (one_lt_div hlog2_pos).mpr (Real.log_lt_log (by norm_num) (by norm_num))
      exact Nat.le_floor (by push_cast; linarith)
    omega
  · have hch7 : (Nat.choose 7 2 : ℝ) = 21 := by norm_num [Nat.choose_two_right]
    have harg7 : 1 + 2 / (2 * ((3 : ℕ) : ℝ) - ((4 : ℕ) : ℝ)) = 2 := by norm_num
    have hlog21_lt : Real.log 21 < 3.3 := by
      have h1 : Real.log 21 < (3 : ℝ) * Real.log 3 := by
        simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (21 : ℝ) < 3 ^ 3)
      linarith [Real.log_three_lt_d9]
    have hfl_le : Nat.floor (Real.log (Nat.choose 7 2 : ℝ) / 2 + 1) ≤ 2 := by
      rw [hch7]
      have hlt3 : Real.log 21 / 2 + 1 < ((2 + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt' (by omega)).mpr hlt3)
    have hexp_ge : 3 ≤ quboExp 3 7 4 := by
      rw [quboExp_def, hch7, harg7]
      have h1 : (2 : ℝ) * Real.log 2 < Real.log 21 := by
        simpa [Real.log_pow] using Real.log_lt_log (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 21)
      have hdiv : 2 < Real.log 21 / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr h1
      exact Nat.le_floor (by push_cast; linarith)
    omega

end SearchSpaceAndErrata

end Papers.arxiv_2211_04637
