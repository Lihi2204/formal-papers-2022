module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Mandelshtam, "On fractal patterns in
   Ulam words", arXiv:2211.14229, https://arxiv.org/abs/2211.14229v2, DOI:
   https://doi.org/10.1016/j.aam.2025.102954. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14229.DyadicTiles

import PaperLib.Data.Nat.Popcount
import Mathlib.Tactic

/-!
# Tensor Product Decomposition, Block Parts, and Quadrant Containment

Formalization of the caveman tensor product decompositions (`\label{inside}` /
`\label{adding-to-right}`, `\label{outside}` / `\label{adding-to-left}`), the four-part partition
of the periodic block, the parts of powers of two, and the quadrant containment relations from
`arXiv:2211.14229` (`namespace
Papers.arxiv_2211_14229`).

## Main declarations

* **Right-extension recurrences (`\label{inside}` / `\label{adding-to-right}`)**:
  `culam_two_pow_mul_of_pos`, `culam_two_pow_mul_add_one_of_pos`, `adding_to_right_even`,
  `adding_to_right_odd`, `culam_two_pow_mul_eq_tensor`, `culam_two_pow_mul_add_one_eq_tensor`,
  `not_culam_two_pow_mul_add_one_at_zero`.
* **Four parts & power-of-two blocks**: `culamPart`, `culamPart_def`, `culamPart_zero`,
  `culamPart_one`, `culamPart_two`, `culamPart_three`, `structure_of_power_two_even`,
  `structure_of_power_two_odd`, `not_culamPart_three_two_pow_succ_at_zero`.
* **Quadrant containment**:
  `culamCount_part_one_eq_two`, `culamPart_one_eq_two`, `cavemanBlockSMul_two_culamPart_three_le`,
  `culamPart_zero_eq_smul_two`, `four_parts_containment`.
* **Left-extension recurrences (`\label{outside}` / `\label{adding-to-left}`)**:
  `adding_to_left`, `adding_to_left_blockTensor`.
* **Witnesses**: `adding_to_right_five_witness`, `culam_twenty_seven_parts_witness`,
  `adding_to_left_273_witness`.

## Source correspondence

* `introduction.tex`: `\label{inside}`,
  Figure `\label{fig:double-ended-hierarchy}` (`273 = 256 + 17`).
* `main-thm.tex`: `\label{adding-to-right}`, Figure `\label{four-parts}` (`y = 27`),
  `\label{four-parts-containment}`.

## Formalization notes

* In `main-thm.tex:129`, the statement
  allows `d` to be any nonnegative integer, contradicting the definition of `E₁[d], E₂[d], O₁[d],
  O₂[d]` for positive `d` (`main-thm.tex:74`), and the `2 ^ d * y + 1` identity fails at `d = 0,
  y = 1, x = 1, z = 1` (`not_culam_two_pow_mul_add_one_at_zero`). Accordingly, `adding_to_right_*`
  requires `0 < d`.
* In `main-thm.tex:222`, the
  `2 ^ k + 1` identities require `0 < k` (which follows from the standing assumptions `2 ^ k ≤ y <
  2 ^ (k + 1)` and `0 < d`; at `k = 0`, `culamPart 3 2 0 (0, 0) = 2 ≠ 0 = tileO₁ 0 (0, 0)`,
  see `not_culamPart_three_two_pow_succ_at_zero`).
-/

public section

namespace Papers.arxiv_2211_14229

/-! ### Bitwise splitting and caveman arithmetic helpers -/

private theorem land_two_pow_decomp_iff (d x a : ℕ) :
    x &&& a = 0 ↔ (x / 2 ^ d) &&& (a / 2 ^ d) = 0 ∧ (x % 2 ^ d) &&& (a % 2 ^ d) = 0 := by
  rw [Nat.eq_iff_testBit_eq, Nat.eq_iff_testBit_eq, Nat.eq_iff_testBit_eq]
  simp only [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow]
  constructor
  · intro h; constructor <;> intro i
    · simpa [Bool.and_eq_false_iff] using h (i + d)
    · by_cases hi : i < d <;> simp [hi, h i]
  · rintro ⟨hhi, hlo⟩ i
    by_cases hi : i < d
    · simpa [hi] using hlo i
    · have := hhi (i - d)
      rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hi)] at this

private theorem land_mod_two_pow_right {m x a : ℕ} (h : x &&& a = 0) :
    x &&& (a % 2 ^ m) = 0 := by
  rw [Nat.eq_iff_testBit_eq]; intro i
  have hi := congrArg (·.testBit i) h
  simp only [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_mod_two_pow] at hi ⊢
  by_cases hm : i < m <;> simp [hm, hi]

private theorem land_mod_two_pow_left_of_lt {m a b : ℕ} (hb : b < 2 ^ m) :
    (a % 2 ^ m) &&& b = a &&& b := by
  rw [Nat.eq_iff_testBit_eq]; intro i
  rw [Nat.testBit_land, Nat.testBit_land]
  by_cases hi : i < m
  · simp [Nat.testBit_mod_two_pow, hi]
  · have hbf : b.testBit i = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide)
        (Nat.le_of_not_lt hi)))
    simp [hbf]

private theorem land_add_two_pow_left_of_lt {m u v : ℕ} (hv : v < 2 ^ m) :
    (2 ^ m + u) &&& v = u &&& v := by
  rw [← land_mod_two_pow_left_of_lt hv, Nat.add_mod_left, land_mod_two_pow_left_of_lt hv]

private theorem land_add_two_pow_right_of_lt {m u v : ℕ} (hu : u < 2 ^ m) :
    u &&& (2 ^ m + v) = u &&& v := by
  rw [Nat.land_comm, land_add_two_pow_left_of_lt hu, Nat.land_comm]

private theorem testBit_ge_false_of_lt_two_pow {n m j : ℕ} (hn : n < 2 ^ m) (hj : m ≤ j) :
    n.testBit j = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hj))

private theorem testBit_eq_true_of_pow_le_lt {n k : ℕ}
    (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) : n.testBit k = true := by
  have hk2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
  have hdiv : n / 2 ^ k = 1 := by
    have h1 : 1 ≤ n / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by simpa)
    have h2 : n / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (by omega)
    omega
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide

private theorem lt_two_pow_of_add_two_pow_land_eq_zero {k x a : ℕ}
    (hx : x < 2 ^ k) (ha : a < 2 ^ (k + 1)) (h : (2 ^ k + x) &&& a = 0) : a < 2 ^ k := by
  by_contra hge
  have hx2 : 2 ^ k + x < 2 ^ (k + 1) := by rw [pow_succ']; omega
  have h1 : (2 ^ k + x).testBit k = true := testBit_eq_true_of_pow_le_lt (Nat.le_add_right _ _) hx2
  have h2 : a.testBit k = true := testBit_eq_true_of_pow_le_lt (Nat.le_of_not_lt hge) ha
  have h0 := congrArg (·.testBit k) h
  rw [Nat.testBit_land, h1, h2, Nat.zero_testBit] at h0; cases h0

private theorem min_mul_two (A B : ℕ) : min (A * B) 2 = min (min A 2 * min B 2) 2 := by
  rcases show A = 0 ∨ A = 1 ∨ 2 ≤ A by omega with rfl | rfl | hA <;>
    rcases show B = 0 ∨ B = 1 ∨ 2 ≤ B by omega with rfl | rfl | hB
  all_goals try simp
  have hmul : 4 ≤ A * B := Nat.mul_le_mul hA hB
  rw [Nat.min_eq_right hA, Nat.min_eq_right hB]
  exact Nat.min_eq_right (by omega)

private theorem min_add_two (u v : ℕ) : min (u + v) 2 = min (min u 2 + min v 2) 2 := by omega

private theorem min_two_mul_add (A B C D : ℕ) :
    min (A * B + C * D) 2 =
      (cavemanAdd (cavemanMul ⟨min A 2, by omega⟩ ⟨min B 2, by omega⟩)
        (cavemanMul ⟨min C 2, by omega⟩ ⟨min D 2, by omega⟩)).val := by
  rw [cavemanAdd_val, cavemanMul_val, cavemanMul_val]
  dsimp only
  have h1 := min_mul_two A B
  have h2 := min_mul_two C D
  omega

private theorem fin3_adding_to_left_aux :
    ∀ a b c0 cs : Fin 3, (cs ≠ 0 → c0 ≠ 0) → (b ≠ 0 → a ≠ 0 ∨ b = 2) →
      min (min (b.val * c0.val) 2 + min (a.val * cs.val) 2) 2 =
        min (min (a.val * cs.val) 2 + min (b.val * min (c0.val + cs.val) 2) 2) 2 := by
  decide

private theorem min_two_adding_to_left (A B C0 CS : ℕ)
    (hCS : CS ≠ 0 → C0 ≠ 0) (hBA : B ≠ 0 → A ≠ 0 ∨ 2 ≤ B) :
    min (B * C0 + A * CS) 2 =
      (cavemanAdd
        (cavemanMul ⟨min A 2, by omega⟩ ⟨min CS 2, by omega⟩)
        (cavemanMul ⟨min B 2, by omega⟩ ⟨min (C0 + CS) 2, by omega⟩)).val := by
  rw [cavemanAdd_val, cavemanMul_val, cavemanMul_val]
  dsimp only
  have h1 := min_mul_two A CS
  have h3 := min_mul_two B C0
  have haux := fin3_adding_to_left_aux ⟨min A 2, by omega⟩ ⟨min B 2, by omega⟩
    ⟨min C0 2, by omega⟩ ⟨min CS 2, by omega⟩
    (fun h h0 ↦ by
      have hc0 : C0 = 0 := by have := congrArg Fin.val h0; dsimp at this; omega
      have hcs : CS = 0 := by by_contra hne; exact absurd hc0 (hCS hne)
      apply h; apply Fin.ext; dsimp; omega)
    (fun h ↦ by
      rcases hBA (by intro hb0; apply h; apply Fin.ext; simp [hb0]) with ha | hb
      · left; intro ha0; apply ha; have := congrArg Fin.val ha0; dsimp at this; omega
      · right; apply Fin.ext; dsimp; omega)
  dsimp only at haux
  rw [min_add_two (B * C0) (A * CS), h3, h1, min_add_two C0 CS]
  exact haux

/-! ### Right-extension recurrences (`\label{inside}` / `\label{adding-to-right}`) -/

/-- Cardinality recurrence for `culamCount (2 ^ d * y)` when `0 < d` and `0 < y`. -/
theorem culamCount_two_pow_mul_of_pos {d y : ℕ} (_hd : 0 < d) (hy : 0 < y) (x z : ℕ) :
    culamCount (2 ^ d * y) x z =
      culamCount (y - 1) (x / 2 ^ d) (z / 2 ^ d) *
        ((oneOneSplits (x % 2 ^ d) (2 ^ d) (z % 2 ^ d)).filter
          fun a ↦ 0 < a ∧ a < 2 ^ d).card +
      culamCount y (x / 2 ^ d) (z / 2 ^ d) := by
  let P := 2 ^ d
  have hP : 0 < P := Nat.two_pow_pos d
  let S := oneOneSplits x (P * y) z
  let S₀ := S.filter fun a ↦ a % P = 0
  let S₁ := S.filter fun a ↦ ¬ a % P = 0
  have hpart : S.card = S₁.card + S₀.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (· % P = 0), Nat.add_comm]
  have hS₀ : S₀.card = culamCount y (x / P) (z / P) := by
    rw [culamCount_def]
    refine Finset.card_nbij' (fun a ↦ a / P) (fun a' ↦ P * a') ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S₀, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha ⊢
      obtain ⟨⟨hle, hx, hz⟩, hmod⟩ := ha
      rw [land_two_pow_decomp_iff d] at hx hz
      have hsub : (P * y - a) / P = y - a / P := by
        have hdm : a = P * (a / P) := by have := Nat.div_add_mod a P; omega
        have hsub' : P * y - P * (a / P) = P * (y - a / P) := (Nat.mul_sub_left_distrib _ _ _).symm
        conv_lhs => rw [hdm, hsub', Nat.mul_div_right _ hP]
      exact ⟨Nat.div_le_of_le_mul hle, hx.1, hsub ▸ hz.1⟩
    · intro a' ha'
      simp only [S₀, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha' ⊢
      refine ⟨⟨Nat.mul_le_mul_left P ha'.1, ?_, ?_⟩, Nat.mul_mod_right P a'⟩
      · rw [land_two_pow_decomp_iff d, Nat.mul_div_right _ hP, Nat.mul_mod_right]
        exact ⟨ha'.2.1, by simp⟩
      · rw [← Nat.mul_sub_left_distrib, land_two_pow_decomp_iff d,
          Nat.mul_div_right _ hP, Nat.mul_mod_right]
        exact ⟨ha'.2.2, by simp⟩
    · intro a ha
      simp only [S₀, Finset.mem_coe, Finset.mem_filter] at ha
      dsimp only; have := Nat.div_add_mod a P; omega
    · intro a' _; dsimp only; exact Nat.mul_div_right a' hP
  have hS₁ : S₁.card = culamCount (y - 1) (x / P) (z / P) *
      ((oneOneSplits (x % P) P (z % P)).filter fun a'' ↦ 0 < a'' ∧ a'' < P).card := by
    rw [culamCount_def, ← Finset.card_product]
    refine Finset.card_nbij' (fun a ↦ (a / P, a % P)) (fun q ↦ P * q.1 + q.2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        mem_oneOneSplits_iff] at ha ⊢
      obtain ⟨⟨hle, hx, hz⟩, hmod⟩ := ha
      have hdiv : a / P ≤ y - 1 := by
        by_contra hge
        have h1 : P * y ≤ P * (a / P) := Nat.mul_le_mul_left P (by omega)
        have hdm := Nat.div_add_mod a P
        have : 0 < a % P := Nat.pos_of_ne_zero hmod
        omega
      rw [land_two_pow_decomp_iff d] at hx hz
      have hmod_lt : a % P < P := Nat.mod_lt a hP
      have hPy : P * (y - 1 - a / P) + P * (a / P) + P = P * y := by
        rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
      have hdm : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
      have heq : P * y - a = P * (y - 1 - a / P) + (P - a % P) := by omega
      have hb_div : (P * y - a) / P = y - 1 - a / P := by
        rw [heq, Nat.mul_add_div hP, Nat.div_eq_of_lt (by omega : P - a % P < P), Nat.add_zero]
      have hb_mod : (P * y - a) % P = P - a % P := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : P - a % P < P)]
      rw [hb_div] at hz; rw [hb_mod] at hz
      exact ⟨⟨hdiv, hx.1, hz.1⟩, ⟨⟨hmod_lt.le, hx.2, hz.2⟩, Nat.pos_of_ne_zero hmod, hmod_lt⟩⟩
    · rintro ⟨a', a''⟩ hq
      simp only [S₁, S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        mem_oneOneSplits_iff] at hq ⊢
      obtain ⟨⟨ha'_le, hx', hz'⟩, ⟨⟨_, hx'', hz''⟩, ha''0, ha''lt⟩⟩ := hq
      have hdiv : (P * a' + a'') / P = a' := by
        rw [Nat.mul_add_div hP, Nat.div_eq_of_lt ha''lt, Nat.add_zero]
      have hmod : (P * a' + a'') % P = a'' := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha''lt]
      have hle : P * a' + a'' ≤ P * y := by
        have : P * a' + P ≤ P * y := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left P (by omega)
        omega
      have hPy : P * (y - 1 - a') + P * a' + P = P * y := by
        rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
      have hb_eq : P * y - (P * a' + a'') = P * (y - 1 - a') + (P - a'') := by omega
      refine ⟨⟨hle, ?_, ?_⟩, by rw [hmod]; omega⟩
      · rw [land_two_pow_decomp_iff d, hdiv, hmod]; exact ⟨hx', hx''⟩
      · rw [hb_eq, land_two_pow_decomp_iff d, Nat.mul_add_div hP,
          Nat.div_eq_of_lt (by omega : P - a'' < P), Nat.add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : P - a'' < P)]
        exact ⟨hz', hz''⟩
    · intro a _; dsimp only; exact Nat.div_add_mod a P
    · rintro ⟨a', a''⟩ hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hq
      ext <;> dsimp only
      · rw [Nat.mul_add_div hP, Nat.div_eq_of_lt hq.2.2.2, Nat.add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq.2.2.2]
  rw [culamCount_def, hpart, hS₀, hS₁]

/-- Cardinality recurrence for `culamCount (2 ^ d * y + 1)` when `0 < d` and `0 < y`. -/
theorem culamCount_two_pow_mul_add_one_of_pos {d y : ℕ} (hd : 0 < d) (hy : 0 < y) (x z : ℕ) :
    culamCount (2 ^ d * y + 1) x z =
      culamCount (y - 1) (x / 2 ^ d) (z / 2 ^ d) *
        ((oneOneSplits (x % 2 ^ d) (2 ^ d + 1) (z % 2 ^ d)).filter
          fun a ↦ 1 < a ∧ a < 2 ^ d).card +
      culamCount y (x / 2 ^ d) (z / 2 ^ d) *
        ((if (x % 2 ^ d + z % 2 ^ d) % 2 = 0 then
            if (x % 2 ^ d) % 2 = 1 then 0 else 2
          else 1)) := by
  let P := 2 ^ d
  have hP : 2 ≤ P := Nat.one_lt_pow (by omega) (by decide)
  have hP_pos : 0 < P := by omega
  have hP_even : P % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
    dsimp [P]; rw [pow_succ']; omega
  let S := oneOneSplits x (P * y + 1) z
  let S₀ := S.filter fun a ↦ a % P = 0
  let S₁ := S.filter fun a ↦ a % P = 1
  let S₂ := S.filter fun a ↦ 1 < a % P
  have h01 : S₀.card + S₁.card + S₂.card = S.card := by
    have hsplit1 := Finset.card_filter_add_card_filter_not (s := S) (fun a ↦ a % P ≤ 1)
    have hle : S.filter (fun a ↦ a % P ≤ 1) = S₀ ∪ S₁ := by
      ext a; simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      by_cases ha : a ∈ S
      · simp only [ha, true_and]; omega
      · simp [ha]
    have hdisj : Disjoint S₀ S₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
    have hgt : S.filter (fun a ↦ ¬ a % P ≤ 1) = S₂ := by
      ext a; simp only [S₂, Finset.mem_filter]
      by_cases ha : a ∈ S
      · simp only [ha, true_and]; omega
      · simp [ha]
    rw [hle, Finset.card_union_of_disjoint hdisj, hgt] at hsplit1; exact hsplit1
  have hS₀ : S₀.card = if z % 2 = 0 then culamCount y (x / P) (z / P) else 0 := by
    split_ifs with hz2
    · rw [culamCount_def]
      refine Finset.card_nbij' (fun a ↦ a / P) (fun a' ↦ P * a') ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S₀, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha ⊢
        obtain ⟨⟨hle, hx, hz⟩, hmod⟩ := ha
        rw [land_two_pow_decomp_iff d] at hx hz
        have hdiv : a / P ≤ y := by
          by_contra hgt
          have h1 : P * (y + 1) ≤ P * (a / P) := Nat.mul_le_mul_left P (by omega)
          have hdm := Nat.div_add_mod a P
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
        have hsub : (P * y + 1 - a) / P = y - a / P := by
          have hdm : a = P * (a / P) := by have := Nat.div_add_mod a P; omega
          have hPy : P * (y - a / P) + P * (a / P) = P * y := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hdiv]
          have heq : P * y + 1 - a = P * (y - a / P) + 1 := by omega
          rw [heq, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt (by omega : 1 < P), Nat.add_zero]
        exact ⟨hdiv, hx.1, hsub ▸ hz.1⟩
      · intro a' ha'
        simp only [S₀, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha' ⊢
        have heq : P * y + 1 - P * a' = P * (y - a') + 1 := by
          have : P * y = P * (y - a') + P * a' := by rw [← Nat.mul_add, Nat.sub_add_cancel ha'.1]
          omega
        refine ⟨⟨by have := Nat.mul_le_mul_left P ha'.1; omega, ?_, ?_⟩, Nat.mul_mod_right P a'⟩
        · rw [land_two_pow_decomp_iff d, Nat.mul_div_right _ hP_pos, Nat.mul_mod_right]
          exact ⟨ha'.2.1, by simp⟩
        · rw [heq, land_two_pow_decomp_iff d, Nat.mul_add_div hP_pos,
            Nat.div_eq_of_lt (by omega : 1 < P), Nat.add_zero, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (by omega : 1 < P)]
          refine ⟨ha'.2.2, ?_⟩
          rw [Nat.land_comm, Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero
            hP_even)]; exact hz2
      · intro a ha
        simp only [S₀, Finset.mem_coe, Finset.mem_filter] at ha
        dsimp only; have := Nat.div_add_mod a P; omega
      · intro a' _; dsimp only; exact Nat.mul_div_right a' hP_pos
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hmod; rw [mem_oneOneSplits_iff] at ha
      have hdiv : a / P ≤ y := by
        by_contra hgt
        have h1 : P * (y + 1) ≤ P * (a / P) := Nat.mul_le_mul_left P (by omega)
        have hdm := Nat.div_add_mod a P
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      have heq : P * y + 1 - a = P * (y - a / P) + 1 := by
        have hdm : a = P * (a / P) := by have := Nat.div_add_mod a P; omega
        have : P * y = P * (y - a / P) + P * (a / P) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdiv]
        omega
      have hz' := ha.2.2; rw [heq] at hz'
      have hm2 : (P * (y - a / P) + 1) % 2 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod, hP_even, Nat.zero_mul, Nat.zero_mod, Nat.zero_add]
      have h0 := congrArg (·.testBit 0) hz'
      rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero, hm2] at h0
      simp at h0; omega
  have hS₁ : S₁.card = if x % 2 = 0 then culamCount y (x / P) (z / P) else 0 := by
    split_ifs with hx2
    · rw [culamCount_def]
      refine Finset.card_nbij' (fun a ↦ a / P) (fun a' ↦ P * a' + 1) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha ⊢
        obtain ⟨⟨hle, hx, hz⟩, hmod⟩ := ha
        rw [land_two_pow_decomp_iff d] at hx hz
        have hdiv : a / P ≤ y := by
          have := Nat.div_add_mod a P; have : P * (a / P) ≤ P * y := by omega
          exact Nat.le_of_mul_le_mul_left this hP_pos
        have hsub : (P * y + 1 - a) / P = y - a / P := by
          have hdm : a = P * (a / P) + 1 := by have := Nat.div_add_mod a P; omega
          have heq : P * y + 1 - a = P * (y - a / P) := by
            have : P * y = P * (y - a / P) + P * (a / P) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hdiv]
            omega
          rw [heq, Nat.mul_div_right _ hP_pos]
        exact ⟨hdiv, hx.1, hsub ▸ hz.1⟩
      · intro a' ha'
        simp only [S₁, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha' ⊢
        have hmod1 : (P * a' + 1) % P = 1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < P)]
        have heq : P * y + 1 - (P * a' + 1) = P * (y - a') := by
          have : P * y = P * (y - a') + P * a' := by rw [← Nat.mul_add, Nat.sub_add_cancel ha'.1]
          omega
        refine ⟨⟨by have := Nat.mul_le_mul_left P ha'.1; omega, ?_, ?_⟩, hmod1⟩
        · rw [land_two_pow_decomp_iff d, Nat.mul_add_div hP_pos,
            Nat.div_eq_of_lt (by omega : 1 < P), Nat.add_zero, hmod1]
          refine ⟨ha'.2.1, ?_⟩
          rw [Nat.and_one_is_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero hP_even)]; exact hx2
        · rw [heq, land_two_pow_decomp_iff d, Nat.mul_div_right _ hP_pos, Nat.mul_mod_right]
          exact ⟨ha'.2.2, by simp⟩
      · intro a ha
        simp only [S₁, Finset.mem_coe, Finset.mem_filter] at ha
        dsimp only; have := Nat.div_add_mod a P; omega
      · intro a' _; dsimp only
        rw [Nat.mul_add_div hP_pos, Nat.div_eq_of_lt (by omega : 1 < P), Nat.add_zero]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hmod; rw [mem_oneOneSplits_iff] at ha
      have h0 := congrArg (·.testBit 0) ha.2.1
      have ha2 : a % 2 = 1 := by
        rw [← Nat.mod_mod_of_dvd a (Nat.dvd_of_mod_eq_zero hP_even), hmod]
      rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero, ha2] at h0
      simp at h0; omega
  have hS₂ : S₂.card = culamCount (y - 1) (x / P) (z / P) *
      ((oneOneSplits (x % P) (P + 1) (z % P)).filter fun a'' ↦ 1 < a'' ∧ a'' < P).card := by
    rw [culamCount_def, ← Finset.card_product]
    refine Finset.card_nbij' (fun a ↦ (a / P, a % P)) (fun q ↦ P * q.1 + q.2) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S₂, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        mem_oneOneSplits_iff] at ha ⊢
      obtain ⟨⟨hle, hx, hz⟩, hgt1⟩ := ha
      have hmod_lt : a % P < P := Nat.mod_lt a hP_pos
      have hdiv : a / P ≤ y - 1 := by
        by_contra hge
        have h1 : P * y ≤ P * (a / P) := Nat.mul_le_mul_left P (by omega)
        have := Nat.div_add_mod a P; omega
      rw [land_two_pow_decomp_iff d] at hx hz
      have hPy : P * (y - 1 - a / P) + P * (a / P) + P = P * y := by
        rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
      have hdm : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
      have heq : P * y + 1 - a = P * (y - 1 - a / P) + (P + 1 - a % P) := by omega
      have hb_div : (P * y + 1 - a) / P = y - 1 - a / P := by
        rw [heq, Nat.mul_add_div hP_pos, Nat.div_eq_of_lt (by omega : P + 1 - a % P < P),
          Nat.add_zero]
      have hb_mod : (P * y + 1 - a) % P = P + 1 - a % P := by
        rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : P + 1 - a % P < P)]
      rw [hb_div] at hz; rw [hb_mod] at hz
      exact ⟨⟨hdiv, hx.1, hz.1⟩, ⟨⟨by omega, hx.2, hz.2⟩, hgt1, hmod_lt⟩⟩
    · rintro ⟨a', a''⟩ hq
      simp only [S₂, S, Finset.mem_coe, Finset.mem_product, Finset.mem_filter,
        mem_oneOneSplits_iff] at hq ⊢
      obtain ⟨⟨ha'_le, hx', hz'⟩, ⟨⟨_, hx'', hz''⟩, ha''1, ha''lt⟩⟩ := hq
      have hdiv : (P * a' + a'') / P = a' := by
        rw [Nat.mul_add_div hP_pos, Nat.div_eq_of_lt ha''lt, Nat.add_zero]
      have hmod : (P * a' + a'') % P = a'' := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha''lt]
      have hle : P * a' + a'' ≤ P * y + 1 := by
        have : P * a' + P ≤ P * y := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left P (by omega)
        omega
      have hPy : P * (y - 1 - a') + P * a' + P = P * y := by
        rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
      have hb_eq : P * y + 1 - (P * a' + a'') = P * (y - 1 - a') + (P + 1 - a'') := by omega
      refine ⟨⟨hle, ?_, ?_⟩, by rw [hmod]; omega⟩
      · rw [land_two_pow_decomp_iff d, hdiv, hmod]; exact ⟨hx', hx''⟩
      · rw [hb_eq, land_two_pow_decomp_iff d, Nat.mul_add_div hP_pos,
          Nat.div_eq_of_lt (by omega : P + 1 - a'' < P), Nat.add_zero, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (by omega : P + 1 - a'' < P)]
        exact ⟨hz', hz''⟩
    · intro a _; dsimp only; exact Nat.div_add_mod a P
    · rintro ⟨a', a''⟩ hq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter] at hq
      ext <;> dsimp only
      · rw [Nat.mul_add_div hP_pos, Nat.div_eq_of_lt hq.2.2.2, Nat.add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hq.2.2.2]
  have hxm : (x % P) % 2 = x % 2 := Nat.mod_mod_of_dvd x (Nat.dvd_of_mod_eq_zero hP_even)
  have hzm : (z % P) % 2 = z % 2 := Nat.mod_mod_of_dvd z (Nat.dvd_of_mod_eq_zero hP_even)
  have hsum_m : (x % P + z % P) % 2 = (x + z) % 2 := by omega
  rw [culamCount_def, ← h01, hS₀, hS₁, hS₂, hsum_m, hxm]
  rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2 <;>
    rcases Nat.mod_two_eq_zero_or_one z with hz2 | hz2 <;>
    simp [hx2, hz2, show (x + z) % 2 = (x % 2 + z % 2) % 2 by omega] <;> ring

/-- General positive-`y` form of the `2 ^ d * y` caveman decomposition (`0 < d`, `0 < y`). -/
theorem culam_two_pow_mul_of_pos {d y : ℕ} (hd : 0 < d) (hy : 0 < y) (x z : ℕ) :
    culam (2 ^ d * y) x z =
      cavemanAdd
        (cavemanMul (culam (y - 1) (x / 2 ^ d) (z / 2 ^ d))
          (tileE₁ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)))
        (cavemanMul (culam y (x / 2 ^ d) (z / 2 ^ d))
          (tileE₂ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩))) := by
  have he1 := congrFun (culamModPowTwo_eq_tileE₁ hd)
    (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
      ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)
  apply Fin.ext
  rw [culam_def]; dsimp only
  rw [culamCount_two_pow_mul_of_pos hd hy x z, ← he1]
  have hres := min_two_mul_add (culamCount (y - 1) (x / 2 ^ d) (z / 2 ^ d))
    ((oneOneSplits (x % 2 ^ d) (2 ^ d) (z % 2 ^ d)).filter fun a ↦ 0 < a ∧ a < 2 ^ d).card
    (culamCount y (x / 2 ^ d) (z / 2 ^ d)) 1
  simpa [culam_def, culamModPowTwo_apply, tileE₂_apply] using hres

/-- General positive-`y` form of the `2 ^ d * y + 1` caveman decomposition (`0 < d`, `0 < y`). -/
theorem culam_two_pow_mul_add_one_of_pos {d y : ℕ} (hd : 0 < d) (hy : 0 < y) (x z : ℕ) :
    culam (2 ^ d * y + 1) x z =
      cavemanAdd
        (cavemanMul (culam (y - 1) (x / 2 ^ d) (z / 2 ^ d))
          (tileO₁ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)))
        (cavemanMul (culam y (x / 2 ^ d) (z / 2 ^ d))
          (tileO₂ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩))) := by
  have ho1 := congrFun (culamModPowTwoSucc_eq_tileO₁ hd)
    (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
      ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)
  apply Fin.ext
  rw [culam_def]; dsimp only
  rw [culamCount_two_pow_mul_add_one_of_pos hd hy x z, ← ho1]
  let c := if (x % 2 ^ d + z % 2 ^ d) % 2 = 0 then
    if (x % 2 ^ d) % 2 = 1 then 0 else 2 else 1
  have hres := min_two_mul_add (culamCount (y - 1) (x / 2 ^ d) (z / 2 ^ d))
    ((oneOneSplits (x % 2 ^ d) (2 ^ d + 1) (z % 2 ^ d)).filter fun a ↦ 1 < a ∧ a < 2 ^ d).card
    (culamCount y (x / 2 ^ d) (z / 2 ^ d)) c
  have hmin_o2 : (⟨min c 2, by omega⟩ : Fin 3) =
      tileO₂ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
        ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩) := by
    rw [tileO₂_apply]; dsimp only [c]; split_ifs <;> rfl
  rw [hmin_o2] at hres
  have hxm : (x % 2 ^ d) % 2 = x % 2 := Nat.mod_mod_of_dvd x (dvd_pow_self 2 hd.ne')
  dsimp only [c] at hres
  simpa [culam_def, culamModPowTwoSucc_apply, hd, hxm] using hres

/-- Part 1 of `\label{adding-to-right}` / `\label{inside}`: pointwise decomposition of
`culam (2 ^ d * y)` for odd `y` and `0 < d`. -/
theorem adding_to_right_even {d y : ℕ} (hd : 0 < d) (hy : Odd y) (x z : ℕ) :
    culam (2 ^ d * y) x z =
      cavemanAdd
        (cavemanMul (culam (y - 1) (x / 2 ^ d) (z / 2 ^ d))
          (tileE₁ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)))
        (cavemanMul (culam y (x / 2 ^ d) (z / 2 ^ d))
          (tileE₂ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩))) :=
  culam_two_pow_mul_of_pos hd hy.pos x z

/-- Part 2 of `\label{adding-to-right}` / `\label{inside}`: pointwise decomposition of
`culam (2 ^ d * y + 1)` for odd `y` and `0 < d`. -/
theorem adding_to_right_odd {d y : ℕ} (hd : 0 < d) (hy : Odd y) (x z : ℕ) :
    culam (2 ^ d * y + 1) x z =
      cavemanAdd
        (cavemanMul (culam (y - 1) (x / 2 ^ d) (z / 2 ^ d))
          (tileO₁ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩)))
        (cavemanMul (culam y (x / 2 ^ d) (z / 2 ^ d))
          (tileO₂ d (⟨x % 2 ^ d, Nat.mod_lt x (Nat.two_pow_pos d)⟩,
            ⟨z % 2 ^ d, Nat.mod_lt z (Nat.two_pow_pos d)⟩))) :=
  culam_two_pow_mul_add_one_of_pos hd hy.pos x z

/-- Tensor-product form of `\label{adding-to-right}` / `\label{inside}` for `culam (2 ^ d * y)`
(`0 < d`, `Odd y`). -/
theorem culam_two_pow_mul_eq_tensor {d y : ℕ} (hd : 0 < d) (hy : Odd y) :
    culam (2 ^ d * y) =
      cavemanFunAdd (cavemanGridTensor d (culam (y - 1)) (tileE₁ d))
        (cavemanGridTensor d (culam y) (tileE₂ d)) := by
  funext x z
  rw [cavemanFunAdd_apply, cavemanGridTensor_apply, cavemanGridTensor_apply]
  exact adding_to_right_even hd hy x z

/-- Tensor-product form of `\label{adding-to-right}` / `\label{inside}` for
`culam (2 ^ d * y + 1)` (`0 < d`, `Odd y`). -/
theorem culam_two_pow_mul_add_one_eq_tensor {d y : ℕ} (hd : 0 < d) (hy : Odd y) :
    culam (2 ^ d * y + 1) =
      cavemanFunAdd (cavemanGridTensor d (culam (y - 1)) (tileO₁ d))
        (cavemanGridTensor d (culam y) (tileO₂ d)) := by
  funext x z
  rw [cavemanFunAdd_apply, cavemanGridTensor_apply, cavemanGridTensor_apply]
  exact adding_to_right_odd hd hy x z

/-- Sharpness witness for `main-thm.tex:129`: `0 < d` cannot be
relaxed to `0 ≤ d`, because at `d = 0, y = 1, x = 1, z = 1`, `Odd 1` holds yet
`culam 2 1 1 = 2 ≠ 0`. -/
theorem not_culam_two_pow_mul_add_one_at_zero :
    Odd 1 ∧
      culam (2 ^ 0 * 1 + 1) 1 1 ≠
        cavemanAdd
          (cavemanMul (culam (1 - 1) (1 / 2 ^ 0) (1 / 2 ^ 0)) (tileO₁ 0 (0, 0)))
          (cavemanMul (culam 1 (1 / 2 ^ 0) (1 / 2 ^ 0)) (tileO₂ 0 (0, 0))) := by
  refine ⟨⟨0, rfl⟩, ?_⟩
  have hc2 : culam 2 1 1 = 2 := by
    have hs : oneOneSplits 1 2 1 = {0, 2} := by
      ext a; simp only [mem_oneOneSplits_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ha, h1, h2⟩ ↦ by interval_cases a <;> simp_all,
        by rintro (rfl | rfl) <;> decide⟩
    apply Fin.ext; rw [culam_def]; change min (culamCount 2 1 1) 2 = 2
    rw [culamCount_def, hs]; decide
  have hc1 : culam 1 1 1 = 0 := by rw [culam_one_eq_if]; decide
  rw [show 2 ^ 0 * 1 + 1 = 2 from rfl, show 1 - 1 = 0 from rfl, show 1 / 2 ^ 0 = 1 from rfl,
    hc2, hc1, culam_zero, tileO₁_eq_zero_of_le (d := 0) (p := (0, 0)) (by decide),
    tileO₂_apply]
  decide

/-! ### Four parts of the periodic block and powers of two -/

/-- Partition of the `2 ^ (k + 1) × 2 ^ (k + 1)` periodic block of `culam y` into four
`2 ^ k × 2 ^ k` quadrants `\culam_0[y], ..., \culam_3[y]`. -/
def culamPart (i : Fin 4) (y k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) : Fin 3 :=
  match i with
  | 0 => culam y p.1.val p.2.val
  | 1 => culam y (2 ^ k + p.1.val) p.2.val
  | 2 => culam y p.1.val (2 ^ k + p.2.val)
  | 3 => culam y (2 ^ k + p.1.val) (2 ^ k + p.2.val)

/-- Definitional expansion of `culamPart`. -/
theorem culamPart_def (i : Fin 4) (y k : ℕ) : culamPart i y k = fun p ↦ match i with
    | 0 => culam y p.1.val p.2.val
    | 1 => culam y (2 ^ k + p.1.val) p.2.val
    | 2 => culam y p.1.val (2 ^ k + p.2.val)
    | 3 => culam y (2 ^ k + p.1.val) (2 ^ k + p.2.val) := by rfl

/-- Evaluation of `culamPart 0`. -/
@[simp] theorem culamPart_zero (y k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamPart 0 y k p = culam y p.1.val p.2.val := by rfl

/-- Evaluation of `culamPart 1`. -/
@[simp] theorem culamPart_one (y k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamPart 1 y k p = culam y (2 ^ k + p.1.val) p.2.val := by rfl

/-- Evaluation of `culamPart 2`. -/
@[simp] theorem culamPart_two (y k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamPart 2 y k p = culam y p.1.val (2 ^ k + p.2.val) := by rfl

/-- Evaluation of `culamPart 3`. -/
@[simp] theorem culamPart_three (y k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamPart 3 y k p = culam y (2 ^ k + p.1.val) (2 ^ k + p.2.val) := by rfl

/-- Symmetry `culamPart 1 y k p = culamPart 2 y k (p.2, p.1)`. -/
theorem culamPart_one_eq_two_swap (y k : ℕ) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    culamPart 1 y k p = culamPart 2 y k (p.2, p.1) := by
  simp [culam_comm]

/-- Part 1 of `\label{structure-of-power-two}`: the four quadrants of `culam (2 ^ k)` in terms of
`tileE₁ k` and `tileE₂ k` (valid for all `k : ℕ`). -/
theorem structure_of_power_two_even (k : ℕ) :
    culamPart 0 (2 ^ k) k = cavemanBlockSMul 2 (tileE₂ k) ∧
      cavemanBlockSMul 2 (tileE₂ k) = cavemanBlockAdd (tileE₁ k) (cavemanBlockSMul 2 (tileE₂ k)) ∧
      culamPart 1 (2 ^ k) k = cavemanBlockAdd (tileE₁ k) (tileE₂ k) ∧
      culamPart 2 (2 ^ k) k = cavemanBlockAdd (tileE₁ k) (tileE₂ k) ∧
      culamPart 3 (2 ^ k) k = tileE₁ k := by
  have hc00 : culam 1 0 0 = 2 := by rw [culam_one_eq_if]; decide
  have hc10 : culam 1 1 0 = 1 := by rw [culam_one_eq_if]; decide
  have hc01 : culam 1 0 1 = 1 := by rw [culam_one_eq_if]; decide
  have hc11 : culam 1 1 1 = 0 := by rw [culam_one_eq_if]; decide
  have h2eq : cavemanBlockSMul 2 (tileE₂ k) =
      cavemanBlockAdd (tileE₁ k) (cavemanBlockSMul 2 (tileE₂ k)) := by
    funext p; simp
  refine ⟨?_, h2eq, ?_, ?_, ?_⟩
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_zero, cavemanBlockSMul_apply, tileE₂_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : x = 0 := by rw [pow_zero] at hx; omega
      obtain rfl : z = 0 := by rw [pow_zero] at hz; omega
      simpa using hc00
    · have had := adding_to_right_even hk (y := 1) ⟨0, rfl⟩ x z
      rw [mul_one, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hz, hc00] at had
      simpa using had
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_one, cavemanBlockAdd_apply, tileE₂_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : x = 0 := by rw [pow_zero] at hx; omega
      obtain rfl : z = 0 := by rw [pow_zero] at hz; omega
      have hzero : tileE₁ 0 (⟨0, hx⟩, ⟨0, hz⟩) = 0 := tileE₁_eq_zero_of_le (by simp)
      rw [hzero]; simp only [pow_zero, Nat.add_zero, hc10]; decide
    · have hdivx : (2 ^ k + x) / 2 ^ k = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx]
      have hmodx : (2 ^ k + x) % 2 ^ k = x := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
      have had := adding_to_right_even hk (y := 1) ⟨0, rfl⟩ (2 ^ k + x) z
      have hp : ((⟨(2 ^ k + x) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
          ⟨z % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) : Fin (2 ^ k) × Fin (2 ^ k)) =
          (⟨x, hx⟩, ⟨z, hz⟩) :=
        Prod.ext (Fin.ext hmodx) (Fin.ext (Nat.mod_eq_of_lt hz))
      rw [mul_one, hdivx, Nat.div_eq_of_lt hz, Nat.sub_self, culam_zero, hc10, hp] at had
      simpa using had
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_two, cavemanBlockAdd_apply, tileE₂_apply]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : x = 0 := by rw [pow_zero] at hx; omega
      obtain rfl : z = 0 := by rw [pow_zero] at hz; omega
      have hzero : tileE₁ 0 (⟨0, hx⟩, ⟨0, hz⟩) = 0 := tileE₁_eq_zero_of_le (by simp)
      rw [hzero]; simp only [pow_zero, Nat.add_zero, hc01]; decide
    · have hdivz : (2 ^ k + z) / 2 ^ k = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hz]
      have hmodz : (2 ^ k + z) % 2 ^ k = z := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz]
      have had := adding_to_right_even hk (y := 1) ⟨0, rfl⟩ x (2 ^ k + z)
      have hp : ((⟨x % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
          ⟨(2 ^ k + z) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) :
            Fin (2 ^ k) × Fin (2 ^ k)) = (⟨x, hx⟩, ⟨z, hz⟩) :=
        Prod.ext (Fin.ext (Nat.mod_eq_of_lt hx)) (Fin.ext hmodz)
      rw [mul_one, Nat.div_eq_of_lt hx, hdivz, Nat.sub_self, culam_zero, hc01, hp] at had
      simpa using had
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_three]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain rfl : x = 0 := by rw [pow_zero] at hx; omega
      obtain rfl : z = 0 := by rw [pow_zero] at hz; omega
      have hzero : tileE₁ 0 (⟨0, hx⟩, ⟨0, hz⟩) = 0 := tileE₁_eq_zero_of_le (by simp)
      rw [hzero]; simp only [pow_zero, Nat.add_zero, hc11]
    · have hdivx : (2 ^ k + x) / 2 ^ k = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx]
      have hdivz : (2 ^ k + z) / 2 ^ k = 1 := by
        rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hz]
      have hmodx : (2 ^ k + x) % 2 ^ k = x := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
      have hmodz : (2 ^ k + z) % 2 ^ k = z := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz]
      have had := adding_to_right_even hk (y := 1) ⟨0, rfl⟩ (2 ^ k + x) (2 ^ k + z)
      have hp : ((⟨(2 ^ k + x) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
          ⟨(2 ^ k + z) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) :
            Fin (2 ^ k) × Fin (2 ^ k)) = (⟨x, hx⟩, ⟨z, hz⟩) :=
        Prod.ext (Fin.ext hmodx) (Fin.ext hmodz)
      rw [mul_one, hdivx, hdivz, Nat.sub_self, culam_zero, hc11, hp] at had
      simpa using had

/-- Part 2 of `\label{structure-of-power-two}`: for `0 < k`, the four quadrants of
`culam (2 ^ k + 1)` in terms of `tileO₁ k` and `tileO₂ k`. -/
theorem structure_of_power_two_odd {k : ℕ} (hk : 0 < k) :
    culamPart 0 (2 ^ k + 1) k = cavemanBlockSMul 2 (tileO₂ k) ∧
      cavemanBlockSMul 2 (tileO₂ k) = cavemanBlockAdd (tileO₁ k) (cavemanBlockSMul 2 (tileO₂ k)) ∧
      culamPart 1 (2 ^ k + 1) k = cavemanBlockAdd (tileO₁ k) (tileO₂ k) ∧
      culamPart 2 (2 ^ k + 1) k = cavemanBlockAdd (tileO₁ k) (tileO₂ k) ∧
      culamPart 3 (2 ^ k + 1) k = tileO₁ k := by
  have hc00 : culam 1 0 0 = 2 := by rw [culam_one_eq_if]; decide
  have hc10 : culam 1 1 0 = 1 := by rw [culam_one_eq_if]; decide
  have hc01 : culam 1 0 1 = 1 := by rw [culam_one_eq_if]; decide
  have hc11 : culam 1 1 1 = 0 := by rw [culam_one_eq_if]; decide
  have h2eq : cavemanBlockSMul 2 (tileO₂ k) =
      cavemanBlockAdd (tileO₁ k) (cavemanBlockSMul 2 (tileO₂ k)) := by
    have h2a : ∀ a : Fin 3, cavemanMul 2 1 = cavemanAdd a (cavemanMul 2 1) := by decide
    funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
    simp only [cavemanBlockSMul_apply, cavemanBlockAdd_apply, tileO₁_apply, tileO₂_apply]
    rcases Nat.mod_two_eq_zero_or_one (x + z) with hsum | hsum
    · rcases Nat.mod_two_eq_zero_or_one x with hx2 | hx2
      · simp only [hsum, hx2, ↓reduceIte, show (0 : ℕ) = 1 ↔ False by decide]
        split_ifs <;> decide
      · simp only [hsum, hx2, ↓reduceIte]; split_ifs <;> decide
    · simp only [hsum, show (1 : ℕ) = 0 ↔ False by decide, ↓reduceIte]
      split_ifs <;> exact h2a _
  refine ⟨?_, h2eq, ?_, ?_, ?_⟩
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_zero, cavemanBlockSMul_apply]
    have had := adding_to_right_odd hk (y := 1) ⟨0, rfl⟩ x z
    have hp : ((⟨x % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
        ⟨z % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) : Fin (2 ^ k) × Fin (2 ^ k)) =
        (⟨x, hx⟩, ⟨z, hz⟩) :=
      Prod.ext (Fin.ext (Nat.mod_eq_of_lt hx)) (Fin.ext (Nat.mod_eq_of_lt hz))
    rw [mul_one, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hz, Nat.sub_self, culam_zero, hc00, hp]
      at had
    have h2' := congrFun h2eq (⟨x, hx⟩, ⟨z, hz⟩)
    simp only [cavemanBlockSMul_apply, cavemanBlockAdd_apply, tileO₂_apply] at h2'
    simpa [← h2'] using had
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_one, cavemanBlockAdd_apply]
    have hdivx : (2 ^ k + x) / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx]
    have hmodx : (2 ^ k + x) % 2 ^ k = x := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
    have had := adding_to_right_odd hk (y := 1) ⟨0, rfl⟩ (2 ^ k + x) z
    have hp : ((⟨(2 ^ k + x) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
        ⟨z % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) : Fin (2 ^ k) × Fin (2 ^ k)) =
        (⟨x, hx⟩, ⟨z, hz⟩) :=
      Prod.ext (Fin.ext hmodx) (Fin.ext (Nat.mod_eq_of_lt hz))
    rw [mul_one, hdivx, Nat.div_eq_of_lt hz, Nat.sub_self, culam_zero, hc10, hp] at had
    simpa using had
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_two, cavemanBlockAdd_apply]
    have hdivz : (2 ^ k + z) / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hz]
    have hmodz : (2 ^ k + z) % 2 ^ k = z := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz]
    have had := adding_to_right_odd hk (y := 1) ⟨0, rfl⟩ x (2 ^ k + z)
    have hp : ((⟨x % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
        ⟨(2 ^ k + z) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) : Fin (2 ^ k) × Fin (2 ^ k)) =
        (⟨x, hx⟩, ⟨z, hz⟩) :=
      Prod.ext (Fin.ext (Nat.mod_eq_of_lt hx)) (Fin.ext hmodz)
    rw [mul_one, Nat.div_eq_of_lt hx, hdivz, Nat.sub_self, culam_zero, hc01, hp] at had
    simpa using had
  · funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩; simp only [culamPart_three]
    have hdivx : (2 ^ k + x) / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx]
    have hdivz : (2 ^ k + z) / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hz]
    have hmodx : (2 ^ k + x) % 2 ^ k = x := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx]
    have hmodz : (2 ^ k + z) % 2 ^ k = z := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hz]
    have had := adding_to_right_odd hk (y := 1) ⟨0, rfl⟩ (2 ^ k + x) (2 ^ k + z)
    have hp : ((⟨(2 ^ k + x) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
        ⟨(2 ^ k + z) % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) : Fin (2 ^ k) × Fin (2 ^ k)) =
        (⟨x, hx⟩, ⟨z, hz⟩) :=
      Prod.ext (Fin.ext hmodx) (Fin.ext hmodz)
    rw [mul_one, hdivx, hdivz, Nat.sub_self, culam_zero, hc11, hp] at had
    simpa using had

/-- Sharpness witness for `0 < k` in `structure_of_power_two_odd`: at `k = 0`,
`culamPart 3 2 0 (0, 0) = 2 ≠ 0 = tileO₁ 0 (0, 0)`. -/
theorem not_culamPart_three_two_pow_succ_at_zero :
    culamPart 3 (2 ^ 0 + 1) 0 (0, 0) ≠ tileO₁ 0 (0, 0) := by
  have hc : culam 2 1 1 = 2 := by
    have hs : oneOneSplits 1 2 1 = {0, 2} := by
      ext a; simp only [mem_oneOneSplits_iff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨ha, h1, h2⟩ ↦ by interval_cases a <;> simp_all,
        by rintro (rfl | rfl) <;> decide⟩
    apply Fin.ext; rw [culam_def]; change min (culamCount 2 1 1) 2 = 2
    rw [culamCount_def, hs]; decide
  have ht : tileO₁ 0 (0, 0) = 0 :=
    tileO₁_eq_zero_of_le (d := 0) (p := (0, 0)) (by decide)
  rw [culamPart_three, ht]
  have heq : culam (2 ^ 0 + 1) (2 ^ 0 + (0 : Fin (2 ^ 0)).val) (2 ^ 0 + (0 : Fin (2 ^ 0)).val) =
      culam 2 1 1 := rfl
  rw [heq, hc]
  decide

/-! ### Four-part containment and `L, S` split identity -/

/-- Exact `culamCount` equality behind `culamPart 1 = culamPart 2`: for `y < 2 ^ (k + 1)` and
`x, z < 2 ^ k`, `culamCount y (2 ^ k + x) z = culamCount y x (2 ^ k + z)`. -/
theorem culamCount_part_one_eq_two {y k x z : ℕ} (hhi : y < 2 ^ (k + 1))
    (hx : x < 2 ^ k) (hz : z < 2 ^ k) :
    culamCount y (2 ^ k + x) z = culamCount y x (2 ^ k + z) := by
  rw [culamCount_def, culamCount_def]
  refine Finset.card_nbij'
    (fun a ↦ if y - a < 2 ^ k then a else 2 ^ k + a)
    (fun b ↦ if b < 2 ^ k then b else b - 2 ^ k) ?_ ?_ ?_ ?_
  · intro a ha; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at ha
    obtain ⟨hle, hax, hbz⟩ := ha
    have ha_lt : a < 2 ^ k :=
      lt_two_pow_of_add_two_pow_land_eq_zero hx (lt_of_le_of_lt hle hhi) hax
    have hxa : x &&& a = 0 := by rwa [land_add_two_pow_left_of_lt ha_lt] at hax
    dsimp only; split_ifs with hb
    · rw [Finset.mem_coe, mem_oneOneSplits_iff]
      exact ⟨hle, hxa, by rwa [Nat.land_comm, land_add_two_pow_left_of_lt hb, Nat.land_comm]⟩
    · have hy_ge : 2 ^ k ≤ y - a := Nat.le_of_not_lt hb
      have ha'_le : 2 ^ k + a ≤ y := by omega
      have hb_lt : y - (2 ^ k + a) < 2 ^ k := by rw [pow_succ'] at hhi; omega
      rw [Finset.mem_coe, mem_oneOneSplits_iff]
      refine ⟨ha'_le, ?_, ?_⟩
      · rwa [land_add_two_pow_right_of_lt hx]
      · have heq : y - a = 2 ^ k + (y - (2 ^ k + a)) := by omega
        rw [heq, land_add_two_pow_left_of_lt hz] at hbz
        rwa [Nat.land_comm, land_add_two_pow_left_of_lt hb_lt, Nat.land_comm]
  · intro b hb; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at hb
    obtain ⟨hle, hxb, hbz⟩ := hb
    have hb_lt : y - b < 2 ^ k :=
      lt_two_pow_of_add_two_pow_land_eq_zero hz (lt_of_le_of_lt (Nat.sub_le y b) hhi)
        (by rwa [Nat.land_comm] at hbz)
    have hb_z : (y - b) &&& z = 0 := by
      rwa [Nat.land_comm, land_add_two_pow_left_of_lt hb_lt, Nat.land_comm] at hbz
    dsimp only; split_ifs with hb_sm
    · rw [Finset.mem_coe, mem_oneOneSplits_iff]
      exact ⟨hle, by rwa [land_add_two_pow_left_of_lt hb_sm], hb_z⟩
    · have hb_ge : 2 ^ k ≤ b := Nat.le_of_not_lt hb_sm
      have ha_lt : b - 2 ^ k < 2 ^ k := by
        have : b < 2 ^ (k + 1) := lt_of_le_of_lt hle hhi; rw [pow_succ'] at this; omega
      rw [Finset.mem_coe, mem_oneOneSplits_iff]
      refine ⟨by omega, ?_, ?_⟩
      · have hxb' : x &&& (b - 2 ^ k) = 0 := by
          rwa [show b = 2 ^ k + (b - 2 ^ k) by omega, land_add_two_pow_right_of_lt hx] at hxb
        rw [land_add_two_pow_left_of_lt ha_lt]; exact hxb'
      · have heq : y - (b - 2 ^ k) = 2 ^ k + (y - b) := by omega
        rw [heq, land_add_two_pow_left_of_lt hz]; exact hb_z
  · intro a ha; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at ha
    have ha_lt : a < 2 ^ k :=
      lt_two_pow_of_add_two_pow_land_eq_zero hx (lt_of_le_of_lt ha.1 hhi) ha.2.1
    dsimp only; split_ifs <;> omega
  · intro b hb; simp only [Finset.mem_coe, mem_oneOneSplits_iff] at hb
    have hb_lt : y - b < 2 ^ k :=
      lt_two_pow_of_add_two_pow_land_eq_zero hz (lt_of_le_of_lt (Nat.sub_le y b) hhi)
        (by rw [Nat.land_comm]; exact hb.2.2)
    dsimp only; split_ifs <;> omega

private theorem exists_mod_two_pow_split_of_add_ge {k a b : ℕ}
    (ha : a < 2 ^ k) (hb : b < 2 ^ k) (hge : 2 ^ k ≤ a + b) :
    ∃ I < k, a % 2 ^ I + b % 2 ^ I + 2 ^ k = a + b := by
  have hab_pos : 0 < a &&& b := by
    by_contra h0
    have hand : a &&& b = 0 := by omega
    have hlor := Nat.lor_add_land a b
    rw [hand, Nat.add_zero] at hlor
    have hlt := Nat.or_lt_two_pow ha hb
    omega
  have hand_lt : a &&& b < 2 ^ k := Nat.and_lt_two_pow a hb
  let I := Nat.log 2 (a &&& b)
  have hI_lo : 2 ^ I ≤ a &&& b := Nat.pow_log_le_self 2 (Nat.ne_of_gt hab_pos)
  have hI_hi : a &&& b < 2 ^ (I + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hI_lt : I < k := Nat.log_lt_of_lt_pow (Nat.ne_of_gt hab_pos) hand_lt
  have hbitI : (a &&& b).testBit I = true := testBit_eq_true_of_pow_le_lt hI_lo hI_hi
  rw [Nat.testBit_land, Bool.and_eq_true] at hbitI
  have hdiv_land : (a / 2 ^ (I + 1)) &&& (b / 2 ^ (I + 1)) = 0 := by
    rw [Nat.eq_iff_testBit_eq]; intro j
    have hj := testBit_ge_false_of_lt_two_pow hI_hi (by omega : I + 1 ≤ j + (I + 1))
    rw [Nat.testBit_land] at hj
    simpa [Nat.testBit_land, Nat.testBit_div_two_pow] using hj
  have ha_div : a / 2 ^ (I + 1) < 2 ^ (k - I - 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (I + 1)), ← pow_add,
      show (k - I - 1) + (I + 1) = k by omega]; exact ha
  have hb_div : b / 2 ^ (I + 1) < 2 ^ (k - I - 1) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (I + 1)), ← pow_add,
      show (k - I - 1) + (I + 1) = k by omega]; exact hb
  have hu_le : a / 2 ^ (I + 1) + b / 2 ^ (I + 1) ≤ 2 ^ (k - I - 1) - 1 := by
    have hlor := Nat.lor_add_land (a / 2 ^ (I + 1)) (b / 2 ^ (I + 1))
    rw [hdiv_land, Nat.add_zero] at hlor
    have hlt := Nat.or_lt_two_pow ha_div hb_div
    omega
  have ha_mod_decomp : a % 2 ^ (I + 1) = a % 2 ^ I + 2 ^ I := by
    have h2 : a % (2 ^ I * 2) = a % 2 ^ I + 2 ^ I * (a / 2 ^ I % 2) := Nat.mod_mul
    have h3 : a / 2 ^ I % 2 = 1 := by
      have ht := hbitI.1; rw [Nat.testBit_eq_decide_div_mod_eq] at ht
      rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ I) with h | h <;> simp_all
    rw [pow_succ, h2, h3, mul_one]
  have hb_mod_decomp : b % 2 ^ (I + 1) = b % 2 ^ I + 2 ^ I := by
    have h2 : b % (2 ^ I * 2) = b % 2 ^ I + 2 ^ I * (b / 2 ^ I % 2) := Nat.mod_mul
    have h3 : b / 2 ^ I % 2 = 1 := by
      have ht := hbitI.2; rw [Nat.testBit_eq_decide_div_mod_eq] at ht
      rcases Nat.mod_two_eq_zero_or_one (b / 2 ^ I) with h | h <;> simp_all
    rw [pow_succ, h2, h3, mul_one]
  have ha_dm := Nat.div_add_mod a (2 ^ (I + 1))
  have hb_dm := Nat.div_add_mod b (2 ^ (I + 1))
  have hpow2 : 2 ^ (I + 1) = 2 * 2 ^ I := pow_succ' 2 I
  let A := a / 2 ^ (I + 1)
  let B := b / 2 ^ (I + 1)
  let u := A + B
  have hp : 2 ^ (I + 1) * 2 ^ (k - I - 1) = 2 ^ k := by
    rw [← pow_add, show I + 1 + (k - I - 1) = k by omega]
  have ha_eq : a = 2 ^ (I + 1) * A + a % 2 ^ I + 2 ^ I := by
    have : 2 ^ (I + 1) * A + a % 2 ^ (I + 1) = a := ha_dm
    rw [ha_mod_decomp] at this; omega
  have hb_eq : b = 2 ^ (I + 1) * B + b % 2 ^ I + 2 ^ I := by
    have : 2 ^ (I + 1) * B + b % 2 ^ (I + 1) = b := hb_dm
    rw [hb_mod_decomp] at this; omega
  have hu_mul : 2 ^ (I + 1) * (u + 1) = 2 ^ (I + 1) * A + 2 ^ (I + 1) * B + 2 * 2 ^ I := by
    dsimp [u]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hpow2]
  have hsum_eq : a + b = 2 ^ (I + 1) * (u + 1) + (a % 2 ^ I + b % 2 ^ I) := by
    omega
  have hu_ge : 2 ^ (k - I - 1) - 1 ≤ u := by
    by_contra hlt
    have hm : 2 ^ (I + 1) * (u + 1) ≤ 2 ^ (I + 1) * (2 ^ (k - I - 1) - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, hp] at hm
    have hra : a % 2 ^ I < 2 ^ I := Nat.mod_lt a (Nat.two_pow_pos I)
    have hrb : b % 2 ^ I < 2 ^ I := Nat.mod_lt b (Nat.two_pow_pos I)
    omega
  have hu_eq : u + 1 = 2 ^ (k - I - 1) := by
    have : 1 ≤ 2 ^ (k - I - 1) := Nat.one_le_two_pow; omega
  rw [hu_eq, hp] at hsum_eq
  exact ⟨I, hI_lt, by omega⟩

private theorem oneOneSplits_sub_two_pow_nonempty_of_part_three {y k x z : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (hx : x < 2 ^ k) (hz : z < 2 ^ k)
    (hne : (oneOneSplits (2 ^ k + x) y (2 ^ k + z)).Nonempty) :
    (oneOneSplits x (y - 2 ^ k) z).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  rw [mem_oneOneSplits_iff] at ha
  obtain ⟨hle, hax, hbz⟩ := ha
  have ha_lt : a < 2 ^ k :=
    lt_two_pow_of_add_two_pow_land_eq_zero hx (lt_of_le_of_lt hle hhi) hax
  have hb_lt : y - a < 2 ^ k :=
    lt_two_pow_of_add_two_pow_land_eq_zero hz (lt_of_le_of_lt (Nat.sub_le y a) hhi)
      (by rwa [Nat.land_comm] at hbz)
  have hxa : x &&& a = 0 := by rwa [land_add_two_pow_left_of_lt ha_lt] at hax
  have hbz' : (y - a) &&& z = 0 := by
    rwa [Nat.land_comm, land_add_two_pow_left_of_lt hb_lt, Nat.land_comm] at hbz
  obtain ⟨I, _, hsumI⟩ := exists_mod_two_pow_split_of_add_ge ha_lt hb_lt (by omega)
  refine ⟨a % 2 ^ I, mem_oneOneSplits_iff.mpr ⟨by omega, land_mod_two_pow_right hxa, ?_⟩⟩
  have hsub : y - 2 ^ k - a % 2 ^ I = (y - a) % 2 ^ I := by omega
  rw [hsub, Nat.land_comm]
  exact land_mod_two_pow_right (by rwa [Nat.land_comm])

/-- Exact split identity relating quadrant `2` (`culamCount y x (2 ^ k + z)`) to
`culamCount (y - 2 ^ k) x z` plus quadrant `3` (`culamCount y (2 ^ k + x) (2 ^ k + z)`). -/
theorem culamCount_add_two_pow_eq {y k x z : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hx : x < 2 ^ k) (hz : z < 2 ^ k) :
    culamCount y x (2 ^ k + z) =
      culamCount (y - 2 ^ k) x z + culamCount y (2 ^ k + x) (2 ^ k + z) := by
  let S := oneOneSplits x y (2 ^ k + z)
  let S_hi := S.filter fun a ↦ 2 ^ k ≤ a
  let S_lo := S.filter fun a ↦ ¬ 2 ^ k ≤ a
  have hpart : S.card = S_hi.card + S_lo.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (2 ^ k ≤ ·)).symm
  have hb_lt_of : ∀ a ∈ S, y - a < 2 ^ k := fun a ha ↦ by
    rw [mem_oneOneSplits_iff] at ha
    exact lt_two_pow_of_add_two_pow_land_eq_zero hz (lt_of_le_of_lt (Nat.sub_le y a) hhi)
      (by rw [Nat.land_comm]; exact ha.2.2)
  have hS_hi : S_hi.card = culamCount (y - 2 ^ k) x z := by
    rw [culamCount_def]
    refine Finset.card_nbij' (fun a ↦ a - 2 ^ k) (fun b ↦ 2 ^ k + b) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [S_hi, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at ha ⊢
      have hb_lt := hb_lt_of a (mem_oneOneSplits_iff.mpr ha.1)
      have ha_lt : a - 2 ^ k < 2 ^ k := by
        have : a < 2 ^ (k + 1) := lt_of_le_of_lt ha.1.1 hhi; rw [pow_succ'] at this; omega
      have hxb : x &&& (a - 2 ^ k) = 0 := by
        have h1 := ha.1.2.1; rw [show a = 2 ^ k + (a - 2 ^ k) by omega,
          land_add_two_pow_right_of_lt hx] at h1; exact h1
      have hsub : y - 2 ^ k - (a - 2 ^ k) = y - a := by omega
      refine ⟨by omega, hxb, ?_⟩
      have hbz := ha.1.2.2; rw [hsub]; rw [Nat.land_comm, land_add_two_pow_left_of_lt hb_lt,
        Nat.land_comm] at hbz; exact hbz
    · intro b hb
      simp only [S_hi, S, Finset.mem_coe, Finset.mem_filter, mem_oneOneSplits_iff] at hb ⊢
      have hsub : y - (2 ^ k + b) = y - 2 ^ k - b := by omega
      have hlt2 : y - 2 ^ k - b < 2 ^ k := by rw [pow_succ'] at hhi; omega
      refine ⟨⟨by omega, ?_, ?_⟩, Nat.le_add_right _ _⟩
      · rw [land_add_two_pow_right_of_lt hx]; exact hb.2.1
      · rw [hsub, Nat.land_comm, land_add_two_pow_left_of_lt hlt2, Nat.land_comm]; exact hb.2.2
    · intro a ha; simp only [S_hi, Finset.mem_coe, Finset.mem_filter] at ha; dsimp only; omega
    · intro b _; dsimp only; exact Nat.add_sub_cancel_left _ _
  have hS_lo : S_lo = oneOneSplits (2 ^ k + x) y (2 ^ k + z) := by
    ext a; simp only [S_lo, S, Finset.mem_filter, mem_oneOneSplits_iff]
    constructor
    · rintro ⟨⟨hle, hx1, hz1⟩, hlt⟩
      exact ⟨hle, by rwa [land_add_two_pow_left_of_lt (by omega : a < 2 ^ k)], hz1⟩
    · rintro ⟨hle, hx1, hz1⟩
      have ha_lt : a < 2 ^ k :=
        lt_two_pow_of_add_two_pow_land_eq_zero hx (lt_of_le_of_lt hle hhi) hx1
      exact ⟨⟨hle, by rwa [land_add_two_pow_left_of_lt ha_lt] at hx1, hz1⟩, by omega⟩
  rw [culamCount_def, hpart, hS_hi, hS_lo]; simp only [culamCount_def]

/-- Part 1 of `\label{four-parts-containment}`: when `y < 2 ^ (k + 1)`,
`culamPart 1 y k = culamPart 2 y k`. -/
theorem culamPart_one_eq_two {y k : ℕ} (hhi : y < 2 ^ (k + 1)) :
    culamPart 1 y k = culamPart 2 y k := by
  funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  simp only [culamPart_one, culamPart_two, culam_def]
  congr 2; exact culamCount_part_one_eq_two hhi hx hz

/-- Part 2 of `\label{four-parts-containment}`: when `2 ^ k ≤ y < 2 ^ (k + 1)`,
`cavemanBlockSMul 2 (culamPart 3 y k) p ≤ culamPart 2 y k p`. -/
theorem cavemanBlockSMul_two_culamPart_three_le {y k : ℕ}
    (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) (p : Fin (2 ^ k) × Fin (2 ^ k)) :
    cavemanBlockSMul 2 (culamPart 3 y k) p ≤ culamPart 2 y k p := by
  rcases p with ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  simp only [cavemanBlockSMul_apply, culamPart_three, culamPart_two]
  have hcount := culamCount_add_two_pow_eq hlo hhi hx hz
  rw [culam_def, culam_def]
  change min (2 * min (culamCount y (2 ^ k + x) (2 ^ k + z)) 2) 2 ≤
    min (culamCount y x (2 ^ k + z)) 2
  by_cases h0 : culamCount y (2 ^ k + x) (2 ^ k + z) = 0
  · simp [h0]
  · have hne : (oneOneSplits (2 ^ k + x) y (2 ^ k + z)).Nonempty :=
      Finset.card_pos.mp (by rw [← culamCount_def]; omega)
    obtain ⟨a, ha⟩ := oneOneSplits_sub_two_pow_nonempty_of_part_three hlo hhi hx hz hne
    have hpos : 0 < culamCount (y - 2 ^ k) x z := by
      rw [culamCount_def]; exact Finset.card_pos.mpr ⟨a, ha⟩
    omega

/-- Part 3 of `\label{four-parts-containment}`: when `2 ^ k ≤ y < 2 ^ (k + 1)`,
`culamPart 0 y k = cavemanBlockSMul 2 (culamPart 2 y k)`. -/
theorem culamPart_zero_eq_smul_two {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    culamPart 0 y k = cavemanBlockSMul 2 (culamPart 2 y k) := by
  funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  simp only [culamPart_zero, cavemanBlockSMul_apply, culamPart_two]
  apply Fin.ext
  rw [culam_def, cavemanMul_val, culam_def]
  change min (culamCount y x z) 2 = min (2 * min (culamCount y x (2 ^ k + z)) 2) 2
  by_cases h0 : culamCount y x (2 ^ k + z) = 0
  · have hzero : culamCount y x z = 0 := by
      rw [culamCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro a ha
      have ha' := mem_oneOneSplits_iff.mp ha
      rcases lt_or_ge (y - a) (2 ^ k) with hb_lt | hb_ge
      · have hm : a ∈ oneOneSplits x y (2 ^ k + z) := mem_oneOneSplits_iff.mpr
          ⟨ha'.1, ha'.2.1, by
            rw [Nat.land_comm, land_add_two_pow_left_of_lt hb_lt, Nat.land_comm]
            exact ha'.2.2⟩
        have hpos : 0 < culamCount y x (2 ^ k + z) := by
          rw [culamCount_def]; exact Finset.card_pos.mpr ⟨a, hm⟩
        omega
      · have ha_lt : a < 2 ^ k := by rw [pow_succ'] at hhi; omega
        have hsub : y - (2 ^ k + a) < 2 ^ k := by rw [pow_succ'] at hhi; omega
        have hm : 2 ^ k + a ∈ oneOneSplits x y (2 ^ k + z) := by
          rw [mem_oneOneSplits_iff]
          refine ⟨by omega, by rw [land_add_two_pow_right_of_lt hx]; exact ha'.2.1, ?_⟩
          have heq : y - a = 2 ^ k + (y - (2 ^ k + a)) := by omega
          have hbz := ha'.2.2
          rw [heq, land_add_two_pow_left_of_lt hz] at hbz
          rwa [Nat.land_comm, land_add_two_pow_left_of_lt hsub, Nat.land_comm]
        have hpos : 0 < culamCount y x (2 ^ k + z) := by
          rw [culamCount_def]; exact Finset.card_pos.mpr ⟨2 ^ k + a, hm⟩
        omega
    simp [h0, hzero]
  · have hne : (oneOneSplits x y (2 ^ k + z)).Nonempty :=
      Finset.card_pos.mp (by rw [← culamCount_def]; omega)
    obtain ⟨a, ha⟩ := hne
    rw [mem_oneOneSplits_iff] at ha
    have hb_lt : y - a < 2 ^ k :=
      lt_two_pow_of_add_two_pow_land_eq_zero hz (lt_of_le_of_lt (Nat.sub_le y a) hhi)
        (by rw [Nat.land_comm]; exact ha.2.2)
    have hbz : (y - a) &&& z = 0 := by
      have := ha.2.2; rwa [Nat.land_comm, land_add_two_pow_left_of_lt hb_lt, Nat.land_comm] at this
    have htwo : 2 ≤ culamCount y x z := by
      rw [culamCount_def]
      rcases lt_or_ge a (2 ^ k) with ha_lt | ha_ge
      · obtain ⟨I, _, hsumI⟩ := exists_mod_two_pow_split_of_add_ge ha_lt hb_lt (by omega)
        have hmem1 : a ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨ha.1, ha.2.1, hbz⟩
        have hmem2 : 2 ^ k + a % 2 ^ I ∈ oneOneSplits x y z := by
          rw [mem_oneOneSplits_iff]; refine ⟨by omega, ?_, ?_⟩
          · rw [land_add_two_pow_right_of_lt hx]; exact land_mod_two_pow_right ha.2.1
          · have hsub : y - (2 ^ k + a % 2 ^ I) = (y - a) % 2 ^ I := by omega
            rw [hsub, Nat.land_comm]
            exact land_mod_two_pow_right (by rwa [Nat.land_comm])
        exact Finset.one_lt_card.mpr ⟨a, hmem1, 2 ^ k + a % 2 ^ I, hmem2, by omega⟩
      · have ha_sub : a - 2 ^ k < 2 ^ k := by
          have : a < 2 ^ (k + 1) := lt_of_le_of_lt ha.1 hhi; rw [pow_succ'] at this; omega
        have hmem1 : a ∈ oneOneSplits x y z := mem_oneOneSplits_iff.mpr ⟨ha.1, ha.2.1, hbz⟩
        have hmem2 : a - 2 ^ k ∈ oneOneSplits x y z := by
          rw [mem_oneOneSplits_iff]; refine ⟨by omega, ?_, ?_⟩
          · have h1 := ha.2.1
            rwa [show a = 2 ^ k + (a - 2 ^ k) by omega, land_add_two_pow_right_of_lt hx] at h1
          · have heq : y - (a - 2 ^ k) = 2 ^ k + (y - a) := by omega
            rw [heq, land_add_two_pow_left_of_lt hz]; exact hbz
        exact Finset.one_lt_card.mpr ⟨a, hmem1, a - 2 ^ k, hmem2, by
          have := Nat.two_pow_pos k; omega⟩
    omega

/-- Combined statement of `\label{four-parts-containment}`: for `2 ^ k ≤ y < 2 ^ (k + 1)`,
`culamPart 1 y k = culamPart 2 y k`, `cavemanBlockSMul 2 (culamPart 3 y k) ≤ culamPart 2 y k`, and
`culamPart 0 y k = cavemanBlockSMul 2 (culamPart 2 y k)`. -/
theorem four_parts_containment {y k : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    culamPart 1 y k = culamPart 2 y k ∧
      (∀ p, cavemanBlockSMul 2 (culamPart 3 y k) p ≤ culamPart 2 y k p) ∧
      culamPart 0 y k = cavemanBlockSMul 2 (culamPart 2 y k) :=
  ⟨culamPart_one_eq_two hhi, cavemanBlockSMul_two_culamPart_three_le hlo hhi,
    culamPart_zero_eq_smul_two hlo hhi⟩

/-! ### Left-extension recurrences (`\label{outside}` / `\label{adding-to-left}`) -/

private theorem land_add_one_of_even_local {a z : ℕ} (ha : a % 2 = 0) (hz : z % 2 = 0) :
    (a + 1) &&& z = 0 ↔ a &&& z = 0 := by
  have hdiv : ∀ i, (a + 1) / 2 ^ (i + 1) = a / 2 ^ (i + 1) := fun i ↦ by
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
    congr 1; omega
  rw [Nat.eq_iff_testBit_eq, Nat.eq_iff_testBit_eq]
  refine forall_congr' fun i ↦ ?_
  rcases i with _ | i
  · simp [Nat.testBit_zero, hz]
  · rw [Nat.testBit_land, Nat.testBit_land, Nat.testBit_eq_decide_div_mod_eq (x := a + 1),
      Nat.testBit_eq_decide_div_mod_eq (x := a), hdiv i]

private theorem land_add_one_of_even_right_local {x a : ℕ} (hx : x % 2 = 0) (ha : a % 2 = 0) :
    x &&& (a + 1) = 0 ↔ x &&& a = 0 := by
  rw [Nat.land_comm, land_add_one_of_even_local ha hx, Nat.land_comm]

private theorem nonempty_splits_pow_two_of_succ {d u v : ℕ} (hd : 0 < d)
    (hne : (oneOneSplits u (2 ^ d + 1) v).Nonempty) :
    (oneOneSplits u (2 ^ d) v).Nonempty := by
  obtain ⟨a, ha⟩ := hne
  rw [mem_oneOneSplits_iff] at ha
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d_even : 2 ^ d % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hd.ne')
  rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
  · have hodd_b : (2 ^ d + 1 - a) % 2 = 1 := by omega
    have hv : v % 2 = 0 := by
      have h0 := congrArg (·.testBit 0) ha.2.2
      rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero, hodd_b] at h0
      simp at h0; omega
    refine ⟨a, mem_oneOneSplits_iff.mpr ⟨by omega, ha.2.1, ?_⟩⟩
    have hev_b : (2 ^ d - a) % 2 = 0 := by omega
    have hsub : 2 ^ d + 1 - a = (2 ^ d - a) + 1 := by omega
    have hzb := ha.2.2; rw [hsub, land_add_one_of_even_local hev_b hv] at hzb; exact hzb
  · have hu : u % 2 = 0 := by
      have h0 := congrArg (·.testBit 0) ha.2.1
      rw [Nat.testBit_land, Nat.zero_testBit, Nat.testBit_zero, Nat.testBit_zero, ha2] at h0
      simp at h0; omega
    refine ⟨a - 1, mem_oneOneSplits_iff.mpr ⟨by omega, ?_, by
      rw [show 2 ^ d - (a - 1) = 2 ^ d + 1 - a by omega]; exact ha.2.2⟩⟩
    have ha1 : (a - 1) % 2 = 0 := by omega
    have heq : a = (a - 1) + 1 := by omega
    have hxa := ha.2.1; rw [heq, land_add_one_of_even_right_local hu ha1] at hxa; exact hxa

/-- Pointwise `\label{adding-to-left}` / `\label{outside}`: for `k ≤ ℓ`, `2 ^ k ≤ y < 2 ^ (k + 1)`,
and `x, z < 2 ^ (ℓ + 1)`, `culam (2 ^ ℓ + y) x z` equals the caveman combination of
`culam (2 ^ (ℓ - k))`, `culam (2 ^ (ℓ - k) + 1)` at `(x / 2 ^ k, z / 2 ^ k)` with
`culamPart 3 y k` and `culamPart 2 y k` at `(x % 2 ^ k, z % 2 ^ k)`. -/
theorem adding_to_left {k ℓ y x z : ℕ} (hkℓ : k ≤ ℓ) (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1))
    (hx : x < 2 ^ (ℓ + 1)) (hz : z < 2 ^ (ℓ + 1)) :
    culam (2 ^ ℓ + y) x z =
      cavemanAdd
        (cavemanMul (culam (2 ^ (ℓ - k)) (x / 2 ^ k) (z / 2 ^ k))
          (culamPart 3 y k (⟨x % 2 ^ k, Nat.mod_lt x (Nat.two_pow_pos k)⟩,
            ⟨z % 2 ^ k, Nat.mod_lt z (Nat.two_pow_pos k)⟩)))
        (cavemanMul (culam (2 ^ (ℓ - k) + 1) (x / 2 ^ k) (z / 2 ^ k))
          (culamPart 2 y k (⟨x % 2 ^ k, Nat.mod_lt x (Nat.two_pow_pos k)⟩,
            ⟨z % 2 ^ k, Nat.mod_lt z (Nat.two_pow_pos k)⟩))) := by
  let P := 2 ^ k
  have hP : 0 < P := Nat.two_pow_pos k
  let D := 2 ^ (ℓ - k)
  have hPD : 2 ^ ℓ = P * D := by rw [← pow_add, Nat.add_sub_cancel' hkℓ]
  have hy_decomp : 2 ^ ℓ + y = P * (D + 1) + (y - P) := by
    rw [Nat.mul_add, Nat.mul_one, ← hPD]; omega
  let S := oneOneSplits x (2 ^ ℓ + y) z
  let T₁ := S.filter fun a ↦ a % P + (2 ^ ℓ + y - a) % P < P
  let T₂ := S.filter fun a ↦ ¬ a % P + (2 ^ ℓ + y - a) % P < P
  have hpart : S.card = T₁.card + T₂.card :=
    (Finset.card_filter_add_card_filter_not (s := S) _).symm
  let x' := x / P; let z' := z / P
  let x'' := x % P; let z'' := z % P
  have hx'' : x'' < P := Nat.mod_lt x hP
  have hz'' : z'' < P := Nat.mod_lt z hP
  have hy_sub : y - P < P := by rw [pow_succ'] at hhi; omega
  have hT₁ : T₁.card = culamCount (D + 1) x' z' * culamCount (y - P) x'' z'' := by
    rw [culamCount_def, culamCount_def, ← Finset.card_product]
    refine Finset.card_nbij' (fun a ↦ (a / P, a % P)) (fun q ↦ P * q.1 + q.2) ?_ ?_ ?_ ?_
    · intro a ha; simp only [T₁, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        mem_oneOneSplits_iff] at ha ⊢
      obtain ⟨⟨hle, hxa, hzb⟩, hlt⟩ := ha
      have ha_mod : a % P < P := Nat.mod_lt a hP
      have hdm : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
      have hb_mod_eq : (2 ^ ℓ + y - a) % P + a % P + P * ((2 ^ ℓ + y - a) / P + a / P) =
          P * (D + 1) + (y - P) := by
        have hdm2 := Nat.div_add_mod (2 ^ ℓ + y - a) P
        rw [Nat.mul_add, ← hy_decomp]; omega
      have hmod_sum : a % P + (2 ^ ℓ + y - a) % P = y - P := by
        have hm := congrArg (· % P) hb_mod_eq
        conv_lhs at hm => rw [Nat.add_comm _ (P * _), Nat.mul_add_mod]
        conv_rhs at hm => rw [Nat.mul_add_mod]
        rw [Nat.add_comm _ (a % P), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt hy_sub] at hm
        omega
      have hdiv_sum : a / P + (2 ^ ℓ + y - a) / P = D + 1 := by
        rw [Nat.add_comm ((2 ^ ℓ + y - a) % P), hmod_sum] at hb_mod_eq
        have : P * ((2 ^ ℓ + y - a) / P + a / P) = P * (D + 1) := by omega
        exact (Nat.add_comm _ _).trans (Nat.eq_of_mul_eq_mul_left hP this)
      rw [land_two_pow_decomp_iff k] at hxa hzb
      have hb_div : (2 ^ ℓ + y - a) / P = D + 1 - a / P := Nat.eq_sub_of_add_eq' hdiv_sum
      have hb_mod : (2 ^ ℓ + y - a) % P = y - P - a % P := by omega
      rw [hb_div] at hzb; rw [hb_mod] at hzb
      exact ⟨⟨by omega, hxa.1, hzb.1⟩, ⟨by omega, hxa.2, hzb.2⟩⟩
    · rintro ⟨a', a''⟩ hq; simp only [T₁, S, Finset.mem_coe, Finset.mem_product,
        Finset.mem_filter, mem_oneOneSplits_iff] at hq ⊢
      obtain ⟨⟨ha', hxa', hzb'⟩, ⟨ha'', hxa'', hzb''⟩⟩ := hq
      have ha''_lt : a'' < P := lt_of_le_of_lt ha'' hy_sub
      have hb''_lt : y - P - a'' < P := by omega
      have hle : P * a' + a'' ≤ 2 ^ ℓ + y := by
        have h1 : P * a' ≤ P * (D + 1) := Nat.mul_le_mul_left P ha'
        rw [hy_decomp]; omega
      have hdiv : (P * a' + a'') / P = a' := by
        rw [Nat.mul_add_div hP, Nat.div_eq_of_lt ha''_lt, Nat.add_zero]
      have hmod : (P * a' + a'') % P = a'' := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha''_lt]
      have hsub : 2 ^ ℓ + y - (P * a' + a'') = P * (D + 1 - a') + (y - P - a'') := by
        have : P * (D + 1) = P * (D + 1 - a') + P * a' := by
          rw [← Nat.mul_add, Nat.sub_add_cancel ha']
        rw [hy_decomp]; omega
      have hb_div : (2 ^ ℓ + y - (P * a' + a'')) / P = D + 1 - a' := by
        rw [hsub, Nat.mul_add_div hP, Nat.div_eq_of_lt hb''_lt, Nat.add_zero]
      have hb_mod : (2 ^ ℓ + y - (P * a' + a'')) % P = y - P - a'' := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hb''_lt]
      refine ⟨⟨hle, ?_, ?_⟩, ?_⟩
      · rw [land_two_pow_decomp_iff k, hdiv, hmod]; exact ⟨hxa', hxa''⟩
      · rw [land_two_pow_decomp_iff k, hb_div, hb_mod]; exact ⟨hzb', hzb''⟩
      · rw [hmod, hb_mod]; omega
    · intro a _; dsimp only; exact Nat.div_add_mod a P
    · rintro ⟨a', a''⟩ hq; simp only [Finset.mem_coe, Finset.mem_product, mem_oneOneSplits_iff]
        at hq
      have ha''_lt : a'' < P := lt_of_le_of_lt hq.2.1 hy_sub
      ext <;> dsimp only
      · rw [Nat.mul_add_div hP, Nat.div_eq_of_lt ha''_lt, Nat.add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha''_lt]
  have hT₂ : T₂.card = culamCount D x' z' * culamCount y (P + x'') (P + z'') := by
    rw [culamCount_def, culamCount_def, ← Finset.card_product]
    refine Finset.card_nbij' (fun a ↦ (a / P, a % P)) (fun q ↦ P * q.1 + q.2) ?_ ?_ ?_ ?_
    · intro a ha; simp only [T₂, S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product,
        mem_oneOneSplits_iff] at ha ⊢
      obtain ⟨⟨hle, hxa, hzb⟩, hge⟩ := ha
      have ha_mod : a % P < P := Nat.mod_lt a hP
      have hb_mod : (2 ^ ℓ + y - a) % P < P := Nat.mod_lt _ hP
      have hdm : a = P * (a / P) + a % P := (Nat.div_add_mod a P).symm
      have hb_mod_eq : (2 ^ ℓ + y - a) % P + a % P + P * ((2 ^ ℓ + y - a) / P + a / P) =
          P * D + y := by
        have hdm2 := Nat.div_add_mod (2 ^ ℓ + y - a) P
        rw [Nat.mul_add, ← hPD]; omega
      have hmod_sum : a % P + (2 ^ ℓ + y - a) % P = y := by
        have hm := congrArg (· % P) hb_mod_eq
        conv_lhs at hm => rw [Nat.add_comm _ (P * _), Nat.mul_add_mod]
        conv_rhs at hm => rw [Nat.mul_add_mod]
        have hm2 : (2 ^ ℓ + y - a) % P + a % P - P = y - P := by
          have : ((2 ^ ℓ + y - a) % P + a % P) % P = (2 ^ ℓ + y - a) % P + a % P - P := by
            rw [Nat.mod_eq_sub_mod (by omega : P ≤ _), Nat.mod_eq_of_lt (by omega)]
          have : y % P = y - P := by
            rw [Nat.mod_eq_sub_mod hlo, Nat.mod_eq_of_lt hy_sub]
          omega
        omega
      have hdiv_sum : a / P + (2 ^ ℓ + y - a) / P = D := by
        rw [Nat.add_comm ((2 ^ ℓ + y - a) % P), hmod_sum] at hb_mod_eq
        have : P * ((2 ^ ℓ + y - a) / P + a / P) = P * D := by omega
        exact (Nat.add_comm _ _).trans (Nat.eq_of_mul_eq_mul_left hP this)
      rw [land_two_pow_decomp_iff k] at hxa hzb
      have hb_div : (2 ^ ℓ + y - a) / P = D - a / P := Nat.eq_sub_of_add_eq' hdiv_sum
      have hb_mod_sub : (2 ^ ℓ + y - a) % P = y - a % P := by omega
      rw [hb_div] at hzb; rw [hb_mod_sub] at hzb
      refine ⟨⟨by omega, hxa.1, hzb.1⟩, ⟨by omega,
        by rw [land_add_two_pow_left_of_lt ha_mod]; exact hxa.2, ?_⟩⟩
      rw [Nat.land_comm, land_add_two_pow_left_of_lt (by omega : y - a % P < P), Nat.land_comm]
      exact hzb.2
    · rintro ⟨a', a''⟩ hq; simp only [T₂, S, Finset.mem_coe, Finset.mem_product,
        Finset.mem_filter, mem_oneOneSplits_iff] at hq ⊢
      obtain ⟨⟨ha', hxa', hzb'⟩, ⟨hle'', hxa'', hzb''⟩⟩ := hq
      have ha''_lt : a'' < P :=
        lt_two_pow_of_add_two_pow_land_eq_zero hx'' (lt_of_le_of_lt hle'' hhi) hxa''
      have hb''_lt : y - a'' < P :=
        lt_two_pow_of_add_two_pow_land_eq_zero hz'' (lt_of_le_of_lt (Nat.sub_le y a'') hhi)
          (by rwa [Nat.land_comm] at hzb'')
      have hle : P * a' + a'' ≤ 2 ^ ℓ + y := by
        have h1 : P * a' ≤ P * D := Nat.mul_le_mul_left P ha'
        rw [hPD]; omega
      have hdiv : (P * a' + a'') / P = a' := by
        rw [Nat.mul_add_div hP, Nat.div_eq_of_lt ha''_lt, Nat.add_zero]
      have hmod : (P * a' + a'') % P = a'' := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha''_lt]
      have hsub : 2 ^ ℓ + y - (P * a' + a'') = P * (D - a') + (y - a'') := by
        have : P * D = P * (D - a') + P * a' := by rw [← Nat.mul_add, Nat.sub_add_cancel ha']
        rw [hPD]; omega
      have hb_div : (2 ^ ℓ + y - (P * a' + a'')) / P = D - a' := by
        rw [hsub, Nat.mul_add_div hP, Nat.div_eq_of_lt hb''_lt, Nat.add_zero]
      have hb_mod : (2 ^ ℓ + y - (P * a' + a'')) % P = y - a'' := by
        rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hb''_lt]
      refine ⟨⟨hle, ?_, ?_⟩, ?_⟩
      · rw [land_two_pow_decomp_iff k, hdiv, hmod]
        exact ⟨hxa', by rwa [land_add_two_pow_left_of_lt ha''_lt] at hxa''⟩
      · rw [land_two_pow_decomp_iff k, hb_div, hb_mod]
        exact ⟨hzb', by rwa [Nat.land_comm, land_add_two_pow_left_of_lt hb''_lt,
          Nat.land_comm] at hzb''⟩
      · rw [hmod, hb_mod]; omega
    · intro a _; dsimp only; exact Nat.div_add_mod a P
    · rintro ⟨a', a''⟩ hq; simp only [Finset.mem_coe, Finset.mem_product, mem_oneOneSplits_iff]
        at hq
      have ha''_lt : a'' < P :=
        lt_two_pow_of_add_two_pow_land_eq_zero hx'' (lt_of_le_of_lt hq.2.1 hhi) hq.2.2.1
      ext <;> dsimp only
      · rw [Nat.mul_add_div hP, Nat.div_eq_of_lt ha''_lt, Nat.add_zero]
      · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha''_lt]
  have hCS_to_C0 : culamCount y (P + x'') (P + z'') ≠ 0 → culamCount (y - P) x'' z'' ≠ 0 := by
    intro hne h0
    have hne' : (oneOneSplits (P + x'') y (P + z'')).Nonempty :=
      Finset.card_pos.mp (by rw [← culamCount_def]; omega)
    obtain ⟨a, ha⟩ := oneOneSplits_sub_two_pow_nonempty_of_part_three hlo hhi hx'' hz'' hne'
    have hpos : 0 < culamCount (y - P) x'' z'' := by
      rw [culamCount_def]; exact Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hB_to_A : culamCount (D + 1) x' z' ≠ 0 →
      culamCount D x' z' ≠ 0 ∨ 2 ≤ culamCount (D + 1) x' z' := by
    intro hB
    rcases Nat.eq_zero_or_pos (ℓ - k) with hd0 | hd_pos
    · have hD : D = 1 := by dsimp [D]; rw [hd0, pow_zero]
      have hℓ_eq : ℓ = k := by omega
      have hx' : x' < 2 := by
        dsimp [x']; rw [Nat.div_lt_iff_lt_mul hP]
        have heq : 2 ^ (ℓ + 1) = 2 * P := by rw [hℓ_eq]; exact pow_succ' 2 k
        omega
      have hz' : z' < 2 := by
        dsimp [z']; rw [Nat.div_lt_iff_lt_mul hP]
        have heq : 2 ^ (ℓ + 1) = 2 * P := by rw [hℓ_eq]; exact pow_succ' 2 k
        omega
      rw [hD]
      interval_cases x' <;> interval_cases z'
      · left; intro h0
        have hc : culam 1 0 0 = 2 := by rw [culam_one_eq_if]; decide
        have hv := congrArg Fin.val hc; rw [culam_def] at hv; dsimp only at hv; omega
      · left; intro h0
        have hc : culam 1 0 1 = 1 := by rw [culam_one_eq_if]; decide
        have hv := congrArg Fin.val hc; rw [culam_def] at hv; dsimp only at hv; omega
      · left; intro h0
        have hc : culam 1 1 0 = 1 := by rw [culam_one_eq_if]; decide
        have hv := congrArg Fin.val hc; rw [culam_def] at hv; dsimp only at hv; omega
      · right
        have hs : oneOneSplits 1 (1 + 1) 1 = {0, 2} := by
          ext a; simp only [mem_oneOneSplits_iff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨ha, _⟩ ↦ by interval_cases a <;> simp_all,
            by rintro (rfl | rfl) <;> decide⟩
        rw [culamCount_def, hs]; decide
    · left
      have hne : (oneOneSplits x' (D + 1) z').Nonempty :=
        Finset.card_pos.mp (by rw [← culamCount_def]; omega)
      obtain ⟨a, ha⟩ := nonempty_splits_pow_two_of_succ hd_pos hne
      have hpos : 0 < culamCount D x' z' := by
        rw [culamCount_def]; exact Finset.card_pos.mpr ⟨a, ha⟩
      omega
  have hcount_L := culamCount_add_two_pow_eq hlo hhi hx'' hz''
  have hgoal := min_two_adding_to_left (culamCount D x' z') (culamCount (D + 1) x' z')
    (culamCount (y - P) x'' z'') (culamCount y (P + x'') (P + z'')) hCS_to_C0 hB_to_A
  have hA : (⟨min (culamCount D x' z') 2, by omega⟩ : Fin 3) =
      culam (2 ^ (ℓ - k)) (x / 2 ^ k) (z / 2 ^ k) := by
    apply Fin.ext; rw [culam_def]
  have hB : (⟨min (culamCount (D + 1) x' z') 2, by omega⟩ : Fin 3) =
      culam (2 ^ (ℓ - k) + 1) (x / 2 ^ k) (z / 2 ^ k) := by
    apply Fin.ext; rw [culam_def]
  have hS : (⟨min (culamCount y (P + x'') (P + z'')) 2, by omega⟩ : Fin 3) =
      culamPart 3 y k (⟨x'', hx''⟩, ⟨z'', hz''⟩) := by
    apply Fin.ext; rw [culamPart_three, culam_def]
  have hL : (⟨min (culamCount (y - P) x'' z'' + culamCount y (P + x'') (P + z'')) 2,
      by omega⟩ : Fin 3) = culamPart 2 y k (⟨x'', hx''⟩, ⟨z'', hz''⟩) := by
    apply Fin.ext; rw [culamPart_two, culam_def]; dsimp only [x'', z'', P]; rw [← hcount_L]
  rw [hA, hB, hS, hL] at hgoal
  apply Fin.ext; rw [culam_def]; dsimp only; rw [culamCount_def]; change min S.card 2 = _
  rw [hpart, hT₁, hT₂]
  exact hgoal

/-- Block-tensor form of `\label{adding-to-left}` / `\label{outside}` on
`Fin (2 ^ (m + 1 + k)) × Fin (2 ^ (m + 1 + k))` (taking `ℓ = m + k`). -/
theorem adding_to_left_blockTensor {m k y : ℕ} (hlo : 2 ^ k ≤ y) (hhi : y < 2 ^ (k + 1)) :
    (fun p : Fin (2 ^ (m + 1 + k)) × Fin (2 ^ (m + 1 + k)) ↦
        culam (2 ^ (m + k) + y) p.1.val p.2.val) =
      cavemanBlockAdd
        (cavemanBlockTensor
          (fun q : Fin (2 ^ (m + 1)) × Fin (2 ^ (m + 1)) ↦ culam (2 ^ m) q.1.val q.2.val)
          (culamPart 3 y k))
        (cavemanBlockTensor
          (fun q : Fin (2 ^ (m + 1)) × Fin (2 ^ (m + 1)) ↦ culam (2 ^ m + 1) q.1.val q.2.val)
          (culamPart 2 y k)) := by
  funext ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  have hℓ : m + 1 + k = m + k + 1 := by omega
  have hsub : m + k - k = m := by omega
  have heq := adding_to_left (k := k) (ℓ := m + k) (by omega) hlo hhi (hℓ ▸ hx) (hℓ ▸ hz)
  simp only [hsub, cavemanBlockAdd_apply, cavemanBlockTensor_apply] at heq ⊢
  exact heq

/-! ### Non-vacuity and concrete benchmark witnesses -/

/-- Non-vacuity witness for `\label{adding-to-right}`: `culam 10 3 2` matches the tensor formula
at `d = 1, y = 5`. -/
theorem adding_to_right_five_witness :
    culam (2 ^ 1 * 5) 3 2 =
      cavemanFunAdd (cavemanGridTensor 1 (culam 4) (tileE₁ 1))
        (cavemanGridTensor 1 (culam 5) (tileE₂ 1)) 3 2 :=
  congrFun (congrFun (culam_two_pow_mul_eq_tensor (d := 1) (y := 5) (by decide) ⟨2, rfl⟩) 3) 2

/-- Non-vacuity witness for Figure `\label{four-parts}` (`y = 27`, `k = 4`): quadrant equality,
containment `2 *̂ culamPart 3 ≤ culamPart 2`, and `culamPart 0 = 2 *̂ culamPart 2`. -/
theorem culam_twenty_seven_parts_witness :
    culamPart 1 27 4 = culamPart 2 27 4 ∧
      (∀ p, cavemanBlockSMul 2 (culamPart 3 27 4) p ≤ culamPart 2 27 4 p) ∧
      culamPart 0 27 4 = cavemanBlockSMul 2 (culamPart 2 27 4) :=
  four_parts_containment (y := 27) (k := 4) (by decide) (by decide)

/-- Non-vacuity witness for Figure `\label{fig:double-ended-hierarchy}` (`273 = 2 ^ 8 + 17`,
`k = 4, ℓ = 8`): `culam 273` on `B₉` satisfies the left-extension tensor formula from `culam 17`. -/
theorem adding_to_left_273_witness :
    (fun p : Fin (2 ^ (4 + 1 + 4)) × Fin (2 ^ (4 + 1 + 4)) ↦
        culam (2 ^ (4 + 4) + 17) p.1.val p.2.val) =
      cavemanBlockAdd
        (cavemanBlockTensor
          (fun q : Fin (2 ^ (4 + 1)) × Fin (2 ^ (4 + 1)) ↦ culam (2 ^ 4) q.1.val q.2.val)
          (culamPart 3 17 4))
        (cavemanBlockTensor
          (fun q : Fin (2 ^ (4 + 1)) × Fin (2 ^ (4 + 1)) ↦ culam (2 ^ 4 + 1) q.1.val q.2.val)
          (culamPart 2 17 4)) :=
  adding_to_left_blockTensor (m := 4) (k := 4) (y := 17) (by decide) (by decide)

end Papers.arxiv_2211_14229
