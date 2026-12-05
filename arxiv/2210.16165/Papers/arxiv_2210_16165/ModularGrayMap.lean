module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manish K Gupta, "On Modular Gray Map", arXiv:2210.16165 (v1), https://arxiv.org/abs/2210.16165.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2210_16165.CarletGray
public import Papers.arxiv_2210_16165.StandardForm

/-!
# The Modular Gray Map over $\mathbb{Z}_{2^s}$

This module formalizes the modular Gray map $\eta^s_g : \mathbb{Z}_{2^s} \to
(\mathbb{Z}_{2^{s-1}})^2$ and its coordinatewise word and generator-matrix extensions under
standard Lean axioms: the four-part partition of $\mathbb{Z}_{2^s}$, the piecewise definition and
binary-digit characterization of $\eta^s_g$, explicit evaluations for $s = 2, 3, 4$ and
specialization at $s = 2$ to the classical binary Gray isometry, homogeneous weight and distance
isometry, its image as the length-`2` first-order Reed-Muller code over $\mathbb{Z}_{2^{s-1}}$,
and coordinatewise extensions to words, length-`2n` tuples, and generator matrices.

## Main declarations

* `Papers.arxiv_2210_16165.modularGrayPart`,
  `Papers.arxiv_2210_16165.pairwise_disjoint_modularGrayPart`,
  `Papers.arxiv_2210_16165.iUnion_modularGrayPart`,
  `Papers.arxiv_2210_16165.natCard_modularGrayPart`: four-part interval partition of
  `ZMod (2 ^ s)`.
* `Papers.arxiv_2210_16165.modularGrayCoord`, `Papers.arxiv_2210_16165.val_modularGrayCoord`,
  `Papers.arxiv_2210_16165.padicDigit_modularGrayCoord_of_lt`,
  `Papers.arxiv_2210_16165.padicDigit_modularGrayCoord_top`,
  `Papers.arxiv_2210_16165.carletGrayCoord_modularGrayCoord`: coordinatewise modular Gray map
  and binary-digit factorization of Carlet's Gray map.
* `Papers.arxiv_2210_16165.modularGrayCoord_two_table`,
  `Papers.arxiv_2210_16165.modularGrayCoord_three_table`,
  `Papers.arxiv_2210_16165.modularGrayCoord_four_table`,
  `Papers.arxiv_2210_16165.hammingDist_modularGrayCoord_two`: value tables for $s = 2, 3, 4$
  and reduction at $s = 2$ to the ordinary Gray map.
* `Papers.arxiv_2210_16165.homogeneousWeight_modularGrayCoord`,
  `Papers.arxiv_2210_16165.homogeneousDist_modularGrayCoord`,
  `Papers.arxiv_2210_16165.modularGrayCoord_injective`: homogeneous weight and distance
  isometry.
* `Papers.arxiv_2210_16165.firstOrderRMTwoGenMatrix`,
  `Papers.arxiv_2210_16165.range_modularGrayCoord_eq_firstOrderRMTwo`,
  `Papers.arxiv_2210_16165.natCard_firstOrderRMTwo`,
  `Papers.arxiv_2210_16165.natCard_firstOrderRMTwo_sourceRing_ne_counterexample`: image as the
  length-`2` first-order Reed-Muller code over $\mathbb{Z}_{2^{s-1}}$.
* `Papers.arxiv_2210_16165.modularGray`, `Papers.arxiv_2210_16165.modularGrayFin`,
  `Papers.arxiv_2210_16165.modularGrayMatrix`: coordinatewise word, length-`2n`, and matrix
  extensions with homogeneous distance and minimum-weight preservation.

## Source correspondence

All references are to `mgray.tex` (`arXiv:2210.16165v1`):
* Section 3 (lines 310–331): partition sets $A_1, A_2, A_3, A_4$ and modular Gray map $\eta^s_g$.
* Section 3, Remark 1 (, lines 333–343): length-`2` first-order Reed-Muller image.
* Section 3, Remark 2 and Example 1 (lines 346–348, 357–407): $s = 2$ Gray map and $s = 2, 3, 4$
  tables.
* Section 3, Proposition 1 (lines 449–460): homogeneous weight and distance isometry.
* Section 3, Remarks 3 and 6 (lines 350–354, 466–470): coordinatewise extensions to words and
  generator matrices.

## Formalization Notes

In `mgray.tex` line 335 (`arXiv:2210.16165v1`, Remark 1 ), the ambient ring of the
length-`2` first-order Reed-Muller image code of $\eta^s_g$ is printed as $\mathbb{Z}_{2^s}$
instead of the codomain ring $\mathbb{Z}_{2^{s-1}}$ (confirmed by the proof of Theorem 1 on
lines 417–420). Over $\mathbb{Z}_{2^{s-1}}$, `range_modularGrayCoord_eq_firstOrderRMTwo` and
`natCard_firstOrderRMTwo` show the generated code equals `Set.range (modularGrayCoord s)` of
cardinality $2^s$; over $\mathbb{Z}_{2^s}$ at $s = 2$,
`natCard_firstOrderRMTwo_sourceRing_ne_counterexample` shows the matrix generates all of
$(\mathbb{Z}_4)^2$ of cardinality $16 \neq 4$.
-/

public section

namespace Papers.arxiv_2210_16165

open Function Matrix

/-! ### Four-part partition of `ZMod (2 ^ s)` -/

section Partition

/-- The four consecutive interval subsets partitioning `ZMod (2 ^ s)` according to the top two
binary digits of `u.val`. -/
def modularGrayPart (s : ℕ) : Fin 4 → Set (ZMod (2 ^ s))
  | 0 => {u | u.val < 2 ^ (s - 2)}
  | 1 => {u | 2 ^ (s - 2) ≤ u.val ∧ u.val < 2 ^ (s - 1)}
  | 2 => {u | 2 ^ (s - 1) ≤ u.val ∧ u.val < 2 ^ (s - 1) + 2 ^ (s - 2)}
  | 3 => {u | 2 ^ (s - 1) + 2 ^ (s - 2) ≤ u.val ∧ u.val < 2 ^ (s - 1) + 2 ^ (s - 1)}

@[simp] theorem mem_modularGrayPart_zero {s : ℕ} {u : ZMod (2 ^ s)} :
    u ∈ modularGrayPart s 0 ↔ u.val < 2 ^ (s - 2) := Iff.rfl
@[simp] theorem mem_modularGrayPart_one {s : ℕ} {u : ZMod (2 ^ s)} :
    u ∈ modularGrayPart s 1 ↔ 2 ^ (s - 2) ≤ u.val ∧ u.val < 2 ^ (s - 1) := Iff.rfl
@[simp] theorem mem_modularGrayPart_two {s : ℕ} {u : ZMod (2 ^ s)} :
    u ∈ modularGrayPart s 2 ↔ 2 ^ (s - 1) ≤ u.val ∧ u.val < 2 ^ (s - 1) + 2 ^ (s - 2) := Iff.rfl
@[simp] theorem mem_modularGrayPart_three {s : ℕ} {u : ZMod (2 ^ s)} :
    u ∈ modularGrayPart s 3 ↔
      2 ^ (s - 1) + 2 ^ (s - 2) ≤ u.val ∧ u.val < 2 ^ (s - 1) + 2 ^ (s - 1) := Iff.rfl

/-- The four subsets `modularGrayPart s c` (`c : Fin 4`) are pairwise disjoint. -/
theorem pairwise_disjoint_modularGrayPart (s : ℕ) : Pairwise (Disjoint on modularGrayPart s) := by
  intro i j hij; rw [Function.onFun_apply, Set.disjoint_left]; intro u hui huj
  have hpos : 0 < 2 ^ (s - 2) := pow_pos (by decide : 0 < 2) (s - 2)
  have hle : 2 ^ (s - 2) ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mem_modularGrayPart_zero,
        mem_modularGrayPart_one, mem_modularGrayPart_two, mem_modularGrayPart_three] at hui huj
       omega)

/-- The four subsets `modularGrayPart s c` (`c : Fin 4`) cover `ZMod (2 ^ s)`. -/
theorem iUnion_modularGrayPart (s : ℕ) : (⋃ c : Fin 4, modularGrayPart s c) = Set.univ := by
  ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hlt : u.val < 2 ^ s := ZMod.val_lt u
  rcases s with _ | _ | t
  · exact ⟨0, by rw [mem_modularGrayPart_zero]; simp_all⟩
  · by_cases h0 : u.val = 0
    · exact ⟨0, by rw [mem_modularGrayPart_zero, h0]; simp⟩
    · exact ⟨2, by rw [mem_modularGrayPart_two]; simp at hlt; norm_num; omega⟩
  · have hpow1 : 2 ^ (t + 2 - 1) = 2 * 2 ^ t := pow_succ' 2 t
    have hpow2 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_succ', pow_succ']; ring
    have hsub2 : 2 ^ (t + 2 - 2) = 2 ^ t := rfl
    by_cases h0 : u.val < 2 ^ t
    · exact ⟨0, h0⟩
    · by_cases h1 : u.val < 2 * 2 ^ t
      · exact ⟨1, by rw [mem_modularGrayPart_one, hsub2, hpow1]; omega⟩
      · by_cases h2 : u.val < 3 * 2 ^ t
        · exact ⟨2, by rw [mem_modularGrayPart_two, hsub2, hpow1]; omega⟩
        · exact ⟨3, by rw [mem_modularGrayPart_three, hsub2, hpow1]; omega⟩

/-- Uniform interval characterization of `modularGrayPart s c` for `2 ≤ s`. -/
theorem mem_modularGrayPart_iff_mul {s : ℕ} (hs : 2 ≤ s) (c : Fin 4) (u : ZMod (2 ^ s)) :
    u ∈ modularGrayPart s c ↔
      c.val * 2 ^ (s - 2) ≤ u.val ∧ u.val < (c.val + 1) * 2 ^ (s - 2) := by
  have hpow1 : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl
  · rw [mem_modularGrayPart_zero]; change _ ↔ 0 * _ ≤ _ ∧ _ < (0 + 1) * _; omega
  · rw [mem_modularGrayPart_one]; change _ ↔ 1 * _ ≤ _ ∧ _ < (1 + 1) * _; omega
  · rw [mem_modularGrayPart_two]; change _ ↔ 2 * _ ≤ _ ∧ _ < (2 + 1) * _; omega
  · rw [mem_modularGrayPart_three]; change _ ↔ 3 * _ ≤ _ ∧ _ < (3 + 1) * _; omega

private lemma mul_add_lt_two_pow {s : ℕ} (hs : 2 ≤ s) (c : Fin 4) (r : Fin (2 ^ (s - 2))) :
    c.val * 2 ^ (s - 2) + r.val < 2 ^ s := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  have hpow2 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_succ', pow_succ']; ring
  have hc : c.val * 2 ^ t ≤ 3 * 2 ^ t := Nat.mul_le_mul_right _ (Nat.le_of_lt_succ c.isLt)
  have hr : r.val < 2 ^ t := r.isLt
  change c.val * 2 ^ t + r.val < 2 ^ (t + 2); omega

/-- Explicit equivalence between `Fin (2 ^ (s - 2))` and `modularGrayPart s c` for `2 ≤ s`. -/
def modularGrayPartEquiv {s : ℕ} (hs : 2 ≤ s) (c : Fin 4) :
    Fin (2 ^ (s - 2)) ≃ modularGrayPart s c where
  toFun r := ⟨((c.val * 2 ^ (s - 2) + r.val : ℕ) : ZMod (2 ^ s)), by
    rw [mem_modularGrayPart_iff_mul hs, ZMod.val_natCast_of_lt (mul_add_lt_two_pow hs c r),
      add_mul, one_mul]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left r.isLt _⟩⟩
  invFun u := ⟨u.1.val - c.val * 2 ^ (s - 2), by
    have hu := (mem_modularGrayPart_iff_mul hs c u.1).mp u.2
    rw [add_mul, one_mul] at hu; omega⟩
  left_inv r := by
    ext; dsimp only; rw [ZMod.val_natCast_of_lt (mul_add_lt_two_pow hs c r)]; omega
  right_inv u := by
    have hu := (mem_modularGrayPart_iff_mul hs c u.1).mp u.2
    ext; dsimp only; rw [Nat.add_sub_cancel' hu.1, ZMod.natCast_zmod_val]

/-- For `2 ≤ s`, each subset `modularGrayPart s c` has cardinality `2 ^ (s - 2)`. -/
theorem natCard_modularGrayPart {s : ℕ} (hs : 2 ≤ s) (c : Fin 4) :
    Nat.card (modularGrayPart s c) = 2 ^ (s - 2) := by
  simpa using Nat.card_congr (modularGrayPartEquiv hs c).symm

end Partition

/-! ### Coordinatewise modular Gray map and binary-digit structure -/

section ModularGrayCoord

/-- The modular Gray map `η^s_g : ZMod (2 ^ s) → Fin 2 → ZMod (2 ^ (s - 1))` defined piecewise
across the four intervals of `ZMod (2 ^ s)`. -/
def modularGrayCoord (s : ℕ) (u : ZMod (2 ^ s)) : Fin 2 → ZMod (2 ^ (s - 1)) :=
  if u.val < 2 ^ (s - 2) then ![(u.val : ZMod (2 ^ (s - 1))), (u.val : ZMod (2 ^ (s - 1)))]
  else if u.val < 2 ^ (s - 1) then
    ![((u.val - 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1))), (u.val : ZMod (2 ^ (s - 1)))]
  else if u.val < 2 ^ (s - 1) + 2 ^ (s - 2) then
    ![((u.val - 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1))),
      ((u.val - 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1)))]
  else
    ![((u.val - 2 ^ (s - 1) : ℕ) : ZMod (2 ^ (s - 1))),
      ((u.val - 3 * 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1)))]

/-- Unfolds `modularGrayCoord s u` to its four-branch piecewise formula. -/
theorem modularGrayCoord_def (s : ℕ) (u : ZMod (2 ^ s)) :
    modularGrayCoord s u =
      if u.val < 2 ^ (s - 2) then ![(u.val : ZMod (2 ^ (s - 1))), (u.val : ZMod (2 ^ (s - 1)))]
      else if u.val < 2 ^ (s - 1) then
        ![((u.val - 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1))), (u.val : ZMod (2 ^ (s - 1)))]
      else if u.val < 2 ^ (s - 1) + 2 ^ (s - 2) then
        ![((u.val - 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1))),
          ((u.val - 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1)))]
      else
        ![((u.val - 2 ^ (s - 1) : ℕ) : ZMod (2 ^ (s - 1))),
          ((u.val - 3 * 2 ^ (s - 2) : ℕ) : ZMod (2 ^ (s - 1)))] := (rfl)

@[simp] theorem modularGrayCoord_zero (s : ℕ) : modularGrayCoord s 0 = 0 := by
  have hpos : 0 < 2 ^ (s - 2) := pow_pos (by decide) _
  rw [modularGrayCoord_def]; simp only [ZMod.val_zero, hpos, ↓reduceIte, Nat.cast_zero]
  ext b; fin_cases b <;> rfl

/-- Branch formula for `modularGrayCoord s u` when `u ∈ modularGrayPart s 0`. -/
theorem modularGrayCoord_of_mem_zero {s : ℕ} {u : ZMod (2 ^ s)} (hu : u ∈ modularGrayPart s 0) :
    modularGrayCoord s u = ![(u.val : ZMod (2 ^ (s - 1))), (u.val : ZMod (2 ^ (s - 1)))] := by
  rw [mem_modularGrayPart_zero] at hu; simp only [modularGrayCoord_def, hu, ↓reduceIte]

/-- Branch formula for `modularGrayCoord s u` when `u ∈ modularGrayPart s 1`. -/
theorem modularGrayCoord_of_mem_one {s : ℕ} {u : ZMod (2 ^ s)} (hu : u ∈ modularGrayPart s 1) :
    modularGrayCoord s u =
      ![(u.val : ZMod (2 ^ (s - 1))) - 2 ^ (s - 2), (u.val : ZMod (2 ^ (s - 1)))] := by
  rcases hu with ⟨hle, hlt⟩
  simp only [modularGrayCoord_def, Nat.not_lt.mpr hle, hlt, ↓reduceIte, Nat.cast_sub hle,
    Nat.cast_pow, Nat.cast_ofNat]

/-- Branch formula for `modularGrayCoord s u` when `u ∈ modularGrayPart s 2`. -/
theorem modularGrayCoord_of_mem_two {s : ℕ} {u : ZMod (2 ^ s)} (hu : u ∈ modularGrayPart s 2) :
    modularGrayCoord s u =
      ![(u.val : ZMod (2 ^ (s - 1))) - 2 ^ (s - 2),
        (u.val : ZMod (2 ^ (s - 1))) - 2 ^ (s - 2)] := by
  rcases hu with ⟨hle1, hlt2⟩
  have hle0 : 2 ^ (s - 2) ≤ u.val :=
    (Nat.pow_le_pow_right (by decide) (by omega : s - 2 ≤ s - 1)).trans hle1
  simp only [modularGrayCoord_def, Nat.not_lt.mpr hle0, Nat.not_lt.mpr hle1, hlt2, ↓reduceIte,
    Nat.cast_sub hle0, Nat.cast_pow, Nat.cast_ofNat]

/-- Branch formula for `modularGrayCoord s u` when `u ∈ modularGrayPart s 3`. -/
theorem modularGrayCoord_of_mem_three {s : ℕ} {u : ZMod (2 ^ s)} (hu : u ∈ modularGrayPart s 3) :
    modularGrayCoord s u =
      ![(u.val : ZMod (2 ^ (s - 1))) - 2 ^ (s - 1),
        (u.val : ZMod (2 ^ (s - 1))) - 3 * 2 ^ (s - 2)] := by
  rcases hu with ⟨hle3, _⟩
  have hu_lt : u.val < 2 ^ s := ZMod.val_lt u
  have hs : 2 ≤ s := by
    by_contra hlt
    rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp at hle3 hu_lt <;> omega
  have hpow1 : 2 ^ (s - 1) = 2 * 2 ^ (s - 2) := by
    rw [show s - 1 = (s - 2) + 1 by omega, pow_succ']
  simp only [modularGrayCoord_def, show ¬ u.val < 2 ^ (s - 2) by omega,
    show ¬ u.val < 2 ^ (s - 1) by omega, show ¬ u.val < 2 ^ (s - 1) + 2 ^ (s - 2) by omega,
    ↓reduceIte, Nat.cast_sub (by omega : 2 ^ (s - 1) ≤ u.val),
    Nat.cast_sub (by omega : 3 * 2 ^ (s - 2) ≤ u.val), Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma grayTopBit_val (k : ℕ) (b : Fin 2) :
    (((k / 2 : ℕ) : ZMod 2) + (k : ZMod 2) * (b.val : ZMod 2)).val = ((k / 2) + k * b.val) % 2 := by
  rw [← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]

/-- Unified integer-representative formula for `(modularGrayCoord s u b).val` when `2 ≤ s`. -/
theorem val_modularGrayCoord {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s)) (b : Fin 2) :
    (modularGrayCoord s u b).val = u.val % 2 ^ (s - 2) +
      (padicDigit 2 s u (s - 1) + padicDigit 2 s u (s - 2) * (b.val : ZMod 2)).val *
        2 ^ (s - 2) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  let R := ZMod (2 ^ (t + 1))
  let f : ZMod (2 ^ (t + 2)) → Fin 2 → R := modularGrayCoord (t + 2)
  have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
  have hpow2 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_succ', pow_succ']; ring
  let r := u.val % 2 ^ t
  have hr_lt : r < 2 ^ t := Nat.mod_lt u.val (pow_pos (by decide) t)
  have hu_decomp : u.val = r + 2 ^ t * (u.val / 2 ^ t) := (Nat.mod_add_div u.val (2 ^ t)).symm
  have hu_lt : u.val < 4 * 2 ^ t := hpow2 ▸ ZMod.val_lt u
  have hd_t : padicDigit 2 (t + 2) u t = ((u.val / 2 ^ t : ℕ) : ZMod 2) := padicDigit_def 2 _ u t
  have hd_t1 : padicDigit 2 (t + 2) u (t + 1) = (((u.val / 2 ^ t) / 2 : ℕ) : ZMod 2) := by
    rw [padicDigit_def, hpow1, mul_comm 2 (2 ^ t), ← Nat.div_div_eq_div_mul]
  have hmg : f u = if u.val < 2 ^ t then ![(u.val : R), (u.val : R)]
      else if u.val < 2 ^ (t + 1) then ![((u.val - 2 ^ t : ℕ) : R), (u.val : R)]
      else if u.val < 2 ^ (t + 1) + 2 ^ t then
        ![((u.val - 2 ^ t : ℕ) : R), ((u.val - 2 ^ t : ℕ) : R)]
      else ![((u.val - 2 ^ (t + 1) : ℕ) : R), ((u.val - 3 * 2 ^ t : ℕ) : R)] := rfl
  change (f u b).val = r +
    (padicDigit 2 (t + 2) u (t + 1) + padicDigit 2 (t + 2) u t * (b.val : ZMod 2)).val * 2 ^ t
  rw [hd_t1, hd_t, grayTopBit_val, hmg]
  generalize u.val / 2 ^ t = k at hu_decomp ⊢
  have hk_lt : k < 4 := Nat.lt_of_mul_lt_mul_left (a := 2 ^ t) (by omega)
  rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Fin.val_zero, Fin.val_one] <;> split_ifs <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    rw [ZMod.val_natCast_of_lt (by omega)] <;> omega

/-- Lower binary digits `j < s - 2` are preserved unchanged by `modularGrayCoord s u b`. -/
theorem padicDigit_modularGrayCoord_of_lt {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s)) (b : Fin 2)
    {j : ℕ} (hj : j < s - 2) :
    padicDigit 2 (s - 1) (modularGrayCoord s u b) j = padicDigit 2 s u j := by
  rw [padicDigit_def, padicDigit_def, val_modularGrayCoord hs u b]
  have hj_pos : 0 < 2 ^ j := pow_pos (by decide) _
  set m := 2 * 2 ^ (s - 2 - (j + 1))
  have hq_eq : 2 ^ (s - 2) = 2 ^ j * m := by
    dsimp [m]; rw [← pow_succ', ← pow_add, show j + (s - 2 - (j + 1) + 1) = s - 2 by omega]
  have hm_zero : (m : ZMod 2) = 0 := by
    dsimp [m]; push_cast; rw [show (2 : ZMod 2) = 0 by decide, zero_mul]
  set t := (padicDigit 2 s u (s - 1) + padicDigit 2 s u (s - 2) * (b.val : ZMod 2)).val
  have hdiv1 : (u.val % 2 ^ (s - 2) + t * 2 ^ (s - 2)) / 2 ^ j =
      (u.val % 2 ^ (s - 2)) / 2 ^ j + t * m := by
    rw [hq_eq, show t * (2 ^ j * m) = 2 ^ j * (t * m) by ring, Nat.add_mul_div_left _ _ hj_pos]
  have hdiv2 : u.val / 2 ^ j =
      (u.val % 2 ^ (s - 2)) / 2 ^ j + m * (u.val / 2 ^ (s - 2)) := by
    have hsplit : u.val = u.val % 2 ^ (s - 2) + 2 ^ j * (m * (u.val / 2 ^ (s - 2))) := by
      conv_lhs => rw [← Nat.mod_add_div u.val (2 ^ (s - 2))]
      rw [hq_eq, mul_assoc]
    conv_lhs => rw [hsplit]
    exact Nat.add_mul_div_left _ _ hj_pos
  rw [hdiv1, hdiv2]; push_cast; simp [hm_zero]

/-- The top binary digit of `modularGrayCoord s u b` at index `s - 2` equals
`padicDigit 2 s u (s - 1) + padicDigit 2 s u (s - 2) * (b.val : ZMod 2)`. -/
theorem padicDigit_modularGrayCoord_top {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s)) (b : Fin 2) :
    padicDigit 2 (s - 1) (modularGrayCoord s u b) (s - 2) =
      padicDigit 2 s u (s - 1) + padicDigit 2 s u (s - 2) * (b.val : ZMod 2) := by
  have hq_pos : 0 < 2 ^ (s - 2) := pow_pos (by decide) _
  have hr_lt : u.val % 2 ^ (s - 2) < 2 ^ (s - 2) := Nat.mod_lt _ hq_pos
  rw [padicDigit_def, val_modularGrayCoord hs u b, Nat.add_mul_div_right _ _ hq_pos,
    Nat.div_eq_of_lt hr_lt, zero_add, ZMod.natCast_zmod_val]

/-- One-step factorization of Carlet's binary Gray map through `modularGrayCoord`: evaluating
`carletGrayCoord 2 (s - 1)` on the branch of `modularGrayCoord s u` selected by `y ⟨s - 2, _⟩`
recovers `carletGrayCoord 2 s u y`. -/
theorem carletGrayCoord_modularGrayCoord {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s))
    (y : Fin (s - 1) → ZMod 2) :
    carletGrayCoord 2 (s - 1)
        (modularGrayCoord s u ⟨(y ⟨s - 2, by omega⟩).val, ZMod.val_lt _⟩)
        (fun i : Fin ((s - 1) - 1) ↦ y ⟨i.val, by omega⟩) =
      carletGrayCoord 2 s u y := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  set b : Fin 2 := ⟨(y (Fin.last t)).val, ZMod.val_lt _⟩
  have hb_cast : (b.val : ZMod 2) = y (Fin.last t) := by dsimp [b]; exact ZMod.natCast_zmod_val _
  have htop : padicDigit 2 (t + 1) (modularGrayCoord (t + 2) u b) t =
      padicDigit 2 (t + 2) u (t + 1) + padicDigit 2 (t + 2) u t * (b.val : ZMod 2) :=
    padicDigit_modularGrayCoord_top hs u b
  change carletGrayCoord 2 (t + 1) (modularGrayCoord (t + 2) u b) (fun i : Fin t ↦ y i.castSucc) =
    carletGrayCoord 2 (t + 2) u y
  rw [carletGrayCoord_apply, carletGrayCoord_apply]
  change padicDigit 2 (t + 1) (modularGrayCoord (t + 2) u b) t +
      (∑ i : Fin t, padicDigit 2 (t + 1) (modularGrayCoord (t + 2) u b) i.val * y i.castSucc) =
    padicDigit 2 (t + 2) u (t + 1) + ∑ i : Fin (t + 1), padicDigit 2 (t + 2) u i.val * y i
  rw [htop, hb_cast, Fin.sum_univ_castSucc]
  have hsum :
      (∑ i : Fin t, padicDigit 2 (t + 1) (modularGrayCoord (t + 2) u b) i.val * y i.castSucc) =
        ∑ i : Fin t, padicDigit 2 (t + 2) u i.castSucc.val * y i.castSucc :=
    Finset.sum_congr rfl fun i _ ↦
      congrArg (· * y i.castSucc)
        (padicDigit_modularGrayCoord_of_lt hs u b (by change i.val < t; exact i.isLt))
  rw [hsum, Fin.val_last]; ring

end ModularGrayCoord

/-! ### Explicit value tables for `s = 2, 3, 4` and the `s = 2` ordinary Gray map -/

section ExamplesAndTwoCase

/-- Explicit value table of `modularGrayCoord 2 : ZMod (2 ^ 2) → Fin 2 → ZMod (2 ^ 1)`. -/
theorem modularGrayCoord_two_table :
    modularGrayCoord 2 0 = ![0, 0] ∧ modularGrayCoord 2 1 = ![0, 1] ∧
    modularGrayCoord 2 2 = ![1, 1] ∧ modularGrayCoord 2 3 = ![1, 0] := by decide

/-- Explicit value table of `modularGrayCoord 3 : ZMod (2 ^ 3) → Fin 2 → ZMod (2 ^ 2)`. -/
theorem modularGrayCoord_three_table :
    modularGrayCoord 3 0 = ![0, 0] ∧ modularGrayCoord 3 1 = ![1, 1] ∧
    modularGrayCoord 3 2 = ![0, 2] ∧ modularGrayCoord 3 3 = ![1, 3] ∧
    modularGrayCoord 3 4 = ![2, 2] ∧ modularGrayCoord 3 5 = ![3, 3] ∧
    modularGrayCoord 3 6 = ![2, 0] ∧ modularGrayCoord 3 7 = ![3, 1] := by decide

/-- Explicit value table of `modularGrayCoord 4 : ZMod (2 ^ 4) → Fin 2 → ZMod (2 ^ 3)`. -/
theorem modularGrayCoord_four_table :
    modularGrayCoord 4 0 = ![0, 0] ∧ modularGrayCoord 4 1 = ![1, 1] ∧
    modularGrayCoord 4 2 = ![2, 2] ∧ modularGrayCoord 4 3 = ![3, 3] ∧
    modularGrayCoord 4 4 = ![0, 4] ∧ modularGrayCoord 4 5 = ![1, 5] ∧
    modularGrayCoord 4 6 = ![2, 6] ∧ modularGrayCoord 4 7 = ![3, 7] ∧
    modularGrayCoord 4 8 = ![4, 4] ∧ modularGrayCoord 4 9 = ![5, 5] ∧
    modularGrayCoord 4 10 = ![6, 6] ∧ modularGrayCoord 4 11 = ![7, 7] ∧
    modularGrayCoord 4 12 = ![4, 0] ∧ modularGrayCoord 4 13 = ![5, 1] ∧
    modularGrayCoord 4 14 = ![6, 2] ∧ modularGrayCoord 4 15 = ![7, 3] := by decide

/-- At `s = 2`, `modularGrayCoord 2` is the ordinary binary Gray isometry from the Lee metric on
`ZMod 4` to the Hamming metric on `Fin 2 → ZMod 2`. -/
theorem hammingDist_modularGrayCoord_two (u v : ZMod (2 ^ 2)) :
    hammingDist (modularGrayCoord 2 u) (modularGrayCoord 2 v) = leeWeightCoord (u - v) := by
  rw [← homogeneousWeightCoord_two_two, homogeneousWeightCoord_two_pow (s := 2) (by decide)]
  fin_cases u <;> fin_cases v <;> decide

/-- At `s = 2`, `modularGrayCoord 2` carries the Lee weight on `ZMod 4` to the Hamming norm on
`Fin 2 → ZMod 2`. -/
theorem hammingNorm_modularGrayCoord_two (u : ZMod (2 ^ 2)) :
    hammingNorm (modularGrayCoord 2 u) = leeWeightCoord u := by
  simpa only [← hammingDist_zero_right, modularGrayCoord_zero, sub_zero] using
    hammingDist_modularGrayCoord_two u 0

end ExamplesAndTwoCase

/-! ### Homogeneous weight and distance isometry -/

section HomogeneousIsometry

private lemma homogeneousWeightCoord_two_pow_val {m : ℕ} (hm : 2 ≤ m) (w : ZMod (2 ^ m)) :
    homogeneousWeightCoord 2 m w =
      if w.val = 0 then 0 else if w.val = 2 ^ (m - 1) then 2 ^ (m - 1) else 2 ^ (m - 2) := by
  rw [homogeneousWeightCoord_two_pow hm]
  have hlt : 2 ^ (m - 1) < 2 ^ m := Nat.pow_lt_pow_right (by decide) (by omega)
  have h0 : (w = 0) ↔ w.val = 0 := (ZMod.val_eq_zero w).symm
  have hmid : (w = (2 ^ (m - 1) : ZMod (2 ^ m))) ↔ w.val = 2 ^ (m - 1) := by
    have hcast : (2 ^ (m - 1) : ZMod (2 ^ m)) = ((2 ^ (m - 1) : ℕ) : ZMod (2 ^ m)) := by norm_cast
    rw [hcast]
    exact ⟨fun h ↦ by rw [h, ZMod.val_natCast_of_lt hlt],
      fun h ↦ by rw [← ZMod.natCast_zmod_val w, h]⟩
  simp only [h0, hmid]

/-- The modular Gray map `modularGrayCoord s` preserves homogeneous weight from `ZMod (2 ^ s)` to
`Fin 2 → ZMod (2 ^ (s - 1))` for `2 ≤ s`, proved directly across the four partition intervals. -/
theorem homogeneousWeight_modularGrayCoord {s : ℕ} (hs : 2 ≤ s) (u : ZMod (2 ^ s)) :
    homogeneousWeight 2 (s - 1) (modularGrayCoord s u) = homogeneousWeightCoord 2 s u := by
  rcases eq_or_lt_of_le hs with rfl | hs3
  · rw [homogeneousWeight_one_exp, hammingNorm_modularGrayCoord_two, homogeneousWeightCoord_two_two]
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 3 := ⟨s - 3, by omega⟩
    let R := ZMod (2 ^ (t + 2))
    let f : ZMod (2 ^ (t + 3)) → Fin 2 → R := modularGrayCoord (t + 3)
    have hpos : 0 < 2 ^ t := pow_pos (by decide) t
    have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
    have hpow2 : 2 ^ (t + 2) = 4 * 2 ^ t := by rw [pow_succ', pow_succ']; ring
    have hpow3 : 2 ^ (t + 3) = 8 * 2 ^ t := by rw [pow_succ', hpow2]; ring
    have hwt_nat {n : ℕ} (hn : n < 2 ^ (t + 2)) :
        homogeneousWeightCoord 2 (t + 2) (n : R) =
          if n = 0 then 0 else if n = 2 ^ (t + 1) then 2 ^ (t + 1) else 2 ^ t := by
      rw [homogeneousWeightCoord_two_pow_val (by omega : 2 ≤ t + 2), ZMod.val_natCast_of_lt hn]; rfl
    have hu_lt : u.val < 2 ^ (t + 3) := ZMod.val_lt u
    have hmem : u ∈ ⋃ c : Fin 4, modularGrayPart (t + 3) c := by
      rw [iUnion_modularGrayPart]; trivial
    have hmg : f u = if u.val < 2 ^ (t + 1) then ![(u.val : R), (u.val : R)]
        else if u.val < 2 ^ (t + 2) then ![((u.val - 2 ^ (t + 1) : ℕ) : R), (u.val : R)]
        else if u.val < 2 ^ (t + 2) + 2 ^ (t + 1) then
          ![((u.val - 2 ^ (t + 1) : ℕ) : R), ((u.val - 2 ^ (t + 1) : ℕ) : R)]
        else ![((u.val - 2 ^ (t + 2) : ℕ) : R), ((u.val - 3 * 2 ^ (t + 1) : ℕ) : R)] := rfl
    rw [Set.mem_iUnion] at hmem
    change homogeneousWeight 2 (t + 2) (f u) = homogeneousWeightCoord 2 (t + 3) u
    rw [homogeneousWeight_def, Fin.sum_univ_two,
      homogeneousWeightCoord_two_pow_val (by omega : 2 ≤ t + 3) u, hmg]
    change _ = if u.val = 0 then 0 else if u.val = 2 ^ (t + 2) then 2 ^ (t + 2) else 2 ^ (t + 1)
    rcases hmem with ⟨c, hc⟩; fin_cases c
    · change u.val < 2 ^ (t + 1) at hc
      simp only [hc, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hwt_nat (by omega)]; split_ifs <;> omega
    · change 2 ^ (t + 1) ≤ u.val ∧ u.val < 2 ^ (t + 2) at hc; rcases hc with ⟨hle, hlt⟩
      simp only [Nat.not_lt.mpr hle, hlt, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hwt_nat (by omega), hwt_nat (by omega)]; split_ifs <;> omega
    · change 2 ^ (t + 2) ≤ u.val ∧ u.val < 2 ^ (t + 2) + 2 ^ (t + 1) at hc
      rcases hc with ⟨hle, hlt⟩
      simp only [show ¬ u.val < 2 ^ (t + 1) by omega, Nat.not_lt.mpr hle, hlt, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hwt_nat (by omega)]; split_ifs <;> omega
    · change 2 ^ (t + 2) + 2 ^ (t + 1) ≤ u.val ∧ u.val < 2 ^ (t + 2) + 2 ^ (t + 2) at hc
      rcases hc with ⟨hle, _⟩
      simp only [show ¬ u.val < 2 ^ (t + 1) by omega, show ¬ u.val < 2 ^ (t + 2) by omega,
        Nat.not_lt.mpr hle, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hwt_nat (by omega), hwt_nat (by omega)]; split_ifs <;> omega

/-- The modular Gray map `modularGrayCoord s` is a metric isometry from `ZMod (2 ^ s)` to
`Fin 2 → ZMod (2 ^ (s - 1))` with respect to the homogeneous distance for `2 ≤ s`. -/
theorem homogeneousDist_modularGrayCoord {s : ℕ} (hs : 2 ≤ s) (u v : ZMod (2 ^ s)) :
    homogeneousDist 2 (s - 1) (modularGrayCoord s u) (modularGrayCoord s v) =
      homogeneousWeightCoord 2 s (u - v) := by
  classical
  rw [← hammingDist_carletGray (by omega : 1 ≤ s - 1) (modularGrayCoord s u)
    (modularGrayCoord s v), ← hammingDist_carletGrayCoord (by omega : 1 ≤ s) u v]
  let e : (Fin (s - 1) → ZMod 2) ≃ Fin 2 × (Fin ((s - 1) - 1) → ZMod 2) :=
    { toFun := fun y ↦ (⟨(y ⟨s - 2, by omega⟩).val, ZMod.val_lt _⟩, fun i ↦ y ⟨i.val, by omega⟩)
      invFun := fun ⟨b, z⟩ j ↦
        if hj : j.val < (s - 1) - 1 then z ⟨j.val, hj⟩ else (b.val : ZMod 2)
      left_inv := fun y ↦ by
        ext j; by_cases hj : j.val < (s - 1) - 1
        · simp [hj]
        · have hjeq : j = ⟨s - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]; simp [show ¬ (s - 2 < (s - 1) - 1) by omega]
      right_inv := fun ⟨b, z⟩ ↦ by
        ext
        · simp only [show ¬ (s - 2 < (s - 1) - 1) by omega, ↓reduceDIte]
          exact ZMod.val_natCast_of_lt b.isLt
        · rename_i i; simp [i.isLt] }
  have hcomp (w : ZMod (2 ^ s)) (y : Fin (s - 1) → ZMod 2) :
      carletGray 2 (s - 1) (modularGrayCoord s w) (e y) = carletGrayCoord 2 s w y := by
    dsimp [e]; rw [carletGray_apply]; exact carletGrayCoord_modularGrayCoord hs w y
  simp only [hammingDist, Finset.card_filter]; rw [← e.sum_comp]
  exact Finset.sum_congr rfl fun y _ ↦ by rw [hcomp u y, hcomp v y]

/-- For `2 ≤ s`, `modularGrayCoord s` is injective. -/
theorem modularGrayCoord_injective {s : ℕ} (hs : 2 ≤ s) :
    Function.Injective (modularGrayCoord s) := by
  intro u v huv
  have h0 : homogeneousWeightCoord 2 s (u - v) = 0 := by
    rw [← homogeneousDist_modularGrayCoord hs u v, huv, homogeneousDist_self]
  exact sub_eq_zero.mp (homogeneousWeightCoord_eq_zero.mp h0)

@[simp] theorem modularGrayCoord_eq_zero_iff {s : ℕ} (hs : 2 ≤ s) {u : ZMod (2 ^ s)} :
    modularGrayCoord s u = 0 ↔ u = 0 :=
  ⟨fun h ↦ modularGrayCoord_injective hs (h.trans (modularGrayCoord_zero s).symm),
    fun h ↦ h ▸ modularGrayCoord_zero s⟩

end HomogeneousIsometry

/-! ### Image as the length-`2` first-order Reed-Muller code -/

section FirstOrderReedMuller

/-- The `2 × 2` generator matrix `![![1, 1], ![0, 2 ^ (s - 2)]]` of the first-order Reed-Muller
code of length `2` over `ZMod (2 ^ (s - 1))`. -/
def firstOrderRMTwoGenMatrix (s : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ (s - 1))) :=
  Matrix.of ![![1, 1], ![0, (2 ^ (s - 2) : ZMod (2 ^ (s - 1)))]]

/-- Unfolds `firstOrderRMTwoGenMatrix s` to `Matrix.of ![![1, 1], ![0, 2 ^ (s - 2)]]`. -/
theorem firstOrderRMTwoGenMatrix_def (s : ℕ) :
    firstOrderRMTwoGenMatrix s =
      Matrix.of ![![1, 1], ![0, (2 ^ (s - 2) : ZMod (2 ^ (s - 1)))]] := (rfl)

/-- For `2 ≤ s`, the image of `modularGrayCoord s` equals the linear code over
`ZMod (2 ^ (s - 1))` generated by `firstOrderRMTwoGenMatrix s`. -/
theorem range_modularGrayCoord_eq_firstOrderRMTwo {s : ℕ} (hs : 2 ≤ s) :
    Set.range (modularGrayCoord s) =
      (ringGeneratedBy (firstOrderRMTwoGenMatrix s) : Set (Fin 2 → ZMod (2 ^ (s - 1)))) := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 2 := ⟨s - 2, by omega⟩
  let R := ZMod (2 ^ (t + 1)); let q : R := (2 : R) ^ t
  let f : ZMod (2 ^ (t + 2)) → Fin 2 → R := modularGrayCoord (t + 2)
  let G : Matrix (Fin 2) (Fin 2) R := firstOrderRMTwoGenMatrix (t + 2)
  let φ : R × Fin 2 → Fin 2 → R := fun p ↦ ![p.1, p.1 + p.2.val * q]
  change Set.range f = (ringGeneratedBy G : Set (Fin 2 → R))
  have h2pow : (2 : R) ^ (t + 1) = 0 := pow_char_zmod_pow_eq_zero 2 (t + 1)
  have htwo_q : (2 : R) * q = 0 := by dsimp [q]; rw [← pow_succ', h2pow]
  have hneg_q : -q = q := by linear_combination -htwo_q
  have hvecMul (a : Fin 2 → R) : a ᵥ* G = ![a 0, a 0 + a 1 * q] := by
    ext b; fin_cases b <;>
      simp [G, q, vecMul_eq_sum, Fin.sum_univ_two, firstOrderRMTwoGenMatrix_def]
  have hsub : Set.range f ⊆ (ringGeneratedBy G : Set (Fin 2 → R)) := by
    rintro _ ⟨u, rfl⟩; rw [SetLike.mem_coe, mem_ringGeneratedBy_iff]
    have hmem : u ∈ ⋃ c : Fin 4, modularGrayPart (t + 2) c := by
      rw [iUnion_modularGrayPart]; trivial
    rw [Set.mem_iUnion] at hmem; rcases hmem with ⟨c, hc⟩; fin_cases c
    · have hmg : f u = ![(u.val : R), (u.val : R)] := modularGrayCoord_of_mem_zero hc
      exact ⟨![(u.val : R), 0], by rw [hvecMul, hmg]; simp⟩
    · have hmg : f u = ![(u.val : R) - q, (u.val : R)] := modularGrayCoord_of_mem_one hc
      exact ⟨![(u.val : R) - q, 1], by rw [hvecMul, hmg]; ext b; fin_cases b <;> simp⟩
    · have hmg : f u = ![(u.val : R) - q, (u.val : R) - q] := modularGrayCoord_of_mem_two hc
      exact ⟨![(u.val : R) - q, 0], by rw [hvecMul, hmg]; simp⟩
    · have hmg : f u = ![(u.val : R) - (2 : R) ^ (t + 1), (u.val : R) - 3 * q] :=
        modularGrayCoord_of_mem_three hc
      have h3 : (3 : R) * q = 2 * q + q := by ring
      refine ⟨![(u.val : R) - (2 : R) ^ (t + 1), 1], ?_⟩
      rw [hvecMul, hmg, h2pow, h3, htwo_q, zero_add, sub_zero, sub_eq_add_neg, hneg_q]
      ext b; fin_cases b <;> simp
  have hcov : (ringGeneratedBy G : Set (Fin 2 → R)) ⊆ φ '' Set.univ := by
    intro x hx; rw [SetLike.mem_coe, mem_ringGeneratedBy_iff] at hx; rcases hx with ⟨a, rfl⟩
    refine ⟨(a 0, ⟨(a 1).val % 2, Nat.mod_lt _ (by decide)⟩), trivial, ?_⟩
    have ha1 : a 1 = (((a 1).val % 2 : ℕ) : R) + 2 * (((a 1).val / 2 : ℕ) : R) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (a 1), ← Nat.mod_add_div (a 1).val 2]
      push_cast; ring
    have hkill : a 1 * q = (((a 1).val % 2 : ℕ) : R) * q := by
      have hmul := congrArg (· * q) ha1
      linear_combination hmul + (((a 1).val / 2 : ℕ) : R) * htwo_q
    rw [hvecMul, hkill]
  apply Set.eq_of_subset_of_ncard_le hsub
  have hrf : (Set.range f).ncard = 2 ^ (t + 2) := by
    rw [Set.ncard_range_of_injective (modularGrayCoord_injective hs), Nat.card_zmod]
  calc (ringGeneratedBy G : Set (Fin 2 → R)).ncard
      ≤ (φ '' Set.univ).ncard := Set.ncard_le_ncard hcov
    _ ≤ (Set.univ : Set (R × Fin 2)).ncard := Set.ncard_image_le
    _ = 2 ^ (t + 2) := by
      rw [Set.ncard_univ, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card,
        Fintype.card_fin, ← pow_succ]
    _ = (Set.range f).ncard := hrf.symm

/-- For `2 ≤ s`, the length-`2` first-order Reed-Muller code generated by
`firstOrderRMTwoGenMatrix s` over `ZMod (2 ^ (s - 1))` has cardinality `2 ^ s`. -/
theorem natCard_firstOrderRMTwo {s : ℕ} (hs : 2 ≤ s) :
    Nat.card (ringGeneratedBy (firstOrderRMTwoGenMatrix s)) = 2 ^ s := by
  change Nat.card (ringGeneratedBy (firstOrderRMTwoGenMatrix s) :
    Set (Fin 2 → ZMod (2 ^ (s - 1)))) = 2 ^ s
  rw [← range_modularGrayCoord_eq_firstOrderRMTwo hs,
    Nat.card_range_of_injective (modularGrayCoord_injective hs), Nat.card_zmod]

/-- Counterexample demonstrating that if `![![1, 1], ![0, 2 ^ (s - 2)]]` is formed over the source
ring `ZMod (2 ^ s)` rather than the codomain `ZMod (2 ^ (s - 1))` at `s = 2`, the generated code
has cardinality `16 ≠ Nat.card (ZMod (2 ^ 2))`. -/
theorem natCard_firstOrderRMTwo_sourceRing_ne_counterexample :
    Nat.card (ringGeneratedBy
      (Matrix.of ![![(1 : ZMod (2 ^ 2)), 1], ![0, (2 ^ (2 - 2) : ZMod (2 ^ 2))]])) ≠
      Nat.card (ZMod (2 ^ 2)) := by
  let M : Matrix (Fin 2) (Fin 2) (ZMod (2 ^ 2)) :=
    Matrix.of ![![(1 : ZMod (2 ^ 2)), 1], ![0, (2 ^ (2 - 2) : ZMod (2 ^ 2))]]
  have htop : ringGeneratedBy M = ⊤ := by
    rw [eq_top_iff]; intro x _; rw [mem_ringGeneratedBy_iff]
    exact ⟨![x 0, x 1 - x 0], by ext b; fin_cases b <;> simp [M, vecMul_eq_sum, Fin.sum_univ_two]⟩
  have hcard : Nat.card (ringGeneratedBy M) = 16 := by
    rw [htop, Nat.card_congr (Submodule.topEquiv (R := ZMod (2 ^ 2))
      (M := Fin 2 → ZMod (2 ^ 2))).toEquiv, Nat.card_fun, Nat.card_zmod,
      Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  change Nat.card (ringGeneratedBy M) ≠ Nat.card (ZMod (2 ^ 2))
  rw [hcard, Nat.card_zmod]; decide

end FirstOrderReedMuller

/-! ### Coordinatewise word, length-`2n`, and generator-matrix extensions -/

section Extensions

/-- Coordinatewise extension of `modularGrayCoord s` from words `ι → ZMod (2 ^ s)` to words
`ι × Fin 2 → ZMod (2 ^ (s - 1))`. -/
def modularGray (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) : ι × Fin 2 → ZMod (2 ^ (s - 1)) :=
  fun ⟨i, b⟩ ↦ modularGrayCoord s (x i) b

/-- Unfolds `modularGray s x p` to `modularGrayCoord s (x p.1) p.2`. -/
theorem modularGray_def (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) (p : ι × Fin 2) :
    modularGray s x p = modularGrayCoord s (x p.1) p.2 := (rfl)

@[simp] theorem modularGray_apply (s : ℕ) {ι : Type*} (x : ι → ZMod (2 ^ s)) (i : ι) (b : Fin 2) :
    modularGray s x (i, b) = modularGrayCoord s (x i) b := (rfl)
@[simp] theorem modularGray_zero (s : ℕ) {ι : Type*} :
    modularGray s (0 : ι → ZMod (2 ^ s)) = 0 := by ext ⟨i, b⟩; simp

/-- For `2 ≤ s`, `modularGray s` is an isometry for `homogeneousDist`. -/
theorem homogeneousDist_modularGray {s : ℕ} {ι : Type*} [Fintype ι] (hs : 2 ≤ s)
    (x y : ι → ZMod (2 ^ s)) :
    homogeneousDist 2 (s - 1) (modularGray s x) (modularGray s y) = homogeneousDist 2 s x y := by
  have hsplit : homogeneousDist 2 (s - 1) (modularGray s x) (modularGray s y) =
      ∑ i : ι, homogeneousDist 2 (s - 1) (modularGrayCoord s (x i))
        (modularGrayCoord s (y i)) := by
    simp only [homogeneousDist_def, homogeneousWeight_def, Pi.sub_apply, modularGray_def]
    rw [Fintype.sum_prod_type]
  rw [hsplit, homogeneousDist_def, homogeneousWeight_def]
  exact Finset.sum_congr rfl fun i _ ↦ homogeneousDist_modularGrayCoord hs (x i) (y i)

/-- For `2 ≤ s`, `modularGray s` preserves `homogeneousWeight`. -/
theorem homogeneousWeight_modularGray {s : ℕ} {ι : Type*} [Fintype ι] (hs : 2 ≤ s)
    (x : ι → ZMod (2 ^ s)) :
    homogeneousWeight 2 (s - 1) (modularGray s x) = homogeneousWeight 2 s x := by
  simpa only [← homogeneousDist_zero_right, modularGray_zero] using
    homogeneousDist_modularGray hs x 0

/-- For `2 ≤ s`, `modularGray s` is injective. -/
theorem modularGray_injective {s : ℕ} {ι : Type*} (hs : 2 ≤ s) :
    Function.Injective (modularGray s (ι := ι)) := by
  intro x y hxy; ext i
  exact modularGrayCoord_injective hs (funext fun b ↦ congrFun hxy (i, b))

/-- For `2 ≤ s`, `modularGray s` preserves the cardinality of any code `C`. -/
theorem natCard_image_modularGray {s : ℕ} {ι : Type*} (hs : 2 ≤ s) (C : Set (ι → ZMod (2 ^ s))) :
    Nat.card (modularGray s '' C) = Nat.card C :=
  Nat.card_image_of_injective (modularGray_injective hs) C

/-- For `2 ≤ s`, `modularGray s` preserves the minimum nonzero homogeneous weight of `C`. -/
theorem homogeneousMinWeight_image_modularGray {s : ℕ} {ι : Type*} [Fintype ι] (hs : 2 ≤ s)
    (C : Set (ι → ZMod (2 ^ s))) :
    homogeneousMinWeight 2 (s - 1) (modularGray s '' C) = homogeneousMinWeight 2 s C := by
  rw [homogeneousMinWeight_def, homogeneousMinWeight_def]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hne, hd⟩
    exact ⟨x, hx, fun h ↦ hne (by simp [h]), (homogeneousWeight_modularGray hs x).symm.trans hd⟩
  · rintro ⟨x, hx, hx0, hd⟩
    exact ⟨modularGray s x, Set.mem_image_of_mem _ hx,
      fun h0 ↦ hx0 (modularGray_injective hs (h0.trans (modularGray_zero s).symm)),
      (homogeneousWeight_modularGray hs x).trans hd⟩

/-- For an additive code `C` over `ZMod (2 ^ s)` (`2 ≤ s`), the minimum pairwise homogeneous
distance of `modularGray s '' C` equals `homogeneousMinWeight 2 s C`. -/
theorem homogeneousMinWeight_image_modularGray_addSubgroup {s : ℕ} {ι : Type*} [Fintype ι]
    (hs : 2 ≤ s) (C : AddSubgroup (ι → ZMod (2 ^ s))) :
    sInf {d | ∃ u ∈ modularGray s '' (C : Set (ι → ZMod (2 ^ s))),
        ∃ v ∈ modularGray s '' (C : Set (ι → ZMod (2 ^ s))),
          u ≠ v ∧ homogeneousDist 2 (s - 1) u v = d} =
      homogeneousMinWeight 2 s (C : Set (ι → ZMod (2 ^ s))) := by
  rw [homogeneousMinWeight_eq_sInf_homogeneousDist]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg _ h),
      (homogeneousDist_modularGray hs x y).symm.trans hd⟩
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    exact ⟨modularGray s x, Set.mem_image_of_mem _ hx, modularGray s y, Set.mem_image_of_mem _ hy,
      (modularGray_injective hs).ne hxy, (homogeneousDist_modularGray hs x y).trans hd⟩

/-- Length-doubling modular Gray map `(Fin n → ZMod (2 ^ s)) → (Fin (2 * n) → ZMod (2 ^ (s - 1)))`
in two-block `[c₀ | c₁]` coordinate order via `splitDoubleFinEquiv n`. -/
def modularGrayFin (s : ℕ) {n : ℕ} (x : Fin n → ZMod (2 ^ s)) : Fin (2 * n) → ZMod (2 ^ (s - 1)) :=
  modularGray s x ∘ splitDoubleFinEquiv n

/-- Unfolds `modularGrayFin s x` to `modularGray s x ∘ splitDoubleFinEquiv n`. -/
theorem modularGrayFin_def (s : ℕ) {n : ℕ} (x : Fin n → ZMod (2 ^ s)) :
    modularGrayFin s x = modularGray s x ∘ splitDoubleFinEquiv n := (rfl)

@[simp] theorem modularGrayFin_zero (s : ℕ) {n : ℕ} :
    modularGrayFin s (0 : Fin n → ZMod (2 ^ s)) = 0 := by ext k; simp [modularGrayFin_def]

/-- Left-block (`k.val < n`) coordinate formula for `modularGrayFin s x`. -/
theorem modularGrayFin_apply_left (s : ℕ) {n : ℕ} (x : Fin n → ZMod (2 ^ s))
    {k : Fin (2 * n)} (hk : k.val < n) :
    modularGrayFin s x k = modularGrayCoord s (x ⟨k.val, hk⟩) 0 := by simp [modularGrayFin_def, hk]

/-- Right-block (`n ≤ k.val`) coordinate formula for `modularGrayFin s x`. -/
theorem modularGrayFin_apply_right (s : ℕ) {n : ℕ} (x : Fin n → ZMod (2 ^ s))
    {k : Fin (2 * n)} (hk : n ≤ k.val) :
    modularGrayFin s x k = modularGrayCoord s (x ⟨k.val - n, by omega⟩) 1 := by
  simp [modularGrayFin_def, hk]

/-- For `2 ≤ s`, `modularGrayFin s` is an isometry for `homogeneousDist`. -/
theorem homogeneousDist_modularGrayFin {s n : ℕ} (hs : 2 ≤ s) (x y : Fin n → ZMod (2 ^ s)) :
    homogeneousDist 2 (s - 1) (modularGrayFin s x) (modularGrayFin s y) =
      homogeneousDist 2 s x y := by
  rw [← homogeneousDist_modularGray hs x y]
  simp only [homogeneousDist_def, homogeneousWeight_def, modularGrayFin_def, Pi.sub_apply,
    Function.comp_apply]
  exact Fintype.sum_equiv (splitDoubleFinEquiv n) _ _ fun _ ↦ rfl

/-- For `2 ≤ s`, `modularGrayFin s` preserves `homogeneousWeight`. -/
theorem homogeneousWeight_modularGrayFin {s n : ℕ} (hs : 2 ≤ s) (x : Fin n → ZMod (2 ^ s)) :
    homogeneousWeight 2 (s - 1) (modularGrayFin s x) = homogeneousWeight 2 s x := by
  simpa only [← homogeneousDist_zero_right, modularGrayFin_zero] using
    homogeneousDist_modularGrayFin hs x 0

/-- For `2 ≤ s`, `modularGrayFin s` is injective. -/
theorem modularGrayFin_injective {s n : ℕ} (hs : 2 ≤ s) :
    Function.Injective (modularGrayFin s (n := n)) := by
  intro x y hxy; apply modularGray_injective hs; ext p
  simpa [modularGrayFin_def] using congrFun hxy ((splitDoubleFinEquiv n).symm p)

/-- For `2 ≤ s`, `modularGrayFin s` preserves code cardinality. -/
theorem natCard_image_modularGrayFin {s n : ℕ} (hs : 2 ≤ s) (C : Set (Fin n → ZMod (2 ^ s))) :
    Nat.card (modularGrayFin s '' C) = Nat.card C :=
  Nat.card_image_of_injective (modularGrayFin_injective hs) C

/-- For an additive code `C` of length `n` over `ZMod (2 ^ s)` (`2 ≤ s`), the minimum pairwise
homogeneous distance of `modularGrayFin s '' C` equals `homogeneousMinWeight 2 s C`. -/
theorem homogeneousMinWeight_image_modularGrayFin_addSubgroup {s n : ℕ} (hs : 2 ≤ s)
    (C : AddSubgroup (Fin n → ZMod (2 ^ s))) :
    sInf {d | ∃ u ∈ modularGrayFin s '' (C : Set (Fin n → ZMod (2 ^ s))),
        ∃ v ∈ modularGrayFin s '' (C : Set (Fin n → ZMod (2 ^ s))),
          u ≠ v ∧ homogeneousDist 2 (s - 1) u v = d} =
      homogeneousMinWeight 2 s (C : Set (Fin n → ZMod (2 ^ s))) := by
  rw [homogeneousMinWeight_eq_sInf_homogeneousDist]; congr 1; ext d; constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    exact ⟨x, hx, y, hy, fun h ↦ hne (congrArg _ h),
      (homogeneousDist_modularGrayFin hs x y).symm.trans hd⟩
  · rintro ⟨x, hx, y, hy, hxy, hd⟩
    exact ⟨modularGrayFin s x, Set.mem_image_of_mem _ hx, modularGrayFin s y,
      Set.mem_image_of_mem _ hy, (modularGrayFin_injective hs).ne hxy,
      (homogeneousDist_modularGrayFin hs x y).trans hd⟩

/-- Row-wise modular Gray map sending an `ρ × n` matrix over `ZMod (2 ^ s)` to an `ρ × (2 * n)`
matrix over `ZMod (2 ^ (s - 1))` in `[c₀ | c₁]` block order. -/
def modularGrayMatrix (s : ℕ) {ρ : Type*} {n : ℕ} (G : Matrix ρ (Fin n) (ZMod (2 ^ s))) :
    Matrix ρ (Fin (2 * n)) (ZMod (2 ^ (s - 1))) :=
  Matrix.of fun r k ↦ modularGrayFin s (G.row r) k

/-- Unfolds `modularGrayMatrix s G` to `Matrix.of fun r k ↦ modularGrayFin s (G.row r) k`. -/
theorem modularGrayMatrix_def (s : ℕ) {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod (2 ^ s))) :
    modularGrayMatrix s G = Matrix.of fun r k ↦ modularGrayFin s (G.row r) k := (rfl)

@[simp] theorem row_modularGrayMatrix (s : ℕ) {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod (2 ^ s))) (r : ρ) :
    (modularGrayMatrix s G).row r = modularGrayFin s (G.row r) := by ext k; rfl

/-- Left-block (`k.val < n`) entry of `modularGrayMatrix s G`. -/
theorem modularGrayMatrix_apply_left (s : ℕ) {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod (2 ^ s))) (r : ρ) {k : Fin (2 * n)} (hk : k.val < n) :
    modularGrayMatrix s G r k = modularGrayCoord s (G r ⟨k.val, hk⟩) 0 :=
  modularGrayFin_apply_left s (G.row r) hk

/-- Right-block (`n ≤ k.val`) entry of `modularGrayMatrix s G`. -/
theorem modularGrayMatrix_apply_right (s : ℕ) {ρ : Type*} {n : ℕ}
    (G : Matrix ρ (Fin n) (ZMod (2 ^ s))) (r : ρ) {k : Fin (2 * n)} (hk : n ≤ k.val) :
    modularGrayMatrix s G r k = modularGrayCoord s (G r ⟨k.val - n, by omega⟩) 1 :=
  modularGrayFin_apply_right s (G.row r) hk

/-- For `2 ≤ s`, `modularGrayMatrix s` is injective on `ρ × n` matrices. -/
theorem modularGrayMatrix_injective {s n : ℕ} {ρ : Type*} (hs : 2 ≤ s) :
    Function.Injective (modularGrayMatrix s (ρ := ρ) (n := n)) := by
  intro G₁ G₂ hG; ext r j
  have hrow : modularGrayFin s (G₁.row r) = modularGrayFin s (G₂.row r) := by
    rw [← row_modularGrayMatrix, ← row_modularGrayMatrix, hG]
  exact congrFun (modularGrayFin_injective hs hrow) j

/-- For `2 ≤ s`, each row of `modularGrayMatrix s G` has homogeneous weight equal to the
homogeneous weight of the corresponding row of `G`. -/
theorem homogeneousWeight_modularGrayMatrix_row {s n : ℕ} {ρ : Type*} (hs : 2 ≤ s)
    (G : Matrix ρ (Fin n) (ZMod (2 ^ s))) (r : ρ) :
    homogeneousWeight 2 (s - 1) ((modularGrayMatrix s G).row r) =
      homogeneousWeight 2 s (G.row r) := by
  rw [row_modularGrayMatrix, homogeneousWeight_modularGrayFin hs]

end Extensions

end Papers.arxiv_2210_16165
