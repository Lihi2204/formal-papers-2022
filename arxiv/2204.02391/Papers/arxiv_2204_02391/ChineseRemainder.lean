module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dave Witte Morris,
   "Hamiltonicity after reversing the directed edges at a vertex of a Cartesian product",
   arXiv:2204.02391 (v1), https://arxiv.org/abs/2204.02391v1.
   Original paper copyright (c) 2022 Dave Witte Morris, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq

import Mathlib.Tactic.Ring

/-!
# Chinese Remainder Representatives and Arithmetic Conditions (`arXiv:2204.02391v1`)

This module develops the Chinese remainder representative
$a_{m,n}(i, j) \in [1, \mathrm{lcm}(m, n)]$ and the number-theoretic criteria characterizing
Hamiltonicity of pushed Cartesian products of directed cycles and rectangle-deleted torus digraphs
from Dave Witte Morris, *Hamiltonicity after reversing the directed edges at a vertex of a
Cartesian product* (`arXiv:2204.02391v1`). All declarations live in
`namespace Papers.arxiv_2204_02391`.

## Main declarations

- **Chinese remainder representatives**: `IsCrtRep`, `isCrtRep_def`, `isCrtRep_iff`,
  `IsCrtRep.unique`, `crtRep`, `crtRep_def`, `isCrtRep_crtRep`,
  `exists_isCrtRep_iff`, `existsUnique_isCrtRep_of_gcd_eq_one`, `crtRep_swap`,
  `crtRepTop`, `crtRepTop_def`, `crtRepTop_ne_top_iff`, `crtRepTop_eq_coe_of_modEq`,
  `crtRepTop_eq_coe_of_gcd_eq_one`, `crtRepTop_swap`, `dvd_crtRep_left`,
  `dvd_crtRep_right`, `crtRep_zero_zero`, `crtRep_neg_self`,
  `crtRep_neg_one_add_neg_one`, `crtRep_neg_two_add_neg_two`, `crtRep_add`,
  `crtRep_two_mul`, `crtRep_add_const`, `crtRep_two_zero_eq`, `crtRep_neg_nat_zero_quot`.
- **Sharp diagonal-shift identities**: `crtRep_sub_one_sub_one`,
  `crtRepTop_sub_one_sub_one_eq`, `crtRepTop_sub_one_sub_one_lt`,
  `crtRepTop_sub_one_sub_one_le`, `counterexample_crtRep_diff_one_one`,
  `crtRep_neg_two_neg_one`, `crtRep_neg_one_neg_two`.
- **L-boundary minimum and arithmetic Hamiltonicity criteria**: `wuBoundaryFinset`,
  `wuMinTop`, `inf_puncturedBox_eq_wuMinTop`, `WuArithCond`, `PushedArithCond`,
  `pushedArithCond_comm`, `pushedArithCond_of_wuArithCond_two_two`,
  `wuArithCond_two_two_or_swap_iff_pushedArithCond`, `pushedArithCond_three_iff`,
  `pushedArithCond_three_five`, `not_pushedArithCond_three_six`,
  `not_pushedArithCond_three_four`, `pushedArithCond_five_eight_gcd_eq_two`,
  `not_pushedArithCond_five_eight`, `not_wuArithCond_three_three_three_two`,
  `not_wuArithCond_of_eq_left`, `not_wuArithCond_of_eq_right`.

## Source correspondence

- Notation 0.1 (`HCPushedVertex.tex`, lines 117–126): `IsCrtRep`, `crtRep`,
  `crtRepTop`, `IsCrtRep.unique`, `exists_isCrtRep_iff`,
  `existsUnique_isCrtRep_of_gcd_eq_one`.
- Proposition 1.1 and
  Corollary 2.5: arithmetic condition `PushedArithCond`.
- Remark 1.3(2) (`\label{mainRems}`, lines 186–187):
  `pushedArithCond_three_iff` and `pushedArithCond_three_five`.
- Theorem 2.3 (`\label{WuThm}`, lines 390–399): `wuBoundaryFinset`, `wuMinTop`,
  `inf_puncturedBox_eq_wuMinTop`, and `WuArithCond`.
- Section 3 (`\label{DerivePfSect}`, lines 434–494):
  `crtRep_sub_one_sub_one`, `crtRep_neg_two_neg_one`, `crtRep_neg_one_neg_two`,
  `crtRep_neg_two_add_neg_two`, `crtRep_two_mul`, and
  `wuArithCond_two_two_or_swap_iff_pushedArithCond`.

## Formalization Notes

- **Statement discrepancy in `\label{SpanIffPf-diff}` (line 457)**: The parenthetical side
  condition on $a_{m,n}(i - 1, j - 1) = a_{m,n}(i, j) - 1$ states
  "unless $i \equiv j \equiv 0 \pmod{\mathrm{lcm}(m, n)}$". Since
  $a_{m,n}(0, 0) = \mathrm{lcm}(m, n)$ while $a_{m,n}(1, 1) = 1$, wrap-around occurs instead
  precisely when $i \equiv 1 \pmod{m}$ and $j \equiv 1 \pmod{n}$ (`crtRep_sub_one_sub_one`,
  witnessed at $(m, n, i, j) = (3, 5, 1, 1)$ by `counterexample_crtRep_diff_one_one`). Every
  application in `\label{SpanIffPf-12=01}` and Section 4 satisfies
  `¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])`, so all downstream results hold as stated.
-/

public section

namespace Papers.arxiv_2204_02391

/-! ### Chinese remainder representatives in `[1, lcm m n]` -/

/-- `IsCrtRep m n i j a` states that `a` lies in `[1, Int.lcm m n]` and satisfies the simultaneous
congruences `a ≡ i [ZMOD m]` and `a ≡ j [ZMOD n]`. -/
def IsCrtRep (m n i j a : ℤ) : Prop :=
  a ≡ i [ZMOD m] ∧ a ≡ j [ZMOD n] ∧ 1 ≤ a ∧ a ≤ (Int.lcm m n : ℤ)

/-- Unfolding equation for `IsCrtRep`. -/
theorem isCrtRep_def (m n i j a : ℤ) :
    IsCrtRep m n i j a = (a ≡ i [ZMOD m] ∧ a ≡ j [ZMOD n] ∧ 1 ≤ a ∧ a ≤ (Int.lcm m n : ℤ)) :=
  (rfl)

@[simp, grind =]
theorem isCrtRep_iff {m n i j a : ℤ} :
    IsCrtRep m n i j a ↔ a ≡ i [ZMOD m] ∧ a ≡ j [ZMOD n] ∧ 1 ≤ a ∧ a ≤ (Int.lcm m n : ℤ) := Iff.rfl

/-- Left congruence projection from `IsCrtRep`. -/
theorem IsCrtRep.modEq_left {m n i j a : ℤ} (h : IsCrtRep m n i j a) : a ≡ i [ZMOD m] := h.1

/-- Right congruence projection from `IsCrtRep`. -/
theorem IsCrtRep.modEq_right {m n i j a : ℤ} (h : IsCrtRep m n i j a) : a ≡ j [ZMOD n] := h.2.1

/-- Lower bound `1 ≤ a` from `IsCrtRep`. -/
theorem IsCrtRep.one_le {m n i j a : ℤ} (h : IsCrtRep m n i j a) : 1 ≤ a := h.2.2.1

/-- Upper bound `a ≤ Int.lcm m n` from `IsCrtRep`. -/
theorem IsCrtRep.le_lcm {m n i j a : ℤ} (h : IsCrtRep m n i j a) : a ≤ (Int.lcm m n : ℤ) := h.2.2.2

/-- Compatibility congruence `i ≡ j [ZMOD Int.gcd m n]` implied by `IsCrtRep m n i j a`. -/
theorem IsCrtRep.modEq {m n i j a : ℤ} (h : IsCrtRep m n i j a) :
    i ≡ j [ZMOD (Int.gcd m n : ℤ)] :=
  (h.modEq_left.symm.of_dvd (Int.gcd_dvd_left m n)).trans
    (h.modEq_right.of_dvd (Int.gcd_dvd_right m n))

/-- Swapping `(m, i)` and `(n, j)` preserves `IsCrtRep`. -/
theorem IsCrtRep.swap {m n i j a : ℤ} (h : IsCrtRep m n i j a) : IsCrtRep n m j i a :=
  ⟨h.modEq_right, h.modEq_left, h.one_le, Int.lcm_comm m n ▸ h.le_lcm⟩

private lemma lcm_pos_of_ne_zero {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (0 : ℤ) < (Int.lcm m n : ℤ) := by
  exact_mod_cast Nat.lcm_pos (Int.natAbs_pos.mpr hm) (Int.natAbs_pos.mpr hn)

/-- At most one integer in `[1, Int.lcm m n]` satisfies `a ≡ i [ZMOD m]` and `a ≡ j [ZMOD n]`
for nonzero `m` and `n`. -/
theorem IsCrtRep.unique {m n i j a₁ a₂ : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h₁ : IsCrtRep m n i j a₁) (h₂ : IsCrtRep m n i j a₂) : a₁ = a₂ := by
  have hL : (0 : ℤ) < (Int.lcm m n : ℤ) := lcm_pos_of_ne_zero hm hn
  have hmod : a₁ ≡ a₂ [ZMOD (Int.lcm m n : ℤ)] :=
    Int.modEq_and_modEq_iff_modEq_lcm.mp
      ⟨h₁.modEq_left.trans h₂.modEq_left.symm, h₁.modEq_right.trans h₂.modEq_right.symm⟩
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hmod
  have h1 := h₁.one_le; have h2 := h₁.le_lcm; have h3 := h₂.one_le; have h4 := h₂.le_lcm
  rcases lt_trichotomy k 0 with hklt | rfl | hkgt
  · have hle := Int.mul_le_mul_of_nonneg_left (by lia : k ≤ -1) hL.le
    lia
  · lia
  · have hge := Int.mul_le_mul_of_nonneg_left (by lia : (1 : ℤ) ≤ k) hL.le
    lia

/-- Computable Chinese remainder representative in `[1, Int.lcm m n]` for `a ≡ i [ZMOD m]` and
`a ≡ j [ZMOD n]` when `m ≠ 0`, `n ≠ 0`, and `Int.gcd m n ∣ j - i`, returning `0` otherwise. -/
def crtRep (m n i j : ℤ) : ℤ :=
  if m ≠ 0 ∧ n ≠ 0 ∧ ((Int.gcd m n : ℤ) ∣ j - i) then
    (i + m * Int.gcdA m n * ((j - i) / (Int.gcd m n : ℤ)) - 1) % (Int.lcm m n : ℤ) + 1
  else 0

/-- Unfolding equation for `crtRep`. -/
theorem crtRep_def (m n i j : ℤ) :
    crtRep m n i j =
      if m ≠ 0 ∧ n ≠ 0 ∧ ((Int.gcd m n : ℤ) ∣ j - i) then
        (i + m * Int.gcdA m n * ((j - i) / (Int.gcd m n : ℤ)) - 1) % (Int.lcm m n : ℤ) + 1
      else 0 := (rfl)

@[simp, grind =]
theorem crtRep_zero_left (n i j : ℤ) : crtRep 0 n i j = 0 := by simp [crtRep_def]

@[simp, grind =]
theorem crtRep_zero_right (m i j : ℤ) : crtRep m 0 i j = 0 := by simp [crtRep_def]

/-- `WithTop ℤ`-valued Chinese remainder representative equal to `(crtRep m n i j : WithTop ℤ)`
when `m ≠ 0`, `n ≠ 0`, and `Int.gcd m n ∣ j - i`, and `⊤` otherwise. -/
def crtRepTop (m n i j : ℤ) : WithTop ℤ :=
  if m ≠ 0 ∧ n ≠ 0 ∧ ((Int.gcd m n : ℤ) ∣ j - i) then (crtRep m n i j : WithTop ℤ) else ⊤

/-- Unfolding equation for `crtRepTop`. -/
theorem crtRepTop_def (m n i j : ℤ) :
    crtRepTop m n i j =
      if m ≠ 0 ∧ n ≠ 0 ∧ ((Int.gcd m n : ℤ) ∣ j - i) then (crtRep m n i j : WithTop ℤ)
      else ⊤ := (rfl)

@[simp, grind =]
theorem crtRepTop_zero_left (n i j : ℤ) : crtRepTop 0 n i j = ⊤ := by simp [crtRepTop_def]

@[simp, grind =]
theorem crtRepTop_zero_right (m i j : ℤ) : crtRepTop m 0 i j = ⊤ := by simp [crtRepTop_def]

/-- When `m ≠ 0`, `n ≠ 0`, and `i ≡ j [ZMOD Int.gcd m n]`, `crtRep m n i j` satisfies
`IsCrtRep m n i j`. -/
theorem isCrtRep_crtRep {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ j [ZMOD (Int.gcd m n : ℤ)]) : IsCrtRep m n i j (crtRep m n i j) := by
  have hdvd : ((Int.gcd m n : ℤ) ∣ j - i) := Int.modEq_iff_dvd.mp h
  have hL : (0 : ℤ) < (Int.lcm m n : ℤ) := lcm_pos_of_ne_zero hm hn
  let q : ℤ := (j - i) / (Int.gcd m n : ℤ)
  let z₀ : ℤ := i + m * Int.gcdA m n * q
  have hc : crtRep m n i j = (z₀ - 1) % (Int.lcm m n : ℤ) + 1 := by
    simp only [crtRep_def, hm, hn, hdvd, ne_eq, not_false_eq_true, and_self, ↓reduceIte, q, z₀]
  rw [hc, isCrtRep_iff]
  have hmodL : (z₀ - 1) % (Int.lcm m n : ℤ) + 1 ≡ z₀ [ZMOD (Int.lcm m n : ℤ)] := by
    simpa [sub_add_cancel] using (Int.mod_modEq (z₀ - 1) (Int.lcm m n : ℤ)).add_right 1
  have hmL : m ∣ (Int.lcm m n : ℤ) := (Int.coe_lcm_dvd_iff.mp dvd_rfl).1
  have hnL : n ∣ (Int.lcm m n : ℤ) := (Int.coe_lcm_dvd_iff.mp dvd_rfl).2
  have hz₀_m : z₀ ≡ i [ZMOD m] := by dsimp [z₀]; rw [mul_assoc]; exact Int.modEq_add_fac_self
  have hz₀_n : z₀ ≡ j [ZMOD n] := by
    have hbez : (Int.gcd m n : ℤ) * q = j - i := Int.mul_ediv_cancel' hdvd
    rw [Int.gcd_eq_gcd_ab m n, add_mul] at hbez
    have hzn : z₀ = j + n * (-(Int.gcdB m n * q)) := by
      have hring : n * Int.gcdB m n * q = -(n * -(Int.gcdB m n * q)) := by ring
      dsimp [z₀]; lia
    rw [hzn]; exact Int.modEq_add_fac_self
  have hnn := Int.emod_nonneg (z₀ - 1) hL.ne'
  have hlt := Int.emod_lt_of_pos (z₀ - 1) hL
  exact ⟨(hmodL.of_dvd hmL).trans hz₀_m, (hmodL.of_dvd hnL).trans hz₀_n, by lia, by lia⟩

/-- When `m` and `n` are nonzero and coprime, `crtRep m n i j` satisfies `IsCrtRep m n i j`
for all `i` and `j`. -/
theorem isCrtRep_crtRep_of_gcd_eq_one {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Int.gcd m n = 1) (i j : ℤ) : IsCrtRep m n i j (crtRep m n i j) :=
  isCrtRep_crtRep hm hn (by rw [hcop, Nat.cast_one]; exact Int.modEq_one)

/-- For nonzero `m` and `n`, a Chinese remainder representative in `[1, Int.lcm m n]` exists if and
only if `i ≡ j [ZMOD Int.gcd m n]`. -/
theorem exists_isCrtRep_iff {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (∃ a, IsCrtRep m n i j a) ↔ i ≡ j [ZMOD (Int.gcd m n : ℤ)] :=
  ⟨fun ⟨_, ha⟩ ↦ ha.modEq, fun h ↦ ⟨crtRep m n i j, isCrtRep_crtRep hm hn h⟩⟩

/-- When `m` and `n` are nonzero and coprime, there exists a unique integer `a` satisfying
`IsCrtRep m n i j a`. -/
theorem existsUnique_isCrtRep_of_gcd_eq_one {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Int.gcd m n = 1) (i j : ℤ) : ∃! a, IsCrtRep m n i j a :=
  ⟨crtRep m n i j, isCrtRep_crtRep_of_gcd_eq_one hm hn hcop i j,
    fun _ hy ↦ hy.unique hm hn (isCrtRep_crtRep_of_gcd_eq_one hm hn hcop i j)⟩

/-- Any integer satisfying `IsCrtRep m n i j a` for nonzero `m` and `n` equals
`crtRep m n i j`. -/
theorem crtRep_eq_of_isCrtRep {m n i j a : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (ha : IsCrtRep m n i j a) : crtRep m n i j = a :=
  (isCrtRep_crtRep hm hn ha.modEq).unique hm hn ha

/-- Under `m ≠ 0`, `n ≠ 0`, and `i ≡ j [ZMOD Int.gcd m n]`, `IsCrtRep m n i j a` holds if and
only if `a = crtRep m n i j`. -/
theorem isCrtRep_iff_eq_crtRep {m n i j a : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ j [ZMOD (Int.gcd m n : ℤ)]) : IsCrtRep m n i j a ↔ a = crtRep m n i j :=
  ⟨fun ha ↦ (crtRep_eq_of_isCrtRep hm hn ha).symm, fun ha ↦ ha ▸ isCrtRep_crtRep hm hn h⟩

/-- For nonzero `m` and `n`, `crtRepTop m n i j ≠ ⊤` if and only if
`i ≡ j [ZMOD Int.gcd m n]`. -/
theorem crtRepTop_ne_top_iff {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    crtRepTop m n i j ≠ ⊤ ↔ i ≡ j [ZMOD (Int.gcd m n : ℤ)] := by
  rw [crtRepTop_def, Int.modEq_iff_dvd]
  by_cases hdvd : (Int.gcd m n : ℤ) ∣ j - i <;> simp [hm, hn, hdvd]

/-- When `m ≠ 0`, `n ≠ 0`, and `i ≡ j [ZMOD Int.gcd m n]`, `crtRepTop m n i j` coerces
`crtRep m n i j`. -/
theorem crtRepTop_eq_coe_of_modEq {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ j [ZMOD (Int.gcd m n : ℤ)]) : crtRepTop m n i j = (crtRep m n i j : WithTop ℤ) := by
  have hdvd : ((Int.gcd m n : ℤ) ∣ j - i) := Int.modEq_iff_dvd.mp h
  simp only [crtRepTop_def, hm, hn, hdvd, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

/-- When `m ≠ 0`, `n ≠ 0`, and `Int.gcd m n = 1`, `crtRepTop m n i j` coerces
`crtRep m n i j` for all `i` and `j`. -/
theorem crtRepTop_eq_coe_of_gcd_eq_one {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hcop : Int.gcd m n = 1) (i j : ℤ) : crtRepTop m n i j = (crtRep m n i j : WithTop ℤ) :=
  crtRepTop_eq_coe_of_modEq hm hn (by rw [hcop, Nat.cast_one]; exact Int.modEq_one)

private lemma gcd_dvd_sub_swap_iff (m n i j : ℤ) :
    ((Int.gcd n m : ℤ) ∣ i - j) ↔ ((Int.gcd m n : ℤ) ∣ j - i) := by
  rw [Int.gcd_comm]
  have hneg : i - j = -(j - i) := by lia
  rw [hneg, Int.dvd_neg]

/-- Swapping `(m, i)` and `(n, j)` leaves `crtRep` unchanged. -/
theorem crtRep_swap (m n i j : ℤ) : crtRep n m j i = crtRep m n i j := by
  by_cases hcond : m ≠ 0 ∧ n ≠ 0 ∧ ((Int.gcd m n : ℤ) ∣ j - i)
  · rcases hcond with ⟨hm, hn, hdvd⟩
    exact crtRep_eq_of_isCrtRep hn hm (isCrtRep_crtRep hm hn (Int.modEq_iff_dvd.mpr hdvd)).swap
  · have hcond' : ¬ (n ≠ 0 ∧ m ≠ 0 ∧ ((Int.gcd n m : ℤ) ∣ i - j)) := fun ⟨hn, hm, hdvd⟩ ↦
      hcond ⟨hm, hn, (gcd_dvd_sub_swap_iff m n i j).mp hdvd⟩
    simp only [crtRep_def, hcond, hcond', ↓reduceIte]

/-- Swapping `(m, i)` and `(n, j)` leaves `crtRepTop` unchanged. -/
theorem crtRepTop_swap (m n i j : ℤ) : crtRepTop n m j i = crtRepTop m n i j := by
  by_cases hcond : m ≠ 0 ∧ n ≠ 0 ∧ ((Int.gcd m n : ℤ) ∣ j - i)
  · rcases hcond with ⟨hm, hn, hdvd⟩
    have hdvd' : ((Int.gcd n m : ℤ) ∣ i - j) := (gcd_dvd_sub_swap_iff m n i j).mpr hdvd
    simp only [crtRepTop_def, hm, hn, hdvd, hdvd', ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, crtRep_swap]
  · have hcond' : ¬ (n ≠ 0 ∧ m ≠ 0 ∧ ((Int.gcd n m : ℤ) ∣ i - j)) := fun ⟨hn, hm, hdvd⟩ ↦
      hcond ⟨hm, hn, (gcd_dvd_sub_swap_iff m n i j).mp hdvd⟩
    simp only [crtRepTop_def, hcond, hcond', ↓reduceIte]

/-- When `0 ≡ j [ZMOD Int.gcd m n]` for nonzero `m` and `n`, `m` divides `crtRep m n 0 j`. -/
theorem dvd_crtRep_left {m n j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : 0 ≡ j [ZMOD (Int.gcd m n : ℤ)]) : m ∣ crtRep m n 0 j :=
  Int.modEq_zero_iff_dvd.mp (isCrtRep_crtRep hm hn h).modEq_left

/-- When `i ≡ 0 [ZMOD Int.gcd m n]` for nonzero `m` and `n`, `n` divides `crtRep m n i 0`. -/
theorem dvd_crtRep_right {m n i : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ 0 [ZMOD (Int.gcd m n : ℤ)]) : n ∣ crtRep m n i 0 :=
  Int.modEq_zero_iff_dvd.mp (isCrtRep_crtRep hm hn h).modEq_right

/-! ### Special values, complementary sums, and doubling law -/

/-- For nonzero `m` and `n`, `crtRep m n 0 0 = Int.lcm m n`. -/
theorem crtRep_zero_zero {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) :
    crtRep m n 0 0 = (Int.lcm m n : ℤ) := by
  have hL : (0 : ℤ) < (Int.lcm m n : ℤ) := lcm_pos_of_ne_zero hm hn
  exact crtRep_eq_of_isCrtRep hm hn
    ⟨Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).1,
      Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).2, by lia, le_rfl⟩

/-- For nonzero `m` and `n` and `1 ≤ k < Int.lcm m n`,
`crtRep m n (-k) (-k) = Int.lcm m n - k`. -/
theorem crtRep_neg_self {m n k : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hk1 : 1 ≤ k) (hkl : k < (Int.lcm m n : ℤ)) :
    crtRep m n (-k) (-k) = (Int.lcm m n : ℤ) - k :=
  crtRep_eq_of_isCrtRep hm hn
    ⟨by simpa using (Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).1).sub_right k,
      by simpa using (Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).2).sub_right k,
      by lia, by lia⟩

private lemma not_dvd_pos_of_lt {d k : ℤ} (hk0 : 0 < k) (hkd : k < d) : ¬ (d ∣ k) :=
  fun hdvd ↦ (Int.le_of_dvd hk0 hdvd).not_gt hkd

private lemma crtRep_neg_k_add_neg_k {m n k : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hk1 : 1 ≤ k) (hk2 : k ≤ 2) (hdvd : (Int.gcd m n : ℤ) ∣ k) :
    crtRep m n (-k) 0 + crtRep m n 0 (-k) = (Int.lcm m n : ℤ) - k := by
  have hm0 : m ≠ 0 := by lia
  have hn0 : n ≠ 0 := by lia
  have hmod : -k ≡ 0 [ZMOD (Int.gcd m n : ℤ)] := Int.modEq_iff_dvd.mpr (by simpa using hdvd)
  have ha := isCrtRep_crtRep hm0 hn0 hmod
  let L : ℤ := (Int.lcm m n : ℤ)
  have hmL : L ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).1
  have hnL : L ≡ 0 [ZMOD n] := Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).2
  have hlt_Lk : crtRep m n (-k) 0 < L - k := by
    by_contra! hge
    have hle := ha.le_lcm
    rcases (by lia : crtRep m n (-k) 0 = L - k ∨
        (k = 2 ∧ crtRep m n (-k) 0 = L - 1) ∨ crtRep m n (-k) 0 = L) with heq | ⟨rfl, heq⟩ | heq
    · have hkn : -k ≡ 0 [ZMOD n] :=
        (by simpa using hnL.sub_right k : L - k ≡ -k [ZMOD n]).symm.trans (heq ▸ ha.modEq_right)
      exact not_dvd_pos_of_lt (d := n) (k := k) (by lia) (by lia)
        (by simpa using Int.modEq_iff_dvd.mp hkn)
    · have h12 : (-1 : ℤ) ≡ -2 [ZMOD m] :=
        (by simpa using hmL.sub_right 1 : L - 1 ≡ -1 [ZMOD m]).symm.trans (heq ▸ ha.modEq_left)
      exact not_dvd_pos_of_lt (d := m) (k := 1) (by lia) (by lia)
        (Int.dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp h12))
    · have hd : m ∣ -k - 0 := Int.modEq_iff_dvd.mp (hmL.symm.trans (heq ▸ ha.modEq_left))
      exact not_dvd_pos_of_lt (d := m) (k := k) (by lia) (by lia)
        (Int.dvd_neg.mp (by simpa using hd))
  have hb : crtRep m n 0 (-k) = L - k - crtRep m n (-k) 0 := by
    have h1 := ha.one_le
    exact crtRep_eq_of_isCrtRep hm0 hn0 ⟨by simpa using (hmL.sub_right k).sub ha.modEq_left,
      by simpa using (hnL.sub_right k).sub ha.modEq_right, by lia, by lia⟩
  lia

/-- For `3 ≤ m`, `3 ≤ n`, and `Int.gcd m n = 1`,
`crtRep m n (-1) 0 + crtRep m n 0 (-1) = Int.lcm m n - 1`. -/
theorem crtRep_neg_one_add_neg_one {m n : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcop : Int.gcd m n = 1) : crtRep m n (-1) 0 + crtRep m n 0 (-1) = (Int.lcm m n : ℤ) - 1 :=
  crtRep_neg_k_add_neg_k hm hn le_rfl (by decide) (by rw [hcop, Nat.cast_one])

/-- For `3 ≤ m`, `3 ≤ n`, and `(Int.gcd m n : ℤ) ∣ 2`,
`crtRep m n (-2) 0 + crtRep m n 0 (-2) = Int.lcm m n - 2`. -/
theorem crtRep_neg_two_add_neg_two {m n : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hdvd : (Int.gcd m n : ℤ) ∣ 2) :
    crtRep m n (-2) 0 + crtRep m n 0 (-2) = (Int.lcm m n : ℤ) - 2 :=
  crtRep_neg_k_add_neg_k hm hn (by decide) le_rfl hdvd

/-- Additive law for `crtRep` when the sum of the two representatives does not exceed
`Int.lcm m n`. -/
theorem crtRep_add {m n i₁ j₁ i₂ j₂ : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h₁ : i₁ ≡ j₁ [ZMOD (Int.gcd m n : ℤ)]) (h₂ : i₂ ≡ j₂ [ZMOD (Int.gcd m n : ℤ)])
    (hle : crtRep m n i₁ j₁ + crtRep m n i₂ j₂ ≤ (Int.lcm m n : ℤ)) :
    crtRep m n (i₁ + i₂) (j₁ + j₂) = crtRep m n i₁ j₁ + crtRep m n i₂ j₂ := by
  have ha₁ := isCrtRep_crtRep hm hn h₁; have ha₂ := isCrtRep_crtRep hm hn h₂
  have h1 := ha₁.one_le; have h2 := ha₂.one_le
  exact crtRep_eq_of_isCrtRep hm hn
    ⟨ha₁.modEq_left.add ha₂.modEq_left, ha₁.modEq_right.add ha₂.modEq_right, by lia, hle⟩

/-- Doubling law for `crtRep` when `2 * crtRep m n i j ≤ Int.lcm m n`. -/
theorem crtRep_two_mul {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ j [ZMOD (Int.gcd m n : ℤ)]) (hle : 2 * crtRep m n i j ≤ (Int.lcm m n : ℤ)) :
    crtRep m n (2 * i) (2 * j) = 2 * crtRep m n i j := by
  simpa [two_mul] using crtRep_add hm hn h h (by simpa [two_mul] using hle)

/-! ### Sharp diagonal-shift identity and specializations -/

/-- Sharp diagonal-shift identity: whenever `m ≠ 0`, `n ≠ 0`, `i ≡ j [ZMOD Int.gcd m n]`, and
`¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])`, shifting both coordinates by `-1` decreases `crtRep`
by `1`. -/
theorem crtRep_sub_one_sub_one {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ j [ZMOD (Int.gcd m n : ℤ)]) (hnot1 : ¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])) :
    crtRep m n (i - 1) (j - 1) = crtRep m n i j - 1 := by
  have ha := isCrtRep_crtRep hm hn h
  have hne1 : crtRep m n i j ≠ 1 := fun heq ↦
    hnot1 ⟨(heq ▸ ha.modEq_left).symm, (heq ▸ ha.modEq_right).symm⟩
  have h1 := ha.one_le; have hL := ha.le_lcm
  exact crtRep_eq_of_isCrtRep hm hn
    ⟨ha.modEq_left.sub_right 1, ha.modEq_right.sub_right 1, by lia, by lia⟩

/-- Exact subtraction form of the diagonal shift on `crtRepTop` when
`crtRepTop m n i j ≠ ⊤` and `¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])`. -/
theorem crtRepTop_sub_one_sub_one_eq {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : crtRepTop m n i j ≠ ⊤) (hnot1 : ¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])) :
    crtRepTop m n (i - 1) (j - 1) = ((crtRep m n i j - 1 : ℤ) : WithTop ℤ) := by
  have hmod : i ≡ j [ZMOD (Int.gcd m n : ℤ)] := (crtRepTop_ne_top_iff hm hn).mp h
  rw [crtRepTop_eq_coe_of_modEq hm hn (hmod.sub_right 1), crtRep_sub_one_sub_one hm hn hmod hnot1]

/-- Strict diagonal-shift inequality on `crtRepTop` when `crtRepTop m n i j ≠ ⊤` and
`¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])`. -/
theorem crtRepTop_sub_one_sub_one_lt {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : crtRepTop m n i j ≠ ⊤) (hnot1 : ¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])) :
    crtRepTop m n (i - 1) (j - 1) < crtRepTop m n i j := by
  have hmod : i ≡ j [ZMOD (Int.gcd m n : ℤ)] := (crtRepTop_ne_top_iff hm hn).mp h
  rw [crtRepTop_sub_one_sub_one_eq hm hn h hnot1, crtRepTop_eq_coe_of_modEq hm hn hmod]
  exact WithTop.coe_lt_coe.mpr (by lia)

/-- Monotone diagonal-shift inequality on `crtRepTop` under `m ≠ 0`, `n ≠ 0`, and
`¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])`, handling nonexistent (`⊤`) terms uniformly. -/
theorem crtRepTop_sub_one_sub_one_le {m n i j : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hnot1 : ¬ (i ≡ 1 [ZMOD m] ∧ j ≡ 1 [ZMOD n])) :
    crtRepTop m n (i - 1) (j - 1) ≤ crtRepTop m n i j := by
  by_cases h : crtRepTop m n i j = ⊤
  · rw [h]; exact le_top
  · exact (crtRepTop_sub_one_sub_one_lt hm hn h hnot1).le

private lemma crtRep_eq_of_rem {m n i j a : ℤ}
    (h : m ≠ 0 ∧ n ≠ 0 ∧ a % m = i % m ∧ a % n = j % n ∧ 1 ≤ a ∧ a ≤ (Int.lcm m n : ℤ)) :
    crtRep m n i j = a :=
  crtRep_eq_of_isCrtRep h.1 h.2.1 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Concrete counterexample `(m, n, i, j) = (3, 5, 1, 1)` showing that excluding only
`i ≡ 0 [ZMOD Int.lcm m n] ∧ j ≡ 0 [ZMOD Int.lcm m n]` does not suffice for
`crtRep m n (i - 1) (j - 1) = crtRep m n i j - 1`: here `crtRep 3 5 1 1 = 1` whereas
`crtRep 3 5 0 0 = 15`. -/
theorem counterexample_crtRep_diff_one_one :
    3 ≤ (3 : ℤ) ∧ 3 ≤ (5 : ℤ) ∧ Int.gcd 3 5 = 1 ∧
      ¬ ((1 : ℤ) ≡ 0 [ZMOD (Int.lcm 3 5 : ℤ)] ∧ (1 : ℤ) ≡ 0 [ZMOD (Int.lcm 3 5 : ℤ)]) ∧
      crtRep 3 5 (1 - 1) (1 - 1) ≠ crtRep 3 5 1 1 - 1 := by
  rw [crtRep_eq_of_rem (a := 15) (by decide), crtRep_eq_of_rem (a := 1) (by decide)]
  decide

/-- For `3 ≤ m`, `3 ≤ n`, and `Int.gcd m n = 1`,
`crtRep m n (-2) (-1) = crtRep m n (-1) 0 - 1`. -/
theorem crtRep_neg_two_neg_one {m n : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Int.gcd m n = 1) :
    crtRep m n (-2) (-1) = crtRep m n (-1) 0 - 1 := by
  have hmod : (-1 : ℤ) ≡ 0 [ZMOD (Int.gcd m n : ℤ)] := by
    rw [hcop, Nat.cast_one]; exact Int.modEq_one
  have hnot1 : ¬ ((-1 : ℤ) ≡ 1 [ZMOD m] ∧ (0 : ℤ) ≡ 1 [ZMOD n]) := fun ⟨_, h01⟩ ↦
    not_dvd_pos_of_lt (d := n) (k := 1) (by lia) (by lia) (by simpa using Int.modEq_iff_dvd.mp h01)
  simpa using crtRep_sub_one_sub_one (by lia) (by lia) hmod hnot1

/-- For `3 ≤ m`, `3 ≤ n`, and `Int.gcd m n = 1`,
`crtRep m n (-1) (-2) = crtRep m n 0 (-1) - 1`. -/
theorem crtRep_neg_one_neg_two {m n : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n) (hcop : Int.gcd m n = 1) :
    crtRep m n (-1) (-2) = crtRep m n 0 (-1) - 1 := by
  have hmod : (0 : ℤ) ≡ -1 [ZMOD (Int.gcd m n : ℤ)] := by
    rw [hcop, Nat.cast_one]; exact Int.modEq_one
  have hnot1 : ¬ ((0 : ℤ) ≡ 1 [ZMOD m] ∧ (-1 : ℤ) ≡ 1 [ZMOD n]) := fun ⟨h01, _⟩ ↦
    not_dvd_pos_of_lt (d := m) (k := 1) (by lia) (by lia) (by simpa using Int.modEq_iff_dvd.mp h01)
  simpa using crtRep_sub_one_sub_one (by lia) (by lia) hmod hnot1

/-! ### Wu's L-boundary minimum and punctured-box reduction -/

/-- Lower-left L-shaped boundary `[-a, 0] × {-b} ∪ {-a} × [-b, 0]` in `ℤ × ℤ`. -/
def wuBoundaryFinset (a b : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(a : ℤ)) 0).image (fun i ↦ (i, -(b : ℤ))) ∪
    (Finset.Icc (-(b : ℤ)) 0).image (fun j ↦ (-(a : ℤ), j))

/-- Unfolding equation for `wuBoundaryFinset`. -/
theorem wuBoundaryFinset_def (a b : ℕ) :
    wuBoundaryFinset a b =
      (Finset.Icc (-(a : ℤ)) 0).image (fun i ↦ (i, -(b : ℤ))) ∪
        (Finset.Icc (-(b : ℤ)) 0).image (fun j ↦ (-(a : ℤ), j)) := (rfl)

@[simp, grind =]
theorem mem_wuBoundaryFinset {a b : ℕ} {p : ℤ × ℤ} :
    p ∈ wuBoundaryFinset a b ↔
      (-(a : ℤ) ≤ p.1 ∧ p.1 ≤ 0 ∧ p.2 = -(b : ℤ)) ∨
        (p.1 = -(a : ℤ) ∧ -(b : ℤ) ≤ p.2 ∧ p.2 ≤ 0) := by
  rcases p with ⟨i, j⟩
  simp only [wuBoundaryFinset_def, Finset.mem_union, Finset.mem_image, Finset.mem_Icc,
    Prod.mk.injEq]
  constructor
  · rintro (⟨_, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨_, ⟨h1, h2⟩, rfl, rfl⟩)
    · exact .inl ⟨h1, h2, rfl⟩
    · exact .inr ⟨rfl, h1, h2⟩
  · rintro (⟨h1, h2, rfl⟩ | ⟨rfl, h1, h2⟩)
    · exact .inl ⟨i, ⟨h1, h2⟩, rfl, rfl⟩
    · exact .inr ⟨j, ⟨h1, h2⟩, rfl, rfl⟩

/-- Minimum of `crtRepTop m n i j` over `wuBoundaryFinset a b` in `WithTop ℤ`, where
nonexistent Chinese remainder representatives (`⊤`) are automatically ignored by the infimum. -/
def wuMinTop (m n a b : ℕ) : WithTop ℤ :=
  (wuBoundaryFinset a b).inf (fun p ↦ crtRepTop m n p.1 p.2)

/-- Unfolding equation for `wuMinTop`. -/
theorem wuMinTop_def (m n a b : ℕ) :
    wuMinTop m n a b = (wuBoundaryFinset a b).inf (fun p ↦ crtRepTop m n p.1 p.2) := (rfl)

/-- `wuMinTop m n a b` is bounded above by `crtRepTop m n p.1 p.2` at every boundary
point `p ∈ wuBoundaryFinset a b`. -/
theorem wuMinTop_le_of_mem {m n a b : ℕ} {p : ℤ × ℤ} (hp : p ∈ wuBoundaryFinset a b) :
    wuMinTop m n a b ≤ crtRepTop m n p.1 p.2 :=
  Finset.inf_le hp

/-- Universal lower-bound characterization of `wuMinTop m n a b`. -/
theorem le_wuMinTop_iff {m n a b : ℕ} {x : WithTop ℤ} :
    x ≤ wuMinTop m n a b ↔ ∀ p ∈ wuBoundaryFinset a b, x ≤ crtRepTop m n p.1 p.2 :=
  Finset.le_inf_iff

private lemma wuMinTop_swap_le (m n a b : ℕ) : wuMinTop n m b a ≤ wuMinTop m n a b := by
  rw [le_wuMinTop_iff]
  intro p hp
  have hp' : (p.2, p.1) ∈ wuBoundaryFinset b a := by
    rw [mem_wuBoundaryFinset] at hp ⊢
    exact hp.symm.imp (fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩) (fun ⟨h1, h2, h3⟩ ↦ ⟨h3, h1, h2⟩)
  exact (wuMinTop_le_of_mem hp').trans_eq (crtRepTop_swap m n p.1 p.2)

/-- Simultaneously swapping `(m, n)` and `(a, b)` leaves `wuMinTop` unchanged. -/
theorem wuMinTop_swap (m n a b : ℕ) : wuMinTop n m b a = wuMinTop m n a b :=
  le_antisymm (wuMinTop_swap_le m n a b) (wuMinTop_swap_le n m b a)

private lemma crtRepTop_sub_nat_le {m n a b : ℕ} (ham : a < m) (hbn : b < n)
    {i j : ℤ} (hi0 : i ≤ 0) (hj0 : j ≤ 0) :
    ∀ k : ℕ, -(a : ℤ) ≤ i - k → -(b : ℤ) ≤ j - k →
      crtRepTop m n (i - k) (j - k) ≤ crtRepTop m n i j
  | 0, _, _ => by simp
  | k + 1, hik, hjk => by
    have hnot1 : ¬ (i - k ≡ 1 [ZMOD (m : ℤ)] ∧ j - k ≡ 1 [ZMOD (n : ℤ)]) := fun ⟨h1, _⟩ ↦
      not_dvd_pos_of_lt (d := (m : ℤ)) (k := 1 - (i - k)) (by lia) (by lia)
        (Int.modEq_iff_dvd.mp h1)
    have hsub_i : i - ((k + 1 : ℕ) : ℤ) = (i - k) - 1 := by lia
    have hsub_j : j - ((k + 1 : ℕ) : ℤ) = (j - k) - 1 := by lia
    exact (hsub_i ▸ hsub_j ▸ crtRepTop_sub_one_sub_one_le (by lia) (by lia) hnot1).trans
      (crtRepTop_sub_nat_le ham hbn hi0 hj0 k (by lia) (by lia))

/-- Punctured-box reduction: for `1 ≤ a < m` and `1 ≤ b < n`, the infimum of `crtRepTop m n`
over the punctured rectangle `([-a, 0] × [-b, 0]) \ {(0, 0)}` equals the L-boundary minimum
`wuMinTop m n a b`. -/
theorem inf_puncturedBox_eq_wuMinTop {m n a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a < m) (hb1 : 1 ≤ b) (hbn : b < n) :
    ((Finset.Icc (-(a : ℤ)) 0 ×ˢ Finset.Icc (-(b : ℤ)) 0).erase (0, 0)).inf
      (fun p ↦ crtRepTop m n p.1 p.2) = wuMinTop m n a b := by
  apply le_antisymm
  · refine Finset.inf_mono (fun ⟨i, j⟩ hp ↦ ?_)
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    rw [mem_wuBoundaryFinset] at hp
    rcases hp with ⟨hi1, hi2, rfl⟩ | ⟨rfl, hj1, hj2⟩
    · exact ⟨fun h0 ↦ by have hj0 := congrArg Prod.snd h0; lia, ⟨hi1, hi2⟩, ⟨le_rfl, by lia⟩⟩
    · exact ⟨fun h0 ↦ by have hi0 := congrArg Prod.fst h0; lia, ⟨le_rfl, by lia⟩, ⟨hj1, hj2⟩⟩
  · rw [Finset.le_inf_iff]
    rintro ⟨i, j⟩ hp
    rw [Finset.mem_erase, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rcases hp with ⟨_, ⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
    rcases le_total (i + (a : ℤ)) (j + (b : ℤ)) with hij | hji
    · let k : ℕ := (i + a).toNat
      have hk : (k : ℤ) = i + (a : ℤ) := Int.toNat_of_nonneg (by lia)
      have hmem : (i - (k : ℤ), j - (k : ℤ)) ∈ wuBoundaryFinset a b :=
        mem_wuBoundaryFinset.mpr (.inr ⟨by lia, by lia, by lia⟩)
      exact (wuMinTop_le_of_mem hmem).trans
        (crtRepTop_sub_nat_le ham hbn hi2 hj2 k (by lia) (by lia))
    · let k : ℕ := (j + b).toNat
      have hk : (k : ℤ) = j + (b : ℤ) := Int.toNat_of_nonneg (by lia)
      have hmem : (i - (k : ℤ), j - (k : ℤ)) ∈ wuBoundaryFinset a b :=
        mem_wuBoundaryFinset.mpr (.inl ⟨by lia, by lia, by lia⟩)
      exact (wuMinTop_le_of_mem hmem).trans
        (crtRepTop_sub_nat_le ham hbn hi2 hj2 k (by lia) (by lia))

/-! ### Wu's rectangle-deletion condition and Morris's pushed-product condition -/

/-- Wu's direct arithmetic condition for `(m, n, a, b)` (before the `(m, a) ↔ (n, b)` swap):
`crtRepTop m n (-a) 0` exists (`≠ ⊤`), attains the L-boundary minimum `wuMinTop m n a b`,
and satisfies `gcd(n - b - b * (crtRep m n (-a) 0 / m), b * (crtRep m n (-a) 0 / n)) = 1`. -/
def WuArithCond (m n a b : ℕ) : Prop :=
  crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧
  crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b ∧
  Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (m : ℤ)))
    ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) = 1

/-- Unfolding equation for `WuArithCond`. -/
theorem wuArithCond_def (m n a b : ℕ) :
    WuArithCond m n a b =
      (crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧
        crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b ∧
        Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (m : ℤ)))
          ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) = 1) := (rfl)

@[simp, grind =]
theorem wuArithCond_iff {m n a b : ℕ} :
    WuArithCond m n a b ↔
      crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤ ∧
      crtRepTop m n (-(a : ℤ)) 0 = wuMinTop m n a b ∧
      Int.gcd ((n : ℤ) - (b : ℤ) - (b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (m : ℤ)))
        ((b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ))) = 1 := Iff.rfl

/-- Morris's symmetric arithmetic condition for `(m, n)`: `m` and `n` are coprime,
`min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) < min (crtRep m n 0 (-1)) (crtRep m n (-1) 0)`,
and `gcd(crtRep m n 0 (-4) / m, crtRep m n (-4) 0 / n) = 1`. -/
def PushedArithCond (m n : ℕ) : Prop :=
  m.Coprime n ∧
  min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) <
    min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) ∧
  Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1

/-- Unfolding equation for `PushedArithCond`. -/
theorem pushedArithCond_def (m n : ℕ) :
    PushedArithCond m n =
      (m.Coprime n ∧
        min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) <
          min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) ∧
        Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1) := (rfl)

@[simp, grind =]
theorem pushedArithCond_iff {m n : ℕ} :
    PushedArithCond m n ↔
      m.Coprime n ∧
      min (crtRep m n 0 (-2)) (crtRep m n (-2) 0) <
        min (crtRep m n 0 (-1)) (crtRep m n (-1) 0) ∧
      Int.gcd (crtRep m n 0 (-4) / (m : ℤ)) (crtRep m n (-4) 0 / (n : ℤ)) = 1 := Iff.rfl

/-- Symmetry of `PushedArithCond` under swapping `m` and `n`. -/
theorem pushedArithCond_comm (m n : ℕ) : PushedArithCond m n ↔ PushedArithCond n m := by
  rw [pushedArithCond_iff, pushedArithCond_iff, Nat.coprime_comm,
    crtRep_swap m n (-2) 0, crtRep_swap m n 0 (-2), min_comm (crtRep m n (-2) 0),
    crtRep_swap m n (-1) 0, crtRep_swap m n 0 (-1), min_comm (crtRep m n (-1) 0),
    crtRep_swap m n (-4) 0, crtRep_swap m n 0 (-4), Int.gcd_comm]

/-! ### Equivalence of `WuArithCond` at `(2, 2)` and `PushedArithCond` -/

private lemma int_gcd_eq_one_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    Int.gcd (m : ℤ) (n : ℤ) = 1 := by simpa [Int.gcd_def] using hcop.gcd_eq_one

private lemma int_lcm_eq_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) :
    (Int.lcm (m : ℤ) (n : ℤ) : ℤ) = (m : ℤ) * (n : ℤ) := by
  exact_mod_cast (by simpa [Int.lcm_def] using hcop.lcm_eq_mul : Int.lcm (m : ℤ) (n : ℤ) = m * n)

private lemma crtRep_neg_two_ne_crtRep_zero_neg_two {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcop : m.Coprime n) : crtRep m n (-2) 0 ≠ crtRep m n 0 (-2) := by
  have hgcd := int_gcd_eq_one_of_coprime hcop
  have hx := isCrtRep_crtRep_of_gcd_eq_one (by lia) (by lia) hgcd (-2) 0
  have hy := isCrtRep_crtRep_of_gcd_eq_one (by lia) (by lia) hgcd 0 (-2)
  exact fun heq ↦ not_dvd_pos_of_lt (d := (m : ℤ)) (k := 2) (by lia) (by lia)
    (Int.dvd_neg.mp (Int.modEq_iff_dvd.mp (hy.modEq_left.symm.trans (heq ▸ hx.modEq_left))))

private lemma crtRep_neg_four_zero_of_lt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcop : m.Coprime n) (hlt : crtRep m n (-2) 0 < crtRep m n 0 (-2)) :
    crtRep m n (-2) 0 + crtRep m n 0 (-2) = (m : ℤ) * (n : ℤ) - 2 ∧
      crtRep m n (-4) 0 = 2 * crtRep m n (-2) 0 := by
  have hgcd := int_gcd_eq_one_of_coprime hcop
  have hlcm := int_lcm_eq_mul_of_coprime hcop
  have hsum : crtRep m n (-2) 0 + crtRep m n 0 (-2) = (m : ℤ) * (n : ℤ) - 2 := by
    have hs := crtRep_neg_two_add_neg_two (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia)
      (by rw [hgcd, Nat.cast_one]; exact one_dvd 2)
    rwa [hlcm] at hs
  refine ⟨hsum, ?_⟩
  have hmod2 : (-2 : ℤ) ≡ 0 [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] := by
    rw [hgcd, Nat.cast_one]; exact Int.modEq_one
  simpa using crtRep_two_mul (by lia) (by lia) hmod2 (by rw [hlcm]; lia)

private lemma crtRep_zero_neg_four_ediv_eq {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hcop : m.Coprime n) (hodd : ¬ ((2 : ℤ) ∣ (n : ℤ)))
    (hlt : crtRep m n (-2) 0 < crtRep m n 0 (-2)) :
    crtRep m n 0 (-4) / (m : ℤ) = (n : ℤ) - 2 - 2 * (crtRep m n (-2) 0 / (m : ℤ)) ∧
      crtRep m n (-4) 0 / (n : ℤ) = 2 * (crtRep m n (-2) 0 / (n : ℤ)) := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hgcd := int_gcd_eq_one_of_coprime hcop
  have hlcm := int_lcm_eq_mul_of_coprime hcop
  let x : ℤ := crtRep m n (-2) 0
  have hx : IsCrtRep m n (-2) 0 x := isCrtRep_crtRep_of_gcd_eq_one hm0 hn0 hgcd (-2) 0
  obtain ⟨hsum, hc40⟩ := crtRep_neg_four_zero_of_lt hm hn hcop hlt
  have hediv_right : crtRep m n (-4) 0 / (n : ℤ) = 2 * (x / (n : ℤ)) := by
    rw [hc40, Int.mul_ediv_assoc 2 (Int.modEq_zero_iff_dvd.mp hx.modEq_right)]
  obtain ⟨q, hq⟩ : (m : ℤ) ∣ x + 2 := by
    simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hx.modEq_left.symm
  have hxm_div : x / (m : ℤ) = q - 1 := by
    have hx_eq : x = ((m : ℤ) - 2) + (m : ℤ) * (q - 1) := by
      have hmq : (m : ℤ) * q = (m : ℤ) * (q - 1) + (m : ℤ) := by ring
      lia
    rw [hx_eq, Int.add_mul_ediv_left _ _ hm0,
      Int.ediv_eq_zero_of_lt (by lia) (by lia), zero_add]
  let z : ℤ := (m : ℤ) * (n : ℤ) - 2 * x - 4
  have hz_fac : z = (m : ℤ) * ((n : ℤ) - 2 - 2 * (x / (m : ℤ))) := by
    dsimp [z]; rw [hxm_div]
    have hmr : (m : ℤ) * ((n : ℤ) - 2 - 2 * (q - 1)) = (m : ℤ) * (n : ℤ) - 2 * ((m : ℤ) * q) := by
      ring
    lia
  have hz_mod_n : z ≡ -4 [ZMOD (n : ℤ)] := by
    have hmn_n := Int.modEq_zero_iff_dvd.mpr (dvd_mul_left (n : ℤ) (m : ℤ))
    have h2x_n : 2 * x ≡ 0 [ZMOD (n : ℤ)] := by simpa using hx.modEq_right.mul_left 2
    dsimp [z]; simpa using (hmn_n.sub h2x_n).sub_right 4
  have hz_ne_neg1 : z ≠ -1 := fun hz1 ↦
    not_dvd_pos_of_lt (d := (m : ℤ)) (k := 1) (by lia) (by lia)
      (Int.dvd_neg.mp (hz1 ▸ ⟨(n : ℤ) - 2 - 2 * (x / (m : ℤ)), hz_fac⟩))
  have hz_ne_zero : z ≠ 0 := by
    intro hz0
    have hd : (n : ℤ) ∣ (-4 : ℤ) - 0 := Int.modEq_iff_dvd.mp (hz0 ▸ hz_mod_n)
    have hn4 : (n : ℤ) ∣ 4 := Int.dvd_neg.mp (by simpa using hd)
    have hn_le4 : (n : ℤ) ≤ 4 := Int.le_of_dvd (by lia) hn4
    rcases (by lia : n = 3 ∨ n = 4) with rfl | rfl
    · exact absurd hn4 (by decide)
    · exact hodd ⟨2, rfl⟩
  have hz_crt : crtRep m n 0 (-4) = z := by
    have hx1 := hx.one_le
    exact crtRep_eq_of_isCrtRep hm0 hn0
      ⟨Int.modEq_zero_iff_dvd.mpr ⟨_, hz_fac⟩, hz_mod_n,
        by have hge : -1 ≤ z := by dsimp [z]; lia
           lia,
        by rw [hlcm]; dsimp [z]; lia⟩
  exact ⟨by rw [hz_crt, hz_fac, Int.mul_ediv_cancel_left _ hm0], hediv_right⟩

/-- Direct implication from `WuArithCond m n 2 2` to `PushedArithCond m n`
for `3 ≤ m` and `3 ≤ n`. -/
theorem pushedArithCond_of_wuArithCond_two_two {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hwu : WuArithCond m n 2 2) : PushedArithCond m n := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  rcases wuArithCond_iff.mp hwu with ⟨hne, hmin, hgcd_wu⟩
  have hodd : ¬ ((2 : ℤ) ∣ (n : ℤ)) := by
    rintro ⟨k, hk⟩
    have hd1 : (2 : ℤ) ∣ (n : ℤ) - (2 : ℕ) - (2 : ℕ) * (crtRep m n (-(2 : ℕ)) 0 / (m : ℤ)) :=
      ⟨k - 1 - (crtRep m n (-2) 0 / (m : ℤ)), by push_cast; lia⟩
    have hd2 : (2 : ℤ) ∣ (2 : ℕ) * (crtRep m n (-(2 : ℕ)) 0 / (n : ℤ)) :=
      ⟨crtRep m n (-2) 0 / (n : ℤ), by push_cast; ring⟩
    have hg := Int.dvd_coe_gcd hd1 hd2
    rw [hgcd_wu, Nat.cast_one] at hg; lia
  have hcop : m.Coprime n := by
    have hmod2 := (crtRepTop_ne_top_iff hm0 hn0).mp (by simpa using hne : crtRepTop m n (-2) 0 ≠ ⊤)
    have hdvd2 : m.gcd n ∣ 2 := by
      exact_mod_cast (by simpa using Int.modEq_iff_dvd.mp hmod2 : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) ∣ 2)
    have hle2 := Nat.le_of_dvd (by decide) hdvd2
    have hpos : 0 < m.gcd n := Nat.gcd_pos_of_pos_left n (by lia)
    rcases (by lia : m.gcd n = 1 ∨ m.gcd n = 2) with h1 | h2
    · exact h1
    · exact absurd (Int.natCast_dvd_natCast.mpr (h2 ▸ Nat.gcd_dvd_right m n : 2 ∣ n)) hodd
  have hgcd1 := int_gcd_eq_one_of_coprime hcop
  have hle_pt : ∀ i j : ℤ, (i, j) ∈ wuBoundaryFinset 2 2 →
      crtRep m n (-2) 0 ≤ crtRep m n i j := fun i j hij ↦ by
    have htop : crtRepTop m n (-2) 0 ≤ crtRepTop m n i j :=
      (by simpa using hmin : crtRepTop m n (-2) 0 = wuMinTop m n 2 2) ▸ wuMinTop_le_of_mem hij
    rwa [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1,
      crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1, WithTop.coe_le_coe] at htop
  have hlt_10 : crtRep m n (-2) 0 < crtRep m n (-1) 0 := by
    have hle := hle_pt (-2) (-1) (by simp)
    have hsh := crtRep_neg_two_neg_one (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
    lia
  have hlt_01 : crtRep m n (-2) 0 < crtRep m n 0 (-1) := by
    have hle := hle_pt (-1) (-2) (by simp)
    have hsh := crtRep_neg_one_neg_two (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
    lia
  have hlt_02 := lt_of_le_of_ne (hle_pt 0 (-2) (by simp))
    (crtRep_neg_two_ne_crtRep_zero_neg_two hm hn hcop)
  obtain ⟨hediv1, hediv2⟩ := crtRep_zero_neg_four_ediv_eq hm hn hcop hodd hlt_02
  refine pushedArithCond_iff.mpr ⟨hcop,
    lt_of_le_of_lt (min_le_right _ _) (lt_min hlt_01 hlt_10), ?_⟩
  rw [hediv1, hediv2]; simpa using hgcd_wu

private lemma wuArithCond_two_two_of_pushedArithCond_of_lt {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hp : PushedArithCond m n) (hlt : crtRep m n (-2) 0 < crtRep m n 0 (-2)) :
    WuArithCond m n 2 2 := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  rcases pushedArithCond_iff.mp hp with ⟨hcop, hmin_lt, hgcd_p⟩
  have hgcd1 := int_gcd_eq_one_of_coprime hcop
  have hlcm := int_lcm_eq_mul_of_coprime hcop
  rw [min_eq_right hlt.le] at hmin_lt
  obtain ⟨hlt_01, hlt_10⟩ := lt_min_iff.mp hmin_lt
  obtain ⟨hsum, hc40⟩ := crtRep_neg_four_zero_of_lt hm hn hcop hlt
  have hodd : ¬ ((2 : ℤ) ∣ (n : ℤ)) := by
    intro h2n
    have hndvd := Int.modEq_zero_iff_dvd.mp
      (isCrtRep_crtRep_of_gcd_eq_one hm0 hn0 hgcd1 (-2) 0).modEq_right
    have heven_r : (2 : ℤ) ∣ crtRep m n (-4) 0 / (n : ℤ) := by
      rw [hc40, Int.mul_ediv_assoc 2 hndvd]; exact dvd_mul_right 2 _
    have hc04 := isCrtRep_crtRep_of_gcd_eq_one hm0 hn0 hgcd1 0 (-4)
    have hmdvd := Int.modEq_zero_iff_dvd.mp hc04.modEq_left
    have h2_c04 : (2 : ℤ) ∣ crtRep m n 0 (-4) := by
      rcases Int.modEq_iff_dvd.mp (hc04.modEq_right.of_dvd h2n) with ⟨t, ht⟩
      exact ⟨-2 - t, by lia⟩
    have h2m_cop : Int.gcd 2 (m : ℤ) = 1 := by
      have hd : Int.gcd 2 (m : ℤ) ∣ Int.gcd (n : ℤ) (m : ℤ) :=
        Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd
          ((Int.gcd_dvd_left 2 (m : ℤ)).trans h2n) (Int.gcd_dvd_right 2 (m : ℤ)))
      rw [Int.gcd_comm (n : ℤ) (m : ℤ), hgcd1] at hd; exact Nat.dvd_one.mp hd
    have heven_l : (2 : ℤ) ∣ crtRep m n 0 (-4) / (m : ℤ) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one (by rwa [Int.mul_ediv_cancel' hmdvd]) h2m_cop
    have hd_gcd : (2 : ℤ) ∣ (1 : ℤ) := by simpa [hgcd_p] using Int.dvd_coe_gcd heven_l heven_r
    lia
  obtain ⟨hediv1, hediv2⟩ := crtRep_zero_neg_four_ediv_eq hm hn hcop hodd hlt
  rw [wuArithCond_iff]
  refine ⟨by rw [crtRepTop_ne_top_iff hm0 hn0, hgcd1, Nat.cast_one]; exact Int.modEq_one,
    le_antisymm ?_ (wuMinTop_le_of_mem (p := (-(2 : ℕ), 0)) (by simp)),
    by simpa [hediv1, hediv2] using hgcd_p⟩
  rw [le_wuMinTop_iff]
  rintro ⟨i, j⟩ hij
  rw [crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1, crtRepTop_eq_coe_of_gcd_eq_one hm0 hn0 hgcd1]
  refine WithTop.coe_le_coe.mpr ?_
  have h9 : (2 : ℤ) < (Int.lcm (m : ℤ) (n : ℤ) : ℤ) := by
    rw [hlcm]
    have hmn9 := Int.mul_le_mul (by lia : (3 : ℤ) ≤ m) (by lia : (3 : ℤ) ≤ n) (by lia) (by lia)
    lia
  have hc22 : crtRep m n (-2) (-2) = (m : ℤ) * (n : ℤ) - 2 := by
    rw [crtRep_neg_self hm0 hn0 (by lia) h9, hlcm]
  have hy1 := (isCrtRep_crtRep_of_gcd_eq_one hm0 hn0 hgcd1 0 (-2)).one_le
  have hsh12 := crtRep_neg_one_neg_two (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
  have hsh21 := crtRep_neg_two_neg_one (m := (m : ℤ)) (n := (n : ℤ)) (by lia) (by lia) hgcd1
  rw [mem_wuBoundaryFinset] at hij
  rcases hij with ⟨hi1, hi2, hj⟩ | ⟨hi, hj1, hj2⟩
  · have hj' : j = -2 := by simpa using hj
    subst hj'; rcases (by lia : i = -2 ∨ i = -1 ∨ i = 0) with rfl | rfl | rfl <;> lia
  · have hi' : i = -2 := by simpa using hi
    subst hi'; rcases (by lia : j = -2 ∨ j = -1 ∨ j = 0) with rfl | rfl | rfl <;> lia

/-- For `3 ≤ m` and `3 ≤ n`, `WuArithCond m n 2 2 ∨ WuArithCond n m 2 2` holds if and only
if `PushedArithCond m n` holds. -/
theorem wuArithCond_two_two_or_swap_iff_pushedArithCond {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (WuArithCond m n 2 2 ∨ WuArithCond n m 2 2) ↔ PushedArithCond m n := by
  refine ⟨fun h ↦ h.elim (pushedArithCond_of_wuArithCond_two_two hm hn)
    (fun hwu ↦ (pushedArithCond_comm m n).mpr (pushedArithCond_of_wuArithCond_two_two hn hm hwu)),
    fun hp ↦ ?_⟩
  rcases lt_or_gt_of_ne (crtRep_neg_two_ne_crtRep_zero_neg_two hm hn
    (pushedArithCond_iff.mp hp).1) with hlt | hgt
  · exact Or.inl (wuArithCond_two_two_of_pushedArithCond_of_lt hm hn hp hlt)
  · refine Or.inr (wuArithCond_two_two_of_pushedArithCond_of_lt hn hm
      ((pushedArithCond_comm m n).mp hp) ?_)
    rwa [crtRep_swap m n 0 (-2), crtRep_swap m n (-2) 0]

/-! ### Specialization at `m = 3` and concrete benchmarks -/

private lemma crtRep_three_of_bounds {n : ℕ} (hn : 3 ≤ n) (hcop : (3).Coprime n)
    (i j a : ℤ) (hm_dvd : (3 : ℤ) ∣ i - a) (hn_dvd : (n : ℤ) ∣ j - a)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 3 * (n : ℤ)) : crtRep (3 : ℕ) n i j = a :=
  crtRep_eq_of_isCrtRep (by decide) (by lia)
    ⟨Int.modEq_iff_dvd.mpr hm_dvd, Int.modEq_iff_dvd.mpr hn_dvd, ha1,
      (int_lcm_eq_mul_of_coprime hcop).symm ▸ ha2⟩

/-- For `3 ≤ n`, `PushedArithCond 3 n` holds if and only if `n % 3 = 2`. -/
theorem pushedArithCond_three_iff {n : ℕ} (hn : 3 ≤ n) :
    PushedArithCond 3 n ↔ n % 3 = 2 := by
  have hm0 : (3 : ℤ) ≠ 0 := by decide
  have hn0 : (n : ℤ) ≠ 0 := by lia
  constructor
  · intro hp
    rcases pushedArithCond_iff.mp hp with ⟨hcop, hmin_lt, _⟩
    rcases (by lia : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · exact absurd (hcop.gcd_eq_one.symm.trans (Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero h0)))
        (by decide)
    · exfalso
      let k : ℤ := (n / 3 : ℕ)
      have hn_eq : (n : ℤ) = 3 * k + 1 := by dsimp [k]; lia
      rw [crtRep_three_of_bounds hn hcop 0 (-2) (2 * n - 2) ⟨-(2 * k), by lia⟩ ⟨-2, by lia⟩
            (by lia) (by lia),
          crtRep_three_of_bounds hn hcop (-2) 0 n ⟨-(k + 1), by lia⟩ ⟨-1, by lia⟩
            (by lia) (by lia),
          crtRep_three_of_bounds hn hcop 0 (-1) (n - 1) ⟨-k, by lia⟩ ⟨-1, by lia⟩
            (by lia) (by lia),
          crtRep_three_of_bounds hn hcop (-1) 0 (2 * n) ⟨-(2 * k + 1), by lia⟩ ⟨-2, by lia⟩
            (by lia) (by lia)] at hmin_lt
      lia
    · exact h2
  · intro h2
    let k : ℤ := (n / 3 : ℕ)
    have hn_eq : (n : ℤ) = 3 * k + 2 := by dsimp [k]; lia
    have hcop : (3).Coprime n := by rw [Nat.Coprime, Nat.gcd_rec, h2]; decide
    rw [pushedArithCond_iff]
    refine ⟨hcop, ?_, ?_⟩
    · rw [crtRep_three_of_bounds hn hcop 0 (-2) (n - 2) ⟨-k, by lia⟩ ⟨-1, by lia⟩ (by lia) (by lia),
          crtRep_three_of_bounds hn hcop (-2) 0 (2 * n) ⟨-(2 * k + 2), by lia⟩ ⟨-2, by lia⟩
            (by lia) (by lia),
          crtRep_three_of_bounds hn hcop 0 (-1) (2 * n - 1) ⟨-(2 * k + 1), by lia⟩ ⟨-2, by lia⟩
            (by lia) (by lia),
          crtRep_three_of_bounds hn hcop (-1) 0 n ⟨-(k + 1), by lia⟩ ⟨-1, by lia⟩ (by lia) (by lia)]
      lia
    · have hm3 : ((3 : ℕ) : ℤ) = 3 := rfl
      rw [crtRep_three_of_bounds hn hcop 0 (-4) (3 * (2 * k)) ⟨-(2 * k), by lia⟩ ⟨-2, by lia⟩
            (by lia) (by lia),
          crtRep_three_of_bounds hn hcop (-4) 0 n ⟨-(k + 2), by lia⟩ ⟨-1, by lia⟩ (by lia) (by lia),
          hm3, Int.mul_ediv_cancel_left _ hm0, Int.ediv_self hn0]
      exact Int.gcd_one_right (2 * k)

/-- Positive benchmark: `PushedArithCond 3 5` holds. -/
theorem pushedArithCond_three_five : PushedArithCond 3 5 :=
  (pushedArithCond_three_iff (by decide)).mpr rfl

/-- Negative benchmark: `PushedArithCond 3 6` fails (`gcd(3, 6) = 3 ≠ 1`). -/
theorem not_pushedArithCond_three_six : ¬ PushedArithCond 3 6 := by
  rw [pushedArithCond_three_iff (by decide)]; decide

/-- Negative benchmark: `PushedArithCond 3 4` fails (`4 % 3 = 1 ≠ 2`, failing the minimum
inequality despite `gcd(3, 4) = 1`). -/
theorem not_pushedArithCond_three_four : ¬ PushedArithCond 3 4 := by
  rw [pushedArithCond_three_iff (by decide)]; decide

/-- Hypothesis-sharpness witness at `(m, n) = (5, 8)`: both coprimality (`Nat.Coprime 5 8`) and
the minimum inequality (`min 30 8 < min 15 24`) hold, yet
`Int.gcd (crtRep 5 8 0 (-4) / 5) (crtRep 5 8 (-4) 0 / 8) = 2`. -/
theorem pushedArithCond_five_eight_gcd_eq_two :
    (5).Coprime 8 ∧
      min (crtRep 5 8 0 (-2)) (crtRep 5 8 (-2) 0) <
        min (crtRep 5 8 0 (-1)) (crtRep 5 8 (-1) 0) ∧
      Int.gcd (crtRep 5 8 0 (-4) / 5) (crtRep 5 8 (-4) 0 / 8) = 2 := by
  rw [crtRep_eq_of_rem (a := 30) (by decide), crtRep_eq_of_rem (a := 8) (by decide),
    crtRep_eq_of_rem (a := 15) (by decide), crtRep_eq_of_rem (a := 24) (by decide),
    crtRep_eq_of_rem (a := 20) (by decide), crtRep_eq_of_rem (a := 16) (by decide)]
  decide

/-- Negative benchmark: `PushedArithCond 5 8` fails solely via the third (`gcd = 1`) clause. -/
theorem not_pushedArithCond_five_eight : ¬ PushedArithCond 5 8 := by
  rw [pushedArithCond_iff]
  rintro ⟨_, _, hgcd⟩
  have h2 := pushedArithCond_five_eight_gcd_eq_two.2.2
  have hcast : crtRep (5 : ℕ) (8 : ℕ) 0 (-4) / (5 : ℕ) = crtRep 5 8 0 (-4) / 5 ∧
      crtRep (5 : ℕ) (8 : ℕ) (-4) 0 / (8 : ℕ) = crtRep 5 8 (-4) 0 / 8 := ⟨rfl, rfl⟩
  rw [hcast.1, hcast.2, h2] at hgcd
  exact absurd hgcd (by decide)

/-- Negative benchmark at `(m, n) = (3, 3)` for `(a, b) = (3, 2)` and `(2, 3)`: neither
`WuArithCond 3 3 3 2` nor `WuArithCond 3 3 2 3` holds. -/
theorem not_wuArithCond_three_three_three_two :
    ¬ WuArithCond 3 3 3 2 ∧ ¬ WuArithCond 3 3 2 3 := by
  constructor
  · rw [wuArithCond_iff]
    rintro ⟨_, hmin, _⟩
    have hc30 : crtRepTop (3 : ℕ) (3 : ℕ) (-(3 : ℕ)) 0 = (3 : WithTop ℤ) := by
      rw [crtRepTop_eq_coe_of_modEq (by decide) (by decide) (by decide)]
      exact congrArg _ (crtRep_eq_of_rem (by decide))
    have hc22 : crtRepTop (3 : ℕ) (3 : ℕ) (-2) (-2) = (1 : WithTop ℤ) := by
      rw [crtRepTop_eq_coe_of_modEq (by decide) (by decide) (by decide)]
      exact congrArg _ (crtRep_eq_of_rem (by decide))
    have hle := wuMinTop_le_of_mem (m := 3) (n := 3) (a := 3) (b := 2) (p := (-2, -2)) (by simp)
    rw [← hmin, hc30, hc22] at hle
    exact absurd (WithTop.coe_le_coe.mp hle) (by decide)
  · rw [wuArithCond_iff]
    rintro ⟨hne, _, _⟩
    rw [crtRepTop_ne_top_iff (by decide) (by decide)] at hne
    exact absurd hne (by decide)

/-! ### Additional shift, quotient, and boundary lemmas for downstream modules -/

/-- Adding a constant `c` to both residues shifts `crtRep` by `c` whenever `crtRep m n i j + c`
remains in `[1, Int.lcm m n]`. -/
theorem crtRep_add_const {m n i j c : ℤ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : i ≡ j [ZMOD (Int.gcd m n : ℤ)])
    (hlo : 1 ≤ crtRep m n i j + c) (hhi : crtRep m n i j + c ≤ (Int.lcm m n : ℤ)) :
    crtRep m n (i + c) (j + c) = crtRep m n i j + c := by
  have ha := isCrtRep_crtRep hm hn h
  exact crtRep_eq_of_isCrtRep hm hn
    ⟨ha.modEq_left.add_right c, ha.modEq_right.add_right c, hlo, hhi⟩

/-- For `3 ≤ m`, `3 ≤ n`, `(Int.gcd m n : ℤ) ∣ 2`, and `crtRep m n 0 (-2) < crtRep m n (-2) 0`,
shifting by `2` yields `crtRep m n 2 0 = crtRep m n 0 (-2) + 2`. -/
theorem crtRep_two_zero_eq {m n : ℤ} (hm : 3 ≤ m) (hn : 3 ≤ n)
    (hdvd : (Int.gcd m n : ℤ) ∣ 2) (hlt : crtRep m n 0 (-2) < crtRep m n (-2) 0) :
    crtRep m n 2 0 = crtRep m n 0 (-2) + 2 := by
  have hm0 : m ≠ 0 := by lia
  have hn0 : n ≠ 0 := by lia
  have hmod : (0 : ℤ) ≡ -2 [ZMOD (Int.gcd m n : ℤ)] :=
    Int.modEq_iff_dvd.mpr (by simpa using hdvd)
  have hsum := crtRep_neg_two_add_neg_two hm hn hdvd
  have h1 := (isCrtRep_crtRep hm0 hn0 hmod).one_le
  have hadd := crtRep_add_const hm0 hn0 hmod (c := 2) (by lia) (by lia)
  simpa using hadd

/-- Quotient and divisibility identities for `x := crtRep m n (-a) 0` when `1 ≤ a < m`, `1 ≤ n`,
and `crtRepTop m n (-a) 0 ≠ ⊤`. -/
theorem crtRep_neg_nat_zero_quot {m n a b : ℕ} (ha1 : 1 ≤ a) (ham : a < m) (hn : 1 ≤ n)
    (hne : crtRepTop m n (-(a : ℤ)) 0 ≠ ⊤) :
    (m : ℤ) ∣ (m : ℤ) * (n : ℤ) - (a : ℤ) * (b : ℤ) -
        (b : ℤ) * crtRep m n (-(a : ℤ)) 0 ∧
      ((m : ℤ) * (n : ℤ) - (a : ℤ) * (b : ℤ) - (b : ℤ) * crtRep m n (-(a : ℤ)) 0) / (m : ℤ) =
        (n : ℤ) - (b : ℤ) - (b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (m : ℤ)) ∧
      (n : ℤ) ∣ (b : ℤ) * crtRep m n (-(a : ℤ)) 0 ∧
      ((b : ℤ) * crtRep m n (-(a : ℤ)) 0) / (n : ℤ) =
        (b : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ)) := by
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hmod : (-(a : ℤ)) ≡ 0 [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] :=
    (crtRepTop_ne_top_iff hm0 hn0).mp hne
  have hx := isCrtRep_crtRep hm0 hn0 hmod
  set x : ℤ := crtRep m n (-(a : ℤ)) 0
  obtain ⟨q, hq⟩ : (m : ℤ) ∣ x + (a : ℤ) := by
    simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hx.modEq_left.symm
  have hx1 := hx.one_le
  have hx_div_m : x / (m : ℤ) = q - 1 := by
    have hx_eq : x = ((m : ℤ) - (a : ℤ)) + (m : ℤ) * (q - 1) := by
      have hring : (m : ℤ) * q = (m : ℤ) * (q - 1) + (m : ℤ) := by ring
      lia
    rw [hx_eq, Int.add_mul_ediv_left _ _ hm0, Int.ediv_eq_zero_of_lt (by lia) (by lia), zero_add]
  have hfac : (m : ℤ) * (n : ℤ) - (a : ℤ) * (b : ℤ) - (b : ℤ) * x =
      (m : ℤ) * ((n : ℤ) - (b : ℤ) - (b : ℤ) * (x / (m : ℤ))) := by
    rw [hx_div_m]
    calc (m : ℤ) * (n : ℤ) - (a : ℤ) * (b : ℤ) - (b : ℤ) * x
        = (m : ℤ) * (n : ℤ) - (b : ℤ) * (x + (a : ℤ)) := by ring
      _ = (m : ℤ) * (n : ℤ) - (b : ℤ) * ((m : ℤ) * q) := by rw [hq]
      _ = (m : ℤ) * ((n : ℤ) - (b : ℤ) - (b : ℤ) * (q - 1)) := by ring
  have hnx : (n : ℤ) ∣ x := Int.modEq_zero_iff_dvd.mp hx.modEq_right
  refine ⟨⟨_, hfac⟩, by rw [hfac, Int.mul_ediv_cancel_left _ hm0],
    dvd_mul_of_dvd_right hnx _, Int.mul_ediv_assoc (b : ℤ) hnx⟩

/-- Boundary exclusion: for `2 ≤ m`, `1 ≤ b < n`, `WuArithCond m n m b` fails. -/
theorem not_wuArithCond_of_eq_left {m n b : ℕ} (hm : 2 ≤ m) (hb1 : 1 ≤ b) (hbn : b < n) :
    ¬ WuArithCond m n m b := by
  rw [wuArithCond_iff]
  rintro ⟨_, hmin, _⟩
  have hm0 : (m : ℤ) ≠ 0 := by lia
  have hn0 : (n : ℤ) ≠ 0 := by lia
  have hnL : (n : ℤ) ≤ (Int.lcm (m : ℤ) (n : ℤ) : ℤ) :=
    Int.le_of_dvd (lcm_pos_of_ne_zero hm0 hn0) (Int.coe_lcm_dvd_iff.mp dvd_rfl).2
  have hcm0 : crtRepTop m n (-(m : ℤ)) 0 = ((Int.lcm (m : ℤ) (n : ℤ) : ℤ) : WithTop ℤ) := by
    have hmod : (-(m : ℤ)) ≡ 0 [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] := by
      refine Int.modEq_zero_iff_dvd.mpr (Int.dvd_neg.mpr ?_)
      simpa [Int.gcd_def] using Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left m n)
    rw [crtRepTop_eq_coe_of_modEq hm0 hn0 hmod]
    congr 1
    have hL_m : (Int.lcm (m : ℤ) (n : ℤ) : ℤ) ≡ -(m : ℤ) [ZMOD (m : ℤ)] :=
      (Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).1).trans
        (Int.modEq_zero_iff_dvd.mpr (Int.dvd_neg.mpr (dvd_refl (m : ℤ)))).symm
    exact crtRep_eq_of_isCrtRep hm0 hn0
      ⟨hL_m, Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).2,
        by have := lcm_pos_of_ne_zero hm0 hn0; lia, le_rfl⟩
  by_cases hbm : b ≤ m
  · have hmem : (-(b : ℤ), -(b : ℤ)) ∈ wuBoundaryFinset m b :=
      mem_wuBoundaryFinset.mpr (.inl ⟨by lia, by lia, rfl⟩)
    have hcbb : crtRepTop m n (-(b : ℤ)) (-(b : ℤ)) =
        ((Int.lcm (m : ℤ) (n : ℤ) - (b : ℤ) : ℤ) : WithTop ℤ) := by
      rw [crtRepTop_eq_coe_of_modEq hm0 hn0 (by simp), crtRep_neg_self hm0 hn0 (by lia) (by lia)]
    have hle := wuMinTop_le_of_mem (m := m) (n := n) hmem
    rw [← hmin, hcm0, hcbb, WithTop.coe_le_coe] at hle
    lia
  · let d : ℕ := m.gcd n
    have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left n (by lia)
    have hdm : d ≤ m := Nat.le_of_dvd (by lia) (Nat.gcd_dvd_left m n)
    have hmem : (-(m : ℤ), -(d : ℤ)) ∈ wuBoundaryFinset m b :=
      mem_wuBoundaryFinset.mpr (.inr ⟨rfl, by lia, by lia⟩)
    have hgcd_eq : (Int.gcd (m : ℤ) (n : ℤ) : ℤ) = (d : ℤ) := by
      simp [d, Int.gcd_def]
    have hmod : (-(m : ℤ)) ≡ -(d : ℤ) [ZMOD (Int.gcd (m : ℤ) (n : ℤ) : ℤ)] := by
      rw [hgcd_eq]
      exact Int.modEq_iff_dvd.mpr
        ⟨((m / d : ℕ) : ℤ) - 1, by
          have hdvd := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
          have : (d : ℤ) * ((m / d : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast hdvd
          change -(d : ℤ) - -(m : ℤ) = (d : ℤ) * (((m / d : ℕ) : ℤ) - 1)
          lia⟩
    have hrep := isCrtRep_crtRep hm0 hn0 hmod
    have hneL : crtRep m n (-(m : ℤ)) (-(d : ℤ)) ≠ (Int.lcm (m : ℤ) (n : ℤ) : ℤ) := by
      intro heq
      have hdvd_n : (n : ℤ) ∣ (d : ℤ) := by
        have h0 := (Int.modEq_zero_iff_dvd.mpr (Int.coe_lcm_dvd_iff.mp dvd_rfl).2).symm.trans
          (heq ▸ hrep.modEq_right)
        exact Int.dvd_neg.mp (by simpa using Int.modEq_iff_dvd.mp h0)
      have := Int.le_of_dvd (by lia) hdvd_n
      lia
    have hle := wuMinTop_le_of_mem (m := m) (n := n) hmem
    rw [← hmin, hcm0, crtRepTop_eq_coe_of_modEq hm0 hn0 hmod, WithTop.coe_le_coe] at hle
    exact hneL (le_antisymm hrep.le_lcm hle)

/-- Boundary exclusion: for `2 ≤ n`, `WuArithCond m n a n` fails because `n` divides both
entries of the `gcd` condition. -/
theorem not_wuArithCond_of_eq_right {m n a : ℕ} (hn : 2 ≤ n) : ¬ WuArithCond m n a n := by
  rw [wuArithCond_iff]
  rintro ⟨_, _, hgcd⟩
  have hd1 : (n : ℤ) ∣ (n : ℤ) - (n : ℤ) - (n : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (m : ℤ)) :=
    ⟨-(crtRep m n (-(a : ℤ)) 0 / (m : ℤ)), by ring⟩
  have hd2 : (n : ℤ) ∣ (n : ℤ) * (crtRep m n (-(a : ℤ)) 0 / (n : ℤ)) := dvd_mul_right _ _
  have hd := Int.dvd_coe_gcd hd1 hd2
  rw [hgcd, Nat.cast_one] at hd
  have := Int.le_of_dvd (by decide) hd
  lia

end Papers.arxiv_2204_02391

end
