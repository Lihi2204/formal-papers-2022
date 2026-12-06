module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Armon, "A proof of the $\frac{n!}{2}$
   conjecture for hook shapes", arXiv:2203.15146 (v1), https://arxiv.org/abs/2203.15146.
   Original paper copyright (c) 2022 Sam Armon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.GarsiaHaiman.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.Rev
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.Tableau

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hook Young Diagrams, Standard Fillings, and Artin Inversion Polynomials

This module formalizes under standard Lean axioms the combinatorics and polynomial constructions
for hook-shaped partitions $\mu = (a, 1^\ell)$:

1. **Hook Young diagrams (`hookDiagram`)**: cell characterization, cardinality $a + \ell$,
   Garsia–Haiman bidegree bounds $b(\mu) = \ell(\ell + 1) / 2$ and $b(\mu') = (a - 1)a / 2$,
   and removable corner structure showing that $(a, 1^\ell)$ for $a \ge 2, \ell \ge 1$ has
   exact corner set $\{(0, a - 1), (\ell, 0)\}$ whose erasures yield $(a - 1, 1^\ell)$ and
   $(a, 1^{\ell - 1})$.
2. **Standard fillings, row/column inversions, and Artin monomials**: standard fillings
   `HookFilling a ℓ` with $(a + \ell)!$ elements and equivalence to `TauCeti.YoungTableau`,
   row and column inversions `rowInv` and `colInv`, per-label multiplicities `rowInvCount` and
   `colInvCount`, the monomials $\varphi_S(X, Y)$ (`phiPoly`), and verification on the worked
   filling of $(5, 1^4)$.
3. **Orbit points, interpolation polynomials, triangularity, and complement symmetry**: rational
   orbit points $p_T$ (`orbitPoint`), interpolation polynomials $\psi_S(X, Y)$ (`psiPoly`) with
   leading homogeneous term $\varphi_S$, diagonal nonvanishing $\psi_S(p_S) \neq 0$, strict
   upper-triangularity under a linear order on fillings (`orbitKey`), and bidegree complementation
   under the reversal involution $\widetilde{S}$ (`complementFilling`).

## Main declarations

* `Papers.arxiv_2203_15146.hookDiagram`, `Papers.arxiv_2203_15146.mem_hookDiagram_iff`,
  `Papers.arxiv_2203_15146.card_hookDiagram`,
  `Papers.arxiv_2203_15146.garsiaHaimanBidegX_hookDiagram`,
  `Papers.arxiv_2203_15146.garsiaHaimanBidegY_hookDiagram`,
  `Papers.arxiv_2203_15146.corners_hookDiagram`,
  `Papers.arxiv_2203_15146.erase_hookDiagram_colEnd`,
  `Papers.arxiv_2203_15146.erase_hookDiagram_rowEnd`
* `Papers.arxiv_2203_15146.HookFilling`, `Papers.arxiv_2203_15146.hookFillingEquivTableau`,
  `Papers.arxiv_2203_15146.card_hookFilling`, `Papers.arxiv_2203_15146.rowInv`,
  `Papers.arxiv_2203_15146.colInv`, `Papers.arxiv_2203_15146.phiExp`,
  `Papers.arxiv_2203_15146.phiPoly`, `Papers.arxiv_2203_15146.phiPoly_exampleFilling`
* `Papers.arxiv_2203_15146.orbitPoint`, `Papers.arxiv_2203_15146.psiPoly`,
  `Papers.arxiv_2203_15146.homogeneousComponent_psiPoly`,
  `Papers.arxiv_2203_15146.eval_orbitPoint_psiPoly_self_ne_zero`,
  `Papers.arxiv_2203_15146.orbitKey_lt_of_eval_psiPoly_ne_zero`,
  `Papers.arxiv_2203_15146.complementFilling`,
  `Papers.arxiv_2203_15146.card_colInv_add_complementFilling`,
  `Papers.arxiv_2203_15146.card_rowInv_add_complementFilling`

## Source correspondence

* Section 2 (lines 94–145 of `half-n-fact-hooks-short.tex`, `arXiv:2203.15146v1`): hook partitions
  $(a, 1^\ell)$, French coordinates, removable cells, and standard fillings.
* Section 3 (lines 206–267 of `half-n-fact-hooks-short.tex`, `arXiv:2203.15146v1`): `rowInv` and
  `colInv` (Definition 3.2), $\varphi_S(X, Y)$ (Definition 3.3), Example 3.1, and orbit-harmonics
  interpolation polynomials $\psi_S$, orbit points $p_T$, triangularity, and reversal symmetry
  $\widetilde{S}$ (Remark 3.1).
* Section 4 preamble (lines 90, 305 of `half-n-fact-hooks-short.tex`, `arXiv:2203.15146v1`): two
  removable cells of $(a, 1^\ell)$ for $a \ge 2, \ell \ge 1$ yielding $\mu = (a, 1^{\ell - 1})$ and
  $\rho = (a - 1, 1^\ell)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15146

/-! ### 1. Hook Young Diagrams `(a, 1^ℓ)` -/

section HookDiagram

/-- The Young diagram of hook shape $(a, 1^\ell)$ (in 0-based French coordinates: first row of
length $a$ along `{(0, j) | j < a}` and first column of height $\ell + 1$ along
`{(i, 0) | i < ℓ + 1}` when $a \ge 1$, and `⊥` when $a = 0$). -/
def hookDiagram (a ℓ : ℕ) : YoungDiagram :=
  if a = 0 then ⊥
  else
    { cells := (Finset.range a).image (0, ·) ∪ (Finset.range (ℓ + 1)).image (·, 0)
      isLowerSet := by
        intro c d hdc hc
        simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hc ⊢
        rcases hc with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
        · left
          have hd1 : d.1 = 0 := Nat.eq_zero_of_le_zero hdc.1
          exact ⟨d.2, Nat.lt_of_le_of_lt hdc.2 hj, Prod.ext hd1.symm rfl⟩
        · right
          have hd2 : d.2 = 0 := Nat.eq_zero_of_le_zero hdc.2
          exact ⟨d.1, Nat.lt_of_le_of_lt hdc.1 hi, Prod.ext rfl hd2.symm⟩ }

/-- When $a = 0$, `hookDiagram 0 ℓ` is the empty Young diagram `⊥`. -/
@[simp, grind =] theorem hookDiagram_zero (ℓ : ℕ) : hookDiagram 0 ℓ = ⊥ := by
  simp [hookDiagram]

/-- Explicit cell finset of `hookDiagram a ℓ` when $1 \le a$. -/
theorem cells_hookDiagram {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).cells =
      (Finset.range a).image (0, ·) ∪ (Finset.range (ℓ + 1)).image (·, 0) := by
  have ha0 : a ≠ 0 := by omega
  simp [hookDiagram, ha0]

/-- Membership characterization for cells of `hookDiagram a ℓ` when $1 \le a$. -/
@[simp, grind =] theorem mem_hookDiagram_iff {a ℓ : ℕ} (ha : 1 ≤ a) {c : ℕ × ℕ} :
    c ∈ hookDiagram a ℓ ↔ (c.1 = 0 ∧ c.2 < a) ∨ (c.2 = 0 ∧ c.1 < ℓ + 1) := by
  rw [← YoungDiagram.mem_cells, cells_hookDiagram ha]
  rcases c with ⟨i, j⟩
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr ⟨rfl, hk⟩
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · exact Or.inr ⟨i, hi, rfl, rfl⟩

/-- Every cell of `hookDiagram a ℓ` lies in row `0` or column `0`. -/
theorem fst_eq_zero_or_snd_eq_zero_of_mem_hookDiagram {a ℓ : ℕ} {c : ℕ × ℕ}
    (hc : c ∈ hookDiagram a ℓ) : c.1 = 0 ∨ c.2 = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp at hc
  · rcases (mem_hookDiagram_iff ha).mp hc with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact Or.inr h2

/-- No cell strictly interior to the quadrant ($i \ge 1$ and $j \ge 1$) belongs to
`hookDiagram a ℓ`. -/
theorem not_mem_hookDiagram_of_pos {a ℓ i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (i, j) ∉ hookDiagram a ℓ := by
  intro hc
  rcases fst_eq_zero_or_snd_eq_zero_of_mem_hookDiagram hc with h | h <;> omega

private theorem cells_hookDiagram_eq_union_Ico {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).cells =
      (Finset.range a).image (0, ·) ∪ (Finset.Ico 1 (ℓ + 1)).image (·, 0) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, mem_hookDiagram_iff ha]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, hj⟩ | ⟨rfl, hi⟩)
    · exact Or.inl ⟨j, hj, rfl, rfl⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hipos
      · exact Or.inl ⟨0, ha, rfl, rfl⟩
      · exact Or.inr ⟨i, ⟨hipos, hi⟩, rfl, rfl⟩
  · rintro (⟨k, hk, rfl, rfl⟩ | ⟨k, hk, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, hk⟩
    · exact Or.inr ⟨rfl, hk.2⟩

private theorem disjoint_row_col_Ico (a ℓ : ℕ) :
    Disjoint ((Finset.range a).image (0, ·)) ((Finset.Ico 1 (ℓ + 1)).image (·, 0)) := by
  rw [Finset.disjoint_left]
  rintro ⟨i, j⟩ h1 h2
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ico, Prod.mk.injEq] at h1 h2
  rcases h1 with ⟨_, _, rfl, _⟩
  rcases h2 with ⟨k, ⟨hk1, _⟩, hk0, _⟩
  omega

/-- Number of cells in `hookDiagram a ℓ` equals $a + \ell$ when $1 \le a$. -/
@[simp, grind =] theorem card_hookDiagram {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).card = a + ℓ := by
  rw [YoungDiagram.card, cells_hookDiagram_eq_union_Ico ha ℓ,
    Finset.card_union_of_disjoint (disjoint_row_col_Ico a ℓ),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    Finset.card_range, Nat.card_Ico]
  omega

/-- The Garsia–Haiman $X$-bidegree bound $b(\mu) = \sum_{(r, c) \in \mu} r$ of $(a, 1^\ell)$
equals $\ell(\ell + 1) / 2$ when $1 \le a$. -/
@[simp, grind =] theorem garsiaHaimanBidegX_hookDiagram {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).garsiaHaimanBidegX = ℓ * (ℓ + 1) / 2 := by
  rw [YoungDiagram.garsiaHaimanBidegX_def, cells_hookDiagram_eq_union_Ico ha ℓ,
    Finset.sum_union (disjoint_row_col_Ico a ℓ),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  have h0 : ∑ x ∈ Finset.range a, (0, x).1 = 0 := by simp
  have h1 : ∑ x ∈ Finset.Ico 1 (ℓ + 1), (x, 0).1 = ∑ x ∈ Finset.range (ℓ + 1), x := by
    have hrange : Finset.range (ℓ + 1) = insert 0 (Finset.Ico 1 (ℓ + 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp), zero_add]
  rw [h0, zero_add, h1, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

/-- The Garsia–Haiman $Y$-bidegree bound $b(\mu') = \sum_{(r, c) \in \mu} c$ of $(a, 1^\ell)$
equals $(a - 1)a / 2$ when $1 \le a$. -/
@[simp, grind =] theorem garsiaHaimanBidegY_hookDiagram {a : ℕ} (ha : 1 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).garsiaHaimanBidegY = (a - 1) * a / 2 := by
  rw [YoungDiagram.garsiaHaimanBidegY_def, cells_hookDiagram_eq_union_Ico ha ℓ,
    Finset.sum_union (disjoint_row_col_Ico a ℓ),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
  have h1 : ∑ x ∈ Finset.Ico 1 (ℓ + 1), (x, 0).2 = 0 := by simp
  have h0 : ∑ x ∈ Finset.range a, (0, x).2 = ∑ x ∈ Finset.range a, x := rfl
  rw [h1, add_zero, h0, Finset.sum_range_id, mul_comm]

/-- The cell $(0, a - 1)$ at the end of row $0$ is a removable corner of `hookDiagram a ℓ`
whenever $2 \le a$. -/
theorem isCorner_hookDiagram_rowEnd {a : ℕ} (ha : 2 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).IsCorner (0, a - 1) := by
  have ha1 : 1 ≤ a := by omega
  rw [YoungDiagram.isCorner_def, mem_hookDiagram_iff ha1, mem_hookDiagram_iff ha1,
    mem_hookDiagram_iff ha1]
  refine ⟨Or.inl ⟨rfl, by omega⟩, ?_, ?_⟩ <;> omega

/-- The cell $(\ell, 0)$ at the top of column $0$ is a removable corner of `hookDiagram a ℓ`
whenever $1 \le a$ and $1 \le \ell$. -/
theorem isCorner_hookDiagram_colEnd {a ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) :
    (hookDiagram a ℓ).IsCorner (ℓ, 0) := by
  rw [YoungDiagram.isCorner_def, mem_hookDiagram_iff ha, mem_hookDiagram_iff ha,
    mem_hookDiagram_iff ha]
  refine ⟨Or.inr ⟨rfl, by omega⟩, ?_, ?_⟩ <;> omega

/-- For $2 \le a$ and $1 \le \ell$, the removable corners of `hookDiagram a ℓ` are precisely
$(0, a - 1)$ and $(\ell, 0)$. -/
theorem corners_hookDiagram {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (hookDiagram a ℓ).corners = {(0, a - 1), (ℓ, 0)} := by
  have ha1 : 1 ≤ a := by omega
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_corners, YoungDiagram.isCorner_def, mem_hookDiagram_iff ha1,
    mem_hookDiagram_iff ha1, mem_hookDiagram_iff ha1]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- For $2 \le a$ and $1 \le \ell$, `hookDiagram a ℓ` has exactly $2$ removable corners. -/
theorem card_corners_hookDiagram {a ℓ : ℕ} (ha : 2 ≤ a) (hℓ : 1 ≤ ℓ) :
    (hookDiagram a ℓ).corners.card = 2 := by
  rw [corners_hookDiagram ha hℓ, Finset.card_pair]
  intro h
  have h1 := congrArg Prod.fst h
  omega

/-- Removing the column-end corner $(\ell, 0)$ from $(a, 1^\ell)$ yields $(a, 1^{\ell - 1})$. -/
@[simp, grind =] theorem erase_hookDiagram_colEnd {a ℓ : ℕ} (ha : 1 ≤ a) (hℓ : 1 ≤ ℓ) :
    (hookDiagram a ℓ).erase (ℓ, 0) = hookDiagram a (ℓ - 1) := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    (isCorner_hookDiagram_colEnd ha hℓ).mem_erase_iff,
    mem_hookDiagram_iff ha, mem_hookDiagram_iff ha, ne_eq, Prod.mk.injEq]
  omega

/-- Removing the row-end corner $(0, a - 1)$ from $(a, 1^\ell)$ yields $(a - 1, 1^\ell)$. -/
@[simp, grind =] theorem erase_hookDiagram_rowEnd {a : ℕ} (ha : 2 ≤ a) (ℓ : ℕ) :
    (hookDiagram a ℓ).erase (0, a - 1) = hookDiagram (a - 1) ℓ := by
  have ha1 : 1 ≤ a := by omega
  have ha1' : 1 ≤ a - 1 := by omega
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    (isCorner_hookDiagram_rowEnd ha ℓ).mem_erase_iff,
    mem_hookDiagram_iff ha1, mem_hookDiagram_iff ha1', ne_eq, Prod.mk.injEq]
  omega

end HookDiagram

/-! ### 2. Standard Fillings `SF(a, 1^ℓ)`, Inversions, and Artin Monomials `\varphi_S` -/

section FillingsAndMonomials

/-- A standard filling of the hook Young diagram $(a, 1^\ell)$, modeled as a bijection from the
cells of `hookDiagram a ℓ` to `Fin (a + ℓ)`. -/
abbrev HookFilling (a ℓ : ℕ) : Type := ↥(hookDiagram a ℓ).cells ≃ Fin (a + ℓ)

/-- Canonical equivalence between `HookFilling a ℓ` and `TauCeti.YoungTableau (hookDiagram a ℓ)`
when $1 \le a$. -/
def hookFillingEquivTableau {a ℓ : ℕ} (ha : 1 ≤ a) :
    HookFilling a ℓ ≃ TauCeti.YoungTableau (hookDiagram a ℓ) :=
  Equiv.equivCongr (Equiv.refl _) (finCongr (card_hookDiagram ha ℓ).symm)

/-- Pointwise evaluation of `hookFillingEquivTableau`. -/
@[simp, grind =] theorem hookFillingEquivTableau_apply {a ℓ : ℕ} (ha : 1 ≤ a)
    (S : HookFilling a ℓ) (c : ↥(hookDiagram a ℓ).cells) :
    hookFillingEquivTableau ha S c = Fin.cast (card_hookDiagram ha ℓ).symm (S c) := by rfl

/-- The number of standard fillings of $(a, 1^\ell)$ equals $(a + \ell)!$ when $1 \le a$. -/
theorem card_hookFilling {a ℓ : ℕ} (ha : 1 ≤ a) :
    Fintype.card (HookFilling a ℓ) = (a + ℓ).factorial := by
  have heq : HookFilling a ℓ ≃ Equiv.Perm (Fin (a + ℓ)) :=
    Equiv.equivCongr
      ((hookDiagram a ℓ).cells.equivFin.trans (finCongr (card_hookDiagram ha ℓ)))
      (Equiv.refl _)
  rw [Fintype.card_congr heq, Fintype.card_perm, Fintype.card_fin]

/-- Canonical standard filling of `hookDiagram a ℓ` (for $1 \le a$), enumerating row $0$ by
$0, \ldots, a - 1$ and the remaining cells $(i, 0)$ ($1 \le i \le \ell$) of column $0$ by
$a + i - 1$. -/
def canonicalHookFilling {a ℓ : ℕ} (ha : 1 ≤ a) : HookFilling a ℓ where
  toFun c :=
    if hc : (c : ℕ × ℕ).1 = 0 then
      ⟨(c : ℕ × ℕ).2, by
        rcases (mem_hookDiagram_iff ha).mp ((YoungDiagram.mem_cells _).mp c.2) with
          ⟨_, hj⟩ | ⟨hj, _⟩ <;> omega⟩
    else
      ⟨a + (c : ℕ × ℕ).1 - 1, by
        rcases (mem_hookDiagram_iff ha).mp ((YoungDiagram.mem_cells _).mp c.2) with
          ⟨h1, _⟩ | ⟨_, hi⟩
        · exact absurd h1 hc
        · omega⟩
  invFun k :=
    if hk : k.1 < a then
      ⟨(0, k.1), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff ha).mpr (Or.inl ⟨rfl, hk⟩))⟩
    else
      ⟨(k.1 - a + 1, 0),
        (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff ha).mpr (Or.inr ⟨rfl, by omega⟩))⟩
  left_inv c := by
    rcases c with ⟨⟨i, j⟩, hc⟩
    have hmem := (mem_hookDiagram_iff ha).mp ((YoungDiagram.mem_cells _).mp hc)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have hj : j < a := by rcases hmem with ⟨_, hj⟩ | ⟨rfl, _⟩ <;> omega
      simp [hj]
    · have hj0 : j = 0 := by rcases hmem with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
      subst hj0
      have hi_ne : i ≠ 0 := by omega
      have hnot_lt : ¬ (a + i - 1 < a) := by omega
      ext <;> simp [hi_ne, hnot_lt]; omega
  right_inv k := by
    by_cases hk : k.1 < a
    · ext; simp [hk]
    · ext; simp [hk]; omega

/-- Cell coordinates of `(canonicalHookFilling ha).symm j`. -/
theorem coe_canonicalHookFilling_symm {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin (a + ℓ)) :
    ((canonicalHookFilling (ℓ := ℓ) ha).symm j : ℕ × ℕ) =
      if j.1 < a then (0, j.1) else (j.1 - a + 1, 0) := by
  by_cases hj : j.1 < a <;> simp [canonicalHookFilling, hj]

/-- The $j$-th cell `(0, j)` of row `0` in `hookDiagram a ℓ` ($1 \le a$). -/
def rowCell {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin a) : ↥(hookDiagram a ℓ).cells :=
  ⟨(0, j.1), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff ha).mpr (Or.inl ⟨rfl, j.2⟩))⟩

/-- The $i$-th cell `(i, 0)` of column `0` in `hookDiagram a ℓ` ($1 \le a$). -/
def colCell {a ℓ : ℕ} (ha : 1 ≤ a) (i : Fin (ℓ + 1)) : ↥(hookDiagram a ℓ).cells :=
  ⟨(i.1, 0), (YoungDiagram.mem_cells _).mpr ((mem_hookDiagram_iff ha).mpr (Or.inr ⟨rfl, i.2⟩))⟩

@[simp, grind =] theorem coe_rowCell {a ℓ : ℕ} (ha : 1 ≤ a) (j : Fin a) :
    (rowCell (ℓ := ℓ) ha j : ℕ × ℕ) = (0, j.1) := by rfl

@[simp, grind =] theorem coe_colCell {a ℓ : ℕ} (ha : 1 ≤ a) (i : Fin (ℓ + 1)) :
    (colCell (ℓ := ℓ) ha i : ℕ × ℕ) = (i.1, 0) := by rfl

/-- The corner cell `(0, 0)` is simultaneously `colCell ha 0` and `rowCell ha ⟨0, ha⟩`. -/
theorem colCell_zero_eq_rowCell_zero {a ℓ : ℕ} (ha : 1 ≤ a) :
    colCell (ℓ := ℓ) ha 0 = rowCell ha ⟨0, ha⟩ := by rfl

/-- Injectivity of `rowCell ha`. -/
theorem rowCell_injective {a ℓ : ℕ} (ha : 1 ≤ a) :
    Function.Injective (rowCell (ℓ := ℓ) ha) := fun j₁ j₂ h ↦
  Fin.ext (by simpa using congrArg (fun c : ↥(hookDiagram a ℓ).cells ↦ (c : ℕ × ℕ).2) h)

/-- Injectivity of `colCell ha`. -/
theorem colCell_injective {a ℓ : ℕ} (ha : 1 ≤ a) :
    Function.Injective (colCell (ℓ := ℓ) ha) := fun i₁ i₂ h ↦
  Fin.ext (by simpa using congrArg (fun c : ↥(hookDiagram a ℓ).cells ↦ (c : ℕ × ℕ).1) h)

/-- 0-based row coordinate of the cell carrying label `k` in the filling `S`. -/
def rowOf {a ℓ : ℕ} (S : HookFilling a ℓ) (k : Fin (a + ℓ)) : ℕ :=
  (S.symm k : ℕ × ℕ).1

/-- 0-based column coordinate of the cell carrying label `k` in the filling `S`. -/
def colOf {a ℓ : ℕ} (S : HookFilling a ℓ) (k : Fin (a + ℓ)) : ℕ :=
  (S.symm k : ℕ × ℕ).2

/-- Definitional expansion of `rowOf`. -/
theorem rowOf_def {a ℓ : ℕ} (S : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    rowOf S k = (S.symm k : ℕ × ℕ).1 := by rfl

/-- Definitional expansion of `colOf`. -/
theorem colOf_def {a ℓ : ℕ} (S : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    colOf S k = (S.symm k : ℕ × ℕ).2 := by rfl

@[simp, grind =] theorem rowOf_apply {a ℓ : ℕ} (S : HookFilling a ℓ)
    (c : ↥(hookDiagram a ℓ).cells) : rowOf S (S c) = (c : ℕ × ℕ).1 := by
  rw [rowOf_def, Equiv.symm_apply_apply]

@[simp, grind =] theorem colOf_apply {a ℓ : ℕ} (S : HookFilling a ℓ)
    (c : ↥(hookDiagram a ℓ).cells) : colOf S (S c) = (c : ℕ × ℕ).2 := by
  rw [colOf_def, Equiv.symm_apply_apply]

/-- Relabeling `S` on the right by `σ : Perm (Fin (a + ℓ))` shifts `rowOf` by `σ⁻¹`. -/
@[simp, grind =] theorem rowOf_trans {a ℓ : ℕ} (S : HookFilling a ℓ)
    (σ : Equiv.Perm (Fin (a + ℓ))) (k : Fin (a + ℓ)) :
    rowOf (S.trans σ) k = rowOf S (σ⁻¹ k) := by rfl

/-- Relabeling `S` on the right by `σ : Perm (Fin (a + ℓ))` shifts `colOf` by `σ⁻¹`. -/
@[simp, grind =] theorem colOf_trans {a ℓ : ℕ} (S : HookFilling a ℓ)
    (σ : Equiv.Perm (Fin (a + ℓ))) (k : Fin (a + ℓ)) :
    colOf (S.trans σ) k = colOf S (σ⁻¹ k) := by rfl

/-- `(rowOf S k, colOf S k)` is always a cell of `hookDiagram a ℓ`. -/
theorem rowOf_colOf_mem {a ℓ : ℕ} (S : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    (rowOf S k, colOf S k) ∈ hookDiagram a ℓ := by
  rw [rowOf_def, colOf_def]
  exact (YoungDiagram.mem_cells _).mp (S.symm k).2

/-- In any hook filling, every label has either `rowOf S k = 0` or `colOf S k = 0`. -/
theorem rowOf_eq_zero_or_colOf_eq_zero {a ℓ : ℕ} (S : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    rowOf S k = 0 ∨ colOf S k = 0 :=
  fst_eq_zero_or_snd_eq_zero_of_mem_hookDiagram (rowOf_colOf_mem S k)

/-- Bound `rowOf S k < ℓ + 1` for $1 \le a$. -/
theorem rowOf_lt {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    rowOf S k < ℓ + 1 := by
  rcases (mem_hookDiagram_iff ha).mp (rowOf_colOf_mem S k) with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega

/-- Bound `colOf S k < a` for $1 \le a$. -/
theorem colOf_lt {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    colOf S k < a := by
  rcases (mem_hookDiagram_iff ha).mp (rowOf_colOf_mem S k) with ⟨_, h1⟩ | ⟨h2, _⟩ <;> omega

/-- Every label is uniquely determined by its `(rowOf, colOf)` coordinates. -/
theorem rowOf_colOf_injective {a ℓ : ℕ} (S : HookFilling a ℓ) :
    Function.Injective fun k ↦ (rowOf S k, colOf S k) := by
  intro k₁ k₂ h
  simp only [rowOf_def, colOf_def, Prod.mk.injEq] at h
  exact S.symm.injective (Subtype.ext (Prod.ext h.1 h.2))

/-- Two hook fillings with identical `rowOf` and `colOf` functions are equal. -/
theorem hookFilling_ext_coords {a ℓ : ℕ} {S T : HookFilling a ℓ}
    (hrow : rowOf S = rowOf T) (hcol : colOf S = colOf T) : S = T := by
  apply Equiv.symm_bijective.injective
  ext k
  · exact congrFun hrow k
  · exact congrFun hcol k

/-- If `rowOf S k = 0`, then `S` places `k` at `rowCell ha ⟨colOf S k, ...⟩`. -/
theorem apply_rowCell_colOf {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) {k : Fin (a + ℓ)}
    (hk : rowOf S k = 0) :
    S (rowCell ha ⟨colOf S k, colOf_lt ha S k⟩) = k := by
  apply S.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (Prod.ext hk.symm rfl)

/-- If `colOf S k = 0`, then `S` places `k` at `colCell ha ⟨rowOf S k, ...⟩`. -/
theorem apply_colCell_rowOf {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) {k : Fin (a + ℓ)}
    (hk : colOf S k = 0) :
    S (colCell ha ⟨rowOf S k, rowOf_lt ha S k⟩) = k := by
  apply S.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (Prod.ext rfl hk.symm)

/-- Exactly $\ell$ labels in a standard filling of $(a, 1^\ell)$ ($1 \le a$) lie strictly above
row $0$ (`1 ≤ rowOf S k`). -/
theorem card_filter_one_le_rowOf {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf S k).card = ℓ := by
  have himg : (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf S k) =
      (Finset.Ico 1 (ℓ + 1)).attach.image
        (fun i ↦ S (colCell ha ⟨i.1, (Finset.mem_Ico.mp i.2).2⟩)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists]
    constructor
    · intro hk
      have hc0 : colOf S k = 0 :=
        (rowOf_eq_zero_or_colOf_eq_zero S k).resolve_left (by omega)
      exact ⟨rowOf S k, Finset.mem_Ico.mpr ⟨hk, rowOf_lt ha S k⟩, apply_colCell_rowOf ha S hc0⟩
    · rintro ⟨i, hi, rfl⟩
      rw [rowOf_apply, coe_colCell]
      exact (Finset.mem_Ico.mp hi).1
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Ico]; omega
  · intro x y hxy
    have hc := colCell_injective ha (S.injective hxy)
    exact Subtype.ext (Fin.ext_iff.mp hc)

/-- Exactly $a - 1$ labels in a standard filling of $(a, 1^\ell)$ ($1 \le a$) lie strictly to the
right of column $0$ (`1 ≤ colOf S k`). -/
theorem card_filter_one_le_colOf {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ colOf S k).card = a - 1 := by
  have himg : (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ colOf S k) =
      (Finset.Ico 1 a).attach.image
        (fun j ↦ S (rowCell ha ⟨j.1, (Finset.mem_Ico.mp j.2).2⟩)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
      Subtype.exists]
    constructor
    · intro hk
      have hr0 : rowOf S k = 0 :=
        (rowOf_eq_zero_or_colOf_eq_zero S k).resolve_right (by omega)
      exact ⟨colOf S k, Finset.mem_Ico.mpr ⟨hk, colOf_lt ha S k⟩, apply_rowCell_colOf ha S hr0⟩
    · rintro ⟨j, hj, rfl⟩
      rw [colOf_apply, coe_rowCell]
      exact (Finset.mem_Ico.mp hj).1
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Ico]
  · intro x y hxy
    have hc := rowCell_injective ha (S.injective hxy)
    exact Subtype.ext (Fin.ext_iff.mp hc)

/-- Row inversions $\mathsf{rowInv}(S)$: pairs `(t, r)` with `r < t` and `t` strictly left of `r`
in row $0$ of `S`. -/
def rowInv {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    Finset (Fin (a + ℓ) × Fin (a + ℓ)) :=
  ((Finset.univ : Finset (Fin a × Fin a)).filter
    (fun p ↦ p.1 < p.2 ∧ S (rowCell ha p.2) < S (rowCell ha p.1))).image
    (fun p ↦ (S (rowCell ha p.1), S (rowCell ha p.2)))

/-- Definitional expansion of `rowInv`. -/
theorem rowInv_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    rowInv ha S =
      ((Finset.univ : Finset (Fin a × Fin a)).filter
        (fun p ↦ p.1 < p.2 ∧ S (rowCell ha p.2) < S (rowCell ha p.1))).image
        (fun p ↦ (S (rowCell ha p.1), S (rowCell ha p.2))) := by rfl

/-- Column inversions $\mathsf{colInv}(S)$: pairs `(d, c)` with `c < d` and `d` strictly above `c`
in column $0$ of `S` (i.e. `i₁ < i₂` with `S (colCell ha i₁) = c` and `S (colCell ha i₂) = d`). -/
def colInv {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    Finset (Fin (a + ℓ) × Fin (a + ℓ)) :=
  ((Finset.univ : Finset (Fin (ℓ + 1) × Fin (ℓ + 1))).filter
    (fun p ↦ p.1 < p.2 ∧ S (colCell ha p.1) < S (colCell ha p.2))).image
    (fun p ↦ (S (colCell ha p.2), S (colCell ha p.1)))

/-- Definitional expansion of `colInv`. -/
theorem colInv_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    colInv ha S =
      ((Finset.univ : Finset (Fin (ℓ + 1) × Fin (ℓ + 1))).filter
        (fun p ↦ p.1 < p.2 ∧ S (colCell ha p.1) < S (colCell ha p.2))).image
        (fun p ↦ (S (colCell ha p.2), S (colCell ha p.1))) := by rfl

/-- Membership characterization for `rowInv ha S` in terms of column indices `j₁ < j₂`. -/
@[simp, grind =] theorem mem_rowInv_iff {a ℓ : ℕ} (ha : 1 ≤ a) {S : HookFilling a ℓ}
    {p : Fin (a + ℓ) × Fin (a + ℓ)} :
    p ∈ rowInv ha S ↔
      p.2 < p.1 ∧ ∃ j₁ j₂ : Fin a, j₁ < j₂ ∧ S (rowCell ha j₁) = p.1 ∧ S (rowCell ha j₂) = p.2 := by
  rcases p with ⟨t, r⟩
  simp only [rowInv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨j₁, j₂, ⟨hj, hlt⟩, h1, h2⟩ ↦ ⟨h1 ▸ h2 ▸ hlt, j₁, j₂, hj, h1, h2⟩,
    fun ⟨hlt, j₁, j₂, hj, h1, h2⟩ ↦ ⟨j₁, j₂, ⟨hj, by rw [h1, h2]; exact hlt⟩, h1, h2⟩⟩

/-- Coordinate characterization of `rowInv ha S`. -/
theorem mem_rowInv_iff_coords {a ℓ : ℕ} (ha : 1 ≤ a) {S : HookFilling a ℓ}
    {t r : Fin (a + ℓ)} :
    (t, r) ∈ rowInv ha S ↔ r < t ∧ rowOf S t = 0 ∧ rowOf S r = 0 ∧ colOf S t < colOf S r := by
  rw [mem_rowInv_iff]
  constructor
  · rintro ⟨hlt, j₁, j₂, hj, rfl, rfl⟩
    simp [Fin.lt_def.mp hj, hlt]
  · rintro ⟨hlt, ht0, hr0, hcol⟩
    refine ⟨hlt, ⟨colOf S t, colOf_lt ha S t⟩, ⟨colOf S r, colOf_lt ha S r⟩, hcol, ?_, ?_⟩
    · exact apply_rowCell_colOf ha S ht0
    · exact apply_rowCell_colOf ha S hr0

/-- Membership characterization for `colInv ha S` in terms of row indices `i₁ < i₂`. -/
@[simp, grind =] theorem mem_colInv_iff {a ℓ : ℕ} (ha : 1 ≤ a) {S : HookFilling a ℓ}
    {p : Fin (a + ℓ) × Fin (a + ℓ)} :
    p ∈ colInv ha S ↔
      p.2 < p.1 ∧ ∃ i₁ i₂ : Fin (ℓ + 1),
        i₁ < i₂ ∧ S (colCell ha i₁) = p.2 ∧ S (colCell ha i₂) = p.1 := by
  rcases p with ⟨d, c⟩
  simp only [colInv, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.exists, Prod.mk.injEq]
  exact ⟨fun ⟨i₁, i₂, ⟨hi, hlt⟩, h2, h1⟩ ↦ ⟨h1 ▸ h2 ▸ hlt, i₁, i₂, hi, h1, h2⟩,
    fun ⟨hlt, i₁, i₂, hi, h1, h2⟩ ↦ ⟨i₁, i₂, ⟨hi, by rw [h1, h2]; exact hlt⟩, h2, h1⟩⟩

/-- Coordinate characterization of `colInv ha S`. -/
theorem mem_colInv_iff_coords {a ℓ : ℕ} (ha : 1 ≤ a) {S : HookFilling a ℓ}
    {d c : Fin (a + ℓ)} :
    (d, c) ∈ colInv ha S ↔ c < d ∧ colOf S d = 0 ∧ colOf S c = 0 ∧ rowOf S c < rowOf S d := by
  rw [mem_colInv_iff]
  constructor
  · rintro ⟨hlt, i₁, i₂, hi, rfl, rfl⟩
    simp [Fin.lt_def.mp hi, hlt]
  · rintro ⟨hlt, hd0, hc0, hrow⟩
    refine ⟨hlt, ⟨rowOf S c, rowOf_lt ha S c⟩, ⟨rowOf S d, rowOf_lt ha S d⟩, hrow, ?_, ?_⟩
    · exact apply_colCell_rowOf ha S hc0
    · exact apply_colCell_rowOf ha S hd0

/-- Per-label column-inversion multiplicity `# {c | (d, c) ∈ colInv ha S}` (exponent of $x_d$ in
$\varphi_S$). -/
def colInvCount {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) (d : Fin (a + ℓ)) : ℕ :=
  ((colInv ha S).filter (fun p ↦ p.1 = d)).card

/-- Per-label row-inversion multiplicity `# {t | (t, r) ∈ rowInv ha S}` (exponent of $y_r$ in
$\varphi_S$). -/
def rowInvCount {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) (r : Fin (a + ℓ)) : ℕ :=
  ((rowInv ha S).filter (fun p ↦ p.2 = r)).card

/-- Definitional expansion of `colInvCount`. -/
theorem colInvCount_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) (d : Fin (a + ℓ)) :
    colInvCount ha S d = ((colInv ha S).filter (fun p ↦ p.1 = d)).card := by rfl

/-- Definitional expansion of `rowInvCount`. -/
theorem rowInvCount_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) (r : Fin (a + ℓ)) :
    rowInvCount ha S r = ((rowInv ha S).filter (fun p ↦ p.2 = r)).card := by rfl

/-- The sum of `colInvCount ha S d` over all `d` equals `(colInv ha S).card`. -/
theorem sum_colInvCount {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    ∑ d : Fin (a + ℓ), colInvCount ha S d = (colInv ha S).card := by
  simp only [colInvCount_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- The sum of `rowInvCount ha S r` over all `r` equals `(rowInv ha S).card`. -/
theorem sum_rowInvCount {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    ∑ r : Fin (a + ℓ), rowInvCount ha S r = (rowInv ha S).card := by
  simp only [rowInvCount_def]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Total inversion degree `#colInv(S) + #rowInv(S)` of a hook filling `S`. -/
def hookInvDeg {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) : ℕ :=
  (colInv ha S).card + (rowInv ha S).card

/-- Definitional expansion of `hookInvDeg`. -/
theorem hookInvDeg_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    hookInvDeg ha S = (colInv ha S).card + (rowInv ha S).card := by rfl

/-- Exponent vector `Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ` of the Artin monomial $\varphi_S(X, Y)$. -/
noncomputable def phiExp {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (colInvCount ha S) (rowInvCount ha S))

@[simp, grind =] theorem phiExp_inl {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ)
    (d : Fin (a + ℓ)) : phiExp ha S (.inl d) = colInvCount ha S d := by rfl

@[simp, grind =] theorem phiExp_inr {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ)
    (r : Fin (a + ℓ)) : phiExp ha S (.inr r) = rowInvCount ha S r := by rfl

/-- Total degree of `phiExp ha S` equals `hookInvDeg ha S`. -/
@[simp, grind =] theorem degree_phiExp {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (phiExp ha S).degree = hookInvDeg ha S := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp [hookInvDeg_def, sum_colInvCount, sum_rowInvCount]

/-- Bivariate weight of `phiExp ha S` equals `((colInv ha S).card, (rowInv ha S).card)`. -/
@[simp, grind =] theorem weight_bivarWeight_phiExp {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    Finsupp.weight (MvPolynomial.bivarWeight (a + ℓ)) (phiExp ha S) =
      ((colInv ha S).card, (rowInv ha S).card) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fintype.sum_sum_type]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum, sum_colInvCount, sum_rowInvCount]

/-- Artin inversion monomial $\varphi_S(X, Y)$ defined by
$\prod_{(d, c) \in \mathsf{colInv}(S)} x_d \prod_{(t, r) \in \mathsf{rowInv}(S)} y_r$
in `MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ`. -/
noncomputable def phiPoly {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ :=
  (∏ p ∈ colInv ha S, MvPolynomial.X (.inl p.1)) *
    (∏ p ∈ rowInv ha S, MvPolynomial.X (.inr p.2))

/-- Definitional expansion of `phiPoly`. -/
theorem phiPoly_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    phiPoly ha S =
      (∏ p ∈ colInv ha S, MvPolynomial.X (.inl p.1)) *
        (∏ p ∈ rowInv ha S, MvPolynomial.X (.inr p.2)) := by rfl

private lemma prod_X_eq_monomial {ι σ : Type*} (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (v i) : MvPolynomial σ ℚ)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (v i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma finset_sum_single_one_apply {ι σ : Type*} [DecidableEq σ] (s : Finset ι)
    (v : ι → σ) (w : σ) :
    (∑ i ∈ s, Finsupp.single (v i) (1 : ℕ)) w = (s.filter (fun i ↦ v i = w)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [Finset.sum_insert hxs, Finsupp.coe_add, Pi.add_apply, ih, Finset.filter_insert]
    by_cases hxw : v x = w
    · rw [ite_eq_left hxw, Finset.card_insert_of_notMem (by simp [hxs]),
        Finsupp.single_apply, ite_eq_left hxw, add_comm]
    · rw [ite_eq_right hxw, Finsupp.single_apply, ite_eq_right hxw, zero_add]

/-- Monomial representation `phiPoly ha S = MvPolynomial.monomial (phiExp ha S) 1`. -/
theorem phiPoly_eq_monomial {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    phiPoly ha S = MvPolynomial.monomial (phiExp ha S) 1 := by
  rw [phiPoly_def, prod_X_eq_monomial, prod_X_eq_monomial, MvPolynomial.monomial_mul_monomial,
    one_mul]
  refine congrArg (fun e ↦ MvPolynomial.monomial e 1) ?_
  ext w
  rw [Finsupp.coe_add, Pi.add_apply, finset_sum_single_one_apply, finset_sum_single_one_apply]
  rcases w with d | r
  · simp [colInvCount_def]
  · simp [rowInvCount_def]

/-- Every Artin monomial `phiPoly ha S` is nonzero. -/
theorem phiPoly_ne_zero {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    phiPoly ha S ≠ 0 := by
  rw [phiPoly_eq_monomial]
  simp

/-- `phiPoly ha S` is bihomogeneous of bidegree `((colInv ha S).card, (rowInv ha S).card)`. -/
theorem isWeightedHomogeneous_phiPoly {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    MvPolynomial.IsWeightedHomogeneous (MvPolynomial.bivarWeight (a + ℓ)) (phiPoly ha S)
      ((colInv ha S).card, (rowInv ha S).card) := by
  rw [phiPoly_eq_monomial]
  exact MvPolynomial.isWeightedHomogeneous_monomial _ _ _ (weight_bivarWeight_phiExp ha S)

/-- `phiPoly ha S` is homogeneous of total degree `hookInvDeg ha S`. -/
theorem isHomogeneous_phiPoly {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (phiPoly ha S).IsHomogeneous (hookInvDeg ha S) := by
  rw [phiPoly_eq_monomial]
  exact MvPolynomial.isHomogeneous_monomial _ (degree_phiExp ha S)

/-- Total degree of `phiPoly ha S` equals `hookInvDeg ha S`. -/
@[simp, grind =] theorem totalDegree_phiPoly {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (phiPoly ha S).totalDegree = hookInvDeg ha S :=
  (isHomogeneous_phiPoly ha S).totalDegree (phiPoly_ne_zero ha S)

/-! #### Worked Filling of `(5, 1^4)` -/

private def exampleRowVec : Fin 5 → Fin 9 := ![4, 5, 2, 1, 7]
private def exampleColVec : Fin 4 → Fin 9 := ![6, 8, 0, 3]

/-- Concrete standard filling of $\mu = (5, 1^4)$ (in 0-based labels `0..8 : Fin 9` shifted from
`1..9`, with row $0$ equal to `[4, 5, 2, 1, 7]` and column $0$ bottom-to-top equal to
`[4, 6, 8, 0, 3]`). -/
def exampleFilling : HookFilling 5 4 where
  toFun c :=
    if hc : (c : ℕ × ℕ).1 = 0 then
      exampleRowVec ⟨(c : ℕ × ℕ).2, by
        rcases (mem_hookDiagram_iff (by decide)).mp ((YoungDiagram.mem_cells _).mp c.2) with
          ⟨_, hj⟩ | ⟨hj, _⟩ <;> omega⟩
    else
      exampleColVec ⟨(c : ℕ × ℕ).1 - 1, by
        rcases (mem_hookDiagram_iff (by decide)).mp ((YoungDiagram.mem_cells _).mp c.2) with
          ⟨h1, _⟩ | ⟨_, hi⟩
        · exact absurd h1 hc
        · omega⟩
  invFun k :=
    match k with
    | ⟨0, _⟩ => colCell (by decide) 3
    | ⟨1, _⟩ => rowCell (by decide) 3
    | ⟨2, _⟩ => rowCell (by decide) 2
    | ⟨3, _⟩ => colCell (by decide) 4
    | ⟨4, _⟩ => rowCell (by decide) 0
    | ⟨5, _⟩ => rowCell (by decide) 1
    | ⟨6, _⟩ => colCell (by decide) 1
    | ⟨7, _⟩ => rowCell (by decide) 4
    | ⟨8, _⟩ => colCell (by decide) 2
  left_inv := by decide
  right_inv := by decide

/-- Row inversions of `exampleFilling` on $(5, 1^4)$ (0-based labels shifted from
`{(5, 3), (5, 2), (6, 3), (6, 2), (3, 2)}`). -/
theorem rowInv_exampleFilling :
    rowInv (by decide : 1 ≤ 5) exampleFilling = {(4, 2), (4, 1), (5, 2), (5, 1), (2, 1)} := by
  decide

/-- Column inversions of `exampleFilling` on $(5, 1^4)$ (0-based labels shifted from
`{(4, 1), (9, 7), (9, 5), (7, 5)}`). -/
theorem colInv_exampleFilling :
    colInv (by decide : 1 ≤ 5) exampleFilling = {(3, 0), (8, 6), (8, 4), (6, 4)} := by
  decide

/-- Evaluation of $\varphi_S(X, Y) = x_4 x_7 x_9^2 y_2^3 y_3^2$ (0-based indices `3, 6, 8` and
`1, 2`) on `exampleFilling`. -/
theorem phiPoly_exampleFilling :
    phiPoly (by decide : 1 ≤ 5) exampleFilling =
      MvPolynomial.X (.inl 3) * MvPolynomial.X (.inl 6) * MvPolynomial.X (.inl 8) ^ 2 *
        MvPolynomial.X (.inr 1) ^ 3 * MvPolynomial.X (.inr 2) ^ 2 := by
  rw [phiPoly_def, colInv_exampleFilling, rowInv_exampleFilling]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton, Finset.prod_singleton]
  ring

end FillingsAndMonomials

/-! ### 3. Orbit Points, Interpolation Polynomials `\psi_S`, Triangularity, and Reversal -/

section OrbitInterpolation

/-- Rational orbit point $p_T : \mathrm{Fin}(a + \ell) \oplus \mathrm{Fin}(a + \ell) \to \mathbb{Q}$
associated to a hook filling `T`, sending `.inl k` to `(rowOf T k : ℚ)` and `.inr k` to
`(colOf T k : ℚ)`. -/
def orbitPoint {a ℓ : ℕ} (T : HookFilling a ℓ) : Fin (a + ℓ) ⊕ Fin (a + ℓ) → ℚ :=
  Sum.elim (fun k ↦ (rowOf T k : ℚ)) (fun k ↦ (colOf T k : ℚ))

@[simp, grind =] theorem orbitPoint_inl {a ℓ : ℕ} (T : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    orbitPoint T (.inl k) = (rowOf T k : ℚ) := by rfl

@[simp, grind =] theorem orbitPoint_inr {a ℓ : ℕ} (T : HookFilling a ℓ) (k : Fin (a + ℓ)) :
    orbitPoint T (.inr k) = (colOf T k : ℚ) := by rfl

/-- Compatibility of `orbitPoint` with label permutation `T.trans σ`. -/
theorem orbitPoint_trans {a ℓ : ℕ} (T : HookFilling a ℓ) (σ : Equiv.Perm (Fin (a + ℓ))) :
    orbitPoint (T.trans σ) = orbitPoint T ∘ Equiv.sumCongr σ⁻¹ σ⁻¹ := by
  funext w; rcases w with k | k <;> rfl

/-- Evaluating `bivarDiagRename σ f` at `orbitPoint T` equals evaluating `f` at
`orbitPoint (T.trans σ⁻¹)`. -/
theorem eval_orbitPoint_bivarDiagRename {a ℓ : ℕ} (T : HookFilling a ℓ)
    (σ : Equiv.Perm (Fin (a + ℓ))) (f : MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ) :
    MvPolynomial.eval (orbitPoint T) (MvPolynomial.bivarDiagRename σ f) =
      MvPolynomial.eval (orbitPoint (T.trans σ⁻¹)) f := by
  rw [MvPolynomial.bivarDiagRename_apply, MvPolynomial.eval_rename, orbitPoint_trans, inv_inv]

/-- Distinct hook fillings have distinct rational orbit points. -/
theorem orbitPoint_injective {a ℓ : ℕ} : Function.Injective (orbitPoint (a := a) (ℓ := ℓ)) := by
  intro S T h
  refine hookFilling_ext_coords (funext fun k ↦ ?_) (funext fun k ↦ ?_)
  · exact Nat.cast_injective (R := ℚ) (congrFun h (.inl k))
  · exact Nat.cast_injective (R := ℚ) (congrFun h (.inr k))

/-- Orbit-harmonics interpolation polynomial
$\psi_S(X, Y) = \prod_{(d, c) \in \mathsf{colInv}(S)} (x_d - \mathrm{row}_S(c))
\prod_{(t, r) \in \mathsf{rowInv}(S)} (y_r - \mathrm{col}_S(t))$. -/
noncomputable def psiPoly {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ :=
  (∏ p ∈ colInv ha S, (MvPolynomial.X (.inl p.1) - MvPolynomial.C (rowOf S p.2 : ℚ))) *
    (∏ p ∈ rowInv ha S, (MvPolynomial.X (.inr p.2) - MvPolynomial.C (colOf S p.1 : ℚ)))

/-- Definitional expansion of `psiPoly`. -/
theorem psiPoly_def {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    psiPoly ha S =
      (∏ p ∈ colInv ha S, (MvPolynomial.X (.inl p.1) - MvPolynomial.C (rowOf S p.2 : ℚ))) *
        (∏ p ∈ rowInv ha S, (MvPolynomial.X (.inr p.2) - MvPolynomial.C (colOf S p.1 : ℚ))) := by
  rfl

/-- Pointwise evaluation formula for `psiPoly ha S` at `orbitPoint T`. -/
theorem eval_orbitPoint_psiPoly {a ℓ : ℕ} (ha : 1 ≤ a) (S T : HookFilling a ℓ) :
    MvPolynomial.eval (orbitPoint T) (psiPoly ha S) =
      (∏ p ∈ colInv ha S, ((rowOf T p.1 : ℚ) - (rowOf S p.2 : ℚ))) *
        (∏ p ∈ rowInv ha S, ((colOf T p.2 : ℚ) - (colOf S p.1 : ℚ))) := by
  simp [psiPoly_def, map_mul, map_prod]

private lemma coeff_mul_ne_zero_decomp {σ : Type*} {f g : MvPolynomial σ ℚ}
    {m : σ →₀ ℕ} (hm : (f * g).coeff m ≠ 0) :
    ∃ m₁ m₂ : σ →₀ ℕ, f.coeff m₁ ≠ 0 ∧ g.coeff m₂ ≠ 0 ∧ m = m₁ + m₂ := by
  classical
  rw [MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨m₁, m₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact ⟨m₁, m₂, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne,
    (Finset.mem_antidiagonal.mp hmem).symm⟩

private lemma coeff_add_ne_zero_or {σ : Type*} {f g : MvPolynomial σ ℚ}
    {m : σ →₀ ℕ} (hm : (f + g).coeff m ≠ 0) : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0 := by
  have hm' : (MvPolynomial.lcoeff ℚ m) (f + g) ≠ 0 := hm
  rw [map_add] at hm'
  by_contra h
  push Not at h
  exact hm' (by simp [MvPolynomial.lcoeff_apply, h.1, h.2])

private lemma coeff_sub_ne_zero_or {σ : Type*} {f g : MvPolynomial σ ℚ}
    {m : σ →₀ ℕ} (hm : (f - g).coeff m ≠ 0) : f.coeff m ≠ 0 ∨ g.coeff m ≠ 0 := by
  have hm' : (MvPolynomial.lcoeff ℚ m) (f - g) ≠ 0 := hm
  rw [map_sub] at hm'
  by_contra h
  push Not at h
  exact hm' (by simp [MvPolynomial.lcoeff_apply, h.1, h.2])

private lemma prod_X_sub_C_sub_prod_X_coeff {ι σ : Type*} (s : Finset ι)
    (v : ι → σ) (c : ι → ℚ) :
    (∀ m, (∏ i ∈ s, (MvPolynomial.X (v i) : MvPolynomial σ ℚ)).coeff m ≠ 0 →
        m.degree = s.card) ∧
      (∀ m, ((∏ i ∈ s, (MvPolynomial.X (v i) - MvPolynomial.C (c i))) -
          (∏ i ∈ s, MvPolynomial.X (v i))).coeff m ≠ 0 → m.degree < s.card) := by
  classical
  have hM_all : ∀ t : Finset ι, ∀ m,
      (∏ i ∈ t, (MvPolynomial.X (v i) : MvPolynomial σ ℚ)).coeff m ≠ 0 → m.degree = t.card := by
    intro t m hm
    rw [prod_X_eq_monomial, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with h
    · subst h; rw [map_sum]; simp [Finsupp.degree_single]
    · exact absurd rfl hm
  refine ⟨hM_all s, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    intro m hm
    rw [Finset.prod_insert hxs, Finset.prod_insert hxs] at hm
    rw [Finset.card_insert_of_notMem hxs]
    set P := ∏ i ∈ s, (MvPolynomial.X (v i) - MvPolynomial.C (c i))
    set M := ∏ i ∈ s, (MvPolynomial.X (v i) : MvPolynomial σ ℚ)
    have hMdeg : ∀ m', M.coeff m' ≠ 0 → m'.degree = s.card := hM_all s
    have hsplit : (MvPolynomial.X (v x) - MvPolynomial.C (c x)) * P - MvPolynomial.X (v x) * M =
        MvPolynomial.X (v x) * (P - M) - MvPolynomial.C (c x) * ((P - M) + M) := by ring
    rw [hsplit] at hm
    rcases coeff_sub_ne_zero_or hm with hm1 | hm2
    · obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := coeff_mul_ne_zero_decomp hm1
      have hd1 : m₁.degree = 1 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hm₁
        split_ifs at hm₁ with h
        · subst h; simp [Finsupp.degree_single]
        · exact absurd rfl hm₁
      have hd2 := ih m₂ hm₂
      rw [map_add, hd1]; omega
    · rw [mul_add] at hm2
      rcases coeff_add_ne_zero_or hm2 with hm2a | hm2b
      · obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := coeff_mul_ne_zero_decomp hm2a
        have hd1 : m₁.degree = 0 := by
          rw [MvPolynomial.C_apply, MvPolynomial.coeff_monomial] at hm₁
          split_ifs at hm₁ with h
          · subst h; simp
          · exact absurd rfl hm₁
        have hd2 := ih m₂ hm₂
        rw [map_add, hd1]; omega
      · obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := coeff_mul_ne_zero_decomp hm2b
        have hd1 : m₁.degree = 0 := by
          rw [MvPolynomial.C_apply, MvPolynomial.coeff_monomial] at hm₁
          split_ifs at hm₁ with h
          · subst h; simp
          · exact absurd rfl hm₁
        have hd2 := hMdeg m₂ hm₂
        rw [map_add, hd1, hd2]; omega

/-- Every monomial in `psiPoly ha S - phiPoly ha S` has total degree strictly less than
`hookInvDeg ha S`. -/
theorem degree_lt_of_mem_support_psiPoly_sub_phiPoly {a ℓ : ℕ} (ha : 1 ≤ a)
    (S : HookFilling a ℓ) {m : Fin (a + ℓ) ⊕ Fin (a + ℓ) →₀ ℕ}
    (hm : m ∈ (psiPoly ha S - phiPoly ha S).support) :
    m.degree < hookInvDeg ha S := by
  classical
  have hm_ne : (psiPoly ha S - phiPoly ha S).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  obtain ⟨hM₁, hR₁⟩ := prod_X_sub_C_sub_prod_X_coeff (colInv ha S)
    (fun p ↦ (.inl p.1 : Fin (a + ℓ) ⊕ Fin (a + ℓ))) (fun p ↦ (rowOf S p.2 : ℚ))
  obtain ⟨hM₂, hR₂⟩ := prod_X_sub_C_sub_prod_X_coeff (rowInv ha S)
    (fun p ↦ (.inr p.2 : Fin (a + ℓ) ⊕ Fin (a + ℓ))) (fun p ↦ (colOf S p.1 : ℚ))
  set P₁ := ∏ p ∈ colInv ha S,
    (MvPolynomial.X (.inl p.1 : Fin (a + ℓ) ⊕ Fin (a + ℓ)) - MvPolynomial.C (rowOf S p.2 : ℚ))
  set M₁ := ∏ p ∈ colInv ha S,
    (MvPolynomial.X (.inl p.1) : MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ)
  set P₂ := ∏ p ∈ rowInv ha S,
    (MvPolynomial.X (.inr p.2 : Fin (a + ℓ) ⊕ Fin (a + ℓ)) - MvPolynomial.C (colOf S p.1 : ℚ))
  set M₂ := ∏ p ∈ rowInv ha S,
    (MvPolynomial.X (.inr p.2) : MvPolynomial (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ)
  have hident : psiPoly ha S - phiPoly ha S =
      ((P₁ - M₁) * (P₂ - M₂) + (P₁ - M₁) * M₂) + M₁ * (P₂ - M₂) := by
    rw [psiPoly_def, phiPoly_def]; ring
  rw [hident] at hm_ne
  rw [hookInvDeg_def]
  rcases coeff_add_ne_zero_or hm_ne with hm12 | hm3
  · rcases coeff_add_ne_zero_or hm12 with hm1 | hm2
    · obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := coeff_mul_ne_zero_decomp hm1
      have h1 := hR₁ m₁ hm₁; have h2 := hR₂ m₂ hm₂
      rw [map_add]; omega
    · obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := coeff_mul_ne_zero_decomp hm2
      have h1 := hR₁ m₁ hm₁; have h2 := hM₂ m₂ hm₂
      rw [map_add]; omega
  · obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := coeff_mul_ne_zero_decomp hm3
    have h1 := hM₁ m₁ hm₁; have h2 := hR₂ m₂ hm₂
    rw [map_add]; omega

/-- All monomials in `psiPoly ha S` have total degree at most `hookInvDeg ha S`, so `psiPoly ha S`
belongs to `MvPolynomial.restrictTotalDegree _ ℚ (hookInvDeg ha S)`. -/
theorem psiPoly_mem_restrictTotalDegree {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    psiPoly ha S ∈
      MvPolynomial.restrictTotalDegree (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ (hookInvDeg ha S) := by
  classical
  rw [MvPolynomial.mem_restrictTotalDegree]
  have heq : psiPoly ha S = (psiPoly ha S - phiPoly ha S) + phiPoly ha S :=
    (sub_add_cancel _ _).symm
  rw [heq]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (totalDegree_phiPoly ha S).le)
  refine Finset.sup_le fun m hm ↦ ?_
  have hlt := degree_lt_of_mem_support_psiPoly_sub_phiPoly ha S hm
  rw [Finsupp.degree_eq_sum] at hlt
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  omega

/-- When `1 ≤ d` and `hookInvDeg ha S = d`, the lower-degree remainder `psiPoly ha S - phiPoly ha S`
lies in `MvPolynomial.restrictTotalDegree _ ℚ (d - 1)`. -/
theorem psiPoly_sub_phiPoly_mem_restrictTotalDegree {a ℓ : ℕ} (ha : 1 ≤ a)
    (S : HookFilling a ℓ) {d : ℕ} (hd : 1 ≤ d) (hdeg : hookInvDeg ha S = d) :
    psiPoly ha S - phiPoly ha S ∈
      MvPolynomial.restrictTotalDegree (Fin (a + ℓ) ⊕ Fin (a + ℓ)) ℚ (d - 1) := by
  rw [MvPolynomial.mem_restrictTotalDegree]
  refine Finset.sup_le fun m hm ↦ ?_
  have hlt := degree_lt_of_mem_support_psiPoly_sub_phiPoly ha S hm
  rw [hdeg, Finsupp.degree_eq_sum] at hlt
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  omega

/-- The top-degree homogeneous component of `psiPoly ha S` in degree `hookInvDeg ha S` is
`phiPoly ha S`. -/
@[simp, grind =] theorem homogeneousComponent_psiPoly {a ℓ : ℕ} (ha : 1 ≤ a)
    (S : HookFilling a ℓ) :
    MvPolynomial.homogeneousComponent (hookInvDeg ha S) (psiPoly ha S) = phiPoly ha S := by
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs with hmdeg
  · by_contra hne
    have hdiff : (psiPoly ha S - phiPoly ha S).coeff m ≠ 0 := by
      change (MvPolynomial.lcoeff ℚ m) (psiPoly ha S - phiPoly ha S) ≠ 0
      rw [map_sub, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
      exact sub_ne_zero.mpr hne
    have hlt := degree_lt_of_mem_support_psiPoly_sub_phiPoly ha S
      (MvPolynomial.mem_support_iff.mpr hdiff)
    exact absurd hmdeg (ne_of_lt hlt)
  · symm
    by_contra hne
    have hwh := isHomogeneous_phiPoly ha S hne
    rw [Pi.one_def, ← Finsupp.degree_eq_weight_one] at hwh
    exact hmdeg hwh

/-- Diagonal nonvanishing: `psiPoly ha S` evaluated at its own orbit point `orbitPoint S` is
nonzero. -/
theorem eval_orbitPoint_psiPoly_self_ne_zero {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    MvPolynomial.eval (orbitPoint S) (psiPoly ha S) ≠ 0 := by
  rw [eval_orbitPoint_psiPoly]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
    (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
  · have hlt : (rowOf S p.2 : ℚ) < (rowOf S p.1 : ℚ) := by
      exact_mod_cast (mem_colInv_iff_coords ha |>.mp hp).2.2.2
    exact sub_ne_zero.mpr (ne_of_gt hlt)
  · have hlt : (colOf S p.1 : ℚ) < (colOf S p.2 : ℚ) := by
      exact_mod_cast (mem_rowInv_iff_coords ha |>.mp hp).2.2.2
    exact sub_ne_zero.mpr (ne_of_gt hlt)

/-- Lexicographic key on `HookFilling a ℓ`, comparing `rowOf S` colexicographically (largest label
first) and breaking ties by comparing `colOf S` lexicographically (smallest label first). -/
def orbitKey {a ℓ : ℕ} (S : HookFilling a ℓ) :
    Colex (Fin (a + ℓ) → ℕ) ×ₗ Lex (Fin (a + ℓ) → ℕ) :=
  toLex (toColex (rowOf S), toLex (colOf S))

/-- `orbitKey` is injective on `HookFilling a ℓ`. -/
theorem orbitKey_injective {a ℓ : ℕ} : Function.Injective (orbitKey (a := a) (ℓ := ℓ)) := by
  intro S T h
  have hp := toLex.injective h
  exact hookFilling_ext_coords (toColex.injective (Prod.mk.inj hp).1)
    (toLex.injective (Prod.mk.inj hp).2)

/-- Strict upper-triangularity of the orbit interpolation matrix $(\psi_S(p_T))$: whenever `S ≠ T`
and `eval (orbitPoint T) (psiPoly ha S) ≠ 0`, we have `orbitKey S < orbitKey T`. -/
theorem orbitKey_lt_of_eval_psiPoly_ne_zero {a ℓ : ℕ} (ha : 1 ≤ a) {S T : HookFilling a ℓ}
    (hne : S ≠ T) (heval : MvPolynomial.eval (orbitPoint T) (psiPoly ha S) ≠ 0) :
    orbitKey S < orbitKey T := by
  rw [eval_orbitPoint_psiPoly] at heval
  have hcol_prod : ∀ p ∈ colInv ha S, (rowOf T p.1 : ℚ) - (rowOf S p.2 : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul heval)
  have hrow_prod : ∀ p ∈ rowInv ha S, (colOf T p.2 : ℚ) - (colOf S p.1 : ℚ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul heval)
  rw [orbitKey, orbitKey, Prod.Lex.toLex_lt_toLex]
  by_cases hrow_eq : rowOf S = rowOf T
  · right
    refine ⟨congrArg toColex hrow_eq, ?_⟩
    have hcol_ne : colOf S ≠ colOf T := fun hc ↦ hne (hookFilling_ext_coords hrow_eq hc)
    rcases lt_trichotomy (toLex (colOf S)) (toLex (colOf T)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (toLex.injective heq) hcol_ne
    · obtain ⟨r, hr_min, hr_lt⟩ :
          ∃ r, (∀ s < r, colOf T s = colOf S s) ∧ colOf T r < colOf S r := hgt
      have hSr0 : rowOf S r = 0 :=
        (rowOf_eq_zero_or_colOf_eq_zero S r).resolve_right (by omega)
      have hTr0 : rowOf T r = 0 := hrow_eq ▸ hSr0
      let j : Fin a := ⟨colOf T r, colOf_lt ha T r⟩
      let t : Fin (a + ℓ) := S (rowCell ha j)
      have ht_row : rowOf S t = 0 := by simp [t]
      have ht_col : colOf S t = colOf T r := by simp [t, j]
      have htr_ne : t ≠ r := fun htr ↦ by rw [htr] at ht_col; omega
      rcases lt_or_gt_of_ne htr_ne with htr | hrt
      · have hTt_col : colOf T t = colOf T r := (hr_min t htr).trans ht_col
        have hTt_row : rowOf T t = rowOf T r :=
          (congrFun hrow_eq t).symm.trans (ht_row.trans hTr0.symm)
        exact absurd (rowOf_colOf_injective T (Prod.ext hTt_row hTt_col)) htr_ne
      · have hmem : (t, r) ∈ rowInv ha S :=
          (mem_rowInv_iff_coords ha).mpr ⟨hrt, ht_row, hSr0, ht_col ▸ hr_lt⟩
        exact absurd (by simp [ht_col]) (hrow_prod (t, r) hmem)
  · left
    rcases lt_trichotomy (toColex (rowOf S)) (toColex (rowOf T)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (toColex.injective heq) hrow_eq
    · obtain ⟨d, hd_max, hd_lt⟩ :
          ∃ d, (∀ e, d < e → rowOf T e = rowOf S e) ∧ rowOf T d < rowOf S d := hgt
      have hSd_pos : 1 ≤ rowOf S d := by omega
      have hSd_col0 : colOf S d = 0 :=
        (rowOf_eq_zero_or_colOf_eq_zero S d).resolve_left (by omega)
      let i : Fin (ℓ + 1) := ⟨rowOf T d, (hd_lt.trans (rowOf_lt ha S d))⟩
      let c : Fin (a + ℓ) := S (colCell ha i)
      have hc_row : rowOf S c = rowOf T d := by simp [c, i]
      have hc_col : colOf S c = 0 := by simp [c]
      have hcd_ne : c ≠ d := fun hcd ↦ by rw [hcd] at hc_row; omega
      rcases lt_or_gt_of_ne hcd_ne with hcd | hdc
      · have hmem : (d, c) ∈ colInv ha S :=
          (mem_colInv_iff_coords ha).mpr ⟨hcd, hSd_col0, hc_col, hc_row ▸ hd_lt⟩
        exact absurd (by simp [hc_row]) (hcol_prod (d, c) hmem)
      · have hTc_row : rowOf T c = rowOf T d := (hd_max c hdc).trans hc_row
        rcases Nat.eq_zero_or_pos (rowOf T d) with hi0 | hipos
        · -- When `rowOf T d = 0`, `c = S(0, 0) > d`; pigeonhole finds `x < d` above row `0` in `T`.
          have hcard_eq :
              (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf T k).card =
                (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf S k).card := by
            rw [card_filter_one_le_rowOf ha T, card_filter_one_le_rowOf ha S]
          have hnot_sub : ¬ (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf T k) ⊆
              (Finset.univ.filter fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf S k) := by
            intro hsub
            have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
            have hd_in : d ∈ Finset.univ.filter (fun k : Fin (a + ℓ) ↦ 1 ≤ rowOf S k) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ d, hSd_pos⟩
            rw [← heq_set, Finset.mem_filter] at hd_in
            omega
          obtain ⟨x, hxT, hxS⟩ := Finset.not_subset.mp hnot_sub
          have hxT_pos : 1 ≤ rowOf T x := (Finset.mem_filter.mp hxT).2
          have hxS_zero : rowOf S x = 0 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxS; omega
          have hxd_lt : x < d := by
            rcases lt_trichotomy x d with h1 | rfl | h2
            · exact h1
            · omega
            · have := hd_max x h2; omega
          have hxc_lt : x < c := hxd_lt.trans hdc
          have hc_row0 : rowOf S c = 0 := hc_row.trans hi0
          have hxS_col_pos : 0 < colOf S x := by
            by_contra h0
            have hx_col0 : colOf S x = 0 := by omega
            have hxc_eq := rowOf_colOf_injective S
              (Prod.ext (hxS_zero.trans hc_row0.symm) (hx_col0.trans hc_col.symm))
            exact absurd hxc_eq (ne_of_lt hxc_lt)
          have hmem : (c, x) ∈ rowInv ha S :=
            (mem_rowInv_iff_coords ha).mpr ⟨hxc_lt, hc_row0, hxS_zero, hc_col ▸ hxS_col_pos⟩
          have hxT_col0 : colOf T x = 0 :=
            (rowOf_eq_zero_or_colOf_eq_zero T x).resolve_left (by omega)
          exact absurd (by simp [hxT_col0, hc_col]) (hrow_prod (c, x) hmem)
        · have hTd_col0 : colOf T d = 0 :=
            (rowOf_eq_zero_or_colOf_eq_zero T d).resolve_left (by omega)
          have hTc_col0 : colOf T c = 0 :=
            (rowOf_eq_zero_or_colOf_eq_zero T c).resolve_left (by omega)
          exact absurd (rowOf_colOf_injective T (Prod.ext hTc_row (hTc_col0.trans hTd_col0.symm)))
            hcd_ne

/-! #### Complement Involution `\widetilde{S}` and Bidegree Symmetry -/

/-- The complement (label-reversal) hook filling $\widetilde{S} = \mathrm{revPerm} \circ S$,
replacing each label $k \in \mathrm{Fin}(a + \ell)$ by $(a + \ell - 1) - k$. -/
def complementFilling {a ℓ : ℕ} (S : HookFilling a ℓ) : HookFilling a ℓ :=
  S.trans Fin.revPerm

@[simp, grind =] theorem complementFilling_apply {a ℓ : ℕ} (S : HookFilling a ℓ)
    (c : ↥(hookDiagram a ℓ).cells) : complementFilling S c = (S c).rev := by rfl

/-- `complementFilling` is an involution (`\widetilde{\widetilde{S}} = S`). -/
@[simp, grind =] theorem complementFilling_complementFilling {a ℓ : ℕ} (S : HookFilling a ℓ) :
    complementFilling (complementFilling S) = S := by
  ext c; simp

/-- `complementFilling` is bijective on `HookFilling a ℓ`. -/
theorem complementFilling_bijective (a ℓ : ℕ) :
    Function.Bijective (complementFilling (a := a) (ℓ := ℓ)) :=
  Function.Involutive.bijective complementFilling_complementFilling

private lemma card_upperPairs (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).card =
      (m - 1) * m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit :
        ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p ↦ p.1 < p.2)).card =
          ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).card + m := by
      have himg :
          ((Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p ↦ p.1 < p.2)) =
            (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).image
              (fun p ↦ (p.1.castSucc, p.2.castSucc))) ∪
            ((Finset.univ : Finset (Fin m)).image (fun i ↦ (i.castSucc, Fin.last m))) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, Prod.exists, Prod.mk.injEq]
        constructor
        · intro hxy
          rcases Fin.eq_castSucc_or_eq_last y with ⟨y', rfl⟩ | rfl
          · exact Or.inl ⟨⟨x.1, lt_trans (Fin.lt_def.mp hxy) y'.2⟩, y', hxy, rfl, rfl⟩
          · exact Or.inr ⟨⟨x.1, Fin.lt_def.mp hxy⟩, rfl, rfl⟩
        · rintro (⟨x', y', hlt, rfl, rfl⟩ | ⟨x', rfl, rfl⟩)
          · exact Fin.castSucc_lt_castSucc_iff.mpr hlt
          · exact Fin.castSucc_lt_last x'
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin m × Fin m)).filter (fun p ↦ p.1 < p.2)).image
            (fun p ↦ (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin m)).image (fun i ↦ (i.castSucc, Fin.last m))) := by
        rw [Finset.disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Prod.exists, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, y', _, _, rfl⟩
        rcases h2 with ⟨_, _, hy⟩
        exact Fin.castSucc_ne_last y' hy.symm
      rw [himg, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ Prod.ext
          (Fin.castSucc_injective m (Prod.mk.inj h).1)
          (Fin.castSucc_injective m (Prod.mk.inj h).2)),
        Finset.card_image_of_injective _ (fun i₁ i₂ h ↦
          Fin.castSucc_injective m (Prod.mk.inj h).1),
        Finset.card_fin]
    rw [hsplit, ih, Nat.add_sub_cancel]
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      obtain ⟨k, hk⟩ : ∃ k, m * (m + 1) = 2 * k := by
        rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j * (2 * j + 1), by ring⟩
        · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
      have hstep : (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * (m + 1) := by ring
      have hk2 : (m + 1) * (m + 1 + 1) = 2 * (k + (m + 1)) := by omega
      rw [hk, hk2, Nat.mul_div_right _ (by decide : 0 < 2),
        Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Column-inversion complementation: `#colInv(S) + #colInv(\widetilde{S}) = b(\mu)`. -/
theorem card_colInv_add_complementFilling {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (colInv ha S).card + (colInv ha (complementFilling S)).card =
      (hookDiagram a ℓ).garsiaHaimanBidegX := by
  let U : Finset (Fin (ℓ + 1) × Fin (ℓ + 1)) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have h1 : (colInv ha S).card =
      (U.filter (fun p ↦ S (colCell ha p.1) < S (colCell ha p.2))).card := by
    rw [colInv_def, Finset.filter_filter]
    refine Finset.card_image_of_injective _ fun p₁ p₂ h ↦ ?_
    have hp := Prod.mk.inj h
    exact Prod.ext (colCell_injective ha (S.injective hp.2))
      (colCell_injective ha (S.injective hp.1))
  have h2 : (colInv ha (complementFilling S)).card =
      (U.filter (fun p ↦ ¬ S (colCell ha p.1) < S (colCell ha p.2))).card := by
    rw [colInv_def]
    have hfilt : (Finset.univ.filter fun p : Fin (ℓ + 1) × Fin (ℓ + 1) ↦
          p.1 < p.2 ∧ complementFilling S (colCell ha p.1) <
            complementFilling S (colCell ha p.2)) =
        U.filter (fun p ↦ ¬ S (colCell ha p.1) < S (colCell ha p.2)) := by
      ext p
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, complementFilling_apply,
        Fin.rev_lt_rev]
      refine and_congr_right fun hlt ↦ ?_
      have hne : S (colCell ha p.1) ≠ S (colCell ha p.2) := fun heq ↦
        ne_of_lt hlt (colCell_injective ha (S.injective heq))
      exact ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne.symm⟩
    rw [hfilt]
    refine Finset.card_image_of_injective _ fun p₁ p₂ h ↦ ?_
    have hp := Prod.mk.inj h
    exact Prod.ext (colCell_injective ha ((complementFilling S).injective hp.2))
      (colCell_injective ha ((complementFilling S).injective hp.1))
  rw [h1, h2, Finset.card_filter_add_card_filter_not, card_upperPairs,
    garsiaHaimanBidegX_hookDiagram ha, Nat.add_sub_cancel]

/-- Row-inversion complementation: `#rowInv(S) + #rowInv(\widetilde{S}) = b(\mu')`. -/
theorem card_rowInv_add_complementFilling {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    (rowInv ha S).card + (rowInv ha (complementFilling S)).card =
      (hookDiagram a ℓ).garsiaHaimanBidegY := by
  let U : Finset (Fin a × Fin a) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have h1 : (rowInv ha S).card =
      (U.filter (fun p ↦ S (rowCell ha p.2) < S (rowCell ha p.1))).card := by
    rw [rowInv_def, Finset.filter_filter]
    refine Finset.card_image_of_injective _ fun p₁ p₂ h ↦ ?_
    have hp := Prod.mk.inj h
    exact Prod.ext (rowCell_injective ha (S.injective hp.1))
      (rowCell_injective ha (S.injective hp.2))
  have h2 : (rowInv ha (complementFilling S)).card =
      (U.filter (fun p ↦ ¬ S (rowCell ha p.2) < S (rowCell ha p.1))).card := by
    rw [rowInv_def]
    have hfilt : (Finset.univ.filter fun p : Fin a × Fin a ↦
          p.1 < p.2 ∧ complementFilling S (rowCell ha p.2) <
            complementFilling S (rowCell ha p.1)) =
        U.filter (fun p ↦ ¬ S (rowCell ha p.2) < S (rowCell ha p.1)) := by
      ext p
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, complementFilling_apply,
        Fin.rev_lt_rev]
      refine and_congr_right fun hlt ↦ ?_
      have hne : S (rowCell ha p.1) ≠ S (rowCell ha p.2) := fun heq ↦
        ne_of_lt hlt (rowCell_injective ha (S.injective heq))
      exact ⟨fun h ↦ not_lt_of_gt h, fun h ↦ lt_of_le_of_ne (not_lt.mp h) hne⟩
    rw [hfilt]
    refine Finset.card_image_of_injective _ fun p₁ p₂ h ↦ ?_
    have hp := Prod.mk.inj h
    exact Prod.ext (rowCell_injective ha ((complementFilling S).injective hp.1))
      (rowCell_injective ha ((complementFilling S).injective hp.2))
  rw [h1, h2, Finset.card_filter_add_card_filter_not, card_upperPairs,
    garsiaHaimanBidegY_hookDiagram ha]

/-- Total-degree complementation:
`hookInvDeg ha S + hookInvDeg ha (complementFilling S) = b(\mu) + b(\mu')`. -/
theorem hookInvDeg_add_complementFilling {a ℓ : ℕ} (ha : 1 ≤ a) (S : HookFilling a ℓ) :
    hookInvDeg ha S + hookInvDeg ha (complementFilling S) =
      (hookDiagram a ℓ).garsiaHaimanBidegX + (hookDiagram a ℓ).garsiaHaimanBidegY := by
  have hc := card_colInv_add_complementFilling ha S
  have hr := card_rowInv_add_complementFilling ha S
  rw [hookInvDeg_def, hookInvDeg_def]; omega

end OrbitInterpolation

/-! ### 4. Homogeneous Differential-Operator Apolarity Lemmas -/

section DiffOpApolarity

private lemma diffOpAlgHom_monomial_monomial_of_degree_eq {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (d : ℕ) (m e : α →₀ ℕ), m.degree = d → e.degree = d →
      MvPolynomial.diffOpAlgHom
        (MvPolynomial.monomial m 1 : MvPolynomial α ℚ) (MvPolynomial.monomial e 1) =
        if m = e then MvPolynomial.C (∏ v : α, ((m v).factorial : ℚ)) else 0 := by
  intro d; induction d with
  | zero =>
    intro m e hm he
    have hm0 : m = 0 := by
      ext v; have hsum : ∑ u : α, m u = 0 := by rwa [← Finsupp.degree_eq_sum]
      exact Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
    have he0 : e = 0 := by
      ext v; have hsum : ∑ u : α, e u = 0 := by rwa [← Finsupp.degree_eq_sum]
      exact Finset.sum_eq_zero_iff.mp hsum v (Finset.mem_univ v)
    subst hm0; subst he0; simp
  | succ d ih =>
    intro m e hm he
    have hmne : m ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hm; exact Nat.succ_ne_zero d hm.symm
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hmne
    have hmv : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    let m' : α →₀ ℕ := m - Finsupp.single v 1
    have hm_eq : m = m' + Finsupp.single v 1 := by
      ext u; by_cases huv : u = v
      · subst huv; simp [m']; omega
      · simp [m', huv]
    have hm'_deg : m'.degree = d := by
      have h := congrArg Finsupp.degree hm_eq; rw [map_add, Finsupp.degree_single] at h; omega
    have hmon : (MvPolynomial.monomial m 1 : MvPolynomial α ℚ) =
        MvPolynomial.monomial m' 1 * MvPolynomial.X v := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hm_eq]
    rw [hmon, MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply,
      MvPolynomial.pderiv_monomial, one_mul]
    rcases Nat.eq_zero_or_pos (e v) with hev0 | hev_pos
    · have hm_ne_e : m ≠ e := fun hme ↦ by rw [hme] at hmv; omega
      rw [hev0, Nat.cast_zero, MvPolynomial.monomial_zero, map_zero, ite_eq_right hm_ne_e]
    · let e' : α →₀ ℕ := e - Finsupp.single v 1
      have he_eq : e = e' + Finsupp.single v 1 := by
        ext u; by_cases huv : u = v
        · subst huv; simp [e']; omega
        · simp [e', huv]
      have he'_deg : e'.degree = d := by
        have h := congrArg Finsupp.degree he_eq; rw [map_add, Finsupp.degree_single] at h; omega
      have hsmul : (MvPolynomial.monomial (e - Finsupp.single v 1) (e v : ℚ) : MvPolynomial α ℚ) =
          (e v : ℚ) • MvPolynomial.monomial e' 1 := by
        change MvPolynomial.monomial e' (e v : ℚ) = _; rw [MvPolynomial.smul_monomial]; simp
      rw [hsmul, map_smul, ih m' e' hm'_deg he'_deg]
      have hme_iff : m = e ↔ m' = e' :=
        ⟨fun h ↦ by rw [hm_eq, he_eq] at h; exact add_right_cancel h,
          fun h ↦ by rw [hm_eq, he_eq, h]⟩
      by_cases hme' : m' = e'
      · have hme : m = e := hme_iff.mpr hme'
        rw [ite_eq_left hme', ite_eq_left hme, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          ← map_mul]
        congr 1; subst hme
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        symm
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
        have hv_eq : m v = m' v + 1 := by rw [hm_eq]; simp
        have hfac : (m v : ℚ) * ((m' v).factorial : ℚ) = ((m v).factorial : ℚ) := by
          rw [hv_eq, Nat.factorial_succ, Nat.cast_mul]
        rw [← mul_assoc, hfac]; congr 1
        exact Finset.prod_congr rfl fun u hu ↦ by
          simp [m', Finset.ne_of_mem_erase hu]
      · have hme : m ≠ e := fun h ↦ hme' (hme_iff.mp h)
        rw [ite_eq_right hme', ite_eq_right hme, smul_zero]

/-- Applying `diffOpAlgHom f` (`f` homogeneous of degree `df`) to `g` (homogeneous of degree `dg`,
`df ≤ dg`) produces a homogeneous polynomial of degree `dg - df`. -/
theorem isHomogeneous_diffOpAlgHom {α : Type*} {f g : MvPolynomial α ℚ} {df dg : ℕ}
    (hf : f.IsHomogeneous df) (hg : g.IsHomogeneous dg) (hle : df ≤ dg) :
    (MvPolynomial.diffOpAlgHom f g).IsHomogeneous (dg - df) := by
  have hpderiv_hom : ∀ (k : ℕ) {h : MvPolynomial α ℚ}, h.IsHomogeneous (k + 1) →
      ∀ v : α, (MvPolynomial.pderiv v h).IsHomogeneous k := fun k h hh v m hm ↦ by
    rw [MvPolynomial.coeff_pderiv] at hm
    have hhm := hh (left_ne_zero_of_mul hm)
    rw [map_add, Finsupp.weight_single, Pi.one_apply, one_smul] at hhm; omega
  have hmon_hom : ∀ (d : ℕ) (m : α →₀ ℕ), m.degree = d → ∀ (c : ℚ) {h : MvPolynomial α ℚ}
      {dh : ℕ}, h.IsHomogeneous dh → d ≤ dh →
      (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m c) h).IsHomogeneous (dh - d) := by
    intro d; induction d with
    | zero =>
      intro m hm c h dh hh _
      have hm0 : m = 0 := by
        rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum,
          Finset.sum_eq_zero_iff] at hm
        ext x; by_cases hx : x ∈ m.support
        · simpa using hm x hx
        · exact Finsupp.notMem_support_iff.mp hx
      subst hm0
      rw [MvPolynomial.monomial_zero', MvPolynomial.diffOpAlgHom_C_apply, Nat.sub_zero,
        ← MvPolynomial.C_mul']
      exact hh.C_mul c
    | succ d ih =>
      intro m hm c h dh hh hd_le; classical
      have hmne : m ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hm; exact Nat.succ_ne_zero d hm.symm
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hmne
      have hmv : 1 ≤ m v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      let m' : α →₀ ℕ := m - Finsupp.single v 1
      have hm_eq : m = m' + Finsupp.single v 1 := by
        ext u; by_cases huv : u = v
        · subst huv; simp [m']; omega
        · simp [m', huv]
      have hm'_deg : m'.degree = d := by
        have hdeg := congrArg Finsupp.degree hm_eq
        rw [map_add, Finsupp.degree_single] at hdeg; omega
      have hmon : MvPolynomial.monomial m c = MvPolynomial.monomial m' c * MvPolynomial.X v := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hm_eq]
      have hdh_eq : dh = (dh - 1) + 1 := by omega
      rw [hmon, MvPolynomial.diffOpAlgHom_mul_apply, MvPolynomial.diffOpAlgHom_X_apply]
      have hsub : dh - 1 - d = dh - (d + 1) := by omega
      exact hsub ▸ ih m' hm'_deg c (hpderiv_hom (dh - 1) (hdh_eq ▸ hh) v) (by omega)
  classical
  rw [f.as_sum, map_sum, LinearMap.sum_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hmd : m.degree = df := by
    rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hm)
  exact hmon_hom df m hmd (f.coeff m) hg hle

/-- Constant term of `diffOpAlgHom (monomial m 1) Q` for homogeneous `Q` of degree `m.degree`. -/
theorem constantCoeff_diffOp_homogeneous_eq {α : Type*} [Fintype α]
    {Q : MvPolynomial α ℚ} {N : ℕ} (hQ : Q.IsHomogeneous N) {m : α →₀ ℕ} (hm : m.degree = N) :
    MvPolynomial.constantCoeff (MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1) Q) =
      Q.coeff m * (∏ v : α, ((m v).factorial : ℚ)) := by
  classical
  have hrewrite : MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1) Q =
      ∑ e ∈ Q.support,
        MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1)
          (MvPolynomial.monomial e (Q.coeff e)) := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum]
  rw [hrewrite, map_sum]
  by_cases hm_supp : m ∈ Q.support
  · rw [Finset.sum_eq_single m]
    · have hsm : MvPolynomial.monomial m (Q.coeff m) =
          (Q.coeff m) • (MvPolynomial.monomial m 1 : MvPolynomial α ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul, diffOpAlgHom_monomial_monomial_of_degree_eq N m m hm hm,
        ite_eq_left rfl, Algebra.smul_def, MvPolynomial.algebraMap_eq, ← map_mul,
        MvPolynomial.constantCoeff_C]
    · intro e he hne
      have he_deg : e.degree = N := by
        rw [Finsupp.degree_eq_weight_one]; exact hQ (MvPolynomial.mem_support_iff.mp he)
      have hsm : MvPolynomial.monomial e (Q.coeff e) =
          (Q.coeff e) • (MvPolynomial.monomial e 1 : MvPolynomial α ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul, diffOpAlgHom_monomial_monomial_of_degree_eq N m e hm he_deg,
        ite_eq_right hne.symm, smul_zero, map_zero]
    · intro hnot; exact absurd hm_supp hnot
  · rw [MvPolynomial.notMem_support_iff.mp hm_supp, zero_mul]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he_deg : e.degree = N := by
      rw [Finsupp.degree_eq_weight_one]; exact hQ (MvPolynomial.mem_support_iff.mp he)
    have hne : m ≠ e := fun hme ↦ hm_supp (hme ▸ he)
    have hsm : MvPolynomial.monomial e (Q.coeff e) =
        (Q.coeff e) • (MvPolynomial.monomial e 1 : MvPolynomial α ℚ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hsm, map_smul, diffOpAlgHom_monomial_monomial_of_degree_eq N m e hm he_deg,
      ite_eq_right hne, smul_zero, map_zero]

/-- Positive-definiteness of the Fischer apolar pairing on homogeneous polynomials over `ℚ`. -/
theorem homogeneous_eq_zero_of_constantCoeff_diffOp_self {α : Type*} [Finite α]
    {q : MvPolynomial α ℚ} {d : ℕ} (hq : q.IsHomogeneous d)
    (h0 : MvPolynomial.constantCoeff (MvPolynomial.diffOpAlgHom q q) = 0) : q = 0 := by
  cases nonempty_fintype α; classical
  have hsum : MvPolynomial.constantCoeff (MvPolynomial.diffOpAlgHom q q) =
      ∑ m ∈ q.support, (q.coeff m) ^ 2 * (∏ v : α, ((m v).factorial : ℚ)) := by
    have hrew : MvPolynomial.diffOpAlgHom q q =
        ∑ m ∈ q.support, (q.coeff m) • MvPolynomial.diffOpAlgHom (MvPolynomial.monomial m 1) q := by
      conv_lhs => arg 1; rw [q.as_sum]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hsm : MvPolynomial.monomial m (q.coeff m) =
          (q.coeff m) • (MvPolynomial.monomial m 1 : MvPolynomial α ℚ) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hsm, map_smul, LinearMap.smul_apply]
    rw [hrew, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_deg : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hq (MvPolynomial.mem_support_iff.mp hm)
    rw [MvPolynomial.constantCoeff_smul, smul_eq_mul,
      constantCoeff_diffOp_homogeneous_eq hq hm_deg, ← mul_assoc, sq]
  rw [hsum] at h0; by_contra hq_ne
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.exists_coeff_ne_zero hq_ne
  have hnonneg : ∀ m ∈ q.support,
      0 ≤ (q.coeff m) ^ 2 * (∏ v : α, ((m v).factorial : ℚ)) := fun _ _ ↦
    mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 m₀
    (MvPolynomial.mem_support_iff.mpr hm₀)
  have hprod_pos : (∏ v : α, ((m₀ v).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact hm₀ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm0).resolve_right hprod_pos))

end DiffOpApolarity

end Papers.arxiv_2203_15146
