module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Pluta, Bernard Russo, "Ternary rings
   of operators arising from inverse semigroups", arXiv:2203.06564,
   https://arxiv.org/abs/2203.06564. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_06564.QuadrantCases
import Mathlib.Data.Nat.Nth

/-!
# Section 3 (Part 2A): Case 1.1.3 — Proposition 3.4, Right-Null/Ample Rows, and Periodicity

Formalizes Case 1.1.3 ($\overline{\beta} = \beta_0$, $\overline{\alpha} = \alpha_0$,
$\overline{\gamma} = \infty$) of Robert Pluta and Bernard Russo, *"Ternary rings of operators
arising from inverse semigroups"* (`arXiv:2203.06564`, `main.tex:1448-1728`):

1. **Right-null, left-null, null, and ample rows (`main.tex:1610-1683`)**:
   - `IsRightNullRow`, `IsLeftNullRow`, `IsNullRow`, `IsRightAmpleRow`, `IsLeftAmpleRow`,
     `IsAmpleRow`.
   - Equivalence of left-ample implying right-ample (`IsLeftAmpleRow.isRightAmpleRow`,
     `isAmpleRow_iff_isRightAmpleRow`) and right-null implying left-null
     (`IsRightNullRow.isLeftNullRow`, `isRightNullRow_iff_isNullRow`).
   - Diagonal projection of off-diagonal elements (`mem_diagShiftSet_of_mem_of_isCase1_1`,
     Diagrams 13–16).
2. **Lemmas 3.5–3.6 (`main.tex:1684, 1688`)**:
   - Lemma 3.5 (`main.tex:1684`): `lem_all_rightNull_eq_diagSubsemiheap` — if all diagonal rows are
     right-null in Case 1.1.3, then $K$ is an infinite diagonal subsemiheap.
   - Lemma 3.6 (`main.tex:1688`): `lem_rightNull_lt_ample`, `lem_finite_rightNull_of_exists_ample`,
     and `exists_least_ampleRow_of_isCase1_1_3` — all right-null rows lie strictly above all ample
     rows, so if an ample row exists there are only finitely many right-null diagonal rows and a
     first ample row $k_0 > 0$.
3. **Corner-containing periodic characterization**:
   - `eq_periodicSubsemiheap_of_minRowShift` and `eq_gridSubsemiheap_of_minRowShift` — any
     quadrant subsemiheap $K \le K_{\alpha_0, \beta_0}$ containing $a_{\alpha_0, \beta_0}$ with
     minimal positive row shift $\sigma > 0$ equals `periodicSubsemiheap α₀ β₀ σ hσ A hA` for
     $A = \{r < \sigma : a_{\alpha_0 + r, \beta_0 + r} \in K\}$.
4. **Proposition 3.4 (`prop:1225212`, `eq:0116223`, `eq:0116224`) and converse**:
   - `prop_case1_1_3` (headline classification into infinite `diagSubsemiheap` or
     `diagPlusPeriodicSubsemiheap`), `prop_case1_1_3_three_way` (explicitly separating infinite
     diagonal, `eq:0116223` `diagPlusGridSubsemiheap`, and proper `eq:0116224`), and
     `prop_case1_1_3_seq` (exact sequence form matching `main.tex:1448-1463`).
   - Converse & iff theorems: `isCase1_1_3_diagSubsemiheap`,
     `isCase1_1_3_diagPlusPeriodicSubsemiheap`, `isCase1_1_3_diagPlusGridSubsemiheap`, and
     `isCase1_1_3_iff_diag_or_periodic`.

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 3):
  - Diagrams `diagram:0116221`–`diagram:0116224` (`main.tex:1492-1679`):
    `mem_diagShiftSet_of_mem_of_isCase1_1`.
  - Null and ample rows (`main.tex:1610-1683`): `IsRightNullRow`, `IsLeftNullRow`, `IsNullRow`,
    `IsRightAmpleRow`, `IsLeftAmpleRow`, `IsAmpleRow`, `IsLeftAmpleRow.isRightAmpleRow`,
    `isAmpleRow_iff_isRightAmpleRow`, `IsRightNullRow.isLeftNullRow`,
    `isRightNullRow_iff_isNullRow`, `isRightNullRow_zero_of_isCase1_1`.
  - Lemma 3.5 (`main.tex:1684`): `lem_all_rightNull_eq_diagSubsemiheap`.
  - Lemma 3.6 (`main.tex:1688`): `lem_rightNull_lt_ample`, `lem_finite_rightNull_of_exists_ample`,
    `exists_least_ampleRow_of_isCase1_1_3`.
  - Proposition 3.4 (`prop:1225212`, `eq:0116223`, `eq:0116224`, `main.tex:1448-1723`):
    `case1_1_3_eq_diagPlusPeriodicSubsemiheap_of_exists_ample`, `prop_case1_1_3`,
    `prop_case1_1_3_three_way`, `prop_case1_1_3_seq`, `isCase1_1_3_diagSubsemiheap`,
    `isCase1_1_3_diagPlusPeriodicSubsemiheap`, `isCase1_1_3_diagPlusGridSubsemiheap`,
    `isCase1_1_3_iff_diag_or_periodic`.
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Section 3.5A: Right-Null, Left-Null, Null, and Ample Rows -/

/-- Row $\alpha_0 + k$ is **right-null** in $K$ relative to $(\alpha_0, \beta_0)$ if
$a_{\alpha_0 + k, \beta_0 + k} \in K$ and no element of $K$ lies strictly to the right of
$(\alpha_0 + k, \beta_0 + k)$ on row $\alpha_0 + k$ (`main.tex:1611`). -/
def IsRightNullRow (K : Subsemiheap E) (α₀ β₀ k : ℤ) : Prop :=
  a (α₀ + k) (β₀ + k) ∈ K ∧ ∀ j : ℤ, β₀ + k < j → a (α₀ + k) j ∉ K

/-- Row $\alpha_0 + k$ is **left-null** in $K$ relative to $(\alpha_0, \beta_0)$ if
$a_{\alpha_0 + k, \beta_0 + k} \in K$ and no element of $K$ lies strictly to the left of
$(\alpha_0 + k, \beta_0 + k)$ on row $\alpha_0 + k$ (`main.tex:1611`). -/
def IsLeftNullRow (K : Subsemiheap E) (α₀ β₀ k : ℤ) : Prop :=
  a (α₀ + k) (β₀ + k) ∈ K ∧ ∀ j : ℤ, j < β₀ + k → a (α₀ + k) j ∉ K

/-- Row $\alpha_0 + k$ is **null** in $K$ relative to $(\alpha_0, \beta_0)$ if
$a_{\alpha_0 + k, \beta_0 + k}$ is the unique element of $K$ on row $\alpha_0 + k$
(`main.tex:1610`). -/
def IsNullRow (K : Subsemiheap E) (α₀ β₀ k : ℤ) : Prop :=
  a (α₀ + k) (β₀ + k) ∈ K ∧ ∀ j : ℤ, j ≠ β₀ + k → a (α₀ + k) j ∉ K

/-- Row $\alpha_0 + k$ is **right-ample** in $K$ relative to $(\alpha_0, \beta_0)$ if
$a_{\alpha_0 + k, \beta_0 + k} \in K$ and $K$ contains an element on row $\alpha_0 + k$ strictly
to the right of the diagonal (`main.tex:1681`). -/
def IsRightAmpleRow (K : Subsemiheap E) (α₀ β₀ k : ℤ) : Prop :=
  a (α₀ + k) (β₀ + k) ∈ K ∧ ∃ j : ℤ, β₀ + k < j ∧ a (α₀ + k) j ∈ K

/-- Row $\alpha_0 + k$ is **left-ample** in $K$ relative to $(\alpha_0, \beta_0)$ if
$a_{\alpha_0 + k, \beta_0 + k} \in K$ and $K$ contains an element on row $\alpha_0 + k$ strictly
to the left of the diagonal (`main.tex:1681`). -/
def IsLeftAmpleRow (K : Subsemiheap E) (α₀ β₀ k : ℤ) : Prop :=
  a (α₀ + k) (β₀ + k) ∈ K ∧ ∃ j : ℤ, j < β₀ + k ∧ a (α₀ + k) j ∈ K

/-- Row $\alpha_0 + k$ is **ample** in $K$ relative to $(\alpha_0, \beta_0)$ if it is left-ample
or right-ample (`main.tex:1681`). -/
def IsAmpleRow (K : Subsemiheap E) (α₀ β₀ k : ℤ) : Prop :=
  IsLeftAmpleRow K α₀ β₀ k ∨ IsRightAmpleRow K α₀ β₀ k

theorem isRightNullRow_iff {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsRightNullRow K α₀ β₀ k ↔
      a (α₀ + k) (β₀ + k) ∈ K ∧ ∀ j : ℤ, β₀ + k < j → a (α₀ + k) j ∉ K := Iff.rfl

theorem isLeftNullRow_iff {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsLeftNullRow K α₀ β₀ k ↔
      a (α₀ + k) (β₀ + k) ∈ K ∧ ∀ j : ℤ, j < β₀ + k → a (α₀ + k) j ∉ K := Iff.rfl

theorem isNullRow_iff {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsNullRow K α₀ β₀ k ↔
      a (α₀ + k) (β₀ + k) ∈ K ∧ ∀ j : ℤ, j ≠ β₀ + k → a (α₀ + k) j ∉ K := Iff.rfl

theorem isRightAmpleRow_iff {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsRightAmpleRow K α₀ β₀ k ↔
      a (α₀ + k) (β₀ + k) ∈ K ∧ ∃ j : ℤ, β₀ + k < j ∧ a (α₀ + k) j ∈ K := Iff.rfl

theorem isLeftAmpleRow_iff {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsLeftAmpleRow K α₀ β₀ k ↔
      a (α₀ + k) (β₀ + k) ∈ K ∧ ∃ j : ℤ, j < β₀ + k ∧ a (α₀ + k) j ∈ K := Iff.rfl

theorem isAmpleRow_iff {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsAmpleRow K α₀ β₀ k ↔ IsLeftAmpleRow K α₀ β₀ k ∨ IsRightAmpleRow K α₀ β₀ k := Iff.rfl

/-- Every left-ample row is right-ample (`main.tex:1681`, via Diagram 2 /
`grid_subset_of_row_pair`). -/
theorem IsLeftAmpleRow.isRightAmpleRow {K : Subsemiheap E} {α₀ β₀ k : ℤ}
    (h : IsLeftAmpleRow K α₀ β₀ k) : IsRightAmpleRow K α₀ β₀ k := by
  rcases h with ⟨hd, j, hlt, hj⟩
  set σ := (β₀ + k - j).toNat
  have hσ : 0 < σ := by omega
  have hσz : (σ : ℤ) = β₀ + k - j := Int.toNat_of_nonneg (by omega)
  have hgrid : gridSubsemiheap (α₀ + k) j σ hσ ≤ K :=
    grid_subset_of_row_pair hσ hj (by rwa [show j + (σ : ℤ) = β₀ + k by omega])
  refine ⟨hd, j + (2 : ℤ) * σ, by omega, ?_⟩
  have hm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, 2, rfl⟩)
  simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_ofNat] using hm

/-- A row is ample if and only if it is right-ample (`main.tex:1681`). -/
theorem isAmpleRow_iff_isRightAmpleRow {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsAmpleRow K α₀ β₀ k ↔ IsRightAmpleRow K α₀ β₀ k :=
  ⟨fun h ↦ h.elim IsLeftAmpleRow.isRightAmpleRow id, Or.inr⟩

/-- Every right-null row is also left-null (`main.tex:1681`). -/
theorem IsRightNullRow.isLeftNullRow {K : Subsemiheap E} {α₀ β₀ k : ℤ}
    (h : IsRightNullRow K α₀ β₀ k) : IsLeftNullRow K α₀ β₀ k := by
  refine ⟨h.1, fun j hlt hj ↦ ?_⟩
  obtain ⟨_, j', hgt, hj'⟩ := (IsLeftAmpleRow.isRightAmpleRow ⟨h.1, j, hlt, hj⟩)
  exact h.2 j' hgt hj'

/-- A row is right-null if and only if it is null (`main.tex:1681`). -/
theorem isRightNullRow_iff_isNullRow {K : Subsemiheap E} {α₀ β₀ k : ℤ} :
    IsRightNullRow K α₀ β₀ k ↔ IsNullRow K α₀ β₀ k := by
  constructor
  · intro h
    refine ⟨h.1, fun j hne ↦ ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h.isLeftNullRow.2 j hlt
    · exact h.2 j hgt
  · intro h
    exact ⟨h.1, fun j hgt ↦ h.2 j (ne_of_gt hgt)⟩

/-- On any diagonal row ($a_{\alpha_0 + k, \beta_0 + k} \in K$), being right-null is equivalent
to not being ample. -/
theorem isRightNullRow_iff_not_isAmpleRow {K : Subsemiheap E} {α₀ β₀ k : ℤ}
    (hd : a (α₀ + k) (β₀ + k) ∈ K) :
    IsRightNullRow K α₀ β₀ k ↔ ¬ IsAmpleRow K α₀ β₀ k := by
  rw [isAmpleRow_iff_isRightAmpleRow, isRightNullRow_iff, isRightAmpleRow_iff]
  constructor
  · rintro ⟨_, hno⟩ ⟨_, j, hgt, hj⟩
    exact hno j hgt hj
  · intro hnot
    refine ⟨hd, fun j hgt hj ↦ hnot ⟨hd, j, hgt, hj⟩⟩

/-- In Case 1.1 (in particular Case 1.1.3), row $\alpha_0$ ($k = 0$) is right-null (and null)
(`main.tex:1611`). -/
theorem isRightNullRow_zero_of_isCase1_1 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1 K α₀ β₀) : IsRightNullRow K α₀ β₀ 0 := by
  obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp h
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq hr0
  refine ⟨by simpa only [add_zero] using h₀, fun j hgt hj ↦ ?_⟩
  rw [add_zero] at hgt hj
  set n := (j - β₀).toNat
  have hnz : (n : ℤ) = j - β₀ := Int.toNat_of_nonneg (by omega)
  have hmem : a α₀ (β₀ + n) ∈ K := by rwa [show β₀ + (n : ℤ) = j by omega]
  have hn0 : n = 0 := rowSpread_eq_zero_iff.mp hr0 n hmem
  omega

/-- Diagrams 13–16 (`diagram:0116221`–`diagram:0116224`, `main.tex:1492-1573`): in Case 1.1,
every element $a_{\alpha_0 + m, \beta_0 + n} \in K$ ($m, n \in \mathbb{N}$) lies at the
intersection of a diagonal row and a diagonal column of $K$. -/
theorem mem_diagShiftSet_of_mem_of_isCase1_1 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1 K α₀ β₀) {m n : ℕ} (hmn : a (α₀ + m) (β₀ + n) ∈ K) :
    m ∈ diagShiftSet K α₀ β₀ ∧ n ∈ diagShiftSet K α₀ β₀ := by
  obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp h
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq hr0
  simpa only [mem_diagShiftSet_iff] using
    diag_mem_of_corner_mem h₀ hmn (Int.natCast_nonneg m) (Int.natCast_nonneg n)

/-! ### Section 3.5B: Lemmas 3.5 and 3.6 (`main.tex:1684, 1688`) -/

private lemma exists_nat_coords_of_le {α₀ β₀ : ℤ} {x : E} (hl : α₀ ≤ x.left) (hr : β₀ ≤ x.right) :
    ∃ m n : ℕ, x = a (α₀ + m) (β₀ + n) := by
  refine ⟨(x.left - α₀).toNat, (x.right - β₀).toNat, ?_⟩
  ext
  · rw [a_left, Int.toNat_of_nonneg (by omega)]; omega
  · rw [a_right, Int.toNat_of_nonneg (by omega)]; omega

/-- **Lemma 3.5 (`main.tex:1684`)**: in Case 1.1.3, if every diagonal row of $K$ is right-null,
then $K$ is the infinite diagonal subsemiheap determined by `diagShiftSet K α₀ β₀`. -/
theorem lem_all_rightNull_eq_diagSubsemiheap {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1_3 K α₀ β₀)
    (hnull : ∀ k ∈ diagShiftSet K α₀ β₀, IsRightNullRow K α₀ β₀ k) :
    K = diagSubsemiheap α₀ β₀ (Nat.cast '' diagShiftSet K α₀ β₀) ∧
      0 ∈ diagShiftSet K α₀ β₀ ∧ (diagShiftSet K α₀ β₀).Infinite := by
  obtain ⟨h11, hγ⟩ := isCase1_1_3_iff.mp h
  obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp h11
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq hr0
  have h0mem : 0 ∈ diagShiftSet K α₀ β₀ := by
    rw [mem_diagShiftSet_iff]
    simpa only [Nat.cast_zero, add_zero] using h₀
  have hinf : (diagShiftSet K α₀ β₀).Infinite := by
    intro hfin
    obtain ⟨k, hkmem, hkle⟩ := gammaBar_eq_top_iff.mp hγ (hfin.toFinset.sup id + 1)
    have hle : k ≤ hfin.toFinset.sup id :=
      Finset.le_sup (f := id) (hfin.mem_toFinset.mpr (mem_diagShiftSet_iff.mpr hkmem))
    omega
  refine ⟨Subsemiheap.ext_mem fun x ↦ ?_, h0mem, hinf⟩
  rw [mem_diagSubsemiheap_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨k, hk, rfl⟩, hEq⟩ ↦ hEq ▸ (mem_diagShiftSet_iff.mp hk)⟩
  have hbdd := (isQuadrantWithMin_iff.mp hq).1 x.left x.right (by rwa [a_eta])
  obtain ⟨m, n, rfl⟩ := exists_nat_coords_of_le hbdd.1 hbdd.2
  have hm_diag : m ∈ diagShiftSet K α₀ β₀ := (mem_diagShiftSet_of_mem_of_isCase1_1 h11 hx).1
  have hm_null : IsNullRow K α₀ β₀ m := isRightNullRow_iff_isNullRow.mp (hnull m hm_diag)
  have hmnEq : β₀ + (n : ℤ) = β₀ + (m : ℤ) := by
    by_contra hne
    exact hm_null.2 (β₀ + n) hne hx
  exact ⟨(m : ℤ), ⟨m, hm_diag, rfl⟩, by rw [hmnEq]⟩

/-- **Lemma 3.6 (`main.tex:1688`, Part 1)**: every right-null row lies strictly above every
ample row. -/
theorem lem_rightNull_lt_ample {K : Subsemiheap E} {α₀ β₀ k₁ k₂ : ℤ}
    (hnull : IsRightNullRow K α₀ β₀ k₁) (hamp : IsAmpleRow K α₀ β₀ k₂) : k₁ < k₂ := by
  obtain ⟨hd₂, j₂, hgt₂, hj₂⟩ := isAmpleRow_iff_isRightAmpleRow.mp hamp
  by_contra hnot
  push Not at hnot
  rcases eq_or_lt_of_le hnot with rfl | hlt
  · exact hnull.2 j₂ hgt₂ hj₂
  · obtain ⟨j', hj'ge, hj'mem⟩ := unbounded_row_of_two_in_row hd₂ hj₂ hgt₂ (β₀ + k₁)
    have hx₃ := (lem_two_points_ge hj'mem hnull.1 (by omega) hj'ge).2.2.1
    have hgt' : β₀ + k₁ < j' + (α₀ + k₁) - (α₀ + k₂) := by omega
    exact hnull.2 (j' + (α₀ + k₁) - (α₀ + k₂)) hgt' hx₃

/-- **Lemma 3.6 (`main.tex:1688`, Part 2)**: if there is at least one ample row at a
nonnegative diagonal shift, then there are only finitely many right-null rows at nonnegative
diagonal shifts. -/
theorem lem_finite_rightNull_of_exists_ample {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hex : ∃ k : ℕ, IsAmpleRow K α₀ β₀ k) :
    {k : ℕ | IsRightNullRow K α₀ β₀ k}.Finite := by
  rcases hex with ⟨k₂, hk₂⟩
  exact (Set.finite_Iio k₂).subset fun k₁ hk₁ ↦ by
    have hlt : (k₁ : ℤ) < (k₂ : ℤ) := lem_rightNull_lt_ample hk₁ hk₂
    exact Set.mem_Iio.mpr (Int.ofNat_lt.mp hlt)

/-- Existence and exact properties of the first ample row $k_0 > 0$ in Case 1.1.3 whenever at
least one ample row exists. -/
theorem exists_least_ampleRow_of_isCase1_1_3 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1_3 K α₀ β₀) (hex : ∃ k : ℕ, IsAmpleRow K α₀ β₀ k) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ IsAmpleRow K α₀ β₀ k₀ ∧
      (∀ k : ℕ, k < k₀ → k ∈ diagShiftSet K α₀ β₀ → IsNullRow K α₀ β₀ k) ∧
      (∀ k : ℕ, k₀ ≤ k → k ∈ diagShiftSet K α₀ β₀ → IsAmpleRow K α₀ β₀ k) := by
  classical
  obtain ⟨h11, _⟩ := isCase1_1_3_iff.mp h
  set k₀ := Nat.find hex
  have hk₀ : IsAmpleRow K α₀ β₀ k₀ := Nat.find_spec hex
  have hk₀pos : 0 < k₀ := by
    have h0null : IsRightNullRow K α₀ β₀ 0 := isRightNullRow_zero_of_isCase1_1 h11
    have hlt : (0 : ℤ) < (k₀ : ℤ) := lem_rightNull_lt_ample h0null hk₀
    omega
  refine ⟨k₀, hk₀pos, hk₀, fun k hlt hk ↦ ?_, fun k hge hk ↦ ?_⟩
  · have hnot : ¬ IsAmpleRow K α₀ β₀ k := Nat.find_min hex hlt
    exact isRightNullRow_iff_isNullRow.mp
      ((isRightNullRow_iff_not_isAmpleRow (mem_diagShiftSet_iff.mp hk)).mpr hnot)
  · by_contra hnot
    have hnull : IsRightNullRow K α₀ β₀ k :=
      (isRightNullRow_iff_not_isAmpleRow (mem_diagShiftSet_iff.mp hk)).mpr hnot
    have hlt : (k : ℤ) < (k₀ : ℤ) := lem_rightNull_lt_ample hnull hk₀
    omega

/-! ### Section 3.5C: Periodic Structure of Corner-Containing Quadrant Subsemiheaps -/

/-- Any subsemiheap $K \le K_{\alpha_0, \beta_0}$ containing the corner $a_{\alpha_0, \beta_0}$
with minimal positive top-row shift $\sigma > 0$ equals the periodic subsemiheap
$\bigcup_{r \in A} K_{\alpha_0 + r, \beta_0 + r}^\sigma$, where
$A = \{r < \sigma : a_{\alpha_0 + r, \beta_0 + r} \in K\}$. -/
theorem eq_periodicSubsemiheap_of_minRowShift {K : Subsemiheap E} {α₀ β₀ : ℤ} {σ : ℕ}
    (hquad : K ≤ quadrantSubsemiheap α₀ β₀) (h₀ : a α₀ β₀ ∈ K) (hσ : 0 < σ)
    (hrow : a α₀ (β₀ + σ) ∈ K) (hmin : ∀ t : ℕ, 0 < t → t < σ → a α₀ (β₀ + t) ∉ K) :
    K = periodicSubsemiheap α₀ β₀ σ hσ {r : ℕ | r < σ ∧ a (α₀ + r) (β₀ + r) ∈ K}
      (fun _ hr ↦ hr.1) := by
  have hgrid : gridSubsemiheap α₀ β₀ σ hσ ≤ K := grid_subset_of_row_pair hσ h₀ hrow
  have hrow_dvd : ∀ n : ℕ, a α₀ (β₀ + n) ∈ K → σ ∣ n := by
    intro n hn
    by_contra hndvd
    set q := n / σ
    set r := n % σ
    have hrpos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ hndvd (Nat.dvd_of_mod_eq_zero hr0)
    have hrlt : r < σ := Nat.mod_lt n hσ
    have hqle : q * σ ≤ n := Nat.div_mul_le_self n σ
    have hqlez : (q : ℤ) * σ ≤ n := by exact_mod_cast hqle
    have hqadd : q * σ + r = n := by
      have := Nat.div_add_mod n σ
      simpa only [q, r, mul_comm] using this
    have hqmem : a α₀ (β₀ + (q : ℤ) * σ) ∈ K := by
      have hm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, q, rfl⟩)
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hm
    have ht := K.triple_mem hn hqmem h₀
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hrEq : β₀ + α₀ + (β₀ + (n : ℤ)) - (β₀ + (q : ℤ) * σ) - α₀ = β₀ + (r : ℤ) := by
      have hqz : (q : ℤ) * σ + (r : ℤ) = (n : ℤ) := by exact_mod_cast hqadd
      linarith
    rw [hrEq] at ht
    exact hmin r hrpos hrlt ht
  have hmod_eq : ∀ {m n : ℕ}, a (α₀ + m) (β₀ + n) ∈ K → m % σ = n % σ := by
    intro m n hmn
    have hle : n ≤ n * σ := Nat.le_mul_of_pos_right n hσ
    have hlez : (n : ℤ) ≤ (n : ℤ) * σ := by exact_mod_cast hle
    have hrow_n : a α₀ (β₀ + (n : ℤ) * σ) ∈ K := by
      have hm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, n, rfl⟩)
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hm
    have ht := K.triple_mem hrow_n hmn h₀
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hrEq : β₀ + (α₀ + (m : ℤ)) + (β₀ + (n : ℤ) * σ) - (β₀ + (n : ℤ)) - α₀ =
        β₀ + ((n * σ + m - n : ℕ) : ℤ) := by
      have hcast : ((n * σ + m - n : ℕ) : ℤ) = (n : ℤ) * σ + (m : ℤ) - (n : ℤ) := by omega
      linarith
    rw [hrEq] at ht
    have hdvd : σ ∣ (n * σ + m - n) := hrow_dvd (n * σ + m - n) ht
    have hmod0 : (n * σ + m - n) % σ = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hadd : (n * σ + m - n) + n = m + n * σ := by omega
    calc m % σ = (m + n * σ) % σ := (Nat.add_mul_mod_self_right m n σ).symm
      _ = ((n * σ + m - n) + n) % σ := by rw [hadd]
      _ = ((n * σ + m - n) % σ + n % σ) % σ := Nat.add_mod _ _ _
      _ = n % σ := by rw [hmod0, zero_add, Nat.mod_mod]
  have hdiag_mod : ∀ {m : ℕ}, a (α₀ + m) (β₀ + m) ∈ K →
      a (α₀ + (m % σ : ℕ)) (β₀ + (m % σ : ℕ)) ∈ K := by
    intro m hm
    set q := m / σ
    set r := m % σ
    have hqle : q * σ ≤ m := Nat.div_mul_le_self m σ
    have hqlez : (q : ℤ) * σ ≤ m := by exact_mod_cast hqle
    have hqadd : q * σ + r = m := by
      have := Nat.div_add_mod m σ
      simpa only [q, r, mul_comm] using this
    have hcol : a (α₀ + (q : ℤ) * σ) β₀ ∈ K := by
      have hcm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨q, 0, rfl⟩)
      simpa only [Nat.cast_zero, zero_mul, add_zero] using hcm
    have ht := K.triple_mem hm h₀ hcol
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hrEq : β₀ + α₀ + (β₀ + (m : ℤ)) - β₀ - (α₀ + (q : ℤ) * σ) = β₀ + (r : ℤ) := by
      have hqz : (q : ℤ) * σ + (r : ℤ) = (m : ℤ) := by exact_mod_cast hqadd
      linarith
    rw [hrEq] at ht
    exact (diag_mem_of_corner_mem h₀ ht (Int.natCast_nonneg m) (Int.natCast_nonneg r)).2
  have hgrid_shift : ∀ {r : ℕ}, r < σ → a (α₀ + r) (β₀ + r) ∈ K →
      gridSubsemiheap (α₀ + r) (β₀ + r) σ hσ ≤ K := by
    intro r hrlt hrmem
    have hcol1 : a (α₀ + σ) β₀ ∈ K := by
      have hm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨1, 0, rfl⟩)
      simpa only [Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, add_zero] using hm
    have hright := (lem_two_points_ge hrmem hcol1 (by omega) (by omega)).1
    have hrEq : β₀ + (r : ℤ) + (α₀ + (σ : ℤ) - (α₀ + (r : ℤ))) + (β₀ + (r : ℤ) - β₀) =
        β₀ + (r : ℤ) + (σ : ℤ) := by omega
    rw [hrEq] at hright
    exact grid_subset_of_row_pair hσ hrmem hright
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [mem_periodicSubsemiheap_iff]
  constructor
  · intro hx
    have hbdd := mem_quadrantSubsemiheap_iff.mp (hquad hx)
    obtain ⟨m, n, rfl⟩ := exists_nat_coords_of_le hbdd.1 hbdd.2
    have hmeq : m % σ = n % σ := hmod_eq hx
    have hdm : a (α₀ + m) (β₀ + m) ∈ K :=
      (diag_mem_of_corner_mem h₀ hx (Int.natCast_nonneg m) (Int.natCast_nonneg n)).1
    refine ⟨m % σ, ⟨Nat.mod_lt m hσ, hdiag_mod hdm⟩,
      mem_gridSubsemiheap_iff.mpr ⟨m / σ, n / σ, ?_⟩⟩
    have hmdiv : ((m % σ : ℕ) : ℤ) + ((m / σ : ℕ) : ℤ) * σ = m := by
      have := Nat.mod_add_div m σ
      exact_mod_cast (by simpa [mul_comm] using this : m % σ + m / σ * σ = m)
    have hndiv : ((m % σ : ℕ) : ℤ) + ((n / σ : ℕ) : ℤ) * σ = n := by
      have := Nat.mod_add_div n σ
      rw [← hmeq] at this
      exact_mod_cast (by simpa [mul_comm] using this : m % σ + n / σ * σ = n)
    congr 1 <;> linarith
  · rintro ⟨r, ⟨hrlt, hrmem⟩, hxgrid⟩
    exact hgrid_shift hrlt hrmem hxgrid

/-- Special case of `eq_periodicSubsemiheap_of_minRowShift` when no diagonal point lies strictly
between $(\alpha_0, \beta_0)$ and $(\alpha_0 + \sigma, \beta_0 + \sigma)$:
$K = K_{\alpha_0, \beta_0}^\sigma$. -/
theorem eq_gridSubsemiheap_of_minRowShift {K : Subsemiheap E} {α₀ β₀ : ℤ} {σ : ℕ}
    (hquad : K ≤ quadrantSubsemiheap α₀ β₀) (h₀ : a α₀ β₀ ∈ K) (hσ : 0 < σ)
    (hrow : a α₀ (β₀ + σ) ∈ K) (hmin : ∀ t : ℕ, 0 < t → t < σ → a α₀ (β₀ + t) ∉ K)
    (hnoDiag : ∀ r : ℕ, 0 < r → r < σ → a (α₀ + r) (β₀ + r) ∉ K) :
    K = gridSubsemiheap α₀ β₀ σ hσ := by
  rw [eq_periodicSubsemiheap_of_minRowShift hquad h₀ hσ hrow hmin]
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [mem_periodicSubsemiheap_iff]
  constructor
  · rintro ⟨r, ⟨hrlt, hrmem⟩, hx⟩
    have hr0 : r = 0 := by
      by_contra hne
      exact hnoDiag r (Nat.pos_of_ne_zero hne) hrlt hrmem
    subst hr0
    simpa only [Nat.cast_zero, add_zero] using hx
  · intro hx
    exact ⟨0, ⟨hσ, by simpa only [Nat.cast_zero, add_zero] using h₀⟩,
      by simpa only [Nat.cast_zero, add_zero] using hx⟩

/-! ### Section 3.5D: Proposition 3.4 (`prop:1225212`, `eq:0116223` & `eq:0116224`) and Converse -/

/-- Exact structure of a Case 1.1.3 subsemiheap that possesses at least one ample row:
it splits into finitely many diagonal points strictly above the first ample row $k_0 > 0$,
together with `periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA` for the minimal positive
right-shift $\sigma > 0$ on row $\alpha_0 + k_0$. -/
theorem case1_1_3_eq_diagPlusPeriodicSubsemiheap_of_exists_ample {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1_3 K α₀ β₀) (hex : ∃ k : ℕ, IsAmpleRow K α₀ β₀ k) :
    ∃ (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀) (σ : ℕ) (hσ : 0 < σ)
      (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
      0 ∈ S ∧ 0 ∈ A ∧
      S = {s : ℕ | s < k₀ ∧ a (α₀ + s) (β₀ + s) ∈ K} ∧
      A = {r : ℕ | r < σ ∧ a (α₀ + k₀ + r) (β₀ + k₀ + r) ∈ K} ∧
      a (α₀ + k₀) (β₀ + k₀ + σ) ∈ K ∧
      (∀ t : ℕ, 0 < t → t < σ → a (α₀ + k₀) (β₀ + k₀ + t) ∉ K) ∧
      K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA := by
  classical
  obtain ⟨h11, _⟩ := isCase1_1_3_iff.mp h
  obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp h11
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq hr0
  obtain ⟨k₀, hk₀pos, hk₀amp, hlt_null, _⟩ := exists_least_ampleRow_of_isCase1_1_3 h hex
  obtain ⟨hk₀diag, j₁, hj₁gt, hj₁mem⟩ := isAmpleRow_iff_isRightAmpleRow.mp hk₀amp
  have hex_shift : ∃ t : ℕ, 0 < t ∧ a (α₀ + k₀) (β₀ + k₀ + t) ∈ K := by
    refine ⟨(j₁ - (β₀ + k₀)).toNat, by omega, ?_⟩
    have hEq : β₀ + (k₀ : ℤ) + ((j₁ - (β₀ + k₀)).toNat : ℤ) = j₁ := by
      have : ((j₁ - (β₀ + k₀)).toNat : ℤ) = j₁ - (β₀ + k₀) := Int.toNat_of_nonneg (by omega)
      omega
    rwa [hEq]
  set σ := Nat.find hex_shift
  have hσspec : 0 < σ ∧ a (α₀ + k₀) (β₀ + k₀ + σ) ∈ K := Nat.find_spec hex_shift
  have hσ : 0 < σ := hσspec.1
  have hσmem : a (α₀ + k₀) (β₀ + k₀ + σ) ∈ K := hσspec.2
  have hσmin : ∀ t : ℕ, 0 < t → t < σ → a (α₀ + k₀) (β₀ + k₀ + t) ∉ K := fun t htpos htlt hmem ↦
    Nat.find_min hex_shift htlt ⟨htpos, hmem⟩
  let S : Set ℕ := {s : ℕ | s < k₀ ∧ a (α₀ + s) (β₀ + s) ∈ K}
  have hS : ∀ s ∈ S, s < k₀ := fun _ hs ↦ hs.1
  let A : Set ℕ := {r : ℕ | r < σ ∧ a (α₀ + k₀ + r) (β₀ + k₀ + r) ∈ K}
  have hA : ∀ r ∈ A, r < σ := fun _ hr ↦ hr.1
  let K' := quadrantCut K (α₀ + k₀) (β₀ + k₀)
  have hK'quad : K' ≤ quadrantSubsemiheap (α₀ + k₀) (β₀ + k₀) := fun _ hx ↦
    mem_quadrantSubsemiheap_iff.mpr (mem_quadrantCut_iff.mp hx).2
  have hK'0 : a (α₀ + k₀) (β₀ + k₀) ∈ K' := mem_quadrantCut_iff.mpr ⟨hk₀diag, le_rfl, le_rfl⟩
  have hK'row : a (α₀ + k₀) (β₀ + k₀ + σ) ∈ K' :=
    mem_quadrantCut_iff.mpr ⟨hσmem, le_rfl, by rw [a_right]; omega⟩
  have hK'min : ∀ t : ℕ, 0 < t → t < σ → a (α₀ + k₀) (β₀ + k₀ + t) ∉ K' := fun t htp htl hm ↦
    hσmin t htp htl (mem_quadrantCut_iff.mp hm).1
  have hAeq : {r : ℕ | r < σ ∧ a (α₀ + k₀ + r) (β₀ + k₀ + r) ∈ K'} = A := by
    ext r
    simp only [Set.mem_ofPred_eq, K', mem_quadrantCut_iff, a_left, a_right, A]
    exact ⟨fun ⟨hlt, hm, _, _⟩ ↦ ⟨hlt, hm⟩, fun ⟨hlt, hm⟩ ↦ ⟨hlt, hm, by omega, by omega⟩⟩
  have hK'eq : K' = periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA := by
    have hper := eq_periodicSubsemiheap_of_minRowShift hK'quad hK'0 hσ hK'row hK'min
    refine Subsemiheap.ext_mem fun x ↦ ?_
    rw [hper, mem_periodicSubsemiheap_iff, mem_periodicSubsemiheap_iff]
    refine exists_congr fun r ↦ and_congr_left fun _ ↦ ?_
    exact Set.ext_iff.mp hAeq r
  refine ⟨k₀, hk₀pos, S, hS, σ, hσ, A, hA,
    ⟨hk₀pos, by simpa only [Nat.cast_zero, add_zero] using h₀⟩,
    ⟨hσ, by simpa only [Nat.cast_zero, add_zero] using hk₀diag⟩,
    rfl, rfl, hσmem, hσmin, Subsemiheap.ext_mem fun x ↦ ?_⟩
  rw [mem_diagPlusPeriodicSubsemiheap_iff, ← hK'eq]
  constructor
  · intro hx
    have hbdd := (isQuadrantWithMin_iff.mp hq).1 x.left x.right (by rwa [a_eta])
    obtain ⟨m, n, rfl⟩ := exists_nat_coords_of_le hbdd.1 hbdd.2
    obtain ⟨hm_diag, hn_diag⟩ := mem_diagShiftSet_of_mem_of_isCase1_1 h11 hx
    by_cases hmk : m < k₀
    · have hm_null : IsNullRow K α₀ β₀ m := hlt_null m hmk hm_diag
      have hEqmn : β₀ + (n : ℤ) = β₀ + (m : ℤ) := by
        by_contra hne; exact hm_null.2 (β₀ + n) hne hx
      exact Or.inl ⟨m, ⟨hmk, mem_diagShiftSet_iff.mp hm_diag⟩, by rw [hEqmn]⟩
    · by_cases hnk : n < k₀
      · exfalso
        have hlt_nm : n < m := by omega
        have hn_null : IsNullRow K α₀ β₀ n := hlt_null n hnk hn_diag
        have hx₁ := (lem_two_points_le (mem_diagShiftSet_iff.mp hn_diag) hx (by omega) le_rfl).1
        have hl : α₀ + (n : ℤ) + (β₀ + (n : ℤ)) - (β₀ + (n : ℤ)) = α₀ + (n : ℤ) := by omega
        have hr : β₀ + (n : ℤ) + (α₀ + (m : ℤ)) - (α₀ + (n : ℤ)) = β₀ + (m : ℤ) := by omega
        rw [hl, hr] at hx₁
        exact hn_null.2 (β₀ + m) (by omega) hx₁
      · exact Or.inr (mem_quadrantCut_iff.mpr ⟨hx, by rw [a_left]; omega, by rw [a_right]; omega⟩)
  · rintro (⟨s, ⟨_, hsmem⟩, rfl⟩ | hxK')
    · exact hsmem
    · exact (mem_quadrantCut_iff.mp hxK').1

/-- **Proposition 3.4 (`prop:1225212`, headline bundled form)**: every Case 1.1.3 subsemiheap $K$
is either an infinite diagonal subsemiheap `diagSubsemiheap α₀ β₀ (Nat.cast '' S)` ($0 \in S$,
$S$ infinite) or a diagonal-plus-periodic subsemiheap
`diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA` ($k_0 > 0$, $0 \in S$, $\sigma > 0$,
$0 \in A$). -/
theorem prop_case1_1_3 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase1_1_3 K α₀ β₀) :
    (∃ S : Set ℕ, 0 ∈ S ∧ S.Infinite ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' S)) ∨
    (∃ (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀) (σ : ℕ) (hσ : 0 < σ)
        (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
      0 ∈ S ∧ 0 ∈ A ∧ K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) := by
  by_cases hex : ∃ k : ℕ, IsAmpleRow K α₀ β₀ k
  · obtain ⟨k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, _, _, _, _, hKeq⟩ :=
      case1_1_3_eq_diagPlusPeriodicSubsemiheap_of_exists_ample h hex
    exact Or.inr ⟨k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hKeq⟩
  · push Not at hex
    have hnull : ∀ k ∈ diagShiftSet K α₀ β₀, IsRightNullRow K α₀ β₀ k := fun k hk ↦
      (isRightNullRow_iff_not_isAmpleRow (mem_diagShiftSet_iff.mp hk)).mpr (hex k)
    obtain ⟨hKeq, h0mem, hinf⟩ := lem_all_rightNull_eq_diagSubsemiheap h hnull
    exact Or.inl ⟨diagShiftSet K α₀ β₀, h0mem, hinf, hKeq⟩

/-- **Proposition 3.4 (`prop:1225212`, three-way form explicitly separating `eq:0116223` and
`eq:0116224`)**: every Case 1.1.3 subsemiheap is either (1) an infinite diagonal subsemiheap,
(2) a diagonal-plus-grid subsemiheap (`eq:0116223`, `diagPlusGridSubsemiheap`), or
(3) a proper multi-component diagonal-plus-periodic subsemiheap (`eq:0116224`, with
$\exists r \in A, 0 < r$). -/
theorem prop_case1_1_3_three_way {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase1_1_3 K α₀ β₀) :
    (∃ S : Set ℕ, 0 ∈ S ∧ S.Infinite ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' S)) ∨
    (∃ (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀) (σ : ℕ) (hσ : 0 < σ),
      0 ∈ S ∧ K = diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ) ∨
    (∃ (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀) (σ : ℕ) (hσ : 0 < σ)
        (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
      0 ∈ S ∧ 0 ∈ A ∧ (∃ r ∈ A, 0 < r) ∧
        K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) := by
  rcases prop_case1_1_3 h with hdiag | ⟨k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hKeq⟩
  · exact Or.inl hdiag
  · by_cases hpos : ∃ r ∈ A, 0 < r
    · exact Or.inr (Or.inr ⟨k₀, hk₀, S, hS, σ, hσ, A, hA, h0S, h0A, hpos, hKeq⟩)
    · push Not at hpos
      refine Or.inr (Or.inl ⟨k₀, hk₀, S, hS, σ, hσ, h0S, ?_⟩)
      rw [hKeq]
      refine Subsemiheap.ext_mem fun x ↦ ?_
      rw [mem_diagPlusPeriodicSubsemiheap_iff, mem_diagPlusGridSubsemiheap_iff,
        mem_periodicSubsemiheap_iff]
      refine or_congr_right
        ⟨?_, fun hx ↦ ⟨0, h0A, by simpa only [Nat.cast_zero, add_zero] using hx⟩⟩
      rintro ⟨r, hrA, hx⟩
      have hr0 : r = 0 := Nat.eq_zero_of_le_zero (hpos r hrA)
      subst hr0
      simpa only [Nat.cast_zero, add_zero] using hx

/-- **Proposition 3.4 (`prop:1225212`, `eq:0116223`, `eq:0116224`, exact sequence form,
`main.tex:1448-1463`)**: there is a strictly increasing sequence $1 \le k_0 < k_1 < \cdots$
enumerating the positive diagonal shifts of $K$ such that either
- $K = \{a_{\alpha_0, \beta_0}\} \cup \{a_{\alpha_0 + k_n, \beta_0 + k_n} : n \in \mathbb{N}\}$, or
- there exist $\ell_0 < j$ (with $\sigma = k_j - k_{\ell_0} > 0$ and no
  $a_{\alpha_0 + k_{\ell_0}, \beta_0 + k_p} \in K$ for $p < j$, $p \ne \ell_0$) such that either
  `eq:0116223` (single grid $K_{\alpha_0 + k_{\ell_0}, \beta_0 + k_{\ell_0}}^\sigma$) or
  `eq:0116224` ($\bigcup_{i = \ell_0}^j K_{\alpha_0 + k_i, \beta_0 + k_i}^\sigma$) holds. -/
theorem prop_case1_1_3_seq {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase1_1_3 K α₀ β₀) :
    ∃ k : ℕ → ℕ,
      StrictMono k ∧
      (∀ n : ℕ, 1 ≤ k n) ∧
      (∀ m : ℕ, a (α₀ + m) (β₀ + m) ∈ K ↔ m = 0 ∨ ∃ n : ℕ, m = k n) ∧
      ((K : Set E) = {a α₀ β₀} ∪ {x : E | ∃ n : ℕ, x = a (α₀ + k n) (β₀ + k n)} ∨
        ∃ (ℓ₀ j : ℕ) (_ : ℓ₀ < j) (hσ : 0 < k j - k ℓ₀),
          (∀ p : ℕ, p < j → p ≠ ℓ₀ → a (α₀ + k ℓ₀) (β₀ + k p) ∉ K) ∧
          ((K : Set E) = {a α₀ β₀} ∪
              {x : E | ∃ i : ℕ, i < ℓ₀ ∧ x = a (α₀ + k i) (β₀ + k i)} ∪
              (gridSubsemiheap (α₀ + k ℓ₀) (β₀ + k ℓ₀) (k j - k ℓ₀) hσ : Set E) ∨
           (K : Set E) = {a α₀ β₀} ∪
              {x : E | ∃ i : ℕ, i < ℓ₀ ∧ x = a (α₀ + k i) (β₀ + k i)} ∪
              ⋃ i ∈ Set.Icc ℓ₀ j,
                (gridSubsemiheap (α₀ + k i) (β₀ + k i) (k j - k ℓ₀) hσ : Set E))) := by
  classical
  obtain ⟨h11, hγ⟩ := isCase1_1_3_iff.mp h
  obtain ⟨hq, hr0, _⟩ := isCase1_1_iff.mp h11
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq hr0
  let P : ℕ → Prop := fun m ↦ 0 < m ∧ a (α₀ + m) (β₀ + m) ∈ K
  have hPinf : {m : ℕ | P m}.Infinite := by
    intro hfin
    obtain ⟨m, hm, hmge⟩ := gammaBar_eq_top_iff.mp hγ (hfin.toFinset.sup id + 1)
    have hPm : P m := ⟨by omega, hm⟩
    have hle : m ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hPm)
    omega
  let k : ℕ → ℕ := Nat.nth P
  have hk_mono : StrictMono k := Nat.nth_strictMono hPinf
  have hk_mem : ∀ n : ℕ, P (k n) := fun n ↦ Nat.nth_mem_of_infinite hPinf n
  have hk_range : ∀ m : ℕ, P m ↔ ∃ n : ℕ, k n = m := fun m ↦ by
    have hrg := Nat.range_nth_of_infinite hPinf
    simpa only [Set.mem_range, Set.mem_ofPred_eq] using (Set.ext_iff.mp hrg m).symm
  have hdiag_iff : ∀ m : ℕ, a (α₀ + m) (β₀ + m) ∈ K ↔ m = 0 ∨ ∃ n : ℕ, m = k n := by
    intro m
    constructor
    · intro hm
      by_cases hm0 : m = 0
      · exact Or.inl hm0
      · obtain ⟨n, hn⟩ := (hk_range m).mp ⟨Nat.pos_of_ne_zero hm0, hm⟩
        exact Or.inr ⟨n, hn.symm⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · simpa only [Nat.cast_zero, add_zero] using h₀
      · exact (hk_mem n).2
  refine ⟨k, hk_mono, fun n ↦ (hk_mem n).1, hdiag_iff, ?_⟩
  by_cases hex : ∃ m : ℕ, IsAmpleRow K α₀ β₀ m
  · obtain ⟨k₀, hk₀pos, S, hS, σ, hσ, A, hA, h0S, h0A, hSeq, hAeq, hσmem, hσmin, hKeq⟩ :=
      case1_1_3_eq_diagPlusPeriodicSubsemiheap_of_exists_ample h hex
    have hk₀diag : a (α₀ + k₀) (β₀ + k₀) ∈ K := by
      have hm : a (α₀ + k₀) (β₀ + k₀) ∈
          diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA :=
        mem_diagPlusPeriodicSubsemiheap_iff.mpr (Or.inr (mem_periodicSubsemiheap_iff.mpr
          ⟨0, h0A, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩⟩))
      rwa [← hKeq] at hm
    obtain ⟨ℓ₀, hℓ₀eq⟩ := (hk_range k₀).mp ⟨hk₀pos, hk₀diag⟩
    have hdiag_σ : a (α₀ + (k₀ + σ : ℕ)) (β₀ + (k₀ + σ : ℕ)) ∈ K :=
      mem_diagShiftSet_iff.mp (mem_diagShiftSet_of_mem_of_isCase1_1 h11 (m := k₀) (n := k₀ + σ)
        (by push_cast; rwa [← add_assoc])).2
    obtain ⟨j, hjeq⟩ := (hk_range (k₀ + σ)).mp ⟨by omega, hdiag_σ⟩
    have hℓj : ℓ₀ < j := hk_mono.lt_iff_lt.mp (by omega)
    have hσeq : k j - k ℓ₀ = σ := by omega
    have hσ' : 0 < k j - k ℓ₀ := by omega
    have hno_p : ∀ p : ℕ, p < j → p ≠ ℓ₀ → a (α₀ + k ℓ₀) (β₀ + k p) ∉ K := by
      intro p hpj hpne hmem
      rcases lt_or_gt_of_ne hpne with hlt | hgt
      · have hkplt : k p < k₀ := by rw [← hℓ₀eq]; exact hk_mono hlt
        rw [hKeq, mem_diagPlusPeriodicSubsemiheap_iff] at hmem
        rcases hmem with ⟨s, hsS, hEq⟩ | hper
        · rw [a_inj] at hEq
          have : s < k₀ := hS s hsS
          omega
        · rw [mem_periodicSubsemiheap_iff] at hper
          rcases hper with ⟨r, _, hxgrid⟩
          rcases mem_gridSubsemiheap_iff.mp hxgrid with ⟨ℓ, m, hEq⟩
          rw [a_inj] at hEq
          have : (0 : ℤ) ≤ (m : ℤ) * σ := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
          omega
      · have hlt1 : k ℓ₀ < k p := hk_mono hgt
        have hlt2 : k p < k j := hk_mono hpj
        have htpos : 0 < k p - k ℓ₀ := by omega
        have htlt : k p - k ℓ₀ < σ := by omega
        have hmem' : a (α₀ + k₀) (β₀ + k₀ + ((k p - k ℓ₀ : ℕ) : ℤ)) ∈ K := by
          rw [← hℓ₀eq]
          rwa [show β₀ + (k ℓ₀ : ℤ) + ((k p - k ℓ₀ : ℕ) : ℤ) = β₀ + (k p : ℤ) by omega]
        exact hσmin (k p - k ℓ₀) htpos htlt hmem'
    have hprefix : ∀ x : E, (∃ s ∈ S, x = a (α₀ + s) (β₀ + s)) ↔
        x ∈ ({a α₀ β₀} ∪ {x : E | ∃ i : ℕ, i < ℓ₀ ∧ x = a (α₀ + k i) (β₀ + k i)}) := by
      intro x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, hSeq]
      constructor
      · rintro ⟨s, ⟨hslt, hsmem⟩, rfl⟩
        by_cases hs0 : s = 0
        · exact Or.inl (by subst hs0; simp only [Nat.cast_zero, add_zero])
        · obtain ⟨i, hieq⟩ := (hk_range s).mp ⟨Nat.pos_of_ne_zero hs0, hsmem⟩
          exact Or.inr ⟨i, hk_mono.lt_iff_lt.mp (by omega), by rw [hieq]⟩
      · rintro (rfl | ⟨i, hilt, rfl⟩)
        · exact ⟨0, ⟨hk₀pos, by simpa only [Nat.cast_zero, add_zero] using h₀⟩, by simp⟩
        · exact ⟨k i, ⟨by rw [← hℓ₀eq]; exact hk_mono hilt, (hk_mem i).2⟩, rfl⟩
    have htail : ∀ x : E,
        x ∈ periodicSubsemiheap (α₀ + k₀) (β₀ + k₀) σ hσ A hA ↔
        x ∈ ⋃ i ∈ Set.Icc ℓ₀ j,
          (gridSubsemiheap (α₀ + k i) (β₀ + k i) (k j - k ℓ₀) hσ' : Set E) := by
      intro x
      simp only [mem_periodicSubsemiheap_iff, Set.mem_iUnion, Set.mem_Icc, exists_prop,
        SetLike.mem_coe, mem_gridSubsemiheap_iff, hAeq, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, ⟨hrlt, hrmem⟩, ℓ, m, rfl⟩
        have hdiag_r : a (α₀ + (k₀ + r : ℕ)) (β₀ + (k₀ + r : ℕ)) ∈ K := by
          push_cast; rwa [← add_assoc, ← add_assoc]
        obtain ⟨i, hieq⟩ := (hk_range (k₀ + r)).mp ⟨by omega, hdiag_r⟩
        refine ⟨i, ⟨hk_mono.le_iff_le.mp (by omega), hk_mono.le_iff_le.mp (by omega)⟩, ℓ, m, ?_⟩
        rw [hσeq, hieq]; push_cast; congr 1 <;> ring
      · rintro ⟨i, ⟨hℓi, hij⟩, ℓ, m, rfl⟩
        rcases eq_or_lt_of_le hij with rfl | hltij
        · refine ⟨0, ⟨hσ, by simpa only [Nat.cast_zero, add_zero] using hk₀diag⟩, ℓ + 1, m + 1, ?_⟩
          rw [hσeq, hjeq]; push_cast; congr 1 <;> ring
        · set r := k i - k ℓ₀
          have hrlt : r < σ := by
            have := hk_mono hltij; omega
          have hki : k₀ + r = k i := by
            have := hk_mono.monotone hℓi; omega
          have hrmem : a (α₀ + k₀ + r) (β₀ + k₀ + r) ∈ K := by
            have := (hk_mem i).2
            rwa [show α₀ + (k₀ : ℤ) + (r : ℤ) = α₀ + (k i : ℤ) by omega,
                 show β₀ + (k₀ : ℤ) + (r : ℤ) = β₀ + (k i : ℤ) by omega]
          refine ⟨r, ⟨hrlt, hrmem⟩, ℓ, m, ?_⟩
          rw [hσeq]; congr 1 <;> omega
    refine Or.inr ⟨ℓ₀, j, hℓj, hσ', hno_p, ?_⟩
    by_cases hsingle : j = ℓ₀ + 1
    · refine Or.inl (Set.ext fun x ↦ ?_)
      rw [SetLike.mem_coe, hKeq, mem_diagPlusPeriodicSubsemiheap_iff, hprefix, htail]
      simp only [Set.mem_union, SetLike.mem_coe, Set.mem_iUnion, Set.mem_Icc, exists_prop]
      refine or_congr_right ⟨?_, fun hx ↦ ⟨ℓ₀, ⟨le_rfl, le_of_lt hℓj⟩, hx⟩⟩
      rintro ⟨i, ⟨hℓi, hij⟩, hx⟩
      rcases (show i = ℓ₀ ∨ i = j by omega) with rfl | rfl
      · exact hx
      · rw [mem_gridSubsemiheap_iff] at hx ⊢
        rcases hx with ⟨ℓ, m, rfl⟩
        refine ⟨ℓ + 1, m + 1, ?_⟩
        rw [hσeq, hjeq, hℓ₀eq]; push_cast; congr 1 <;> ring
    · refine Or.inr (Set.ext fun x ↦ ?_)
      rw [SetLike.mem_coe, hKeq, mem_diagPlusPeriodicSubsemiheap_iff, hprefix, htail]
      rfl
  · push Not at hex
    have hnull : ∀ m ∈ diagShiftSet K α₀ β₀, IsRightNullRow K α₀ β₀ m := fun m hm ↦
      (isRightNullRow_iff_not_isAmpleRow (mem_diagShiftSet_iff.mp hm)).mpr (hex m)
    obtain ⟨hKeq, _, _⟩ := lem_all_rightNull_eq_diagSubsemiheap h hnull
    refine Or.inl (Set.ext fun x ↦ ?_)
    rw [SetLike.mem_coe, hKeq, mem_diagSubsemiheap_iff]
    simp only [Set.mem_image, mem_diagShiftSet_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      rcases (hdiag_iff m).mp hm with rfl | ⟨n, rfl⟩
      · exact Or.inl (by simp only [Nat.cast_zero, add_zero])
      · exact Or.inr ⟨n, rfl⟩
    · rintro (rfl | ⟨n, rfl⟩)
      · exact ⟨(0 : ℤ), ⟨0, by simpa only [Nat.cast_zero, add_zero] using h₀, rfl⟩, by simp⟩
      · exact ⟨(k n : ℤ), ⟨k n, (hk_mem n).2, rfl⟩, rfl⟩

/-- Converse (1) for Proposition 3.4: every infinite diagonal subsemiheap containing $0$ lies in
Case 1.1.3. -/
theorem isCase1_1_3_diagSubsemiheap (α₀ β₀ : ℤ) {S : Set ℕ} (h0 : 0 ∈ S) (hinf : S.Infinite) :
    IsCase1_1_3 (diagSubsemiheap α₀ β₀ (Nat.cast '' S)) α₀ β₀ := by
  have hmem : ∀ i j : ℤ, a i j ∈ diagSubsemiheap α₀ β₀ (Nat.cast '' S) ↔
      ∃ k ∈ S, i = α₀ + k ∧ j = β₀ + k := fun _ _ ↦ by
    simp only [mem_diagSubsemiheap_iff, Set.mem_image, a_inj]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h1, h2⟩ ↦ ⟨k, hk, h1, h2⟩,
      fun ⟨k, hk, h1, h2⟩ ↦ ⟨(k : ℤ), ⟨k, hk, rfl⟩, h1, h2⟩⟩
  have h₀ : a α₀ β₀ ∈ diagSubsemiheap α₀ β₀ (Nat.cast '' S) :=
    (hmem α₀ β₀).mpr ⟨0, h0, by simp, by simp⟩
  rw [isCase1_1_3_iff, isCase1_1_iff, isQuadrantWithMin_iff]
  refine ⟨⟨⟨fun i j hij ↦ by obtain ⟨k, _, rfl, rfl⟩ := (hmem i j).mp hij; omega,
    ⟨β₀, h₀⟩, ⟨α₀, h₀⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [rowSpread_eq_zero_iff]; intro n hn; obtain ⟨k, _, h1, h2⟩ := (hmem _ _).mp hn; omega
  · rw [colSpread_eq_zero_iff]; intro m hm; obtain ⟨k, _, h1, h2⟩ := (hmem _ _).mp hm; omega
  · rw [gammaBar_eq_top_iff]
    intro M
    by_contra hno
    push Not at hno
    apply hinf
    exact (Set.finite_Iio M).subset fun k hk ↦ hno k ((hmem _ _).mpr ⟨k, hk, rfl, rfl⟩)

/-- Converse (2) for Proposition 3.4: every diagonal-plus-periodic subsemiheap with $k_0 > 0$,
$0 \in S$, $\sigma > 0$, and $0 \in A$ lies in Case 1.1.3. -/
theorem isCase1_1_3_diagPlusPeriodicSubsemiheap (α₀ β₀ : ℤ) {k₀ : ℕ} (hk₀ : 0 < k₀)
    {S : Set ℕ} (hS : ∀ s ∈ S, s < k₀) (h0S : 0 ∈ S)
    {σ : ℕ} (hσ : 0 < σ) {A : Set ℕ} (hA : ∀ r ∈ A, r < σ) (h0A : 0 ∈ A) :
    IsCase1_1_3 (diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) α₀ β₀ := by
  let K := diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA
  have h₀ : a α₀ β₀ ∈ K := mem_diagPlusPeriodicSubsemiheap_iff.mpr
    (Or.inl ⟨0, h0S, by simp only [Nat.cast_zero, add_zero]⟩)
  rw [isCase1_1_3_iff, isCase1_1_iff, isQuadrantWithMin_iff]
  refine ⟨⟨⟨fun i j hij ↦ ?_, ⟨β₀, h₀⟩, ⟨α₀, h₀⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [mem_diagPlusPeriodicSubsemiheap_iff] at hij
    rcases hij with ⟨s, _, hEq⟩ | hper
    · rw [a_inj] at hEq; omega
    · rw [mem_periodicSubsemiheap_iff] at hper
      rcases hper with ⟨r, _, hxgrid⟩
      rcases mem_gridSubsemiheap_iff.mp hxgrid with ⟨ℓ, m, hEq⟩
      rw [a_inj] at hEq
      have hℓ : (0 : ℤ) ≤ (ℓ : ℤ) * σ := mul_nonneg (Int.natCast_nonneg ℓ) (Int.natCast_nonneg σ)
      have hm : (0 : ℤ) ≤ (m : ℤ) * σ := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
      omega
  · rw [rowSpread_eq_zero_iff]
    intro n hn
    rw [mem_diagPlusPeriodicSubsemiheap_iff] at hn
    rcases hn with ⟨s, _, hEq⟩ | hper
    · rw [a_inj] at hEq; omega
    · rw [mem_periodicSubsemiheap_iff] at hper
      rcases hper with ⟨r, _, hxgrid⟩
      rcases mem_gridSubsemiheap_iff.mp hxgrid with ⟨ℓ, m, hEq⟩
      rw [a_inj] at hEq
      have hℓ : (0 : ℤ) ≤ (ℓ : ℤ) * σ := mul_nonneg (Int.natCast_nonneg ℓ) (Int.natCast_nonneg σ)
      omega
  · rw [colSpread_eq_zero_iff]
    intro m hm
    rw [mem_diagPlusPeriodicSubsemiheap_iff] at hm
    rcases hm with ⟨s, _, hEq⟩ | hper
    · rw [a_inj] at hEq; omega
    · rw [mem_periodicSubsemiheap_iff] at hper
      rcases hper with ⟨r, _, hxgrid⟩
      rcases mem_gridSubsemiheap_iff.mp hxgrid with ⟨ℓ, m', hEq⟩
      rw [a_inj] at hEq
      have hm' : (0 : ℤ) ≤ (m' : ℤ) * σ := mul_nonneg (Int.natCast_nonneg m') (Int.natCast_nonneg σ)
      omega
  · rw [gammaBar_eq_top_iff]
    intro M
    refine ⟨k₀ + M * σ, ?_, ?_⟩
    · rw [mem_diagPlusPeriodicSubsemiheap_iff]
      refine Or.inr (mem_periodicSubsemiheap_iff.mpr
        ⟨0, h0A, mem_gridSubsemiheap_iff.mpr ⟨M, M, ?_⟩⟩)
      push_cast; congr 1 <;> ring
    · have : M ≤ M * σ := Nat.le_mul_of_pos_right M hσ
      omega

/-- Converse (3) for Proposition 3.4: every diagonal-plus-grid subsemiheap with $k_0 > 0$,
$0 \in S$, and $\sigma > 0$ lies in Case 1.1.3. -/
theorem isCase1_1_3_diagPlusGridSubsemiheap (α₀ β₀ : ℤ) {k₀ : ℕ} (hk₀ : 0 < k₀)
    {S : Set ℕ} (hS : ∀ s ∈ S, s < k₀) (h0S : 0 ∈ S) {σ : ℕ} (hσ : 0 < σ) :
    IsCase1_1_3 (diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ) α₀ β₀ := by
  have hA : ∀ r ∈ ({0} : Set ℕ), r < σ := fun _ hr ↦ by
    simpa only [Set.mem_singleton_iff] using hr ▸ hσ
  have hEq : diagPlusGridSubsemiheap α₀ β₀ k₀ S hS σ hσ =
      diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ {0} hA :=
    Subsemiheap.ext_mem fun x ↦ by
      simp only [mem_diagPlusGridSubsemiheap_iff, mem_diagPlusPeriodicSubsemiheap_iff,
        mem_periodicSubsemiheap_iff, Set.mem_singleton_iff, exists_eq_left, Nat.cast_zero, add_zero]
  rw [hEq]
  exact isCase1_1_3_diagPlusPeriodicSubsemiheap α₀ β₀ hk₀ hS h0S hσ hA (Set.mem_singleton 0)

/-- Full if-and-only-if characterization of Case 1.1.3 (`prop:1225212`). -/
theorem isCase1_1_3_iff_diag_or_periodic {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_1_3 K α₀ β₀ ↔
      (∃ S : Set ℕ, 0 ∈ S ∧ S.Infinite ∧ K = diagSubsemiheap α₀ β₀ (Nat.cast '' S)) ∨
      (∃ (k₀ : ℕ) (_ : 0 < k₀) (S : Set ℕ) (hS : ∀ s ∈ S, s < k₀) (σ : ℕ) (hσ : 0 < σ)
          (A : Set ℕ) (hA : ∀ r ∈ A, r < σ),
        0 ∈ S ∧ 0 ∈ A ∧ K = diagPlusPeriodicSubsemiheap α₀ β₀ k₀ S hS σ hσ A hA) :=
  ⟨prop_case1_1_3, fun h ↦ h.elim
    (fun ⟨_, h0, hinf, hK⟩ ↦ hK ▸ isCase1_1_3_diagSubsemiheap α₀ β₀ h0 hinf)
    (fun ⟨_, hk₀, _, hS, _, hσ, _, hA, h0S, h0A, hK⟩ ↦
      hK ▸ isCase1_1_3_diagPlusPeriodicSubsemiheap α₀ β₀ hk₀ hS h0S hσ hA h0A)⟩

end Papers.arxiv_2203_06564

end
