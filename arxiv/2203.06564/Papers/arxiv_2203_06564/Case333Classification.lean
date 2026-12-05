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

public import Papers.arxiv_2203_06564.SubcaseElimination

/-!
# Section 3 (Part 3): Case 3.3.3 Classification (Lemma 3.14 – Proposition 3.18)

Formalizes the complete classification of Case 3.3.3 subsemiheaps of the extended bicyclic
semigroup $E$ from Section 3 of Robert Pluta and Bernard Russo, *"Ternary rings of operators
arising from inverse semigroups"* (`arXiv:2203.06564`, `main.tex:2108-2820`):

1. **Symmetry helpers**: star-duality invariance of Cases (12) and (13) and translation invariance
   of Cases (1), (12), and (13).
2. **Case (12) structure — Lemma 3.14 (`lem:1201211`, `main.tex:2108-2266`)**: all seven parts
   `(a)`–`(g)` (`lem_case3_3_3_12_a`–`lem_case3_3_3_12_g` and bundled `lem_case3_3_3_12`).
3. **Case (12) classification — Proposition 3.15 (`prop:1213211`, `main.tex:2282-2309`) &
   Erratum 6**:
   - `prop315_missing_corner_and_shift_counterexample`: refutes the literal formula
     $K = \bigcup_{i=0}^n K_{q_i, q_i}^p$ ($q_0 = q \ge 1$), which omits both the corner grid
     $K_{\alpha_0, \beta_0}^p$ ($q = 0$) and the $(\alpha_0, \beta_0)$ base shift.
   - `prop_case3_3_3_12` and `prop_case3_3_3_12_eq_sup_iSup`: repaired classification
     $K = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$ with $p = \mathrm{minRowShift}$,
     $A = \{k < p : a_{\alpha_0 + k, \beta_0 + k} \in K\}$, $0 \in A$, and $q \in A$.
4. **Case (13) classification — Proposition 3.16 (`prop:1211211`, `main.tex:2359-2518`)**:
   `prop_case3_3_3_13` proving $K = K_{\alpha_0, \beta_0}^p$.
5. **Elimination of Cases (1) and (2) — Lemma 3.17 (`lem:1230211`, `main.tex:2732-2803`)**:
   `not_isCase3_3_3_1` (via the quadrant cuts $K \cap K_{r, 0}$ and $K \cap K_{0, p}$ and
   comparison on $K_{r, p}$) and `not_isCase3_3_3_2` (by star-duality).
6. **Complete Case 3.3.3 classification — Proposition 3.18 (`prop:0102221`, `main.tex:2806-2820`)**:
   `prop_case3_3_3`, `mem_corner_of_isCase3_3_3`, `isCase3_3_3_periodicSubsemiheap`, and the
   unified biconditional `isCase3_3_3_iff_periodicSubsemiheap`.

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 3):
  - Lemma 3.14 (`lem:1201211`, `main.tex:2108-2266`): `lem_case3_3_3_12_a`–`lem_case3_3_3_12_g`,
    `lem_case3_3_3_12`.
  - Proposition 3.15 (`prop:1213211`, `main.tex:2282-2309`):
    `prop315_missing_corner_and_shift_counterexample`, `prop_case3_3_3_12`,
    `prop_case3_3_3_12_eq_sup_iSup`.
  - Proposition 3.16 (`prop:1211211`, `main.tex:2359-2518`): `prop_case3_3_3_13`.
  - Lemma 3.17 (`lem:1230211`, `main.tex:2732-2803`): `not_isCase3_3_3_1`, `not_isCase3_3_3_2`.
  - Proposition 3.18 (`prop:0102221`, `main.tex:2806-2820`): `prop_case3_3_3`,
    `mem_corner_of_isCase3_3_3`, `isCase3_3_3_periodicSubsemiheap`,
    `isCase3_3_3_iff_periodicSubsemiheap`.

## Formalization Notes

- Proposition 3.15 (`prop:1213211`, `main.tex:2289`) and Proposition 3.18 (`prop:0102221`,
  `main.tex:2810`): the printed union $\bigcup_{i=0}^n K_{q_i, q_i}^p$ with $q = q_0 < \dots < q_n
  < p$ omits both the base grid $K_{\alpha_0, \beta_0}^p$ (corresponding to $q = 0$) and the
  translation shift $(\alpha_0, \beta_0)$. Witnessed by
  `prop315_missing_corner_and_shift_counterexample` and repaired in `prop_case3_3_3_12`,
  `prop_case3_3_3`, and `isCase3_3_3_iff_periodicSubsemiheap`.
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Symmetry Helpers: Star-Duality and Translation Invariance -/

/-- Star-duality preserves Case 3.3.3 subcase (12). -/
theorem isCase3_3_3_12_mapAntiEquiv_star_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_12 (K.mapAntiEquiv starAntiEquiv) β₀ α₀ ↔ IsCase3_3_3_12 K α₀ β₀ := by
  simp only [isCase3_3_3_12_iff, isCase3_3_3_mapAntiEquiv_star_iff,
    minRowShift_mapAntiEquiv_star, minColShift_mapAntiEquiv_star, minDiagShift_mapAntiEquiv_star]
  exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by omega, h2.symm⟩⟩

/-- Star-duality preserves Case 3.3.3 subcase (13). -/
theorem isCase3_3_3_13_mapAntiEquiv_star_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_13 (K.mapAntiEquiv starAntiEquiv) β₀ α₀ ↔ IsCase3_3_3_13 K α₀ β₀ := by
  simp only [isCase3_3_3_13_iff, isCase3_3_3_mapAntiEquiv_star_iff,
    minRowShift_mapAntiEquiv_star, minColShift_mapAntiEquiv_star, minDiagShift_mapAntiEquiv_star]
  exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by omega⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.symm, by omega⟩⟩

/-- Translation preserves Case 3.3.3 subcase (1). -/
theorem isCase3_3_3_1_map_translate_iff {K : Subsemiheap E} {α₀ β₀ δ₁ δ₂ : ℤ} :
    IsCase3_3_3_1 (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) ↔
      IsCase3_3_3_1 K α₀ β₀ := by
  simp only [isCase3_3_3_1_iff, isCase3_3_3_map_translate_iff,
    minRowShift_map_translate, minColShift_map_translate, minDiagShift_map_translate]

/-- Translation preserves Case 3.3.3 subcase (12). -/
theorem isCase3_3_3_12_map_translate_iff {K : Subsemiheap E} {α₀ β₀ δ₁ δ₂ : ℤ} :
    IsCase3_3_3_12 (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) ↔
      IsCase3_3_3_12 K α₀ β₀ := by
  simp only [isCase3_3_3_12_iff, isCase3_3_3_map_translate_iff,
    minRowShift_map_translate, minColShift_map_translate, minDiagShift_map_translate]

/-- Translation preserves Case 3.3.3 subcase (13). -/
theorem isCase3_3_3_13_map_translate_iff {K : Subsemiheap E} {α₀ β₀ δ₁ δ₂ : ℤ} :
    IsCase3_3_3_13 (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) ↔
      IsCase3_3_3_13 K α₀ β₀ := by
  simp only [isCase3_3_3_13_iff, isCase3_3_3_map_translate_iff,
    minRowShift_map_translate, minColShift_map_translate, minDiagShift_map_translate]

/-! ### Case (12): Lemma 3.14 (`lem:1201211`, `main.tex:2108-2266`) -/

private lemma grid_le_of_case3_3_3_12 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3_12 K α₀ β₀) :
    gridSubsemiheap α₀ β₀ (minRowShift K α₀ β₀) (minRowShift_pos (isCase3_3_3_12_iff.mp h).1) ≤ K :=
  grid_subset_of_row_pair (minRowShift_pos (isCase3_3_3_12_iff.mp h).1)
    (mem_corner_of_isCase3_3_3_12 h) (mem_minRowShift (isCase3_3_3_12_iff.mp h).1)

/-- **Lemma 3.14 (`lem:1201211`), part (a)**: in Case (12), rows $1, \dots, q - 1$ contain no
elements of $K$ above the diagonal, and columns $1, \dots, q - 1$ contain no elements of $K$
below the diagonal. -/
theorem lem_case3_3_3_12_a {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    (∀ i j : ℕ, 1 ≤ i → i < minDiagShift K α₀ β₀ → i < j → a (α₀ + i) (β₀ + j) ∉ K) ∧
    (∀ i j : ℕ, 1 ≤ j → j < minDiagShift K α₀ β₀ → j < i → a (α₀ + i) (β₀ + j) ∉ K) := by
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_isCase3_3_3_12 h
  refine ⟨fun i j hi1 hiq _ hmem ↦ ?_, fun i j hj1 hjq _ hmem ↦ ?_⟩
  · have hdiag := (diag_mem_of_corner_mem h₀ hmem (Int.natCast_nonneg i) (Int.natCast_nonneg j)).1
    exact notMem_diag_of_lt_minDiagShift (by omega) hiq hdiag
  · have hdiag := (diag_mem_of_corner_mem h₀ hmem (Int.natCast_nonneg i) (Int.natCast_nonneg j)).2
    exact notMem_diag_of_lt_minDiagShift (by omega) hjq hdiag

/-- **Lemma 3.14 (`lem:1201211`), part (b)**: in Case (12), for $1 \le i \le p - q$, neither
$a_{\alpha_0 + q, \beta_0 + q + i}$ nor $a_{\alpha_0 + q + i, \beta_0 + q}$ belongs to $K$. -/
theorem lem_case3_3_3_12_b {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    (∀ i : ℕ, 1 ≤ i → i ≤ minRowShift K α₀ β₀ - minDiagShift K α₀ β₀ →
      a (α₀ + minDiagShift K α₀ β₀) (β₀ + minDiagShift K α₀ β₀ + i) ∉ K) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ minRowShift K α₀ β₀ - minDiagShift K α₀ β₀ →
      a (α₀ + minDiagShift K α₀ β₀ + i) (β₀ + minDiagShift K α₀ β₀) ∉ K) := by
  have hrow_aux : ∀ {L : Subsemiheap E} {α β : ℤ}, IsCase3_3_3_12 L α β →
      ∀ i : ℕ, 1 ≤ i → i ≤ minRowShift L α β - minDiagShift L α β →
        a (α + minDiagShift L α β) (β + minDiagShift L α β + i) ∉ L := by
    intro L α β hL i hi1 hile hmem
    obtain ⟨hL333, hqr, hrp⟩ := isCase3_3_3_12_iff.mp hL
    set p := minRowShift L α β
    set q := minDiagShift L α β
    have hqp : q < p := by omega
    have hqpos : 0 < q := minDiagShift_pos hL333
    have ht := L.triple_mem (mem_minRowShift hL333) hmem (mem_corner_of_isCase3_3_3_12 hL)
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hEq : β + (α + (q : ℤ)) + (β + (p : ℤ)) - (β + (q : ℤ) + (i : ℤ)) - α =
        β + ((p - i : ℕ) : ℤ) := by omega
    rw [hEq] at ht
    exact notMem_row_of_lt_minRowShift (by omega) (by omega) ht
  obtain ⟨_, _, hrp⟩ := isCase3_3_3_12_iff.mp h
  refine ⟨hrow_aux h, fun i hi1 hile hmem ↦ ?_⟩
  have hstar := isCase3_3_3_12_mapAntiEquiv_star_iff.mpr h
  have hile' : i ≤ minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ -
      minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ := by
    rw [minRowShift_mapAntiEquiv_star, minDiagShift_mapAntiEquiv_star, hrp]
    exact hile
  have hmem' : a (β₀ + minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀)
      (α₀ + minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ + i) ∈
      K.mapAntiEquiv starAntiEquiv := by
    rw [minDiagShift_mapAntiEquiv_star, mem_mapAntiEquiv_star_a_iff]
    exact hmem
  exact hrow_aux hstar i hi1 hile' hmem'

/-- **Lemma 3.14 (`lem:1201211`), part (c)**: in Case (12), neither $a_{\alpha_0 + q, \beta_0 + p}$
nor $a_{\alpha_0 + p, \beta_0 + q}$ belongs to $K$. -/
theorem lem_case3_3_3_12_c {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    a (α₀ + minDiagShift K α₀ β₀) (β₀ + minRowShift K α₀ β₀) ∉ K ∧
    a (α₀ + minRowShift K α₀ β₀) (β₀ + minDiagShift K α₀ β₀) ∉ K := by
  obtain ⟨_, hqr, hrp⟩ := isCase3_3_3_12_iff.mp h
  set p := minRowShift K α₀ β₀
  set q := minDiagShift K α₀ β₀
  have hqp : q < p := by omega
  have hb := lem_case3_3_3_12_b h
  refine ⟨?_, ?_⟩
  · have h1 := hb.1 (p - q) (by omega) le_rfl
    have hEq : β₀ + (q : ℤ) + ((p - q : ℕ) : ℤ) = β₀ + (p : ℤ) := by omega
    rwa [hEq] at h1
  · have h2 := hb.2 (p - q) (by omega) le_rfl
    have hEq : α₀ + (q : ℤ) + ((p - q : ℕ) : ℤ) = α₀ + (p : ℤ) := by omega
    rwa [hEq] at h2

/-- **Lemma 3.14 (`lem:1201211`), part (d)**: in Case (12), for every $m \in \mathbb{N}$ and
$m p < j < m p + q$ (resp. $m p < i < m p + q$), $a_{\alpha_0 + q, \beta_0 + j} \notin K$
(resp. $a_{\alpha_0 + i, \beta_0 + q} \notin K$). -/
theorem lem_case3_3_3_12_d {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    (∀ m j : ℕ, m * minRowShift K α₀ β₀ < j → j < m * minRowShift K α₀ β₀ + minDiagShift K α₀ β₀ →
      a (α₀ + minDiagShift K α₀ β₀) (β₀ + j) ∉ K) ∧
    (∀ m i : ℕ, m * minRowShift K α₀ β₀ < i → i < m * minRowShift K α₀ β₀ + minDiagShift K α₀ β₀ →
      a (α₀ + i) (β₀ + minDiagShift K α₀ β₀) ∉ K) := by
  have hrow_aux : ∀ {L : Subsemiheap E} {α β : ℤ}, IsCase3_3_3_12 L α β →
      ∀ m j : ℕ, m * minRowShift L α β < j →
        j < m * minRowShift L α β + minDiagShift L α β →
        a (α + minDiagShift L α β) (β + j) ∉ L := by
    intro L α β hL m j hgt hlt hmem
    obtain ⟨hL333, _, _⟩ := isCase3_3_3_12_iff.mp hL
    set p := minRowShift L α β
    set q := minDiagShift L α β
    have hmp : a α (β + ((m * p : ℕ) : ℤ)) ∈ L := by
      have hg := grid_le_of_case3_3_3_12 hL
        (mem_gridSubsemiheap_iff.mpr ⟨0, m, rfl⟩)
      simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul] using hg
    have ht := L.triple_mem hmp hmem (mem_minDiagShift hL333)
    rw [triple_a_case3 (by omega) le_rfl] at ht
    have hEq : α + (β + (j : ℤ)) - (β + ((m * p : ℕ) : ℤ)) + (α + (q : ℤ)) - (α + (q : ℤ)) =
        α + ((j - m * p : ℕ) : ℤ) := by omega
    rw [hEq] at ht
    have hdiag := (diag_mem_of_corner_mem (mem_corner_of_isCase3_3_3_12 hL) ht
      (Int.natCast_nonneg _) (Int.natCast_nonneg _)).1
    exact notMem_diag_of_lt_minDiagShift (by omega) (by omega) hdiag
  obtain ⟨_, _, hrp⟩ := isCase3_3_3_12_iff.mp h
  refine ⟨hrow_aux h, fun m i hgt hlt hmem ↦ ?_⟩
  have hstar := isCase3_3_3_12_mapAntiEquiv_star_iff.mpr h
  have hgt' : m * minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ < i := by
    rw [minRowShift_mapAntiEquiv_star, hrp]; exact hgt
  have hlt' : i < m * minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ +
      minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ := by
    rw [minRowShift_mapAntiEquiv_star, minDiagShift_mapAntiEquiv_star, hrp]; exact hlt
  have hmem' : a (β₀ + minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀) (α₀ + i) ∈
      K.mapAntiEquiv starAntiEquiv := by
    rw [minDiagShift_mapAntiEquiv_star, mem_mapAntiEquiv_star_a_iff]; exact hmem
  exact hrow_aux hstar m i hgt' hlt' hmem'

/-- **Lemma 3.14 (`lem:1201211`), part (e)**: in Case (12), both
$a_{\alpha_0 + q, \beta_0 + p + q}$ and $a_{\alpha_0 + p + q, \beta_0 + q}$ belong to $K$. -/
theorem lem_case3_3_3_12_e {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    a (α₀ + minDiagShift K α₀ β₀) (β₀ + minRowShift K α₀ β₀ + minDiagShift K α₀ β₀) ∈ K ∧
    a (α₀ + minRowShift K α₀ β₀ + minDiagShift K α₀ β₀) (β₀ + minDiagShift K α₀ β₀) ∈ K := by
  obtain ⟨h333, hqr, hrp⟩ := isCase3_3_3_12_iff.mp h
  set p := minRowShift K α₀ β₀
  set q := minDiagShift K α₀ β₀
  have hqp : q < p := by omega
  have hcol : a (α₀ + p) β₀ ∈ K := by rw [← hrp]; exact mem_minColShift h333
  have hge := lem_two_points_ge (mem_minDiagShift h333) hcol (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · have h1 := hge.1
    have hEq : β₀ + (q : ℤ) + (α₀ + (p : ℤ) - (α₀ + (q : ℤ))) + (β₀ + (q : ℤ) - β₀) =
        β₀ + (p : ℤ) + (q : ℤ) := by omega
    rwa [hEq] at h1
  · have h2 := hge.2.1
    have hEq : α₀ + (p : ℤ) + (β₀ + (q : ℤ)) - β₀ = α₀ + (p : ℤ) + (q : ℤ) := by omega
    rwa [hEq] at h2

/-- **Lemma 3.14 (`lem:1201211`), part (f)**: in Case (12), for every $m \in \mathbb{N}$ and
$m p + q < j \le (m + 1) p$ (resp. $m p + q < i \le (m + 1) p$),
$a_{\alpha_0 + q, \beta_0 + j} \notin K$ (resp. $a_{\alpha_0 + i, \beta_0 + q} \notin K$). -/
theorem lem_case3_3_3_12_f {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    (∀ m j : ℕ, m * minRowShift K α₀ β₀ + minDiagShift K α₀ β₀ < j →
      j ≤ (m + 1) * minRowShift K α₀ β₀ → a (α₀ + minDiagShift K α₀ β₀) (β₀ + j) ∉ K) ∧
    (∀ m i : ℕ, m * minRowShift K α₀ β₀ + minDiagShift K α₀ β₀ < i →
      i ≤ (m + 1) * minRowShift K α₀ β₀ → a (α₀ + i) (β₀ + minDiagShift K α₀ β₀) ∉ K) := by
  have hrow_aux : ∀ {L : Subsemiheap E} {α β : ℤ}, IsCase3_3_3_12 L α β →
      ∀ m j : ℕ, m * minRowShift L α β + minDiagShift L α β < j →
        j ≤ (m + 1) * minRowShift L α β → a (α + minDiagShift L α β) (β + j) ∉ L := by
    intro L α β hL m j hgt hle hmem
    obtain ⟨hL333, _, _⟩ := isCase3_3_3_12_iff.mp hL
    set p := minRowShift L α β
    set q := minDiagShift L α β
    have hmp : a α (β + ((m * p : ℕ) : ℤ)) ∈ L := by
      have hg := grid_le_of_case3_3_3_12 hL
        (mem_gridSubsemiheap_iff.mpr ⟨0, m, rfl⟩)
      simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul] using hg
    have ht := L.triple_mem hmp hmem (mem_minDiagShift hL333)
    rw [triple_a_case3 (by omega) le_rfl] at ht
    have hmul : (m + 1) * p = m * p + p := by ring
    set i := j - m * p - q
    have hi1 : 1 ≤ i := by omega
    have hile : i ≤ p - q := by omega
    have hEq : α + (β + (j : ℤ)) - (β + ((m * p : ℕ) : ℤ)) + (α + (q : ℤ)) - (α + (q : ℤ)) =
        α + (q : ℤ) + (i : ℤ) := by omega
    rw [hEq] at ht
    exact (lem_case3_3_3_12_b hL).2 i hi1 hile ht
  obtain ⟨_, _, hrp⟩ := isCase3_3_3_12_iff.mp h
  refine ⟨hrow_aux h, fun m i hgt hle hmem ↦ ?_⟩
  have hstar := isCase3_3_3_12_mapAntiEquiv_star_iff.mpr h
  have hgt' : m * minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ +
      minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ < i := by
    rw [minRowShift_mapAntiEquiv_star, minDiagShift_mapAntiEquiv_star, hrp]; exact hgt
  have hle' : i ≤ (m + 1) * minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ := by
    rw [minRowShift_mapAntiEquiv_star, hrp]; exact hle
  have hmem' : a (β₀ + minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀) (α₀ + i) ∈
      K.mapAntiEquiv starAntiEquiv := by
    rw [minDiagShift_mapAntiEquiv_star, mem_mapAntiEquiv_star_a_iff]; exact hmem
  exact hrow_aux hstar m i hgt' hle' hmem'

/-- **Lemma 3.14 (`lem:1201211`), part (g)**: in Case (12), for every $m \in \mathbb{N}$ and
$m p < j < (m + 1) p$ (resp. $m p < i < (m + 1) p$), $a_{\alpha_0, \beta_0 + j} \notin K$
(resp. $a_{\alpha_0 + i, \beta_0} \notin K$). -/
theorem lem_case3_3_3_12_g {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    (∀ m j : ℕ, m * minRowShift K α₀ β₀ < j → j < (m + 1) * minRowShift K α₀ β₀ →
      a α₀ (β₀ + j) ∉ K) ∧
    (∀ m i : ℕ, m * minRowShift K α₀ β₀ < i → i < (m + 1) * minRowShift K α₀ β₀ →
      a (α₀ + i) β₀ ∉ K) := by
  have hrow_aux : ∀ {L : Subsemiheap E} {α β : ℤ}, IsCase3_3_3_12 L α β →
      ∀ m j : ℕ, m * minRowShift L α β < j → j < (m + 1) * minRowShift L α β →
        a α (β + j) ∉ L := by
    intro L α β hL m j hgt hlt hmem
    set p := minRowShift L α β
    have hmp : a (α + ((m * p : ℕ) : ℤ)) β ∈ L := by
      have hg := grid_le_of_case3_3_3_12 hL
        (mem_gridSubsemiheap_iff.mpr ⟨m, 0, rfl⟩)
      simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul] using hg
    have ht := L.triple_mem hmem (mem_corner_of_isCase3_3_3_12 hL) hmp
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hmul : (m + 1) * p = m * p + p := by ring
    have hEq : β + α + (β + (j : ℤ)) - β - (α + ((m * p : ℕ) : ℤ)) =
        β + ((j - m * p : ℕ) : ℤ) := by omega
    rw [hEq] at ht
    exact notMem_row_of_lt_minRowShift (by omega) (by omega) ht
  obtain ⟨_, _, hrp⟩ := isCase3_3_3_12_iff.mp h
  refine ⟨hrow_aux h, fun m i hgt hlt hmem ↦ ?_⟩
  have hstar := isCase3_3_3_12_mapAntiEquiv_star_iff.mpr h
  have hgt' : m * minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ < i := by
    rw [minRowShift_mapAntiEquiv_star, hrp]; exact hgt
  have hlt' : i < (m + 1) * minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ := by
    rw [minRowShift_mapAntiEquiv_star, hrp]; exact hlt
  have hmem' : a β₀ (α₀ + i) ∈ K.mapAntiEquiv starAntiEquiv :=
    mem_mapAntiEquiv_star_a_iff.mpr hmem
  exact hrow_aux hstar m i hgt' hlt' hmem'

/-- **Lemma 3.14 (`lem:1201211`, `main.tex:2108-2155`)**: bundled summary of all seven parts
`(a)`–`(g)` in Case 3.3.3 subcase (12). -/
theorem lem_case3_3_3_12 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    let p := minRowShift K α₀ β₀
    let q := minDiagShift K α₀ β₀
    ((∀ i j : ℕ, 1 ≤ i → i < q → i < j → a (α₀ + i) (β₀ + j) ∉ K) ∧
     (∀ i j : ℕ, 1 ≤ j → j < q → j < i → a (α₀ + i) (β₀ + j) ∉ K)) ∧
    ((∀ i : ℕ, 1 ≤ i → i ≤ p - q → a (α₀ + q) (β₀ + q + i) ∉ K) ∧
     (∀ i : ℕ, 1 ≤ i → i ≤ p - q → a (α₀ + q + i) (β₀ + q) ∉ K)) ∧
    (a (α₀ + q) (β₀ + p) ∉ K ∧ a (α₀ + p) (β₀ + q) ∉ K) ∧
    ((∀ m j : ℕ, m * p < j → j < m * p + q → a (α₀ + q) (β₀ + j) ∉ K) ∧
     (∀ m i : ℕ, m * p < i → i < m * p + q → a (α₀ + i) (β₀ + q) ∉ K)) ∧
    (a (α₀ + q) (β₀ + p + q) ∈ K ∧ a (α₀ + p + q) (β₀ + q) ∈ K) ∧
    ((∀ m j : ℕ, m * p + q < j → j ≤ (m + 1) * p → a (α₀ + q) (β₀ + j) ∉ K) ∧
     (∀ m i : ℕ, m * p + q < i → i ≤ (m + 1) * p → a (α₀ + i) (β₀ + q) ∉ K)) ∧
    ((∀ m j : ℕ, m * p < j → j < (m + 1) * p → a α₀ (β₀ + j) ∉ K) ∧
     (∀ m i : ℕ, m * p < i → i < (m + 1) * p → a (α₀ + i) β₀ ∉ K)) :=
  ⟨lem_case3_3_3_12_a h, lem_case3_3_3_12_b h, lem_case3_3_3_12_c h, lem_case3_3_3_12_d h,
   lem_case3_3_3_12_e h, lem_case3_3_3_12_f h, lem_case3_3_3_12_g h⟩

/-! ### Shared Periodicity Reduction for Cases (12) and (13) -/

private lemma row_mod_of_corner_grid {K : Subsemiheap E} {α₀ β₀ : ℤ} {p : ℕ} (hp : 0 < p)
    (h₀ : a α₀ β₀ ∈ K) (hrow : a α₀ (β₀ + p) ∈ K) {j : ℕ} :
    ∀ i : ℕ, a (α₀ + i) (β₀ + j) ∈ K → a (α₀ + (i % p : ℕ)) (β₀ + j) ∈ K := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hlt : i < p
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hle : p ≤ i := not_lt.mp hlt
      have ht := K.triple_mem hrow h₀ hi
      rw [triple_a_case2 (by omega) (by omega)] at ht
      have hEq : α₀ + (α₀ + (i : ℤ)) - α₀ - (β₀ + (p : ℤ)) + β₀ =
          α₀ + ((i - p : ℕ) : ℤ) := by omega
      rw [hEq] at ht
      rw [Nat.mod_eq_sub_mod hle]
      exact ih (i - p) (by omega) ht

private lemma col_mod_of_corner_grid {K : Subsemiheap E} {α₀ β₀ : ℤ} {p : ℕ} (hp : 0 < p)
    (h₀ : a α₀ β₀ ∈ K) (hcol : a (α₀ + p) β₀ ∈ K) {i : ℕ} :
    ∀ j : ℕ, a (α₀ + i) (β₀ + j) ∈ K → a (α₀ + i) (β₀ + (j % p : ℕ)) ∈ K := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hlt : j < p
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hle : p ≤ j := not_lt.mp hlt
      have ht := K.triple_mem hj h₀ hcol
      rw [triple_a_case1 (by omega) (by omega)] at ht
      have hEq : β₀ + α₀ + (β₀ + (j : ℤ)) - β₀ - (α₀ + (p : ℤ)) =
          β₀ + ((j - p : ℕ) : ℤ) := by omega
      rw [hEq] at ht
      rw [Nat.mod_eq_sub_mod hle]
      exact ih (j - p) (by omega) ht

private lemma eq_of_mem_box_of_minShifts_eq {K : Subsemiheap E} {α₀ β₀ : ℤ} {p : ℕ}
    (h₀ : a α₀ β₀ ∈ K) (hrow : a α₀ (β₀ + p) ∈ K) (hcol : a (α₀ + p) β₀ ∈ K)
    (hminRow : ∀ n : ℕ, 0 < n → n < p → a α₀ (β₀ + n) ∉ K)
    (hminCol : ∀ m : ℕ, 0 < m → m < p → a (α₀ + m) β₀ ∉ K)
    {i j : ℕ} (hi : i < p) (hj : j < p) (hmem : a (α₀ + i) (β₀ + j) ∈ K) : i = j := by
  rcases lt_trichotomy i j with hij | hij | hji
  · have ht1 := K.triple_mem hrow h₀ hmem
    rw [triple_a_case1 (by omega) (by omega)] at ht1
    have hEq1 : β₀ + (j : ℤ) + α₀ + (β₀ + (p : ℤ)) - β₀ - (α₀ + (i : ℤ)) =
        β₀ + ((j + p - i : ℕ) : ℤ) := by omega
    rw [hEq1] at ht1
    have ht2 := K.triple_mem ht1 h₀ hcol
    rw [triple_a_case1 (by omega) (by omega)] at ht2
    have hEq2 : β₀ + α₀ + (β₀ + ((j + p - i : ℕ) : ℤ)) - β₀ - (α₀ + (p : ℤ)) =
        β₀ + ((j - i : ℕ) : ℤ) := by omega
    rw [hEq2] at ht2
    exact absurd ht2 (hminRow (j - i) (by omega) (by omega))
  · exact hij
  · have ht1 := K.triple_mem hmem h₀ hcol
    rw [triple_a_case2 (by omega) (by omega)] at ht1
    have hEq1 : α₀ + (i : ℤ) + (α₀ + (p : ℤ)) - α₀ - (β₀ + (j : ℤ)) + β₀ =
        α₀ + ((i + p - j : ℕ) : ℤ) := by omega
    rw [hEq1] at ht1
    have ht2 := K.triple_mem hrow h₀ ht1
    rw [triple_a_case2 (by omega) (by omega)] at ht2
    have hEq2 : α₀ + (α₀ + ((i + p - j : ℕ) : ℤ)) - α₀ - (β₀ + (p : ℤ)) + β₀ =
        α₀ + ((i - j : ℕ) : ℤ) := by omega
    rw [hEq2] at ht2
    exact absurd ht2 (hminCol (i - j) (by omega) (by omega))

private lemma eq_periodicSubsemiheap_of_corner_and_equal_shifts {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h333 : IsCase3_3_3 K α₀ β₀) (h₀ : a α₀ β₀ ∈ K)
    (hrp : minColShift K α₀ β₀ = minRowShift K α₀ β₀) :
    let p := minRowShift K α₀ β₀
    let A : Set ℕ := {k : ℕ | k < p ∧ a (α₀ + k) (β₀ + k) ∈ K}
    K = periodicSubsemiheap α₀ β₀ p (minRowShift_pos h333) A (fun _ hk ↦ hk.1) := by
  intro p A
  have hp : 0 < p := minRowShift_pos h333
  have hrow : a α₀ (β₀ + p) ∈ K := mem_minRowShift h333
  have hcol : a (α₀ + p) β₀ ∈ K := by
    change a (α₀ + minRowShift K α₀ β₀) β₀ ∈ K
    rw [← hrp]
    exact mem_minColShift h333
  have hminRow : ∀ n : ℕ, 0 < n → n < p → a α₀ (β₀ + n) ∉ K :=
    fun n hn0 hlt ↦ notMem_row_of_lt_minRowShift hn0 hlt
  have hminCol : ∀ m : ℕ, 0 < m → m < p → a (α₀ + m) β₀ ∉ K :=
    fun m hm0 hlt ↦ notMem_col_of_lt_minColShift hm0 (by omega)
  have hbdd := (isQuadrantWithMin_iff.mp (isCase3_3_iff.mp (isCase3_3_3_iff.mp h333).1).1).1
  refine Subsemiheap.ext_mem fun x ↦ ?_
  rw [mem_periodicSubsemiheap_iff]
  constructor
  · intro hx
    have hxb := hbdd x.left x.right (by rwa [a_eta])
    set i := (x.left - α₀).toNat
    set j := (x.right - β₀).toNat
    have hi : α₀ + (i : ℤ) = x.left := by
      have : (i : ℤ) = x.left - α₀ := Int.toNat_of_nonneg (by omega); omega
    have hj : β₀ + (j : ℤ) = x.right := by
      have : (j : ℤ) = x.right - β₀ := Int.toNat_of_nonneg (by omega); omega
    have hxa : a (α₀ + i) (β₀ + j) ∈ K := by rw [hi, hj, a_eta]; exact hx
    have hbox : a (α₀ + (i % p : ℕ)) (β₀ + (j % p : ℕ)) ∈ K :=
      col_mod_of_corner_grid hp h₀ hcol j (row_mod_of_corner_grid hp h₀ hrow i hxa)
    have hmodEq : i % p = j % p := eq_of_mem_box_of_minShifts_eq h₀ hrow hcol hminRow hminCol
      (Nat.mod_lt i hp) (Nat.mod_lt j hp) hbox
    have hkA : i % p ∈ A := ⟨Nat.mod_lt i hp, by rwa [← hmodEq] at hbox⟩
    refine ⟨i % p, hkA, mem_gridSubsemiheap_iff.mpr ⟨i / p, j / p, ?_⟩⟩
    have hid : i % p + (i / p) * p = i := by
      simpa [add_comm, mul_comm] using Nat.div_add_mod i p
    have hjd : j % p + (j / p) * p = j := by
      simpa [add_comm, mul_comm] using Nat.div_add_mod j p
    have hidz : ((i % p : ℕ) : ℤ) + ((i / p : ℕ) : ℤ) * (p : ℤ) = (i : ℤ) := by exact_mod_cast hid
    have hjdz : ((j % p : ℕ) : ℤ) + ((j / p : ℕ) : ℤ) * (p : ℤ) = (j : ℤ) := by exact_mod_cast hjd
    ext
    · rw [a_left, ← hi]; linarith
    · rw [a_right, ← hj, hmodEq]; linarith
  · rintro ⟨k, hkA, hgrid⟩
    have hkk : a (α₀ + k) (β₀ + k) ∈ K := hkA.2
    have hkp : a (α₀ + k) (β₀ + k + p) ∈ K := by
      have ht := K.triple_mem hkk h₀ hrow
      rw [triple_a_case1 (by omega) (by omega)] at ht
      have hEq : β₀ + (p : ℤ) + α₀ + (β₀ + (k : ℤ)) - β₀ - α₀ = β₀ + (k : ℤ) + (p : ℤ) := by omega
      rwa [hEq] at ht
    exact grid_subset_of_row_pair hp hkk hkp hgrid

/-! ### Case (12): Proposition 3.15 (`prop:1213211`) & Erratum 6 -/

/-- **Erratum 6 counterexample to Proposition 3.15 (`prop:1213211`, `main.tex:2289`)**:
1. For $K = K_{0, 0}^2 \cup K_{1, 1}^2$, $K$ lies in Case (12) at $(0, 0)$ with $p = r = 2$ and
   $q = 1$, yet the literal printed union $\bigcup_{i=0}^n K_{q_i, q_i}^p = K_{1, 1}^2$
   ($1 \le q_0 < \dots < q_n < p$) omits the corner $a_{0, 0} \in K$, so $K \ne K_{1, 1}^2$.
2. For the shifted subsemiheap $K' = K_{1, 2}^2 \cup K_{2, 3}^2$, $K'$ lies in Case (12) at
   $(1, 2)$ with $p = r = 2$ and $q = 1$, yet $a_{1, 2} \in K'$ does not belong to the unshifted
   union $K_{0, 0}^2 \cup K_{1, 1}^2$, showing that the $(\alpha_0, \beta_0)$ base shift is
   also necessary. -/
theorem prop315_missing_corner_and_shift_counterexample :
    let hA : ∀ k ∈ ({0, 1} : Set ℕ), k < 2 := fun k hk ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk; omega
    let K := periodicSubsemiheap 0 0 2 (by decide) {0, 1} hA
    let K' := periodicSubsemiheap 1 2 2 (by decide) {0, 1} hA
    (IsCase3_3_3_12 K 0 0 ∧ minRowShift K 0 0 = 2 ∧ minDiagShift K 0 0 = 1) ∧
    (a 0 0 ∈ K ∧ a 0 0 ∉ gridSubsemiheap 1 1 2 (by decide) ∧
      K ≠ gridSubsemiheap 1 1 2 (by decide)) ∧
    (IsCase3_3_3_12 K' 1 2 ∧ a 1 2 ∈ K' ∧ a 1 2 ∉ K ∧ K' ≠ K) := by
  intro hA K K'
  have hK := isCase3_3_3_12_periodicSubsemiheap 0 0 2 le_rfl
  have hK' := isCase3_3_3_12_periodicSubsemiheap 1 2 2 le_rfl
  have ha00K : a 0 0 ∈ K := mem_periodicSubsemiheap_iff.mpr
    ⟨0, Set.mem_insert 0 {1}, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩⟩
  have ha00Not : a 0 0 ∉ gridSubsemiheap 1 1 2 (by decide) := by
    rw [mem_gridSubsemiheap_iff_mod]
    simp only [a_left, a_right]
    omega
  have ha12K' : a 1 2 ∈ K' := mem_periodicSubsemiheap_iff.mpr
    ⟨0, Set.mem_insert 0 {1}, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩⟩
  have ha12NotK : a 1 2 ∉ K := by
    rw [mem_periodicSubsemiheap_iff]
    rintro ⟨k, hk, hgrid⟩
    rw [mem_gridSubsemiheap_iff_mod] at hgrid
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    simp only [a_left, a_right, zero_add] at hgrid
    rcases hk with rfl | rfl <;> norm_num at hgrid
  refine ⟨⟨hK.1, hK.2.2.1, hK.2.1⟩,
    ⟨ha00K, ha00Not, fun hEq ↦ ha00Not (hEq ▸ ha00K)⟩,
    ⟨hK'.1, ha12K', ha12NotK, fun hEq ↦ ha12NotK (hEq ▸ ha12K')⟩⟩

/-- **Proposition 3.15 (`prop:1213211`, repaired — Erratum 6)**: in Case (12) at $(\alpha_0,
\beta_0)$, with $p = \mathrm{minRowShift}(K, \alpha_0, \beta_0) \ge 2$ and
$A = \{k < p : a_{\alpha_0 + k, \beta_0 + k} \in K\}$, we have $0 \in A$,
$q = \mathrm{minDiagShift}(K, \alpha_0, \beta_0) \in A$, and
$K = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$. -/
theorem prop_case3_3_3_12 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_12 K α₀ β₀) :
    let p := minRowShift K α₀ β₀
    let A : Set ℕ := {k : ℕ | k < p ∧ a (α₀ + k) (β₀ + k) ∈ K}
    2 ≤ p ∧ 0 ∈ A ∧ minDiagShift K α₀ β₀ ∈ A ∧
    K = periodicSubsemiheap α₀ β₀ p (minRowShift_pos (isCase3_3_3_12_iff.mp h).1) A
      (fun _ hk ↦ hk.1) := by
  intro p A
  obtain ⟨h333, hqr, hrp⟩ := isCase3_3_3_12_iff.mp h
  have hp : 0 < p := minRowShift_pos h333
  have hqpos : 0 < minDiagShift K α₀ β₀ := minDiagShift_pos h333
  have hqp : minDiagShift K α₀ β₀ < p := by omega
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_isCase3_3_3_12 h
  refine ⟨by omega, ⟨hp, by simpa only [Nat.cast_zero, add_zero] using h₀⟩,
    ⟨hqp, mem_minDiagShift h333⟩, eq_periodicSubsemiheap_of_corner_and_equal_shifts h333 h₀ hrp⟩

/-- Lattice-supremum form of Proposition 3.15 (`prop:1213211`, repaired): in Case (12),
$K = K_{\alpha_0, \beta_0}^p \vee \bigvee_{k \in A \setminus \{0\}}
K_{\alpha_0 + k, \beta_0 + k}^p$. -/
theorem prop_case3_3_3_12_eq_sup_iSup {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3_12 K α₀ β₀) :
    let p := minRowShift K α₀ β₀
    let hp := minRowShift_pos (isCase3_3_3_12_iff.mp h).1
    let A : Set ℕ := {k : ℕ | k < p ∧ a (α₀ + k) (β₀ + k) ∈ K}
    K = gridSubsemiheap α₀ β₀ p hp ⊔
      ⨆ k ∈ A \ {0}, gridSubsemiheap (α₀ + k) (β₀ + k) p hp := by
  intro p hp A
  obtain ⟨_, h0A, _, hEq⟩ := prop_case3_3_3_12 h
  rw [hEq]
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [mem_periodicSubsemiheap_iff] at hx
    rcases hx with ⟨k, hkA, hgrid⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, add_zero] at hgrid
      exact (le_sup_left : gridSubsemiheap α₀ β₀ p hp ≤ _) hgrid
    · have hkmem : k ∈ A \ {0} := ⟨hkA, hk0⟩
      exact (le_sup_right : _ ≤ gridSubsemiheap α₀ β₀ p hp ⊔ _)
        ((le_iSup₂ (f := fun k (_ : k ∈ A \ {0}) ↦
          gridSubsemiheap (α₀ + k) (β₀ + k) p hp) k hkmem) hgrid)
  · refine sup_le ?_ (iSup₂_le fun k hk x hx ↦
      mem_periodicSubsemiheap_iff.mpr ⟨k, hk.1, hx⟩)
    intro x hx
    exact mem_periodicSubsemiheap_iff.mpr ⟨0, h0A, by simpa only [Nat.cast_zero, add_zero] using hx⟩

/-! ### Case (13): Proposition 3.16 (`prop:1211211`, `main.tex:2359-2518`) -/

/-- **Proposition 3.16 (`prop:1211211`, `main.tex:2359`)**: in Case (13) ($r = p = q$),
$K = K_{\alpha_0, \beta_0}^p$. -/
theorem prop_case3_3_3_13 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3_13 K α₀ β₀) :
    K = gridSubsemiheap α₀ β₀ (minRowShift K α₀ β₀)
      (minRowShift_pos (isCase3_3_3_13_iff.mp h).1) := by
  obtain ⟨h333, hrp, hpq⟩ := isCase3_3_3_13_iff.mp h
  set p := minRowShift K α₀ β₀
  have hp : 0 < p := minRowShift_pos h333
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_isCase3_3_3_13 h
  have hEq := eq_periodicSubsemiheap_of_corner_and_equal_shifts h333 h₀ hrp
  refine hEq.trans (Subsemiheap.ext_mem fun x ↦ ?_)
  rw [mem_periodicSubsemiheap_iff]
  constructor
  · rintro ⟨k, ⟨hklt, hkk⟩, hgrid⟩
    have hk0 : k = 0 := by
      by_contra hne
      exact notMem_diag_of_lt_minDiagShift (Nat.pos_of_ne_zero hne) (by rw [← hpq]; exact hklt) hkk
    subst hk0
    simpa only [Nat.cast_zero, add_zero] using hgrid
  · intro hx
    exact ⟨0, ⟨hp, by simpa only [Nat.cast_zero, add_zero] using h₀⟩,
      by simpa only [Nat.cast_zero, add_zero] using hx⟩

/-! ### Cases (1) and (2): Lemma 3.17 (`lem:1230211`, `main.tex:2732-2803`) -/

private lemma periodicSubsemiheap_of_case3_3_3_corner {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h333 : IsCase3_3_3 K α₀ β₀) (h₀ : a α₀ β₀ ∈ K) :
    ∃ (σ : ℕ) (hσ : 0 < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
      0 ∈ A ∧ K = periodicSubsemiheap α₀ β₀ σ hσ A hA := by
  rcases case3_3_3_surviving_subcases h333 with ⟨_, hnot⟩ | ⟨_, hnot⟩ | ⟨h12, _⟩ | ⟨h13, _⟩
  · exact absurd h₀ hnot
  · exact absurd h₀ hnot
  · obtain ⟨_, h0A, _, hEq⟩ := prop_case3_3_3_12 h12
    exact ⟨minRowShift K α₀ β₀, minRowShift_pos h333,
      {k : ℕ | k < minRowShift K α₀ β₀ ∧ a (α₀ + k) (β₀ + k) ∈ K},
      fun _ hk ↦ hk.1, h0A, hEq⟩
  · have hp := minRowShift_pos h333
    refine ⟨minRowShift K α₀ β₀, hp, {0},
      fun k hk ↦ by rw [Set.mem_singleton_iff] at hk; omega,
      Set.mem_singleton 0, ?_⟩
    refine (prop_case3_3_3_13 h13).trans (Subsemiheap.ext_mem fun x ↦ ?_)
    simp only [mem_periodicSubsemiheap_iff, Set.mem_singleton_iff, exists_eq_left,
      Nat.cast_zero, add_zero]

private lemma quadrantCut_col_isCase3_3_3 {K : Subsemiheap E} {r : ℕ}
    (hcol : colSpread K 0 0 = ⊤) (hr : a r 0 ∈ K) :
    IsCase3_3_3 (quadrantCut K r 0) r 0 := by
  have hcolTop : colSpread (quadrantCut K r 0) r 0 = ⊤ := by
    rw [colSpread_eq_top_iff]
    intro M
    obtain ⟨m, hm, hle⟩ := colSpread_eq_top_iff.mp hcol (M + r)
    simp only [zero_add] at hm
    refine ⟨m - r, mem_quadrantCut_iff.mpr ⟨?_, ?_, ?_⟩, by omega⟩
    · have hEq : (r : ℤ) + ((m - r : ℕ) : ℤ) = (m : ℤ) := by omega
      rwa [hEq]
    · simp only [a_left]; omega
    · simp only [a_right]; omega
  obtain ⟨ρ₀, hρ₀mem, hρ₀ge⟩ := colSpread_eq_top_iff.mp hcolTop 1
  have hρ₀pos : 0 < ρ₀ := by omega
  have hrCut : a r 0 ∈ quadrantCut K r 0 :=
    mem_quadrantCut_iff.mpr ⟨hr, by simp only [a_left]; omega, by simp only [a_right]; omega⟩
  have hgrid : gridSubsemiheap r 0 ρ₀ hρ₀pos ≤ quadrantCut K r 0 :=
    grid_subset_of_col_pair hρ₀pos hrCut hρ₀mem
  rw [isCase3_3_3_iff, isCase3_3_iff, isQuadrantWithMin_iff]
  refine ⟨⟨⟨fun i j hij ↦ ?_, ⟨0, hrCut⟩, ⟨r, hrCut⟩⟩, ?_, hcolTop⟩, ?_⟩
  · have h := (mem_quadrantCut_iff.mp hij).2
    simpa only [a_left, a_right] using h
  · rw [rowSpread_eq_top_iff]
    intro M
    refine ⟨M * ρ₀, ?_, Nat.le_mul_of_pos_right M hρ₀pos⟩
    have hg := hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, M, rfl⟩)
    simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul] using hg
  · rw [gammaBar_eq_top_iff]
    intro M
    refine ⟨M * ρ₀, ?_, Nat.le_mul_of_pos_right M hρ₀pos⟩
    have hg := hgrid (mem_gridSubsemiheap_iff.mpr ⟨M, M, rfl⟩)
    simpa only [Nat.cast_mul] using hg

private lemma quadrantCut_row_isCase3_3_3 {K : Subsemiheap E} {p : ℕ}
    (hrow : rowSpread K 0 0 = ⊤) (hp : a 0 p ∈ K) :
    IsCase3_3_3 (quadrantCut K 0 p) 0 p := by
  have hstar_col : colSpread (K.mapAntiEquiv starAntiEquiv) 0 0 = ⊤ := by
    rwa [colSpread_mapAntiEquiv_star]
  have hp_star : a p 0 ∈ K.mapAntiEquiv starAntiEquiv := mem_mapAntiEquiv_star_a_iff.mpr hp
  have h333 := quadrantCut_col_isCase3_3_3 hstar_col hp_star
  have hEq : (quadrantCut (K.mapAntiEquiv starAntiEquiv) p 0).mapAntiEquiv starAntiEquiv =
      quadrantCut K 0 p := by
    refine Subsemiheap.ext_mem fun x ↦ ?_
    rw [← a_eta x, mem_mapAntiEquiv_star_a_iff, mem_quadrantCut_iff, mem_quadrantCut_iff,
      mem_mapAntiEquiv_star_a_iff]
    simp only [a_left, a_right]
    tauto
  rw [← hEq]
  exact isCase3_3_3_mapAntiEquiv_star_iff.mpr h333

private lemma not_isCase3_3_3_1_zero {K : Subsemiheap E} (h : IsCase3_3_3_1 K 0 0) : False := by
  obtain ⟨h333, hrp, hpq⟩ := isCase3_3_3_1_iff.mp h
  obtain ⟨h33, _⟩ := isCase3_3_3_iff.mp h333
  obtain ⟨_, hrowTop, hcolTop⟩ := isCase3_3_iff.mp h33
  set r := minColShift K 0 0
  set p := minRowShift K 0 0
  set q := minDiagShift K 0 0
  have hrpos : 0 < r := minColShift_pos h333
  have hrMem : a r 0 ∈ K := by simpa only [zero_add] using mem_minColShift h333
  have hpMem : a 0 p ∈ K := by simpa only [zero_add] using mem_minRowShift h333
  have hqMem : a q q ∈ K := by simpa only [zero_add] using mem_minDiagShift h333
  have hK1_333 : IsCase3_3_3 (quadrantCut K r 0) r 0 := quadrantCut_col_isCase3_3_3 hcolTop hrMem
  have hK2_333 : IsCase3_3_3 (quadrantCut K 0 p) 0 p := quadrantCut_row_isCase3_3_3 hrowTop hpMem
  have hrCut : a r 0 ∈ quadrantCut K r 0 :=
    mem_quadrantCut_iff.mpr ⟨hrMem, by simp only [a_left]; omega, by simp only [a_right]; omega⟩
  have hpCut : a 0 p ∈ quadrantCut K 0 p :=
    mem_quadrantCut_iff.mpr ⟨hpMem, by simp only [a_left]; omega, by simp only [a_right]; omega⟩
  obtain ⟨ρ, hρpos, A₁, hA₁, h0A₁, hK1⟩ := periodicSubsemiheap_of_case3_3_3_corner hK1_333 hrCut
  obtain ⟨σ, hσpos, A₂, hA₂, h0A₂, hK2⟩ := periodicSubsemiheap_of_case3_3_3_corner hK2_333 hpCut
  have hagree : ∀ i j : ℤ, (r : ℤ) ≤ i → (p : ℤ) ≤ j →
      (a i j ∈ quadrantCut K r 0 ↔ a i j ∈ quadrantCut K 0 p) := fun i j hi hj ↦ by
    simp only [mem_quadrantCut_iff, a_left, a_right]
    constructor <;> intro hm <;> refine ⟨hm.1, by omega, by omega⟩
  have hK1_to_K2 : ∀ ℓ m : ℕ, p ≤ m * ρ →
      ∃ c : ℤ, (r : ℤ) + (p : ℤ) + ((ℓ : ℤ) - m) * ρ = c * σ := by
    intro ℓ m hm
    have hmem1 : a ((r : ℤ) + (ℓ : ℤ) * ρ) ((m : ℤ) * ρ) ∈ quadrantCut K r 0 := by
      rw [hK1, mem_periodicSubsemiheap_iff]
      refine ⟨0, h0A₁, mem_gridSubsemiheap_iff.mpr ⟨ℓ, m, ?_⟩⟩
      simp only [Nat.cast_zero, add_zero, zero_add]
    have hℓ_nonneg : (0 : ℤ) ≤ (ℓ : ℤ) * ρ :=
      mul_nonneg (Int.natCast_nonneg ℓ) (Int.natCast_nonneg ρ)
    have hm_ge : (p : ℤ) ≤ (m : ℤ) * ρ := by exact_mod_cast hm
    have hmem2 : a ((r : ℤ) + (ℓ : ℤ) * ρ) ((m : ℤ) * ρ) ∈ quadrantCut K 0 p :=
      (hagree _ _ (by omega) hm_ge).mp hmem1
    rw [hK2, mem_periodicSubsemiheap_iff] at hmem2
    rcases hmem2 with ⟨k, _, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ', m', hEq⟩
    rw [a_inj] at hEq
    refine ⟨(ℓ' : ℤ) - m', ?_⟩
    linarith
  have hK2_to_K1 : ∀ ℓ m : ℕ, r ≤ ℓ * σ →
      ∃ d : ℤ, ((ℓ : ℤ) - m) * σ - ((r : ℤ) + (p : ℤ)) = d * ρ := by
    intro ℓ m hℓ
    have hmem2 : a ((ℓ : ℤ) * σ) ((p : ℤ) + (m : ℤ) * σ) ∈ quadrantCut K 0 p := by
      rw [hK2, mem_periodicSubsemiheap_iff]
      refine ⟨0, h0A₂, mem_gridSubsemiheap_iff.mpr ⟨ℓ, m, ?_⟩⟩
      simp only [Nat.cast_zero, add_zero, zero_add]
    have hm_nonneg : (0 : ℤ) ≤ (m : ℤ) * σ :=
      mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
    have hℓ_ge : (r : ℤ) ≤ (ℓ : ℤ) * σ := by exact_mod_cast hℓ
    have hmem1 : a ((ℓ : ℤ) * σ) ((p : ℤ) + (m : ℤ) * σ) ∈ quadrantCut K r 0 :=
      (hagree _ _ hℓ_ge (by omega)).mpr hmem2
    rw [hK1, mem_periodicSubsemiheap_iff] at hmem1
    rcases hmem1 with ⟨j, _, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ', m', hEq⟩
    rw [a_inj] at hEq
    refine ⟨(ℓ' : ℤ) - m', ?_⟩
    linarith
  obtain ⟨c₁, hc₁⟩ := hK1_to_K2 0 p (Nat.le_mul_of_pos_right p hρpos)
  obtain ⟨c₂, hc₂⟩ := hK1_to_K2 1 p (Nat.le_mul_of_pos_right p hρpos)
  have hσ_dvd_ρ : σ ∣ ρ := by
    have hz : (σ : ℤ) ∣ (ρ : ℤ) := ⟨c₂ - c₁, by push_cast at hc₁ hc₂; linarith⟩
    exact Int.ofNat_dvd.mp hz
  obtain ⟨d₁, hd₁⟩ := hK2_to_K1 r 0 (Nat.le_mul_of_pos_right r hσpos)
  obtain ⟨d₂, hd₂⟩ := hK2_to_K1 r 1 (Nat.le_mul_of_pos_right r hσpos)
  have hρ_dvd_σ : ρ ∣ σ := by
    have hz : (ρ : ℤ) ∣ (σ : ℤ) := ⟨d₁ - d₂, by push_cast at hd₁ hd₂; linarith⟩
    exact Int.ofNat_dvd.mp hz
  have hρσ : ρ = σ := Nat.dvd_antisymm hρ_dvd_σ hσ_dvd_ρ
  have hqK2 : a q q ∈ quadrantCut K 0 p :=
    mem_quadrantCut_iff.mpr ⟨hqMem, by simp only [a_left]; omega, by simp only [a_right]; omega⟩
  rw [hK2, mem_periodicSubsemiheap_iff] at hqK2
  rcases hqK2 with ⟨k, _, hgrid⟩
  rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ', m', hEq⟩
  rw [a_inj] at hEq
  have hσ_dvd_p : σ ∣ p := by
    have hz : (σ : ℤ) ∣ (p : ℤ) := ⟨(ℓ' : ℤ) - m', by linarith⟩
    exact Int.ofNat_dvd.mp hz
  obtain ⟨m₀, hm₀⟩ := hσ_dvd_p
  have hrpMem : a r p ∈ K := by
    have hmem1 : a r p ∈ quadrantCut K r 0 := by
      rw [hK1, mem_periodicSubsemiheap_iff]
      refine ⟨0, h0A₁, mem_gridSubsemiheap_iff.mpr ⟨0, m₀, ?_⟩⟩
      rw [hρσ, hm₀]
      simp only [Nat.cast_zero, add_zero, zero_add, Nat.cast_mul]
      congr 1 <;> ring
    exact (mem_quadrantCut_iff.mp hmem1).1
  have h00 : a 0 0 ∈ K := by
    have ht := K.triple_mem hpMem hrpMem hrMem
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hEq' : (0 : ℤ) + (r : ℤ) + (p : ℤ) - (p : ℤ) - (r : ℤ) = 0 := by omega
    rwa [hEq'] at ht
  exact not_isCase3_3_3_1_of_corner_mem h h00

/-- **Lemma 3.17 (`lem:1230211`, `main.tex:2732`)**, first part: Case 3.3.3 subcase (1)
($r < p < q$) does not occur. -/
theorem not_isCase3_3_3_1 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_1 K α₀ β₀ := fun h ↦ by
  have h0 : IsCase3_3_3_1 (K.map (translateSemiheapEquiv (-α₀) (-β₀)).toSemiheapHom) 0 0 := by
    simpa only [add_neg_cancel] using
      (isCase3_3_3_1_map_translate_iff (K := K) (α₀ := α₀) (β₀ := β₀)
        (δ₁ := -α₀) (δ₂ := -β₀)).mpr h
  exact not_isCase3_3_3_1_zero h0

/-- **Lemma 3.17 (`lem:1230211`, `main.tex:2732`)**, second part: Case 3.3.3 subcase (2)
($p < r < q$) does not occur (star-dual to subcase (1)). -/
theorem not_isCase3_3_3_2 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_2 K α₀ β₀ :=
  fun h ↦ not_isCase3_3_3_1 (isCase3_3_3_1_mapAntiEquiv_star_iff.mpr h)

/-! ### Complete Case 3.3.3 Classification: Proposition 3.18 (`prop:0102221`) -/

/-- **Proposition 3.18 (`prop:0102221`, repaired — Erratum 6)**: every Case 3.3.3 subsemiheap
at $(\alpha_0, \beta_0)$ falls into either subcase (13) with $K = K_{\alpha_0, \beta_0}^p$, or
subcase (12) with $K = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$ where
$p = \mathrm{minRowShift}(K, \alpha_0, \beta_0) \ge 2$,
$A = \{k < p : a_{\alpha_0 + k, \beta_0 + k} \in K\}$, $0 \in A$, and
$\mathrm{minDiagShift}(K, \alpha_0, \beta_0) \in A$. -/
theorem prop_case3_3_3 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    (IsCase3_3_3_13 K α₀ β₀ ∧
      K = gridSubsemiheap α₀ β₀ (minRowShift K α₀ β₀) (minRowShift_pos h)) ∨
    (IsCase3_3_3_12 K α₀ β₀ ∧
      let p := minRowShift K α₀ β₀
      let A : Set ℕ := {k : ℕ | k < p ∧ a (α₀ + k) (β₀ + k) ∈ K}
      2 ≤ p ∧ 0 ∈ A ∧ minDiagShift K α₀ β₀ ∈ A ∧
      K = periodicSubsemiheap α₀ β₀ p (minRowShift_pos h) A (fun _ hk ↦ hk.1)) := by
  rcases case3_3_3_surviving_subcases h with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h12, _⟩ | ⟨h13, _⟩
  · exact absurd h1 not_isCase3_3_3_1
  · exact absurd h2 not_isCase3_3_3_2
  · exact Or.inr ⟨h12, prop_case3_3_3_12 h12⟩
  · exact Or.inl ⟨h13, prop_case3_3_3_13 h13⟩

/-- Every Case 3.3.3 subsemiheap at $(\alpha_0, \beta_0)$ necessarily contains the corner
$a_{\alpha_0, \beta_0}$. -/
theorem mem_corner_of_isCase3_3_3 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    a α₀ β₀ ∈ K := by
  rcases prop_case3_3_3 h with ⟨h13, _⟩ | ⟨h12, _⟩
  · exact mem_corner_of_isCase3_3_3_13 h13
  · exact mem_corner_of_isCase3_3_3_12 h12

/-- Converse to Proposition 3.18: every unshifted periodic subsemiheap
$\bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$ with $p > 0$ and $0 \in A \subseteq
\{0, \dots, p - 1\}$ lies in Case 3.3.3 at $(\alpha_0, \beta_0)$. -/
theorem isCase3_3_3_periodicSubsemiheap (α₀ β₀ : ℤ) (p : ℕ) (hp : 0 < p)
    (A : Set ℕ) (hA : ∀ k ∈ A, k < p) (h0A : 0 ∈ A) :
    IsCase3_3_3 (periodicSubsemiheap α₀ β₀ p hp A hA) α₀ β₀ := by
  have hgrid : gridSubsemiheap α₀ β₀ p hp ≤ periodicSubsemiheap α₀ β₀ p hp A hA :=
    fun x hx ↦ mem_periodicSubsemiheap_iff.mpr
      ⟨0, h0A, by simpa only [Nat.cast_zero, add_zero] using hx⟩
  rw [isCase3_3_3_iff, isCase3_3_iff, isQuadrantWithMin_iff]
  refine ⟨⟨⟨fun i j hij ↦ ?_,
    ⟨β₀, hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩)⟩,
    ⟨α₀, hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩)⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [mem_periodicSubsemiheap_iff] at hij
    rcases hij with ⟨k, _, hmem⟩
    rw [mem_gridSubsemiheap_iff_mod] at hmem
    simp only [a_left, a_right] at hmem
    omega
  · rw [rowSpread_eq_top_iff]
    intro M
    refine ⟨M * p, ?_, Nat.le_mul_of_pos_right M hp⟩
    have hg := hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, M, rfl⟩)
    simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul] using hg
  · rw [colSpread_eq_top_iff]
    intro M
    refine ⟨M * p, ?_, Nat.le_mul_of_pos_right M hp⟩
    have hg := hgrid (mem_gridSubsemiheap_iff.mpr ⟨M, 0, rfl⟩)
    simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_mul] using hg
  · rw [gammaBar_eq_top_iff]
    intro M
    refine ⟨M * p, ?_, Nat.le_mul_of_pos_right M hp⟩
    have hg := hgrid (mem_gridSubsemiheap_iff.mpr ⟨M, M, rfl⟩)
    simpa only [Nat.cast_mul] using hg

/-- Unified biconditional characterization of Case 3.3.3 (`prop:0102221`, repaired):
$K$ lies in Case 3.3.3 at $(\alpha_0, \beta_0)$ if and only if
$K = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$ for some $p > 0$ and
$A \subseteq \{0, \dots, p - 1\}$ with $0 \in A$. -/
theorem isCase3_3_3_iff_periodicSubsemiheap {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3 K α₀ β₀ ↔
      ∃ (p : ℕ) (hp : 0 < p) (A : Set ℕ) (hA : ∀ k ∈ A, k < p),
        0 ∈ A ∧ K = periodicSubsemiheap α₀ β₀ p hp A hA :=
  ⟨fun h ↦ periodicSubsemiheap_of_case3_3_3_corner h (mem_corner_of_isCase3_3_3 h),
   fun ⟨p, hp, A, hA, h0A, hEq⟩ ↦ hEq ▸ isCase3_3_3_periodicSubsemiheap α₀ β₀ p hp A hA h0A⟩

end Papers.arxiv_2203_06564

end
