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

/-!
# Section 3 (Part 2): Elimination of Cases 1.2–3.3.2, Erratum 5, and Case 3.3.3 Subcases

Formalizes Section 3 (Part 2) of Robert Pluta and Bernard Russo, *"Ternary rings of operators
arising from inverse semigroups"* (`arXiv:2203.06564`, `main.tex:1729-2068`):

1. **Elimination of Cases 1.2–3.2 (Lemmas 3.7–3.11)**:
   - Lemma 3.7 (`lem:1211211`): `not_isCase1_2`, `not_isCase1_3`.
   - Lemma 3.8 (`lem:1211212`): `not_isCase2_1`.
   - Lemma 3.9 (`lem:1211213`): `not_isCase2_2`.
   - Lemma 3.10 (`lem:1211214`): `not_isCase2_3`, `not_isCase2_of_quadrant`.
   - Lemma 3.11 (`lem:1211215`): `not_isCase3_1`, `not_isCase3_2`.
2. **Proposition 3.12 (`prop:1217211`) and Erratum 5 (Case 3.3.1 Classification)**:
   - Valid parts: `not_isCase3_3_2` (Case 3.3.2 never occurs) and
     `not_isCase3_3_1_of_corner_mem` (Case 3.3.1 with $a_{\alpha_0, \beta_0} \in K$ never occurs).
   - Erratum 5 counterexample: `prop312_case331_counterexample` exhibits the diagonal-free shifted
     periodic subsemiheap `shiftedPeriodicSubsemiheap 0 0 2 _ 1 {0, 1} _` in Case 3.3.1.
   - Erratum 5 sharp repair: `case3_3_1_classification` and
     `isCase3_3_1_iff_shiftedPeriodicSubsemiheap` prove that a subsemiheap $K$ lies in Case 3.3.1
     at $(\alpha_0, \beta_0)$ if and only if
     $K = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + ((k + d) \bmod \sigma)}^\sigma$ for some
     $\sigma \ge 2$, $0 < d < \sigma$, and $A \subseteq \{0, \dots, \sigma - 1\}$ containing $0$
     and $\sigma - d$.
3. **Case 3.3.3 Minimal Shifts, 13-Subcase Partition, and Lemma 3.13 (`lem:1112211`)**:
   - Minimal positive shifts `minRowShift` ($p$), `minColShift` ($r$), and `minDiagShift` ($q$),
     their 13 ordering subcases `IsCase3_3_3_1`–`IsCase3_3_3_13`, exhaustive partition
     `case3_3_3_subcases_partition`, Equation `eq:1112211` (`triple_minShifts_cases`), and
     Lemma 3.13 (`lem_case3_3_3_elimination`, `case3_3_3_surviving_subcases`).

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 3):
  - Lemma 3.7 (`lem:1211211`, `main.tex:1729`): `not_isCase1_2`, `not_isCase1_3`.
  - Lemma 3.8 (`lem:1211212`, `main.tex:1824`): `not_isCase2_1`.
  - Lemma 3.9 (`lem:1211213`, `main.tex:1852`): `not_isCase2_2`.
  - Lemma 3.10 (`lem:1211214`, `main.tex:1876`): `not_isCase2_3`, `not_isCase2_of_quadrant`.
  - Lemma 3.11 (`lem:1211215`, `main.tex:1905`): `not_isCase3_1`, `not_isCase3_2`.
  - Proposition 3.12 (`prop:1217211`, `main.tex:1915`): `not_isCase3_3_2`,
    `not_isCase3_3_1_of_corner_mem`, `prop312_case331_counterexample`,
    `isCase3_3_1_shiftedPeriodicSubsemiheap`, `case3_3_1_classification`,
    `isCase3_3_1_iff_shiftedPeriodicSubsemiheap`.
  - Case 3.3.3 setup & Lemma 3.13 (`eq:1112211`, `lem:1112211`, `main.tex:1940-2068`):
    `minRowShift`, `minColShift`, `minDiagShift`, `IsCase3_3_3_1`–`IsCase3_3_3_13`,
    `case3_3_3_subcases_partition`, `triple_minShifts_cases`, `lem_case3_3_3_elimination`,
    `case3_3_3_surviving_subcases`.

## Formalization Notes

- Proposition 3.12 (`prop:1217211`, `main.tex:1915-1922`): Case 3.3.2 indeed does not occur, and
  Case 3.3.1 does not occur when $a_{\alpha_0, \beta_0} \in K$, but diagonal-free Case 3.3.1
  subsemiheaps do exist; witnessed by `prop312_case331_counterexample` and completely classified
  as `shiftedPeriodicSubsemiheap` with $\sigma \ge 2$, $0 < d < \sigma$, and
  $\{0, \sigma - d\} \subseteq A$ in `case3_3_1_classification` and
  `isCase3_3_1_iff_shiftedPeriodicSubsemiheap`.
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Section 3.6: Elimination of Cases 1.2–3.2 (Lemmas 3.7–3.11) -/

private lemma exists_pos_row_of_rowSpread_pos {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hpos : 0 < rowSpread K α₀ β₀) : ∃ p : ℕ, 0 < p ∧ a α₀ (β₀ + p) ∈ K := by
  by_contra hno
  push Not at hno
  have h0 : rowSpread K α₀ β₀ = 0 := by
    rw [rowSpread_eq_zero_iff]
    intro n hn
    by_contra hne
    exact hno n (Nat.pos_of_ne_zero hne) hn
  exact ne_of_gt hpos h0

private lemma exists_pos_col_of_colSpread_pos {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hpos : 0 < colSpread K α₀ β₀) : ∃ r : ℕ, 0 < r ∧ a (α₀ + r) β₀ ∈ K := by
  obtain ⟨r, hrpos, hr⟩ := exists_pos_row_of_rowSpread_pos
    (K := K.mapAntiEquiv starAntiEquiv) (α₀ := β₀) (β₀ := α₀)
    (by rwa [rowSpread_mapAntiEquiv_star])
  exact ⟨r, hrpos, mem_mapAntiEquiv_star_a_iff.mp hr⟩

private lemma not_rowSpread_eq_zero_of_colSpread_pos {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hq : IsQuadrantWithMin K α₀ β₀) (hr0 : rowSpread K α₀ β₀ = 0)
    (hcpos : 0 < colSpread K α₀ β₀) : False := by
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero hq hr0
  obtain ⟨r, hrpos, hr⟩ := exists_pos_col_of_colSpread_pos hcpos
  have hx1 := (lem_two_points_le h₀ hr (by omega) le_rfl).1
  have hl : α₀ + β₀ - β₀ = α₀ := by omega
  have hrEq : β₀ + (α₀ + (r : ℤ)) - α₀ = β₀ + r := by omega
  rw [hl, hrEq] at hx1
  have hr0' := rowSpread_eq_zero_iff.mp hr0 r hx1
  omega

private lemma not_rowSpread_finite_of_colSpread_pos {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hrpos : 0 < rowSpread K α₀ β₀) (hrlt : rowSpread K α₀ β₀ < ⊤)
    (hcpos : 0 < colSpread K α₀ β₀) : False := by
  obtain ⟨p, hppos, _, hpmem, hpmax⟩ := rowSpread_pos_and_lt_top_iff.mp ⟨hrpos, hrlt⟩
  obtain ⟨r, hrpos', hrmem⟩ := exists_pos_col_of_colSpread_pos hcpos
  have hx1 := (lem_two_points_ge hpmem hrmem (by omega) (by omega)).1
  have hEq : β₀ + (p : ℤ) + (α₀ + (r : ℤ) - α₀) + (β₀ + (p : ℤ) - β₀) =
      β₀ + ((2 * p + r : ℕ) : ℤ) := by push_cast; omega
  rw [hEq] at hx1
  have hle := hpmax (2 * p + r) hx1
  omega

/-- **Lemma 3.7 (`lem:1211211`, `main.tex:1729`)**, first part: Case 1.2 does not occur. -/
theorem not_isCase1_2 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase1_2 K α₀ β₀ := fun h ↦ by
  obtain ⟨hq, hr0, hcpos, _⟩ := isCase1_2_iff.mp h
  exact not_rowSpread_eq_zero_of_colSpread_pos hq hr0 hcpos

/-- **Lemma 3.7 (`lem:1211211`, `main.tex:1729`)**, second part: Case 1.3 does not occur. -/
theorem not_isCase1_3 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase1_3 K α₀ β₀ := fun h ↦ by
  obtain ⟨hq, hr0, hctop⟩ := isCase1_3_iff.mp h
  exact not_rowSpread_eq_zero_of_colSpread_pos hq hr0 (by rw [hctop]; exact bot_lt_top)

/-- **Lemma 3.8 (`lem:1211212`, `main.tex:1824`)**: Case 2.1 does not occur. -/
theorem not_isCase2_1 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase2_1 K α₀ β₀ := fun h ↦ by
  obtain ⟨hq, hrpos, hrlt, hc0⟩ := isCase2_1_iff.mp h
  exact not_isCase1_2 (K := K.mapAntiEquiv starAntiEquiv) (α₀ := β₀) (β₀ := α₀)
    (isCase1_2_iff.mpr ⟨isQuadrantWithMin_mapAntiEquiv_star_iff.mpr hq,
     by rw [rowSpread_mapAntiEquiv_star]; exact hc0,
     by rw [colSpread_mapAntiEquiv_star]; exact hrpos,
     by rw [colSpread_mapAntiEquiv_star]; exact hrlt⟩)

/-- **Lemma 3.9 (`lem:1211213`, `main.tex:1852`)**: Case 2.2 does not occur. -/
theorem not_isCase2_2 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase2_2 K α₀ β₀ := fun h ↦ by
  obtain ⟨_, hrpos, hrlt, hcpos, _⟩ := isCase2_2_iff.mp h
  exact not_rowSpread_finite_of_colSpread_pos hrpos hrlt hcpos

/-- **Lemma 3.10 (`lem:1211214`, `main.tex:1876`)**: Case 2.3 does not occur. -/
theorem not_isCase2_3 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase2_3 K α₀ β₀ := fun h ↦ by
  obtain ⟨_, hrpos, hrlt, hctop⟩ := isCase2_3_iff.mp h
  exact not_rowSpread_finite_of_colSpread_pos hrpos hrlt (by rw [hctop]; exact bot_lt_top)

/-- **Lemma 3.10 (`lem:1211214`, `main.tex:1876`)**, consequence: Case 2
($\beta_0 < \overline{\beta} < \infty$) does not occur. -/
theorem not_isCase2_of_quadrant {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    ¬ (IsCase2_1 K α₀ β₀ ∨ IsCase2_2 K α₀ β₀ ∨ IsCase2_3 K α₀ β₀) := by
  rintro (h | h | h)
  · exact not_isCase2_1 h
  · exact not_isCase2_2 h
  · exact not_isCase2_3 h

/-- **Lemma 3.11 (`lem:1211215`, `main.tex:1905`)**, first part: Case 3.1 does not occur
(star-dual to Case 1.3). -/
theorem not_isCase3_1 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_1 K α₀ β₀ := fun h ↦ by
  obtain ⟨hq, hrtop, hc0⟩ := isCase3_1_iff.mp h
  exact not_isCase1_3 (K := K.mapAntiEquiv starAntiEquiv) (α₀ := β₀) (β₀ := α₀)
    (isCase1_3_iff.mpr ⟨isQuadrantWithMin_mapAntiEquiv_star_iff.mpr hq,
     by rw [rowSpread_mapAntiEquiv_star]; exact hc0,
     by rw [colSpread_mapAntiEquiv_star]; exact hrtop⟩)

/-- **Lemma 3.11 (`lem:1211215`, `main.tex:1905`)**, second part: Case 3.2 does not occur
(star-dual to Case 2.3). -/
theorem not_isCase3_2 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_2 K α₀ β₀ := fun h ↦ by
  obtain ⟨hq, hrtop, hcpos, hclt⟩ := isCase3_2_iff.mp h
  exact not_isCase2_3 (K := K.mapAntiEquiv starAntiEquiv) (α₀ := β₀) (β₀ := α₀)
    (isCase2_3_iff.mpr ⟨isQuadrantWithMin_mapAntiEquiv_star_iff.mpr hq,
     by rw [rowSpread_mapAntiEquiv_star]; exact hcpos,
     by rw [rowSpread_mapAntiEquiv_star]; exact hclt,
     by rw [colSpread_mapAntiEquiv_star]; exact hrtop⟩)

/-! ### Section 3.7: Proposition 3.12 (`prop:1217211`) and Erratum 5 (Case 3.3.1 Classification) -/

/-- **Proposition 3.12 (`prop:1217211`, `main.tex:1915`)**, valid part 1: Case 3.3.2
($\overline{\beta} = \infty$, $\overline{\alpha} = \infty$, $0 < \overline{\gamma} < \infty$)
does not occur. -/
theorem not_isCase3_3_2 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_2 K α₀ β₀ := by
  intro h
  obtain ⟨h33, hγpos, hγlt⟩ := isCase3_3_2_iff.mp h
  obtain ⟨_, hrtop, _⟩ := isCase3_3_iff.mp h33
  obtain ⟨γ, hγp, _, hγmem, _⟩ := gammaBar_pos_and_lt_top_iff.mp ⟨hγpos, hγlt⟩
  obtain ⟨n, hnmem, hnle⟩ := rowSpread_eq_top_iff.mp hrtop (γ + 1)
  have hx3 := (lem_two_points_ge hnmem hγmem (by omega) (by omega)).2.2.1
  have hEq : β₀ + (n : ℤ) + (α₀ + (γ : ℤ)) - α₀ = β₀ + ((n + γ : ℕ) : ℤ) := by
    push_cast; omega
  rw [hEq] at hx3
  have hEq' := no_other_in_diag_row_of_gammaBar_lt_top hγlt hγmem hx3
  omega

/-- **Proposition 3.12 (`prop:1217211`, `main.tex:1915`)**, valid part 2: Case 3.3.1 with
$a_{\alpha_0, \beta_0} \in K$ does not occur. -/
theorem not_isCase3_3_1_of_corner_mem {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_1 K α₀ β₀) (h₀ : a α₀ β₀ ∈ K) : False := by
  obtain ⟨h33, hγ0⟩ := isCase3_3_1_iff.mp h
  obtain ⟨_, hrtop, _⟩ := isCase3_3_iff.mp h33
  obtain ⟨n, hnmem, hnle⟩ := rowSpread_eq_top_iff.mp hrtop 1
  have hdiag := (diag_mem_of_corner_mem h₀ (m := 0) (n := n)
    (by simpa only [add_zero] using hnmem) le_rfl (Int.natCast_nonneg n)).2
  exact gammaBar_eq_zero_iff.mp hγ0 n (by omega) hdiag

/-- Every Case 3.3.1 subsemiheap omits the corner $a_{\alpha_0, \beta_0}$. -/
theorem not_mem_corner_of_isCase3_3_1 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_1 K α₀ β₀) : a α₀ β₀ ∉ K :=
  fun h₀ ↦ not_isCase3_3_1_of_corner_mem h h₀

/-- Every Case 3.3.1 subsemiheap is completely disjoint from the main diagonal
$\{a_{\alpha_0 + k, \beta_0 + k} : k \in \mathbb{N}\}$. -/
theorem diag_notMem_of_isCase3_3_1 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_1 K α₀ β₀) (k : ℕ) : a (α₀ + k) (β₀ + k) ∉ K := by
  by_cases hk : k = 0
  · subst hk
    simpa only [Nat.cast_zero, add_zero] using not_mem_corner_of_isCase3_3_1 h
  · exact gammaBar_eq_zero_iff.mp (isCase3_3_1_iff.mp h).2 k (Nat.pos_of_ne_zero hk)

/-- Every `shiftedPeriodicSubsemiheap` with $\sigma \ge 2$, $0 < d < \sigma$, and
$\{0, \sigma - d\} \subseteq A \subseteq \{0, \dots, \sigma - 1\}$ lies in Case 3.3.1 at
$(\alpha_0, \beta_0)$. -/
theorem isCase3_3_1_shiftedPeriodicSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 2 ≤ σ)
    (d : ℕ) (hd0 : 0 < d) (hd : d < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ)
    (h0A : 0 ∈ A) (hsubA : σ - d ∈ A) :
    IsCase3_3_1 (shiftedPeriodicSubsemiheap α₀ β₀ σ (by omega) d A hA) α₀ β₀ := by
  have hσpos : 0 < σ := by omega
  have hsub_mod : ((σ - d) + d) % σ = 0 := by
    rw [Nat.sub_add_cancel (le_of_lt hd), Nat.mod_self]
  have h0_mod : (0 + d) % σ = d := by rw [zero_add, Nat.mod_eq_of_lt hd]
  rw [isCase3_3_1_iff, isCase3_3_iff, isQuadrantWithMin_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i j hij
    rw [mem_shiftedPeriodicSubsemiheap_iff] at hij
    rcases hij with ⟨k, _, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, hEq⟩
    rw [a_inj] at hEq
    have hℓ : (0 : ℤ) ≤ (ℓ : ℤ) * σ := mul_nonneg (Int.natCast_nonneg ℓ) (Int.natCast_nonneg σ)
    have hm : (0 : ℤ) ≤ (m : ℤ) * σ := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
    omega
  · refine ⟨β₀ + d, mem_shiftedPeriodicSubsemiheap_iff.mpr
      ⟨0, h0A, mem_gridSubsemiheap_iff.mpr ⟨0, 0, ?_⟩⟩⟩
    rw [h0_mod]
    simp only [Nat.cast_zero, add_zero, zero_mul]
  · refine ⟨α₀ + (σ - d : ℕ), mem_shiftedPeriodicSubsemiheap_iff.mpr
      ⟨σ - d, hsubA, mem_gridSubsemiheap_iff.mpr ⟨0, 0, ?_⟩⟩⟩
    rw [hsub_mod]
    simp only [Nat.cast_zero, add_zero, zero_mul]
  · rw [rowSpread_eq_top_iff]
    intro M
    refine ⟨d + M * σ, mem_shiftedPeriodicSubsemiheap_iff.mpr
      ⟨0, h0A, mem_gridSubsemiheap_iff.mpr ⟨0, M, ?_⟩⟩, ?_⟩
    · rw [h0_mod]
      simp only [Nat.cast_zero, add_zero, zero_mul]
      congr 1; push_cast; ring
    · have : M ≤ M * σ := Nat.le_mul_of_pos_right M hσpos
      omega
  · rw [colSpread_eq_top_iff]
    intro M
    refine ⟨(σ - d) + M * σ, mem_shiftedPeriodicSubsemiheap_iff.mpr
      ⟨σ - d, hsubA, mem_gridSubsemiheap_iff.mpr ⟨M, 0, ?_⟩⟩, ?_⟩
    · rw [hsub_mod]
      simp only [Nat.cast_zero, add_zero, zero_mul]
      congr 1; push_cast; ring
    · have : M ≤ M * σ := Nat.le_mul_of_pos_right M hσpos
      omega
  · rw [gammaBar_eq_zero_iff]
    intro n _ hn
    rw [mem_shiftedPeriodicSubsemiheap_iff] at hn
    rcases hn with ⟨k, _, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, hEq⟩
    rw [a_inj] at hEq
    set r := (k + d) % σ
    have hdiff : (r : ℤ) + (m : ℤ) * σ - ((k : ℤ) + (ℓ : ℤ) * σ) = 0 := by omega
    have hmod : ((r : ℤ) - (k : ℤ)) % (σ : ℤ) = 0 := by
      have : (r : ℤ) - (k : ℤ) = ((ℓ : ℤ) - m) * (σ : ℤ) := by linarith
      rw [this, Int.mul_emod_left]
    have hrem : (r : ℤ) = (k : ℤ) + (d : ℤ) - (((k + d) / σ : ℕ) : ℤ) * (σ : ℤ) := by
      have hdm : ((k + d) / σ) * σ + r = k + d := by
        simpa [r, mul_comm] using Nat.div_add_mod (k + d) σ
      have hdmz : ((((k + d) / σ : ℕ) : ℤ) * (σ : ℤ)) + (r : ℤ) = (k : ℤ) + (d : ℤ) := by
        exact_mod_cast hdm
      linarith
    have hdiv : ((r : ℤ) - (k : ℤ)) % (σ : ℤ) = (d : ℤ) % (σ : ℤ) := by
      rw [show (r : ℤ) - (k : ℤ) = (d : ℤ) + (-(((k + d) / σ : ℕ) : ℤ)) * (σ : ℤ) by linarith,
        Int.add_mul_emod_self_right]
    rw [hdiv, Int.emod_eq_of_lt (Int.natCast_nonneg d) (by exact_mod_cast hd)] at hmod
    omega

/-- **Erratum 5 counterexample to Proposition 3.12 (`prop:1217211`, `main.tex:1915`)**:
the shifted periodic subsemiheap $K = K_{0, 1}^2 \cup K_{1, 0}^2 =
\{a_{i, j} : i, j \ge 0 \land i - j \equiv 1 \pmod{2}\}$ lies in Case 3.3.1 at $(0, 0)$ (with
$\overline{\beta} = \infty$, $\overline{\alpha} = \infty$, $\overline{\gamma} = 0$, and
completely empty main diagonal). -/
theorem prop312_case331_counterexample :
    let hA : ∀ k ∈ ({0, 1} : Set ℕ), k < 2 := fun k hk ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk; omega
    let K := shiftedPeriodicSubsemiheap 0 0 2 (by decide) 1 {0, 1} hA
    IsCase3_3_1 K 0 0 ∧ (∀ k : ℕ, a k k ∉ K) := by
  intro hA K
  have h331 : IsCase3_3_1 K 0 0 :=
    isCase3_3_1_shiftedPeriodicSubsemiheap 0 0 2 le_rfl 1 Nat.zero_lt_one (by decide) {0, 1} hA
      (Set.mem_insert 0 {1}) (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
  exact ⟨h331, fun k ↦ by simpa only [zero_add] using diag_notMem_of_isCase3_3_1 h331 k⟩

private lemma diagOffset_triple (x y z : E) :
    (Semiheap.triple x y z).right - (Semiheap.triple x y z).left =
      (x.right - x.left) - (y.right - y.left) + (z.right - z.left) := by
  rw [triple_E_eq]
  simp only [ExtendedBicyclic.mul_left, ExtendedBicyclic.mul_right,
    ExtendedBicyclic.star_left, ExtendedBicyclic.star_right]
  omega

private lemma mem_diffSet_zsmul {K : Subsemiheap E} {x₀ : E} (hx₀ : x₀ ∈ K)
    {t : ℤ} (ht : ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = t) :
    ∀ c : ℤ, ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = c * t := by
  have h0 : ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = 0 := ⟨x₀, hx₀, by omega⟩
  have hneg : ∀ s : ℤ, (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s) →
      ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = -s := by
    rintro s ⟨x, hx, rfl⟩
    refine ⟨Semiheap.triple x₀ x x₀, K.triple_mem hx₀ hx hx₀, ?_⟩
    rw [diagOffset_triple]; omega
  have hadd : ∀ s₁ s₂ : ℤ,
      (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s₁) →
      (∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s₂) →
      ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = s₁ + s₂ := by
    rintro s₁ s₂ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩
    refine ⟨Semiheap.triple x₁ x₀ x₂, K.triple_mem hx₁ hx₀ hx₂, ?_⟩
    rw [diagOffset_triple]; omega
  have hnat : ∀ n : ℕ, ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = (n : ℤ) * t := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, zero_mul] using h0
    | succ n ih =>
      have h' := hadd ((n : ℤ) * t) t ih ht
      simpa only [Nat.cast_succ, add_mul, one_mul] using h'
  intro c
  rcases Int.natAbs_eq c with hc | hc
  · rw [hc]; exact hnat c.natAbs
  · rw [hc, neg_mul]; exact hneg _ (hnat c.natAbs)

private lemma row_shift_add_mul {K : Subsemiheap E} {J σ : ℕ}
    (hJ : a 0 J ∈ K) (hJσ : a 0 (J + σ) ∈ K) {r s : ℤ} (hr : 0 ≤ r) (hmem : a r s ∈ K) :
    ∀ ℓ : ℕ, a (r + (ℓ : ℤ) * σ) s ∈ K := by
  intro ℓ
  induction ℓ with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hmem
  | succ ℓ ih =>
    have ht := K.triple_mem hJ hJσ ih
    rw [triple_a_case3 (by omega) (by
      have : (0 : ℤ) ≤ (ℓ : ℤ) * σ := mul_nonneg (Int.natCast_nonneg ℓ) (Int.natCast_nonneg σ)
      omega)] at ht
    have hEq : 0 + ((J : ℤ) + σ) - (J : ℤ) + (r + (ℓ : ℤ) * σ) - 0 =
        r + (((ℓ + 1 : ℕ) : ℤ) * σ) := by push_cast; ring
    rwa [hEq] at ht

private lemma row_shift_sub_mod {K : Subsemiheap E} {J σ : ℕ} (hσ : 0 < σ)
    (hJ : a 0 J ∈ K) (hJσ : a 0 (J + σ) ∈ K) {s : ℤ} :
    ∀ n : ℕ, a n s ∈ K → a (n % σ : ℕ) s ∈ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hlt : n < σ
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hle : σ ≤ n := not_lt.mp hlt
      have ht := K.triple_mem hJσ hJ hn
      rw [triple_a_case2 (by omega) (by omega)] at ht
      have hEq : 0 + (n : ℤ) - 0 - ((J : ℤ) + σ) + (J : ℤ) = ((n - σ : ℕ) : ℤ) := by omega
      rw [hEq] at ht
      have hrec := ih (n - σ) (by omega) ht
      rw [Nat.mod_eq_sub_mod hle]
      exact hrec

private lemma col_shift_add_mul {K : Subsemiheap E} {I σ : ℕ}
    (hI : a I 0 ∈ K) (hIσ : a (I + σ) 0 ∈ K) {r s : ℤ} (hs : 0 ≤ s) (hmem : a r s ∈ K) :
    ∀ m : ℕ, a r (s + (m : ℤ) * σ) ∈ K := by
  intro m
  induction m with
  | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using hmem
  | succ m ih =>
    have hm : (0 : ℤ) ≤ (m : ℤ) * σ := mul_nonneg (Int.natCast_nonneg m) (Int.natCast_nonneg σ)
    have ht := K.triple_mem ih hIσ hI
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hEq : 0 + ((I : ℤ) + σ) + (s + (m : ℤ) * σ) - 0 - (I : ℤ) =
        s + (((m + 1 : ℕ) : ℤ) * σ) := by push_cast; ring
    rwa [hEq] at ht

private lemma col_shift_sub_mod {K : Subsemiheap E} {I σ : ℕ} (hσ : 0 < σ)
    (hI : a I 0 ∈ K) (hIσ : a (I + σ) 0 ∈ K) {r : ℤ} :
    ∀ n : ℕ, a r n ∈ K → a r (n % σ : ℕ) ∈ K := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hlt : n < σ
    · rwa [Nat.mod_eq_of_lt hlt]
    · have hle : σ ≤ n := not_lt.mp hlt
      have ht := K.triple_mem hn hI hIσ
      rw [triple_a_case1 (by omega) (by omega)] at ht
      have hEq : 0 + (I : ℤ) + (n : ℤ) - 0 - ((I : ℤ) + σ) = ((n - σ : ℕ) : ℤ) := by omega
      rw [hEq] at ht
      have hrec := ih (n - σ) (by omega) ht
      rw [Nat.mod_eq_sub_mod hle]
      exact hrec

private lemma mod_eq_of_sub_emod {σ d k s' : ℕ} (hd : d < σ) (hs' : s' < σ)
    (hmod : ((s' : ℤ) - (k : ℤ)) % (σ : ℤ) = (d : ℤ)) : s' = (k + d) % σ := by
  have h1 : (s' : ℤ) % (σ : ℤ) = ((k : ℤ) + (d : ℤ)) % (σ : ℤ) := by
    calc (s' : ℤ) % (σ : ℤ)
        = (((s' : ℤ) - (k : ℤ)) + (k : ℤ)) % (σ : ℤ) := by rw [sub_add_cancel]
      _ = ((((s' : ℤ) - (k : ℤ)) % (σ : ℤ)) + (k : ℤ) % (σ : ℤ)) % (σ : ℤ) := Int.add_emod _ _ _
      _ = ((d : ℤ) % (σ : ℤ) + (k : ℤ) % (σ : ℤ)) % (σ : ℤ) := by
          rw [hmod, Int.emod_eq_of_lt (Int.natCast_nonneg d) (by exact_mod_cast hd)]
      _ = ((d : ℤ) + (k : ℤ)) % (σ : ℤ) := (Int.add_emod _ _ _).symm
      _ = ((k : ℤ) + (d : ℤ)) % (σ : ℤ) := by rw [add_comm]
  have h2 : (s' : ℤ) % (σ : ℤ) = (s' : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg s') (by exact_mod_cast hs')
  have h3 : ((k : ℤ) + (d : ℤ)) % (σ : ℤ) = (((k + d) % σ : ℕ) : ℤ) := by exact_mod_cast rfl
  omega

private lemma case3_3_1_classification_zero {K : Subsemiheap E} (h : IsCase3_3_1 K 0 0) :
    ∃ (σ : ℕ) (hσ : 2 ≤ σ) (d : ℕ) (_ : d < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
      0 < d ∧ 0 ∈ A ∧ σ - d ∈ A ∧
      K = shiftedPeriodicSubsemiheap 0 0 σ (by omega) d A hA := by
  obtain ⟨h33, _⟩ := isCase3_3_1_iff.mp h
  obtain ⟨hq, hrtop, hctop⟩ := isCase3_3_iff.mp h33
  have hbdd : ∀ i j : ℤ, a i j ∈ K → 0 ≤ i ∧ 0 ≤ j := (isQuadrantWithMin_iff.mp hq).1
  have hdiag : ∀ k : ℕ, a k k ∉ K := fun k ↦ by
    simpa only [zero_add] using diag_notMem_of_isCase3_3_1 h k
  obtain ⟨n₀, hn₀mem, hn₀le⟩ := rowSpread_eq_top_iff.mp hrtop 1
  simp only [zero_add] at hn₀mem
  obtain ⟨n₁, hn₁mem, hn₁le⟩ := rowSpread_eq_top_iff.mp hrtop (n₀ + 1)
  simp only [zero_add] at hn₁mem
  let x₀ : E := a 0 n₀
  have hx₀ : x₀ ∈ K := hn₀mem
  have hx₀off : x₀.right - x₀.left = (n₀ : ℤ) := by simp [x₀]
  have hex_pos : ∃ k : ℕ, 0 < k ∧ ∃ x ∈ K, (x.right - x.left) - (n₀ : ℤ) = (k : ℤ) :=
    ⟨n₁ - n₀, by omega, a 0 n₁, hn₁mem, by simp [a_left, a_right]; omega⟩
  classical
  let σ : ℕ := Nat.find hex_pos
  have hσspec := Nat.find_spec hex_pos
  have hσpos : 0 < σ := hσspec.1
  obtain ⟨x₁, hx₁, hx₁off'⟩ := hσspec.2
  have hx₁off : (x₁.right - x₁.left) - (n₀ : ℤ) = (σ : ℤ) := hx₁off'
  have hx₁diff : ∃ x ∈ K, (x.right - x.left) - (x₀.right - x₀.left) = (σ : ℤ) :=
    ⟨x₁, hx₁, by rw [hx₀off]; exact hx₁off⟩
  have hσmin : ∀ k : ℕ, 0 < k → (∃ x ∈ K, (x.right - x.left) - (n₀ : ℤ) = (k : ℤ)) → σ ≤ k :=
    fun k hk hxk ↦ Nat.find_min' hex_pos ⟨hk, hxk⟩
  have hdiff_mem : ∀ x ∈ K, (σ : ℤ) ∣ (x.right - x.left) - (n₀ : ℤ) := by
    intro x hx
    set t := (x.right - x.left) - (n₀ : ℤ)
    set rem := t % (σ : ℤ)
    have hrem0 : 0 ≤ rem := Int.emod_nonneg t (by exact_mod_cast (ne_of_gt hσpos))
    have hremlt : rem < (σ : ℤ) := Int.emod_lt_of_pos t (by exact_mod_cast hσpos)
    obtain ⟨y, hy, hyoff⟩ := mem_diffSet_zsmul hx₀ hx₁diff (-(t / σ))
    rw [hx₀off] at hyoff
    have hcomb : ∃ z ∈ K, (z.right - z.left) - (n₀ : ℤ) = rem := by
      refine ⟨Semiheap.triple x x₀ y, K.triple_mem hx hx₀ hy, ?_⟩
      rw [diagOffset_triple, hx₀off]
      have hdiv := Int.emod_add_mul_ediv t (σ : ℤ)
      linarith
    have hrem_zero : rem = 0 := by
      by_contra hne
      have hle := hσmin rem.toNat (by omega) (by
        rcases hcomb with ⟨z, hz, hzoff⟩
        exact ⟨z, hz, by rw [Int.toNat_of_nonneg hrem0]; exact hzoff⟩)
      omega
    exact Int.dvd_of_emod_eq_zero hrem_zero
  let d : ℕ := n₀ % σ
  have hd : d < σ := Nat.mod_lt n₀ hσpos
  have hmod_all : ∀ x ∈ K, (x.right - x.left) % (σ : ℤ) = (d : ℤ) := by
    intro x hx
    obtain ⟨c, hc⟩ := hdiff_mem x hx
    have h1 : x.right - x.left = (n₀ : ℤ) + c * (σ : ℤ) := by linarith
    rw [h1, Int.add_mul_emod_self_right]
    exact_mod_cast rfl
  have hd0 : 0 < d := by
    by_contra hd0'
    have hd_eq : d = 0 := by omega
    have hdvd : (σ : ℤ) ∣ (n₀ : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast hd_eq)
    obtain ⟨c, hc⟩ := hdvd
    obtain ⟨y, hy, hyoff⟩ := mem_diffSet_zsmul hx₀ hx₁diff (-c)
    rw [hx₀off] at hyoff
    have hy0 : y.right = y.left := by linarith
    have hyl : 0 ≤ y.left := (hbdd y.left y.right (by rwa [a_eta])).1
    have hya : a y.left.toNat y.left.toNat ∈ K := by
      have heq : a (y.left.toNat : ℤ) (y.left.toNat : ℤ) = y := by
        ext
        · rw [a_left, Int.toNat_of_nonneg hyl]
        · rw [a_right, Int.toNat_of_nonneg hyl, hy0]
      rwa [heq]
    exact hdiag y.left.toNat hya
  have hσ2 : 2 ≤ σ := by omega
  have hx₁bdd := hbdd x₁.left x₁.right (by rwa [a_eta])
  set r₁ := x₁.left.toNat
  set s₁ := x₁.right.toNat
  have hr₁ : (r₁ : ℤ) = x₁.left := Int.toNat_of_nonneg hx₁bdd.1
  have hs₁ : (s₁ : ℤ) = x₁.right := Int.toNat_of_nonneg hx₁bdd.2
  have hx₁a : a r₁ s₁ ∈ K := by rw [hr₁, hs₁, a_eta]; exact hx₁
  obtain ⟨N, hNmem, hNle⟩ := rowSpread_eq_top_iff.mp hrtop (max n₀ s₁)
  simp only [zero_add] at hNmem
  have hN_n₀ : n₀ ≤ N := le_trans (le_max_left _ _) hNle
  have hN_s₁ : s₁ ≤ N := le_trans (le_max_right _ _) hNle
  set J : ℕ := 2 * N - n₀ - σ
  have hJ_eq : (J : ℤ) = 2 * (N : ℤ) - (n₀ : ℤ) - (σ : ℤ) := by omega
  have hJ_mem : a 0 J ∈ K := by
    have ht := K.triple_mem hNmem hx₁a hNmem
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hEq : (N : ℤ) + (r₁ : ℤ) + (N : ℤ) - (s₁ : ℤ) - 0 = (J : ℤ) := by omega
    rwa [hEq] at ht
  have hJσ_mem : a 0 (J + σ) ∈ K := by
    have ht := K.triple_mem hNmem hn₀mem hNmem
    rw [triple_a_case1 (by omega) (by omega)] at ht
    have hEq : (N : ℤ) + 0 + (N : ℤ) - (n₀ : ℤ) - 0 = ((J + σ : ℕ) : ℤ) := by push_cast; omega
    rwa [hEq] at ht
  obtain ⟨M, hMmem, hMle⟩ := colSpread_eq_top_iff.mp hctop r₁
  simp only [zero_add] at hMmem
  set I : ℕ := 2 * M + n₀
  have hI_mem : a I 0 ∈ K := by
    have ht := K.triple_mem hMmem hn₀mem hMmem
    rw [triple_a_case3 (by omega) (by omega)] at ht
    have hEq : (M : ℤ) + (n₀ : ℤ) - 0 + (M : ℤ) - 0 = (I : ℤ) := by omega
    rwa [hEq] at ht
  have hIσ_mem : a (I + σ) 0 ∈ K := by
    have ht := K.triple_mem hMmem hx₁a hMmem
    rw [triple_a_case3 (by omega) (by omega)] at ht
    have hEq : (M : ℤ) + (s₁ : ℤ) - 0 + (M : ℤ) - (r₁ : ℤ) = ((I + σ : ℕ) : ℤ) := by
      push_cast; omega
    rwa [hEq] at ht
  let A : Set ℕ := {k : ℕ | k < σ ∧ ∃ j : ℤ, a k j ∈ K}
  have hA : ∀ k ∈ A, k < σ := fun _ hk ↦ hk.1
  have h0A : 0 ∈ A := ⟨hσpos, n₀, by simpa only [Nat.cast_zero] using hn₀mem⟩
  have hsubA : σ - d ∈ A := by
    set m₀ := M % σ
    have hMmod : a (m₀ : ℕ) 0 ∈ K := row_shift_sub_mod hσpos hJ_mem hJσ_mem M hMmem
    have hmod := hmod_all _ hMmod
    simp only [a_left, a_right, zero_sub] at hmod
    have hlt : m₀ < σ := Nat.mod_lt M hσpos
    have hpos : 0 < m₀ := by
      by_contra h0
      have heq0 : m₀ = 0 := by omega
      rw [heq0, Nat.cast_zero, neg_zero, Int.zero_emod] at hmod
      omega
    have hneg : (-(m₀ : ℤ)) % (σ : ℤ) = (σ : ℤ) - (m₀ : ℤ) := by
      rw [show (-(m₀ : ℤ)) = ((σ : ℤ) - (m₀ : ℤ)) + (-1) * (σ : ℤ) by ring,
        Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hneg] at hmod
    have hEq : m₀ = σ - d := by omega
    rw [hEq] at hMmod
    exact ⟨by omega, 0, hMmod⟩
  refine ⟨σ, hσ2, d, hd, A, hA, hd0, h0A, hsubA, Subsemiheap.ext_mem fun x ↦ ?_⟩
  rw [mem_shiftedPeriodicSubsemiheap_iff]
  constructor
  · intro hx
    have hxb := hbdd x.left x.right (by rwa [a_eta])
    set r := x.left.toNat
    set s := x.right.toNat
    have hr : (r : ℤ) = x.left := Int.toNat_of_nonneg hxb.1
    have hs : (s : ℤ) = x.right := Int.toNat_of_nonneg hxb.2
    have hxa : a r s ∈ K := by rw [hr, hs, a_eta]; exact hx
    have hkmem : a (r % σ : ℕ) s ∈ K := row_shift_sub_mod hσpos hJ_mem hJσ_mem r hxa
    have hkA : r % σ ∈ A := ⟨Nat.mod_lt r hσpos, s, hkmem⟩
    have hksmod : a (r % σ : ℕ) (s % σ : ℕ) ∈ K :=
      col_shift_sub_mod hσpos hI_mem hIσ_mem s hkmem
    have hsEq : s % σ = (r % σ + d) % σ :=
      mod_eq_of_sub_emod hd (Nat.mod_lt s hσpos)
        (by simpa [a_left, a_right] using hmod_all _ hksmod)
    refine ⟨r % σ, hkA, mem_gridSubsemiheap_iff.mpr ⟨r / σ, s / σ, ?_⟩⟩
    have hrd : r % σ + (r / σ) * σ = r := by
      simpa [add_comm, mul_comm] using Nat.div_add_mod r σ
    have hsd : s % σ + (s / σ) * σ = s := by
      simpa [add_comm, mul_comm] using Nat.div_add_mod s σ
    ext
    · rw [a_left, zero_add, ← hr]; exact_mod_cast hrd.symm
    · rw [a_right, zero_add, ← hsEq, ← hs]; exact_mod_cast hsd.symm
  · rintro ⟨k, hkA, hgrid⟩
    rcases mem_gridSubsemiheap_iff.mp hgrid with ⟨ℓ, m, rfl⟩
    obtain ⟨hklt, j, hjmem⟩ := hkA
    have hjb : 0 ≤ j := (hbdd k j hjmem).2
    set jn := j.toNat
    have hjn : (jn : ℤ) = j := Int.toNat_of_nonneg hjb
    have hkj : a k jn ∈ K := by rwa [hjn]
    have hkmod : a k (jn % σ : ℕ) ∈ K := col_shift_sub_mod hσpos hI_mem hIσ_mem jn hkj
    have hjEq : jn % σ = (k + d) % σ :=
      mod_eq_of_sub_emod hd (Nat.mod_lt jn hσpos)
        (by simpa [a_left, a_right] using hmod_all _ hkmod)
    rw [hjEq] at hkmod
    have h1 := row_shift_add_mul hJ_mem hJσ_mem (Int.natCast_nonneg k) hkmod ℓ
    have h2 := col_shift_add_mul hI_mem hIσ_mem (Int.natCast_nonneg ((k + d) % σ)) h1 m
    simpa only [zero_add] using h2

/-- **Erratum 5 sharp repair of Proposition 3.12 (`prop:1217211`)**: every Case 3.3.1 subsemiheap
at $(\alpha_0, \beta_0)$ is a shifted periodic subsemiheap
$\bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + ((k + d) \bmod \sigma)}^\sigma$ with $\sigma \ge 2$,
$0 < d < \sigma$, and $\{0, \sigma - d\} \subseteq A \subseteq \{0, \dots, \sigma - 1\}$. -/
theorem case3_3_1_classification {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_1 K α₀ β₀) :
    ∃ (σ : ℕ) (hσ : 2 ≤ σ) (d : ℕ) (_ : d < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
      0 < d ∧ 0 ∈ A ∧ σ - d ∈ A ∧
      K = shiftedPeriodicSubsemiheap α₀ β₀ σ (by omega) d A hA := by
  obtain ⟨h33, hγ0⟩ := isCase3_3_1_iff.mp h
  obtain ⟨hq, hrtop, hctop⟩ := isCase3_3_iff.mp h33
  let K' := K.map (translateSemiheapEquiv (-α₀) (-β₀)).toSemiheapHom
  have h331' : IsCase3_3_1 K' 0 0 := by
    rw [isCase3_3_1_iff, isCase3_3_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa only [add_neg_cancel] using
        (isQuadrantWithMin_map_translate_iff (K := K) (α₀ := α₀) (β₀ := β₀)
          (δ₁ := -α₀) (δ₂ := -β₀)).mpr hq
    · simpa only [add_neg_cancel] using
        (rowSpread_map_translate K α₀ β₀ (-α₀) (-β₀)).trans hrtop
    · simpa only [add_neg_cancel] using
        (colSpread_map_translate K α₀ β₀ (-α₀) (-β₀)).trans hctop
    · simpa only [add_neg_cancel] using
        (gammaBar_map_translate K α₀ β₀ (-α₀) (-β₀)).trans hγ0
  obtain ⟨σ, hσ, d, hd, A, hA, hd0, h0A, hsubA, hK'⟩ := case3_3_1_classification_zero h331'
  refine ⟨σ, hσ, d, hd, A, hA, hd0, h0A, hsubA, Subsemiheap.ext_mem fun x ↦ ?_⟩
  have hmem : x ∈ K ↔ a (x.left - α₀) (x.right - β₀) ∈ K' := by
    rw [mem_map_translate_a_iff]
    have hEq : a (x.left - α₀ - -α₀) (x.right - β₀ - -β₀) = x := by
      ext <;> simp only [a_left, a_right] <;> omega
    rw [hEq]
  rw [hmem, hK', mem_shiftedPeriodicSubsemiheap_iff, mem_shiftedPeriodicSubsemiheap_iff]
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_gridSubsemiheap_iff, zero_add]
  refine exists_congr fun ℓ ↦ exists_congr fun m ↦ ?_
  constructor
  · intro hEq
    have h1 := congrArg ExtendedBicyclic.left hEq
    have h2 := congrArg ExtendedBicyclic.right hEq
    simp only [a_left, a_right] at h1 h2
    ext <;> simp only [a_left, a_right] <;> omega
  · rintro rfl
    simp only [a_left, a_right, a_inj]
    omega

/-- Complete biconditional characterization of Case 3.3.1 (Erratum 5). -/
theorem isCase3_3_1_iff_shiftedPeriodicSubsemiheap {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_1 K α₀ β₀ ↔
      ∃ (σ : ℕ) (hσ : 2 ≤ σ) (d : ℕ) (_ : d < σ) (A : Set ℕ) (hA : ∀ k ∈ A, k < σ),
        0 < d ∧ 0 ∈ A ∧ σ - d ∈ A ∧
        K = shiftedPeriodicSubsemiheap α₀ β₀ σ (by omega) d A hA :=
  ⟨case3_3_1_classification,
   fun ⟨σ, hσ, d, hd, A, hA, hd0, h0A, hsubA, hEq⟩ ↦
     hEq ▸ isCase3_3_1_shiftedPeriodicSubsemiheap α₀ β₀ σ hσ d hd0 hd A hA h0A hsubA⟩

/-- Summary of Lemmas 3.7–3.11 and Proposition 3.12 (valid part): every Case (1) subsemiheap
with coordinate minima $(\alpha_0, \beta_0)$ falls into one of the five surviving subcases
1.1.1, 1.1.2, 1.1.3, 3.3.1, or 3.3.3. -/
theorem quadrant_surviving_cases {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) :
    IsCase1_1_1 K α₀ β₀ ∨ IsCase1_1_2 K α₀ β₀ ∨ IsCase1_1_3 K α₀ β₀ ∨
      IsCase3_3_1 K α₀ β₀ ∨ IsCase3_3_3 K α₀ β₀ := by
  obtain ⟨h9, hγ⟩ := quadrant_subcases_partition h
  rcases h9 with h11 | h12 | h13 | h21 | h22 | h23 | h31 | h32 | h33
  · rcases hγ with hγ0 | hγf | hγt
    · exact Or.inl (isCase1_1_1_iff.mpr ⟨h11, hγ0⟩)
    · exact Or.inr (Or.inl (isCase1_1_2_iff.mpr ⟨h11, hγf⟩))
    · exact Or.inr (Or.inr (Or.inl (isCase1_1_3_iff.mpr ⟨h11, hγt⟩)))
  · exact absurd h12 not_isCase1_2
  · exact absurd h13 not_isCase1_3
  · exact absurd h21 not_isCase2_1
  · exact absurd h22 not_isCase2_2
  · exact absurd h23 not_isCase2_3
  · exact absurd h31 not_isCase3_1
  · exact absurd h32 not_isCase3_2
  · rcases hγ with hγ0 | hγf | hγt
    · exact Or.inr (Or.inr (Or.inr (Or.inl (isCase3_3_1_iff.mpr ⟨h33, hγ0⟩))))
    · exact absurd (isCase3_3_2_iff.mpr ⟨h33, hγf⟩) not_isCase3_3_2
    · exact Or.inr (Or.inr (Or.inr (Or.inr (isCase3_3_3_iff.mpr ⟨h33, hγt⟩))))

/-! ### Section 3.8: Case 3.3.3 Minimal Shifts, 13-Subcase Partition, and Lemma 3.13 -/

/-- Minimal positive horizontal shift $p = \min\{n \ge 1 : a_{\alpha_0, \beta_0 + n} \in K\}$
along row $\alpha_0$ (`main.tex:1943`). -/
noncomputable def minRowShift (K : Subsemiheap E) (α₀ β₀ : ℤ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ a α₀ (β₀ + n) ∈ K}

/-- Minimal positive vertical shift $r = \min\{m \ge 1 : a_{\alpha_0 + m, \beta_0} \in K\}$
along column $\beta_0$ (`main.tex:1944`). -/
noncomputable def minColShift (K : Subsemiheap E) (α₀ β₀ : ℤ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ a (α₀ + m) β₀ ∈ K}

/-- Minimal positive diagonal shift $q = \min\{k \ge 1 : a_{\alpha_0 + k, \beta_0 + k} \in K\}$
(`main.tex:1945`). -/
noncomputable def minDiagShift (K : Subsemiheap E) (α₀ β₀ : ℤ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ a (α₀ + k) (β₀ + k) ∈ K}

theorem minRowShift_pos {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    0 < minRowShift K α₀ β₀ := by
  obtain ⟨n, hn, hle⟩ := rowSpread_eq_top_iff.mp (isCase3_3_iff.mp (isCase3_3_3_iff.mp h).1).2.1 1
  exact (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ a α₀ (β₀ + n) ∈ K}) ⟨n, by omega, hn⟩).1

theorem mem_minRowShift {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    a α₀ (β₀ + minRowShift K α₀ β₀) ∈ K := by
  obtain ⟨n, hn, hle⟩ := rowSpread_eq_top_iff.mp (isCase3_3_iff.mp (isCase3_3_3_iff.mp h).1).2.1 1
  exact (Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ a α₀ (β₀ + n) ∈ K}) ⟨n, by omega, hn⟩).2

theorem notMem_row_of_lt_minRowShift {K : Subsemiheap E} {α₀ β₀ : ℤ} {n : ℕ}
    (hn0 : 0 < n) (hlt : n < minRowShift K α₀ β₀) : a α₀ (β₀ + n) ∉ K :=
  fun hm ↦ not_le_of_gt hlt (Nat.sInf_le ⟨hn0, hm⟩)

theorem minRowShift_eq_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} {p : ℕ} (hp : 0 < p) :
    minRowShift K α₀ β₀ = p ↔
      a α₀ (β₀ + p) ∈ K ∧ ∀ n : ℕ, 0 < n → n < p → a α₀ (β₀ + n) ∉ K := by
  constructor
  · rintro rfl
    have hmem := Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ a α₀ (β₀ + n) ∈ K}) (by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp only [minRowShift, hempty, Nat.sInf_empty] at hp
      omega)
    exact ⟨hmem.2, fun n hn0 hlt ↦ notMem_row_of_lt_minRowShift hn0 hlt⟩
  · rintro ⟨hmem, hmin⟩
    refine le_antisymm (Nat.sInf_le ⟨hp, hmem⟩) ?_
    have hspec := Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ a α₀ (β₀ + n) ∈ K}) ⟨p, hp, hmem⟩
    by_contra hlt
    exact hmin _ hspec.1 (not_le.mp hlt) hspec.2

theorem minColShift_pos {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    0 < minColShift K α₀ β₀ := by
  obtain ⟨m, hm, hle⟩ := colSpread_eq_top_iff.mp (isCase3_3_iff.mp (isCase3_3_3_iff.mp h).1).2.2 1
  exact (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ a (α₀ + m) β₀ ∈ K}) ⟨m, by omega, hm⟩).1

theorem mem_minColShift {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    a (α₀ + minColShift K α₀ β₀) β₀ ∈ K := by
  obtain ⟨m, hm, hle⟩ := colSpread_eq_top_iff.mp (isCase3_3_iff.mp (isCase3_3_3_iff.mp h).1).2.2 1
  exact (Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ a (α₀ + m) β₀ ∈ K}) ⟨m, by omega, hm⟩).2

theorem notMem_col_of_lt_minColShift {K : Subsemiheap E} {α₀ β₀ : ℤ} {m : ℕ}
    (hm0 : 0 < m) (hlt : m < minColShift K α₀ β₀) : a (α₀ + m) β₀ ∉ K :=
  fun hm ↦ not_le_of_gt hlt (Nat.sInf_le ⟨hm0, hm⟩)

theorem minColShift_eq_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} {r : ℕ} (hr : 0 < r) :
    minColShift K α₀ β₀ = r ↔
      a (α₀ + r) β₀ ∈ K ∧ ∀ m : ℕ, 0 < m → m < r → a (α₀ + m) β₀ ∉ K := by
  constructor
  · rintro rfl
    have hmem := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ a (α₀ + m) β₀ ∈ K}) (by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp only [minColShift, hempty, Nat.sInf_empty] at hr
      omega)
    exact ⟨hmem.2, fun m hm0 hlt ↦ notMem_col_of_lt_minColShift hm0 hlt⟩
  · rintro ⟨hmem, hmin⟩
    refine le_antisymm (Nat.sInf_le ⟨hr, hmem⟩) ?_
    have hspec := Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ a (α₀ + m) β₀ ∈ K}) ⟨r, hr, hmem⟩
    by_contra hlt
    exact hmin _ hspec.1 (not_le.mp hlt) hspec.2

theorem minDiagShift_pos {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    0 < minDiagShift K α₀ β₀ := by
  obtain ⟨k, hk, hle⟩ := gammaBar_eq_top_iff.mp (isCase3_3_3_iff.mp h).2 1
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ a (α₀ + k) (β₀ + k) ∈ K}) ⟨k, by omega, hk⟩).1

theorem mem_minDiagShift {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    a (α₀ + minDiagShift K α₀ β₀) (β₀ + minDiagShift K α₀ β₀) ∈ K := by
  obtain ⟨k, hk, hle⟩ := gammaBar_eq_top_iff.mp (isCase3_3_3_iff.mp h).2 1
  exact (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ a (α₀ + k) (β₀ + k) ∈ K}) ⟨k, by omega, hk⟩).2

theorem notMem_diag_of_lt_minDiagShift {K : Subsemiheap E} {α₀ β₀ : ℤ} {k : ℕ}
    (hk0 : 0 < k) (hlt : k < minDiagShift K α₀ β₀) : a (α₀ + k) (β₀ + k) ∉ K :=
  fun hk ↦ not_le_of_gt hlt (Nat.sInf_le ⟨hk0, hk⟩)

theorem minDiagShift_eq_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} {q : ℕ} (hq : 0 < q) :
    minDiagShift K α₀ β₀ = q ↔
      a (α₀ + q) (β₀ + q) ∈ K ∧ ∀ k : ℕ, 0 < k → k < q → a (α₀ + k) (β₀ + k) ∉ K := by
  constructor
  · rintro rfl
    have hmem := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ a (α₀ + k) (β₀ + k) ∈ K}) (by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp only [minDiagShift, hempty, Nat.sInf_empty] at hq
      omega)
    exact ⟨hmem.2, fun k hk0 hlt ↦ notMem_diag_of_lt_minDiagShift hk0 hlt⟩
  · rintro ⟨hmem, hmin⟩
    refine le_antisymm (Nat.sInf_le ⟨hq, hmem⟩) ?_
    have hspec := Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ a (α₀ + k) (β₀ + k) ∈ K}) ⟨q, hq, hmem⟩
    by_contra hlt
    exact hmin _ hspec.1 (not_le.mp hlt) hspec.2

theorem minRowShift_mapAntiEquiv_star (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    minRowShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ = minColShift K α₀ β₀ := by
  simp only [minRowShift, minColShift, mem_mapAntiEquiv_star_a_iff]

theorem minColShift_mapAntiEquiv_star (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    minColShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ = minRowShift K α₀ β₀ := by
  simp only [minRowShift, minColShift, mem_mapAntiEquiv_star_a_iff]

theorem minDiagShift_mapAntiEquiv_star (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    minDiagShift (K.mapAntiEquiv starAntiEquiv) β₀ α₀ = minDiagShift K α₀ β₀ := by
  simp only [minDiagShift, mem_mapAntiEquiv_star_a_iff]

theorem isCase3_3_3_mapAntiEquiv_star_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3 (K.mapAntiEquiv starAntiEquiv) β₀ α₀ ↔ IsCase3_3_3 K α₀ β₀ := by
  simp only [isCase3_3_3_iff, isCase3_3_iff, isQuadrantWithMin_mapAntiEquiv_star_iff,
    rowSpread_mapAntiEquiv_star, colSpread_mapAntiEquiv_star, gammaBar_mapAntiEquiv_star]
  tauto

theorem minRowShift_map_translate (K : Subsemiheap E) (α₀ β₀ δ₁ δ₂ : ℤ) :
    minRowShift (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      minRowShift K α₀ β₀ := by
  have hS : {n : ℕ | 0 < n ∧ a (α₀ + δ₁) (β₀ + δ₂ + n) ∈
        K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom} =
      {n : ℕ | 0 < n ∧ a α₀ (β₀ + n) ∈ K} := Set.ext fun n ↦ by
    simp only [Set.mem_ofPred_eq, mem_map_translate_a_iff, add_sub_cancel_right]
    rw [show β₀ + δ₂ + (n : ℤ) - δ₂ = β₀ + n by omega]
  simp only [minRowShift, hS]

theorem minColShift_map_translate (K : Subsemiheap E) (α₀ β₀ δ₁ δ₂ : ℤ) :
    minColShift (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      minColShift K α₀ β₀ := by
  have hS : {m : ℕ | 0 < m ∧ a (α₀ + δ₁ + m) (β₀ + δ₂) ∈
        K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom} =
      {m : ℕ | 0 < m ∧ a (α₀ + m) β₀ ∈ K} := Set.ext fun m ↦ by
    simp only [Set.mem_ofPred_eq, mem_map_translate_a_iff, add_sub_cancel_right]
    rw [show α₀ + δ₁ + (m : ℤ) - δ₁ = α₀ + m by omega]
  simp only [minColShift, hS]

theorem minDiagShift_map_translate (K : Subsemiheap E) (α₀ β₀ δ₁ δ₂ : ℤ) :
    minDiagShift (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      minDiagShift K α₀ β₀ := by
  have hS : {k : ℕ | 0 < k ∧ a (α₀ + δ₁ + k) (β₀ + δ₂ + k) ∈
        K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom} =
      {k : ℕ | 0 < k ∧ a (α₀ + k) (β₀ + k) ∈ K} := Set.ext fun k ↦ by
    simp only [Set.mem_ofPred_eq, mem_map_translate_a_iff]
    rw [show α₀ + δ₁ + (k : ℤ) - δ₁ = α₀ + k by omega,
        show β₀ + δ₂ + (k : ℤ) - δ₂ = β₀ + k by omega]
  simp only [minDiagShift, hS]

theorem isCase3_3_3_map_translate_iff {K : Subsemiheap E} {α₀ β₀ δ₁ δ₂ : ℤ} :
    IsCase3_3_3 (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) ↔
      IsCase3_3_3 K α₀ β₀ := by
  simp only [isCase3_3_3_iff, isCase3_3_iff, isQuadrantWithMin_map_translate_iff,
    rowSpread_map_translate, colSpread_map_translate, gammaBar_map_translate]

/-- Case 3.3.3 subcase (1): $r < p < q$ (`main.tex:2001`). -/
def IsCase3_3_3_1 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minColShift K α₀ β₀ < minRowShift K α₀ β₀ ∧
    minRowShift K α₀ β₀ < minDiagShift K α₀ β₀

/-- Case 3.3.3 subcase (2): $p < r < q$ (`main.tex:2002`). -/
def IsCase3_3_3_2 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minRowShift K α₀ β₀ < minColShift K α₀ β₀ ∧
    minColShift K α₀ β₀ < minDiagShift K α₀ β₀

/-- Case 3.3.3 subcase (3): $p < q < r$ (`main.tex:2004`). -/
def IsCase3_3_3_3 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minRowShift K α₀ β₀ < minDiagShift K α₀ β₀ ∧
    minDiagShift K α₀ β₀ < minColShift K α₀ β₀

/-- Case 3.3.3 subcase (4): $r < q < p$ (`main.tex:2006`). -/
def IsCase3_3_3_4 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minColShift K α₀ β₀ < minDiagShift K α₀ β₀ ∧
    minDiagShift K α₀ β₀ < minRowShift K α₀ β₀

/-- Case 3.3.3 subcase (5): $q < r < p$ (`main.tex:2008`). -/
def IsCase3_3_3_5 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minDiagShift K α₀ β₀ < minColShift K α₀ β₀ ∧
    minColShift K α₀ β₀ < minRowShift K α₀ β₀

/-- Case 3.3.3 subcase (6): $q < p < r$ (`main.tex:2010`). -/
def IsCase3_3_3_6 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minDiagShift K α₀ β₀ < minRowShift K α₀ β₀ ∧
    minRowShift K α₀ β₀ < minColShift K α₀ β₀

/-- Case 3.3.3 subcase (7): $r = p < q$ (`main.tex:2013`). -/
def IsCase3_3_3_7 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minColShift K α₀ β₀ = minRowShift K α₀ β₀ ∧
    minRowShift K α₀ β₀ < minDiagShift K α₀ β₀

/-- Case 3.3.3 subcase (8): $p = q < r$ (`main.tex:2014`). -/
def IsCase3_3_3_8 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minRowShift K α₀ β₀ = minDiagShift K α₀ β₀ ∧
    minDiagShift K α₀ β₀ < minColShift K α₀ β₀

/-- Case 3.3.3 subcase (9): $r = q < p$ (`main.tex:2015`). -/
def IsCase3_3_3_9 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minColShift K α₀ β₀ = minDiagShift K α₀ β₀ ∧
    minDiagShift K α₀ β₀ < minRowShift K α₀ β₀

/-- Case 3.3.3 subcase (10): $r < p = q$ (`main.tex:2016`). -/
def IsCase3_3_3_10 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minColShift K α₀ β₀ < minRowShift K α₀ β₀ ∧
    minRowShift K α₀ β₀ = minDiagShift K α₀ β₀

/-- Case 3.3.3 subcase (11): $p < r = q$ (`main.tex:2017`). -/
def IsCase3_3_3_11 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minRowShift K α₀ β₀ < minColShift K α₀ β₀ ∧
    minColShift K α₀ β₀ = minDiagShift K α₀ β₀

/-- Case 3.3.3 subcase (12): $q < r = p$ (`main.tex:2018`). -/
def IsCase3_3_3_12 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minDiagShift K α₀ β₀ < minColShift K α₀ β₀ ∧
    minColShift K α₀ β₀ = minRowShift K α₀ β₀

/-- Case 3.3.3 subcase (13): $r = p = q$ (`main.tex:2019`). -/
def IsCase3_3_3_13 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3_3 K α₀ β₀ ∧ minColShift K α₀ β₀ = minRowShift K α₀ β₀ ∧
    minRowShift K α₀ β₀ = minDiagShift K α₀ β₀

theorem isCase3_3_3_1_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_1 K α₀ β₀ ↔ IsCase3_3_3 K α₀ β₀ ∧
      minColShift K α₀ β₀ < minRowShift K α₀ β₀ ∧
      minRowShift K α₀ β₀ < minDiagShift K α₀ β₀ := Iff.rfl

theorem isCase3_3_3_2_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_2 K α₀ β₀ ↔ IsCase3_3_3 K α₀ β₀ ∧
      minRowShift K α₀ β₀ < minColShift K α₀ β₀ ∧
      minColShift K α₀ β₀ < minDiagShift K α₀ β₀ := Iff.rfl

theorem isCase3_3_3_12_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_12 K α₀ β₀ ↔ IsCase3_3_3 K α₀ β₀ ∧
      minDiagShift K α₀ β₀ < minColShift K α₀ β₀ ∧
      minColShift K α₀ β₀ = minRowShift K α₀ β₀ := Iff.rfl

theorem isCase3_3_3_13_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_13 K α₀ β₀ ↔ IsCase3_3_3 K α₀ β₀ ∧
      minColShift K α₀ β₀ = minRowShift K α₀ β₀ ∧
      minRowShift K α₀ β₀ = minDiagShift K α₀ β₀ := Iff.rfl

/-- Star-duality swaps Case 3.3.3 subcases (1) and (2). -/
theorem isCase3_3_3_1_mapAntiEquiv_star_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3_1 (K.mapAntiEquiv starAntiEquiv) β₀ α₀ ↔ IsCase3_3_3_2 K α₀ β₀ := by
  simp only [IsCase3_3_3_1, IsCase3_3_3_2, isCase3_3_3_mapAntiEquiv_star_iff,
    minRowShift_mapAntiEquiv_star, minColShift_mapAntiEquiv_star, minDiagShift_mapAntiEquiv_star]

/-- Exhaustive partition of Case 3.3.3 into its 13 ordering subcases (`main.tex:2000-2020`). -/
theorem case3_3_3_subcases_partition {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3 K α₀ β₀) :
    IsCase3_3_3_1 K α₀ β₀ ∨ IsCase3_3_3_2 K α₀ β₀ ∨ IsCase3_3_3_3 K α₀ β₀ ∨
    IsCase3_3_3_4 K α₀ β₀ ∨ IsCase3_3_3_5 K α₀ β₀ ∨ IsCase3_3_3_6 K α₀ β₀ ∨
    IsCase3_3_3_7 K α₀ β₀ ∨ IsCase3_3_3_8 K α₀ β₀ ∨ IsCase3_3_3_9 K α₀ β₀ ∨
    IsCase3_3_3_10 K α₀ β₀ ∨ IsCase3_3_3_11 K α₀ β₀ ∨ IsCase3_3_3_12 K α₀ β₀ ∨
    IsCase3_3_3_13 K α₀ β₀ := by
  set p := minRowShift K α₀ β₀
  set r := minColShift K α₀ β₀
  set q := minDiagShift K α₀ β₀
  rcases lt_trichotomy r p with hrp | hrp | hpr
  · rcases lt_trichotomy p q with hpq | hpq | hqp
    · exact Or.inl ⟨h, hrp, hpq⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨h, hrp, hpq⟩)))))))))
    · rcases lt_trichotomy r q with hrq | hrq | hqr
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrq, hqp⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨h, hrq, hqp⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hqr, hrp⟩))))
  · rcases lt_trichotomy p q with hpq | hpq | hqp
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrp, hpq⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inr ⟨h, hrp, hpq⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨h, by change q < r; rw [hrp]; exact hqp, hrp⟩)))))))))))
  · rcases lt_trichotomy r q with hrq | hrq | hqr
    · exact Or.inr (Or.inl ⟨h, hpr, hrq⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨h, hpr, hrq⟩))))))))))
    · rcases lt_trichotomy p q with hpq | hpq | hqp
      · exact Or.inr (Or.inr (Or.inl ⟨h, hpq, hqr⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hpq, hqr⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hqp, hpr⟩)))))

/-- **Equation `eq:1112211` (`main.tex:2029-2038`)**: four-branch evaluation of
$a_{\alpha_0, \beta_0 + p} a_{\alpha_0 + q, \beta_0 + q}^* a_{\alpha_0 + r, \beta_0}$. -/
theorem triple_minShifts_cases (α₀ β₀ : ℤ) (p q r : ℕ) :
    (r ≤ p ∧ q ≤ p →
      Semiheap.triple (a α₀ (β₀ + p)) (a (α₀ + q) (β₀ + q)) (a (α₀ + r) β₀) =
        a α₀ (β₀ + (p - r : ℕ))) ∧
    (p ≤ r ∧ q ≤ p →
      Semiheap.triple (a α₀ (β₀ + p)) (a (α₀ + q) (β₀ + q)) (a (α₀ + r) β₀) =
        a (α₀ + (r - p : ℕ)) β₀) ∧
    (q ≤ r ∧ p ≤ q →
      Semiheap.triple (a α₀ (β₀ + p)) (a (α₀ + q) (β₀ + q)) (a (α₀ + r) β₀) =
        a (α₀ + (r - p : ℕ)) β₀) ∧
    (r ≤ q ∧ p ≤ q →
      Semiheap.triple (a α₀ (β₀ + p)) (a (α₀ + q) (β₀ + q)) (a (α₀ + r) β₀) =
        a (α₀ + (q - p : ℕ)) (β₀ + (q - r : ℕ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hrp, hqp⟩
    rw [triple_a_case1 (by omega) (by omega)]
    congr 1; omega
  · rintro ⟨hpr, hqp⟩
    rw [triple_a_case2 (by omega) (by omega)]
    congr 1; omega
  · rintro ⟨hqr, hpq⟩
    rw [triple_a_case3 (by omega) (by omega)]
    congr 1; omega
  · rintro ⟨hrq, hpq⟩
    rw [triple_a_case4 (by omega) (by omega)]
    congr 1 <;> omega

private lemma triple_minShifts_mem {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase3_3_3 K α₀ β₀) :
    Semiheap.triple (a α₀ (β₀ + minRowShift K α₀ β₀))
      (a (α₀ + minDiagShift K α₀ β₀) (β₀ + minDiagShift K α₀ β₀))
      (a (α₀ + minColShift K α₀ β₀) β₀) ∈ K :=
  K.triple_mem (mem_minRowShift h) (mem_minDiagShift h) (mem_minColShift h)

/-- Lemma 3.13 (`lem:1112211`): Case (1) with $a_{\alpha_0, \beta_0} \in K$ does not occur. -/
theorem not_isCase3_3_3_1_of_corner_mem {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3_1 K α₀ β₀) (h₀ : a α₀ β₀ ∈ K) : False := by
  have hx1 := (lem_two_points_le h₀ (mem_minColShift h.1) (by omega) le_rfl).1
  have hl : α₀ + β₀ - β₀ = α₀ := by omega
  have hr : β₀ + (α₀ + (minColShift K α₀ β₀ : ℤ)) - α₀ = β₀ + minColShift K α₀ β₀ := by omega
  rw [hl, hr] at hx1
  exact notMem_row_of_lt_minRowShift (minColShift_pos h.1) h.2.1 hx1

/-- Lemma 3.13 (`lem:1112211`): Case (2) with $a_{\alpha_0, \beta_0} \in K$ does not occur. -/
theorem not_isCase3_3_3_2_of_corner_mem {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3_2 K α₀ β₀) (h₀ : a α₀ β₀ ∈ K) : False :=
  not_isCase3_3_3_1_of_corner_mem (isCase3_3_3_1_mapAntiEquiv_star_iff.mpr h)
    (mem_mapAntiEquiv_star_a_iff.mpr h₀)

/-- Lemma 3.13 (`lem:1112211`): Case (3) ($p < q < r$) does not occur. -/
theorem not_isCase3_3_3_3 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_3 K α₀ β₀ := by
  rintro ⟨h333, hpq, hqr⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).2.2.1 ⟨le_of_lt hqr, le_of_lt hpq⟩] at ht
  have hp := minRowShift_pos h333
  exact notMem_col_of_lt_minColShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (4) ($r < q < p$) does not occur. -/
theorem not_isCase3_3_3_4 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_4 K α₀ β₀ := by
  rintro ⟨h333, hrq, hqp⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).1 ⟨le_of_lt (lt_trans hrq hqp), le_of_lt hqp⟩] at ht
  have hr := minColShift_pos h333
  exact notMem_row_of_lt_minRowShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (5) ($q < r < p$) does not occur. -/
theorem not_isCase3_3_3_5 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_5 K α₀ β₀ := by
  rintro ⟨h333, hqr, hrp⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).1 ⟨le_of_lt hrp, le_of_lt (lt_trans hqr hrp)⟩] at ht
  have hr := minColShift_pos h333
  exact notMem_row_of_lt_minRowShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (6) ($q < p < r$) does not occur. -/
theorem not_isCase3_3_3_6 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_6 K α₀ β₀ := by
  rintro ⟨h333, hqp, hpr⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).2.1 ⟨le_of_lt hpr, le_of_lt hqp⟩] at ht
  have hp := minRowShift_pos h333
  exact notMem_col_of_lt_minColShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (7) ($r = p < q$) does not occur. -/
theorem not_isCase3_3_3_7 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_7 K α₀ β₀ := by
  rintro ⟨h333, hrp, hpq⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).2.2.2 ⟨by omega, le_of_lt hpq⟩, hrp] at ht
  have hp := minRowShift_pos h333
  exact notMem_diag_of_lt_minDiagShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (8) ($p = q < r$) does not occur. -/
theorem not_isCase3_3_3_8 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_8 K α₀ β₀ := by
  rintro ⟨h333, hpq, hqr⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).2.1 ⟨by omega, by omega⟩] at ht
  have hp := minRowShift_pos h333
  exact notMem_col_of_lt_minColShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (9) ($r = q < p$) does not occur. -/
theorem not_isCase3_3_3_9 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_9 K α₀ β₀ := by
  rintro ⟨h333, hrq, hqp⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).1 ⟨by omega, le_of_lt hqp⟩] at ht
  have hr := minColShift_pos h333
  exact notMem_row_of_lt_minRowShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (10) ($r < p = q$) does not occur. -/
theorem not_isCase3_3_3_10 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_10 K α₀ β₀ := by
  rintro ⟨h333, hrp, hpq⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).1 ⟨le_of_lt hrp, by omega⟩] at ht
  have hr := minColShift_pos h333
  exact notMem_row_of_lt_minRowShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): Case (11) ($p < r = q$) does not occur. -/
theorem not_isCase3_3_3_11 {K : Subsemiheap E} {α₀ β₀ : ℤ} : ¬ IsCase3_3_3_11 K α₀ β₀ := by
  rintro ⟨h333, hpr, hrq⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).2.2.1 ⟨by omega, by omega⟩] at ht
  have hp := minRowShift_pos h333
  exact notMem_col_of_lt_minColShift (by omega) (by omega) ht

/-- Lemma 3.13 (`lem:1112211`): in Case (12) ($q < r = p$), necessarily
$a_{\alpha_0, \beta_0} \in K$. -/
theorem mem_corner_of_isCase3_3_3_12 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3_12 K α₀ β₀) : a α₀ β₀ ∈ K := by
  rcases h with ⟨h333, hqr, hrp⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).1 ⟨by omega, by omega⟩,
    hrp, Nat.sub_self, Nat.cast_zero, add_zero] at ht
  exact ht

/-- Lemma 3.13 (`lem:1112211`): in Case (13) ($r = p = q$), necessarily
$a_{\alpha_0, \beta_0} \in K$. -/
theorem mem_corner_of_isCase3_3_3_13 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3_13 K α₀ β₀) : a α₀ β₀ ∈ K := by
  rcases h with ⟨h333, hrp, hpq⟩
  have ht := triple_minShifts_mem h333
  rw [(triple_minShifts_cases α₀ β₀ _ _ _).2.2.1 ⟨by omega, by omega⟩,
    hrp, Nat.sub_self, Nat.cast_zero, add_zero] at ht
  exact ht

/-- Lemma 3.13 (`lem:1112211`): if $a_{\alpha_0, \beta_0} \notin K$, Case (12) does not occur. -/
theorem not_isCase3_3_3_12_of_corner_notMem {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hnot : a α₀ β₀ ∉ K) : ¬ IsCase3_3_3_12 K α₀ β₀ :=
  fun h ↦ hnot (mem_corner_of_isCase3_3_3_12 h)

/-- Lemma 3.13 (`lem:1112211`): if $a_{\alpha_0, \beta_0} \notin K$, Case (13) does not occur. -/
theorem not_isCase3_3_3_13_of_corner_notMem {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hnot : a α₀ β₀ ∉ K) : ¬ IsCase3_3_3_13 K α₀ β₀ :=
  fun h ↦ hnot (mem_corner_of_isCase3_3_3_13 h)

/-- **Lemma 3.13 (`lem:1112211`, `main.tex:2024`)**: Cases (3) through (11) do not occur;
if $a_{\alpha_0, \beta_0} \in K$, Cases (1) and (2) do not occur; and in Cases (12) and (13),
$a_{\alpha_0, \beta_0} \in K$ (so neither occurs when $a_{\alpha_0, \beta_0} \notin K$). -/
theorem lem_case3_3_3_elimination (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    (¬ IsCase3_3_3_3 K α₀ β₀ ∧ ¬ IsCase3_3_3_4 K α₀ β₀ ∧ ¬ IsCase3_3_3_5 K α₀ β₀ ∧
     ¬ IsCase3_3_3_6 K α₀ β₀ ∧ ¬ IsCase3_3_3_7 K α₀ β₀ ∧ ¬ IsCase3_3_3_8 K α₀ β₀ ∧
     ¬ IsCase3_3_3_9 K α₀ β₀ ∧ ¬ IsCase3_3_3_10 K α₀ β₀ ∧ ¬ IsCase3_3_3_11 K α₀ β₀) ∧
    (a α₀ β₀ ∈ K → ¬ IsCase3_3_3_1 K α₀ β₀ ∧ ¬ IsCase3_3_3_2 K α₀ β₀) ∧
    (IsCase3_3_3_12 K α₀ β₀ → a α₀ β₀ ∈ K) ∧
    (IsCase3_3_3_13 K α₀ β₀ → a α₀ β₀ ∈ K) :=
  ⟨⟨not_isCase3_3_3_3, not_isCase3_3_3_4, not_isCase3_3_3_5, not_isCase3_3_3_6,
    not_isCase3_3_3_7, not_isCase3_3_3_8, not_isCase3_3_3_9, not_isCase3_3_3_10,
    not_isCase3_3_3_11⟩,
   fun h₀ ↦ ⟨fun h1 ↦ not_isCase3_3_3_1_of_corner_mem h1 h₀,
     fun h2 ↦ not_isCase3_3_3_2_of_corner_mem h2 h₀⟩,
   mem_corner_of_isCase3_3_3_12,
   mem_corner_of_isCase3_3_3_13⟩

/-- Surviving subcases of Case 3.3.3 after Lemma 3.13 (`main.tex:2071`): every Case 3.3.3
subsemiheap falls into Case (1) or (2) with $a_{\alpha_0, \beta_0} \notin K$, or Case (12) or
(13) with $a_{\alpha_0, \beta_0} \in K$. -/
theorem case3_3_3_surviving_subcases {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase3_3_3 K α₀ β₀) :
    (IsCase3_3_3_1 K α₀ β₀ ∧ a α₀ β₀ ∉ K) ∨
    (IsCase3_3_3_2 K α₀ β₀ ∧ a α₀ β₀ ∉ K) ∨
    (IsCase3_3_3_12 K α₀ β₀ ∧ a α₀ β₀ ∈ K) ∨
    (IsCase3_3_3_13 K α₀ β₀ ∧ a α₀ β₀ ∈ K) := by
  rcases case3_3_3_subcases_partition h with
    h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
  · exact Or.inl ⟨h1, fun h₀ ↦ not_isCase3_3_3_1_of_corner_mem h1 h₀⟩
  · exact Or.inr (Or.inl ⟨h2, fun h₀ ↦ not_isCase3_3_3_2_of_corner_mem h2 h₀⟩)
  · exact absurd h3 not_isCase3_3_3_3
  · exact absurd h4 not_isCase3_3_3_4
  · exact absurd h5 not_isCase3_3_3_5
  · exact absurd h6 not_isCase3_3_3_6
  · exact absurd h7 not_isCase3_3_3_7
  · exact absurd h8 not_isCase3_3_3_8
  · exact absurd h9 not_isCase3_3_3_9
  · exact absurd h10 not_isCase3_3_3_10
  · exact absurd h11 not_isCase3_3_3_11
  · exact Or.inr (Or.inr (Or.inl ⟨h12, mem_corner_of_isCase3_3_3_12 h12⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h13, mem_corner_of_isCase3_3_3_13 h13⟩))

/-- Non-vacuity of Case 3.3.3 subcase (13): every grid subsemiheap $K_{\alpha_0, \beta_0}^\sigma$
($\sigma > 0$) lies in Case (13) with $p = r = q = \sigma$. -/
theorem isCase3_3_3_13_gridSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 0 < σ) :
    IsCase3_3_3_13 (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ ∧
      minRowShift (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ = σ ∧
      minColShift (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ = σ ∧
      minDiagShift (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ = σ := by
  have hmem : ∀ m n : ℕ, a (α₀ + m) (β₀ + n) ∈ gridSubsemiheap α₀ β₀ σ hσ ↔
      σ ∣ m ∧ σ ∣ n := fun m n ↦ by
    rw [mem_gridSubsemiheap_iff_mod]
    simp only [a_left, a_right, le_add_iff_nonneg_right, Int.natCast_nonneg,
      add_sub_cancel_left, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero h1),
        Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero h2)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr h1),
        Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr h2)⟩⟩
  have h333 : IsCase3_3_3 (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ := by
    rw [isCase3_3_3_iff, isCase3_3_iff, isQuadrantWithMin_iff]
    refine ⟨⟨⟨fun i j hij ↦ ?_, ⟨β₀, ?_⟩, ⟨α₀, ?_⟩⟩, ?_, ?_⟩, ?_⟩
    · rw [mem_gridSubsemiheap_iff_mod] at hij; exact ⟨hij.1, hij.2.1⟩
    · exact mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩
    · exact mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩
    · rw [rowSpread_eq_top_iff]; intro M
      refine ⟨M * σ, ?_, Nat.le_mul_of_pos_right M hσ⟩
      have := (hmem 0 (M * σ)).mpr ⟨dvd_zero σ, dvd_mul_left σ M⟩
      simpa only [Nat.cast_zero, add_zero] using this
    · rw [colSpread_eq_top_iff]; intro M
      refine ⟨M * σ, ?_, Nat.le_mul_of_pos_right M hσ⟩
      have := (hmem (M * σ) 0).mpr ⟨dvd_mul_left σ M, dvd_zero σ⟩
      simpa only [Nat.cast_zero, add_zero] using this
    · rw [gammaBar_eq_top_iff]; intro M
      exact ⟨M * σ, (hmem (M * σ) (M * σ)).mpr ⟨dvd_mul_left σ M, dvd_mul_left σ M⟩,
        Nat.le_mul_of_pos_right M hσ⟩
  have hp : minRowShift (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ = σ := by
    rw [minRowShift_eq_iff hσ]
    refine ⟨by simpa only [Nat.cast_zero, add_zero] using (hmem 0 σ).mpr ⟨dvd_zero σ, dvd_refl σ⟩,
      fun n hn0 hlt hm ↦ ?_⟩
    have hdvd := ((hmem 0 n).mp (by simpa only [Nat.cast_zero, add_zero] using hm)).2
    exact absurd (Nat.le_of_dvd hn0 hdvd) (not_le_of_gt hlt)
  have hr : minColShift (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ = σ := by
    rw [minColShift_eq_iff hσ]
    refine ⟨by simpa only [Nat.cast_zero, add_zero] using (hmem σ 0).mpr ⟨dvd_refl σ, dvd_zero σ⟩,
      fun m hm0 hlt hm ↦ ?_⟩
    have hdvd := ((hmem m 0).mp (by simpa only [Nat.cast_zero, add_zero] using hm)).1
    exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hlt)
  have hq : minDiagShift (gridSubsemiheap α₀ β₀ σ hσ) α₀ β₀ = σ := by
    rw [minDiagShift_eq_iff hσ]
    refine ⟨(hmem σ σ).mpr ⟨dvd_refl σ, dvd_refl σ⟩, fun k hk0 hlt hm ↦ ?_⟩
    exact absurd (Nat.le_of_dvd hk0 ((hmem k k).mp hm).1) (not_le_of_gt hlt)
  exact ⟨⟨h333, by rw [hr, hp], by rw [hp, hq]⟩, hp, hr, hq⟩

/-- Non-vacuity of Case 3.3.3 subcase (12): for $\sigma \ge 2$, the periodic subsemiheap
$K_{0, 0}^\sigma \cup K_{1, 1}^\sigma$ lies in Case (12) with $q = 1 < r = p = \sigma$. -/
theorem isCase3_3_3_12_periodicSubsemiheap (α₀ β₀ : ℤ) (σ : ℕ) (hσ : 2 ≤ σ) :
    let hA : ∀ k ∈ ({0, 1} : Set ℕ), k < σ := fun k hk ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk; omega
    let K := periodicSubsemiheap α₀ β₀ σ (by omega) {0, 1} hA
    IsCase3_3_3_12 K α₀ β₀ ∧ minDiagShift K α₀ β₀ = 1 ∧
      minRowShift K α₀ β₀ = σ ∧ minColShift K α₀ β₀ = σ := by
  intro hA K
  have hσpos : 0 < σ := by omega
  have h1mod : (1 : ℤ) % (σ : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hmem : ∀ m n : ℕ, a (α₀ + m) (β₀ + n) ∈ K ↔
      (σ ∣ m ∧ σ ∣ n) ∨ (m % σ = 1 ∧ n % σ = 1) := fun m n ↦ by
    rw [mem_periodicSubsemiheap_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, mem_gridSubsemiheap_iff_mod,
      a_left, a_right]
    constructor
    · rintro ⟨k, rfl | rfl, hl, hr, hml, hmr⟩
      · simp only [Nat.cast_zero, add_zero, add_sub_cancel_left] at hml hmr
        exact Or.inl ⟨Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hml),
          Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero hmr)⟩
      · simp only [Nat.cast_one] at hl hr hml hmr
        have h1 : ((m : ℤ) - 1) % (σ : ℤ) = 0 := by
          rwa [show α₀ + (m : ℤ) - (α₀ + 1) = (m : ℤ) - 1 by omega] at hml
        have h2 : ((n : ℤ) - 1) % (σ : ℤ) = 0 := by
          rwa [show β₀ + (n : ℤ) - (β₀ + 1) = (n : ℤ) - 1 by omega] at hmr
        refine Or.inr ⟨?_, ?_⟩
        · have hmEq : (m : ℤ) % (σ : ℤ) = 1 % (σ : ℤ) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h1
          rw [h1mod] at hmEq
          exact_mod_cast hmEq
        · have hnEq : (n : ℤ) % (σ : ℤ) = 1 % (σ : ℤ) :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr h2
          rw [h1mod] at hnEq
          exact_mod_cast hnEq
    · rintro (⟨hm, hn⟩ | ⟨hm, hn⟩)
      · refine ⟨0, Or.inl rfl, by omega, by omega, ?_, ?_⟩
        · simp only [Nat.cast_zero, add_zero, add_sub_cancel_left]
          exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hm)
        · simp only [Nat.cast_zero, add_zero, add_sub_cancel_left]
          exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hn)
      · have hm1 : 1 ≤ m := by
          by_contra h0; have hm0 : m = 0 := by omega
          rw [hm0, Nat.zero_mod] at hm; omega
        have hn1 : 1 ≤ n := by
          by_contra h0; have hn0 : n = 0 := by omega
          rw [hn0, Nat.zero_mod] at hn; omega
        refine ⟨1, Or.inr rfl, by omega, by omega, ?_, ?_⟩
        · rw [show α₀ + (m : ℤ) - (α₀ + (1 : ℕ)) = (m : ℤ) - 1 by push_cast; omega]
          rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, h1mod]
          exact_mod_cast hm
        · rw [show β₀ + (n : ℤ) - (β₀ + (1 : ℕ)) = (n : ℤ) - 1 by push_cast; omega]
          rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero, h1mod]
          exact_mod_cast hn
  have h333 : IsCase3_3_3 K α₀ β₀ := by
    rw [isCase3_3_3_iff, isCase3_3_iff, isQuadrantWithMin_iff]
    refine ⟨⟨⟨fun i j hij ↦ ?_, ⟨β₀, ?_⟩, ⟨α₀, ?_⟩⟩, ?_, ?_⟩, ?_⟩
    · rw [mem_periodicSubsemiheap_iff] at hij
      rcases hij with ⟨k, _, hgrid⟩
      rw [mem_gridSubsemiheap_iff_mod] at hgrid
      simp only [a_left, a_right] at hgrid
      omega
    · exact mem_periodicSubsemiheap_iff.mpr
        ⟨0, Set.mem_insert 0 {1}, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩⟩
    · exact mem_periodicSubsemiheap_iff.mpr
        ⟨0, Set.mem_insert 0 {1}, mem_gridSubsemiheap_iff.mpr ⟨0, 0, by simp⟩⟩
    · rw [rowSpread_eq_top_iff]; intro M
      refine ⟨M * σ, ?_, Nat.le_mul_of_pos_right M hσpos⟩
      have := (hmem 0 (M * σ)).mpr (Or.inl ⟨dvd_zero σ, dvd_mul_left σ M⟩)
      simpa only [Nat.cast_zero, add_zero] using this
    · rw [colSpread_eq_top_iff]; intro M
      refine ⟨M * σ, ?_, Nat.le_mul_of_pos_right M hσpos⟩
      have := (hmem (M * σ) 0).mpr (Or.inl ⟨dvd_mul_left σ M, dvd_zero σ⟩)
      simpa only [Nat.cast_zero, add_zero] using this
    · rw [gammaBar_eq_top_iff]; intro M
      exact ⟨M * σ, (hmem (M * σ) (M * σ)).mpr (Or.inl ⟨dvd_mul_left σ M, dvd_mul_left σ M⟩),
        Nat.le_mul_of_pos_right M hσpos⟩
  have hq : minDiagShift K α₀ β₀ = 1 := by
    rw [minDiagShift_eq_iff Nat.zero_lt_one]
    refine ⟨(hmem 1 1).mpr (Or.inr ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩),
      fun k hk0 hlt _ ↦ by omega⟩
  have hp : minRowShift K α₀ β₀ = σ := by
    rw [minRowShift_eq_iff hσpos]
    refine ⟨by simpa only [Nat.cast_zero, add_zero] using
        (hmem 0 σ).mpr (Or.inl ⟨dvd_zero σ, dvd_refl σ⟩), fun n hn0 hlt hm ↦ ?_⟩
    rcases (hmem 0 n).mp (by simpa only [Nat.cast_zero, add_zero] using hm) with
      ⟨_, hdvd⟩ | ⟨h0, _⟩
    · exact absurd (Nat.le_of_dvd hn0 hdvd) (not_le_of_gt hlt)
    · simp at h0
  have hr : minColShift K α₀ β₀ = σ := by
    rw [minColShift_eq_iff hσpos]
    refine ⟨by simpa only [Nat.cast_zero, add_zero] using
        (hmem σ 0).mpr (Or.inl ⟨dvd_refl σ, dvd_zero σ⟩), fun m hm0 hlt hm ↦ ?_⟩
    rcases (hmem m 0).mp (by simpa only [Nat.cast_zero, add_zero] using hm) with
      ⟨hdvd, _⟩ | ⟨_, h0⟩
    · exact absurd (Nat.le_of_dvd hm0 hdvd) (not_le_of_gt hlt)
    · simp at h0
  exact ⟨⟨h333, by rw [hq, hr]; omega, by rw [hr, hp]⟩, hq, hp, hr⟩

end Papers.arxiv_2203_06564

end
