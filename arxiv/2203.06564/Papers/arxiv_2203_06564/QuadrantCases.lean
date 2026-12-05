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

public import Papers.arxiv_2203_06564.DiagramsExamples
public import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Sort

/-!
# Section 3 (Part 1): Global Four-Case Partition, Remark 3.1, and Cases 1.1.1–1.1.2

Formalizes Section 3 (Part 1) of Robert Pluta and Bernard Russo, *"Ternary rings of operators
arising from inverse semigroups"* (`arXiv:2203.06564`, `main.tex:1057-1446`):

1. **Row/column lower bounds and the four global cases**: `HasRowLowerBound`, `HasColLowerBound`,
   `rowMin`, `colMin`, the mutually exclusive exhaustive partition `IsCase1` (Quadrant),
   `IsCase2` (Right Half Plane), `IsCase3` (Lower Half Plane), and `IsCase4` (Full Plane),
   together with `starAntiEquiv` duality swapping Cases (2) and (3).
2. **Remark 3.1 (`rem:0308221`) and Erratum 4**: `rowCut`, `colCut`, `quadrantCut`; the valid
   directed inductive-limit reductions of Case (2) and Case (3) subsemiheaps to Case (1); the
   compiling counterexample `remark31_counterexample` refuting the Case (4) claim that
   $K_{(\alpha)} = K \cap \{i \ge \alpha\}$ lies in Case (3) (or $K^{(\beta)}$ in Case (2)); and
   the sharp repair `exists_monotone_isCase1_iSup_eq` realizing every nonempty subsemiheap as a
   monotone supremum of Case (1) quadrant cuts $K \cap K_{-n, -n}$.
3. **Case (1) parameters and 27-subcase scheme**: `IsQuadrantWithMin`, `rowShiftSet`,
   `colShiftSet`, `diagShiftSet`, `rowSpread`, `colSpread`, `betaBar`, `alphaBar`, `gammaBar`,
   the nine primary subcases `IsCase1_1`–`IsCase3_3`, subcases `IsCase1_1_1`–`IsCase1_1_3` and
   `IsCase3_3_1`–`IsCase3_3_3`, boundary-uniqueness and corner-membership lemmas, and the
   diagonal projection lemmas `diag_mem_of_diag_mem_le` and `diag_mem_of_corner_mem`.
4. **Case 1.1.1 (Lemma 3.2, `lem:1225211`)**: `lem_case1_1_1`, `lem_case1_1_1_eq_diagSubsemiheap`.
5. **Case 1.1.2 (Proposition 3.3, `prop:1225211`)**: `no_other_in_diag_row_of_gammaBar_lt_top`,
   `no_other_in_diag_col_of_gammaBar_lt_top`, `off_diag_notMem_of_corner_mem_of_gammaBar_lt_top`,
   `case1_1_2_eq_diagSubsemiheap`, and `prop_case1_1_2`.

## Source correspondence

- `main.tex` (`arXiv:2203.06564`, Section 3):
  - Section 3 intro (`main.tex:1057-1076`): `HasRowLowerBound`, `HasColLowerBound`, `rowMin`,
    `colMin`, `IsCase1`–`IsCase4`, `cases_partition`, `cases_pairwise_disjoint`,
    `isCase2_mapAntiEquiv_star_iff_isCase3`.
  - Remark 3.1 (`rem:0308221`, `main.tex:1077-1097`): `rowCut`, `colCut`, `quadrantCut`,
    `isCase1_quadrantCut_of_isCase2`, `iSup_quadrantCut_row_of_isCase2`,
    `isCase1_quadrantCut_of_isCase3`, `iSup_quadrantCut_col_of_isCase3`,
    `remark31_counterexample`, `iSup_quadrantCut_neg_eq`, `exists_monotone_isCase1_iSup_eq`.
  - Case (1) setup (`main.tex:1100-1144`): `IsQuadrantWithMin`, `betaBar`, `alphaBar`, `gammaBar`,
    `IsCase1_1`–`IsCase3_3`, `IsCase1_1_1`–`IsCase1_1_3`, `IsCase3_3_1`–`IsCase3_3_3`,
    `quadrant_subcases_partition`, `row_unique_of_rowSpread_lt_top`,
    `col_unique_of_colSpread_lt_top`, `mem_corner_of_rowSpread_eq_zero`,
    `mem_corner_of_colSpread_eq_zero`, `diag_mem_of_corner_mem`.
  - Lemma 3.2 (`lem:1225211`, `main.tex:1146-1190`): `lem_case1_1_1`,
    `lem_case1_1_1_eq_diagSubsemiheap`.
  - Proposition 3.3 (`prop:1225211`, `main.tex:1256-1446`):
    `no_other_in_diag_row_of_gammaBar_lt_top`, `no_other_in_diag_col_of_gammaBar_lt_top`,
    `case1_1_2_eq_diagSubsemiheap`, `prop_case1_1_2`.

## Formalization Notes

- Remark 3.1 (`rem:0308221`, `main.tex:1091, 1094`): in Case (4), $K_{(\alpha)} = K \cap
  \{a_{i, j} : i \ge \alpha\}$ need not lie in Case (3) and $K^{(\beta)} = K \cap
  \{a_{i, j} : j \ge \beta\}$ need not lie in Case (2); for the negative diagonal
  $K = \{a_{k, k} : k \le 0\}$, each cut is empty when $\alpha > 0$ (resp. $\beta > 0$) and lies
  in Case (1) when $\alpha \le 0$ (resp. $\beta \le 0$). Witnessed by `remark31_counterexample`
  and repaired directly via $K = \bigvee_{n} (K \cap K_{-n, -n})$ in
  `exists_monotone_isCase1_iSup_eq`.
-/

public section

namespace Papers.arxiv_2203_06564

open Semigroup InverseSemigroup

/-! ### Section 3.0: Lower Bounds, `rowMin`/`colMin`, Four Global Cases, and Star-Duality -/

/-- A subsemiheap $K \le E$ has a row lower bound ($\alpha_0 \ne -\infty$). -/
def HasRowLowerBound (K : Subsemiheap E) : Prop :=
  ∃ α : ℤ, ∀ i j : ℤ, a i j ∈ K → α ≤ i

/-- A subsemiheap $K \le E$ has a column lower bound ($\beta_0 \ne -\infty$). -/
def HasColLowerBound (K : Subsemiheap E) : Prop :=
  ∃ β : ℤ, ∀ i j : ℤ, a i j ∈ K → β ≤ j

theorem hasRowLowerBound_iff {K : Subsemiheap E} :
    HasRowLowerBound K ↔ ∃ α : ℤ, ∀ x ∈ K, α ≤ x.left :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun x hx ↦ hα x.left x.right (by rwa [a_eta])⟩,
   fun ⟨α, hα⟩ ↦ ⟨α, fun i j hij ↦ hα (a i j) hij⟩⟩

theorem hasColLowerBound_iff {K : Subsemiheap E} :
    HasColLowerBound K ↔ ∃ β : ℤ, ∀ x ∈ K, β ≤ x.right :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨β, fun x hx ↦ hβ x.left x.right (by rwa [a_eta])⟩,
   fun ⟨β, hβ⟩ ↦ ⟨β, fun i j hij ↦ hβ (a i j) hij⟩⟩

theorem HasRowLowerBound.mono {K₁ K₂ : Subsemiheap E} (h : K₁ ≤ K₂)
    (h₂ : HasRowLowerBound K₂) : HasRowLowerBound K₁ :=
  let ⟨α, hα⟩ := h₂; ⟨α, fun i j hij ↦ hα i j (h hij)⟩

theorem HasColLowerBound.mono {K₁ K₂ : Subsemiheap E} (h : K₁ ≤ K₂)
    (h₂ : HasColLowerBound K₂) : HasColLowerBound K₁ :=
  let ⟨β, hβ⟩ := h₂; ⟨β, fun i j hij ↦ hβ i j (h hij)⟩

/-- Membership in the `starAntiEquiv`-image swaps coordinates: $a_{i, j} \in K^*$ iff
$a_{j, i} \in K$. -/
theorem mem_mapAntiEquiv_star_a_iff {K : Subsemiheap E} {i j : ℤ} :
    a i j ∈ K.mapAntiEquiv starAntiEquiv ↔ a j i ∈ K := by
  simpa only [starAntiEquiv_apply, star_a] using
    Subsemiheap.mem_mapAntiEquiv_iff_mem starAntiEquiv (T := K) (x := a j i)

theorem nonempty_mapAntiEquiv_star_iff {K : Subsemiheap E} :
    ((K.mapAntiEquiv starAntiEquiv : Subsemiheap E) : Set E).Nonempty ↔ (K : Set E).Nonempty := by
  rw [Subsemiheap.coe_mapAntiEquiv]; exact Set.image_nonempty

theorem hasRowLowerBound_mapAntiEquiv_star_iff {K : Subsemiheap E} :
    HasRowLowerBound (K.mapAntiEquiv starAntiEquiv) ↔ HasColLowerBound K :=
  ⟨fun ⟨α, hα⟩ ↦ ⟨α, fun i j hij ↦ hα j i (mem_mapAntiEquiv_star_a_iff.mpr hij)⟩,
   fun ⟨β, hβ⟩ ↦ ⟨β, fun i j hij ↦ hβ j i (mem_mapAntiEquiv_star_a_iff.mp hij)⟩⟩

theorem hasColLowerBound_mapAntiEquiv_star_iff {K : Subsemiheap E} :
    HasColLowerBound (K.mapAntiEquiv starAntiEquiv) ↔ HasRowLowerBound K :=
  ⟨fun ⟨β, hβ⟩ ↦ ⟨β, fun i j hij ↦ hβ j i (mem_mapAntiEquiv_star_a_iff.mpr hij)⟩,
   fun ⟨α, hα⟩ ↦ ⟨α, fun i j hij ↦ hα j i (mem_mapAntiEquiv_star_a_iff.mp hij)⟩⟩

private lemma exists_least_row {K : Subsemiheap E} (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) :
    ∃ α₀ : ℤ, (∃ j : ℤ, a α₀ j ∈ K) ∧ ∀ i j : ℤ, a i j ∈ K → α₀ ≤ i := by
  rcases hrow with ⟨α, hα⟩
  rcases hne with ⟨x, hx⟩
  have hex : ∃ n : ℕ, ∃ j : ℤ, a (α + n) j ∈ K := by
    have hle : α ≤ x.left := hα x.left x.right (by rwa [a_eta])
    refine ⟨(x.left - α).toNat, x.right, ?_⟩
    have hEq : α + ((x.left - α).toNat : ℤ) = x.left := by
      rw [Int.toNat_of_nonneg (by omega)]; omega
    rw [hEq, a_eta]; exact hx
  classical
  refine ⟨α + Nat.find hex, Nat.find_spec hex, fun i j hij ↦ ?_⟩
  have hle : α ≤ i := hα i j hij
  have hmem : ∃ j', a (α + ((i - α).toNat : ℤ)) j' ∈ K := by
    refine ⟨j, ?_⟩
    have hEq : α + ((i - α).toNat : ℤ) = i := by rw [Int.toNat_of_nonneg (by omega)]; omega
    rwa [hEq]
  have hn₀ : Nat.find hex ≤ (i - α).toNat := Nat.find_min' hex hmem
  have hcast : ((i - α).toNat : ℤ) = i - α := Int.toNat_of_nonneg (by omega)
  omega

private lemma exists_least_col {K : Subsemiheap E} (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) :
    ∃ β₀ : ℤ, (∃ i : ℤ, a i β₀ ∈ K) ∧ ∀ i j : ℤ, a i j ∈ K → β₀ ≤ j := by
  obtain ⟨β₀, ⟨i, hi⟩, hle⟩ := exists_least_row (nonempty_mapAntiEquiv_star_iff.mpr hne)
    (hasRowLowerBound_mapAntiEquiv_star_iff.mpr hcol)
  exact ⟨β₀, ⟨i, mem_mapAntiEquiv_star_a_iff.mp hi⟩,
    fun p q hpq ↦ hle q p (mem_mapAntiEquiv_star_a_iff.mpr hpq)⟩

/-- Least row index $\alpha_0 = \inf\{\alpha \in \mathbb{Z} : \exists \beta, a_{\alpha, \beta}
\in K\}$ of a nonempty row-bounded subsemiheap $K \le E$. -/
noncomputable def rowMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) : ℤ :=
  Classical.choose (exists_least_row hne hrow)

/-- Least column index $\beta_0 = \inf\{\beta \in \mathbb{Z} : \exists \alpha, a_{\alpha, \beta}
\in K\}$ of a nonempty column-bounded subsemiheap $K \le E$. -/
noncomputable def colMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) : ℤ :=
  Classical.choose (exists_least_col hne hcol)

theorem exists_mem_rowMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) : ∃ j : ℤ, a (rowMin K hne hrow) j ∈ K :=
  (Classical.choose_spec (exists_least_row hne hrow)).1

theorem rowMin_le (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) {i j : ℤ} (h : a i j ∈ K) : rowMin K hne hrow ≤ i :=
  (Classical.choose_spec (exists_least_row hne hrow)).2 i j h

theorem rowMin_le_left (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) {x : E} (hx : x ∈ K) : rowMin K hne hrow ≤ x.left :=
  rowMin_le K hne hrow (by rwa [a_eta])

theorem le_rowMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) {α : ℤ} (hα : ∀ i j : ℤ, a i j ∈ K → α ≤ i) :
    α ≤ rowMin K hne hrow :=
  let ⟨j, hj⟩ := exists_mem_rowMin K hne hrow; hα _ j hj

theorem rowMin_eq_iff (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) {α₀ : ℤ} :
    rowMin K hne hrow = α₀ ↔ (∃ j : ℤ, a α₀ j ∈ K) ∧ ∀ i j : ℤ, a i j ∈ K → α₀ ≤ i :=
  ⟨fun h ↦ h ▸ ⟨exists_mem_rowMin K hne hrow, fun _ _ h' ↦ rowMin_le K hne hrow h'⟩,
   fun ⟨⟨_, hj⟩, hle⟩ ↦ le_antisymm (rowMin_le K hne hrow hj) (le_rowMin K hne hrow hle)⟩

theorem exists_mem_colMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) : ∃ i : ℤ, a i (colMin K hne hcol) ∈ K :=
  (Classical.choose_spec (exists_least_col hne hcol)).1

theorem colMin_le (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) {i j : ℤ} (h : a i j ∈ K) : colMin K hne hcol ≤ j :=
  (Classical.choose_spec (exists_least_col hne hcol)).2 i j h

theorem colMin_le_right (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) {x : E} (hx : x ∈ K) : colMin K hne hcol ≤ x.right :=
  colMin_le K hne hcol (by rwa [a_eta])

theorem le_colMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) {β : ℤ} (hβ : ∀ i j : ℤ, a i j ∈ K → β ≤ j) :
    β ≤ colMin K hne hcol :=
  let ⟨i, hi⟩ := exists_mem_colMin K hne hcol; hβ i _ hi

theorem colMin_eq_iff (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) {β₀ : ℤ} :
    colMin K hne hcol = β₀ ↔ (∃ i : ℤ, a i β₀ ∈ K) ∧ ∀ i j : ℤ, a i j ∈ K → β₀ ≤ j :=
  ⟨fun h ↦ h ▸ ⟨exists_mem_colMin K hne hcol, fun _ _ h' ↦ colMin_le K hne hcol h'⟩,
   fun ⟨⟨_, hi⟩, hle⟩ ↦ le_antisymm (colMin_le K hne hcol hi) (le_colMin K hne hcol hle)⟩

theorem le_quadrantSubsemiheap_rowMin_colMin (K : Subsemiheap E) (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) (hcol : HasColLowerBound K) :
    K ≤ quadrantSubsemiheap (rowMin K hne hrow) (colMin K hne hcol) :=
  fun _ hx ↦ ⟨rowMin_le_left K hne hrow hx, colMin_le_right K hne hcol hx⟩

theorem rowMin_mapAntiEquiv_star {K : Subsemiheap E} (hne : (K : Set E).Nonempty)
    (hcol : HasColLowerBound K) :
    rowMin (K.mapAntiEquiv starAntiEquiv) (nonempty_mapAntiEquiv_star_iff.mpr hne)
      (hasRowLowerBound_mapAntiEquiv_star_iff.mpr hcol) = colMin K hne hcol := by
  rw [rowMin_eq_iff]
  obtain ⟨i, hi⟩ := exists_mem_colMin K hne hcol
  exact ⟨⟨i, mem_mapAntiEquiv_star_a_iff.mpr hi⟩,
    fun _ _ hij ↦ colMin_le K hne hcol (mem_mapAntiEquiv_star_a_iff.mp hij)⟩

theorem colMin_mapAntiEquiv_star {K : Subsemiheap E} (hne : (K : Set E).Nonempty)
    (hrow : HasRowLowerBound K) :
    colMin (K.mapAntiEquiv starAntiEquiv) (nonempty_mapAntiEquiv_star_iff.mpr hne)
      (hasColLowerBound_mapAntiEquiv_star_iff.mpr hrow) = rowMin K hne hrow := by
  rw [colMin_eq_iff]
  obtain ⟨j, hj⟩ := exists_mem_rowMin K hne hrow
  exact ⟨⟨j, mem_mapAntiEquiv_star_a_iff.mpr hj⟩,
    fun _ _ hij ↦ rowMin_le K hne hrow (mem_mapAntiEquiv_star_a_iff.mp hij)⟩

/-- **Case (1) (Quadrant)**: $K$ is nonempty with $\alpha_0 \ne -\infty$ and
$\beta_0 \ne -\infty$ (`main.tex:1071`). -/
def IsCase1 (K : Subsemiheap E) : Prop :=
  (K : Set E).Nonempty ∧ HasRowLowerBound K ∧ HasColLowerBound K

/-- **Case (2) (Right Half Plane)**: $K$ is nonempty with $\alpha_0 = -\infty$ and
$\beta_0 \ne -\infty$ (`main.tex:1072`). -/
def IsCase2 (K : Subsemiheap E) : Prop :=
  (K : Set E).Nonempty ∧ ¬ HasRowLowerBound K ∧ HasColLowerBound K

/-- **Case (3) (Lower Half Plane)**: $K$ is nonempty with $\alpha_0 \ne -\infty$ and
$\beta_0 = -\infty$ (`main.tex:1073`). -/
def IsCase3 (K : Subsemiheap E) : Prop :=
  (K : Set E).Nonempty ∧ HasRowLowerBound K ∧ ¬ HasColLowerBound K

/-- **Case (4) (Full Plane)**: $K$ is nonempty with $\alpha_0 = -\infty$ and
$\beta_0 = -\infty$ (`main.tex:1074`). -/
def IsCase4 (K : Subsemiheap E) : Prop :=
  (K : Set E).Nonempty ∧ ¬ HasRowLowerBound K ∧ ¬ HasColLowerBound K

theorem isCase1_iff {K : Subsemiheap E} :
    IsCase1 K ↔ (K : Set E).Nonempty ∧ HasRowLowerBound K ∧ HasColLowerBound K := Iff.rfl

theorem isCase2_iff {K : Subsemiheap E} :
    IsCase2 K ↔ (K : Set E).Nonempty ∧ ¬ HasRowLowerBound K ∧ HasColLowerBound K := Iff.rfl

theorem isCase3_iff {K : Subsemiheap E} :
    IsCase3 K ↔ (K : Set E).Nonempty ∧ HasRowLowerBound K ∧ ¬ HasColLowerBound K := Iff.rfl

theorem isCase4_iff {K : Subsemiheap E} :
    IsCase4 K ↔ (K : Set E).Nonempty ∧ ¬ HasRowLowerBound K ∧ ¬ HasColLowerBound K := Iff.rfl

theorem IsCase1.nonempty {K : Subsemiheap E} (h : IsCase1 K) : (K : Set E).Nonempty := h.1
theorem IsCase1.hasRowLowerBound {K : Subsemiheap E} (h : IsCase1 K) : HasRowLowerBound K := h.2.1
theorem IsCase1.hasColLowerBound {K : Subsemiheap E} (h : IsCase1 K) : HasColLowerBound K := h.2.2
theorem IsCase2.nonempty {K : Subsemiheap E} (h : IsCase2 K) : (K : Set E).Nonempty := h.1
theorem IsCase2.hasColLowerBound {K : Subsemiheap E} (h : IsCase2 K) : HasColLowerBound K := h.2.2
theorem IsCase3.nonempty {K : Subsemiheap E} (h : IsCase3 K) : (K : Set E).Nonempty := h.1
theorem IsCase3.hasRowLowerBound {K : Subsemiheap E} (h : IsCase3 K) : HasRowLowerBound K := h.2.1

/-- Exhaustive four-case partition for every nonempty subsemiheap $K \le E$. -/
theorem cases_partition {K : Subsemiheap E} (hne : (K : Set E).Nonempty) :
    IsCase1 K ∨ IsCase2 K ∨ IsCase3 K ∨ IsCase4 K := by
  by_cases hrow : HasRowLowerBound K <;> by_cases hcol : HasColLowerBound K
  · exact Or.inl ⟨hne, hrow, hcol⟩
  · exact Or.inr (Or.inr (Or.inl ⟨hne, hrow, hcol⟩))
  · exact Or.inr (Or.inl ⟨hne, hrow, hcol⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hne, hrow, hcol⟩))

/-- Mutual exclusivity of the four global cases `IsCase1`–`IsCase4`. -/
theorem cases_pairwise_disjoint (K : Subsemiheap E) :
    ¬ (IsCase1 K ∧ IsCase2 K) ∧ ¬ (IsCase1 K ∧ IsCase3 K) ∧ ¬ (IsCase1 K ∧ IsCase4 K) ∧
    ¬ (IsCase2 K ∧ IsCase3 K) ∧ ¬ (IsCase2 K ∧ IsCase4 K) ∧ ¬ (IsCase3 K ∧ IsCase4 K) :=
  ⟨fun ⟨h1, h2⟩ ↦ h2.2.1 h1.2.1, fun ⟨h1, h3⟩ ↦ h3.2.2 h1.2.2,
   fun ⟨h1, h4⟩ ↦ h4.2.1 h1.2.1, fun ⟨h2, h3⟩ ↦ h2.2.1 h3.2.1,
   fun ⟨h2, h4⟩ ↦ h4.2.2 h2.2.2, fun ⟨h3, h4⟩ ↦ h4.2.1 h3.2.1⟩

/-- `starAntiEquiv` preserves Case (1) (Quadrant). -/
theorem isCase1_mapAntiEquiv_star_iff {K : Subsemiheap E} :
    IsCase1 (K.mapAntiEquiv starAntiEquiv) ↔ IsCase1 K := by
  simp only [IsCase1, nonempty_mapAntiEquiv_star_iff, hasRowLowerBound_mapAntiEquiv_star_iff,
    hasColLowerBound_mapAntiEquiv_star_iff, and_comm]

/-- Star-duality swaps Case (2) (Right Half Plane) and Case (3) (Lower Half Plane). -/
theorem isCase2_mapAntiEquiv_star_iff_isCase3 {K : Subsemiheap E} :
    IsCase2 (K.mapAntiEquiv starAntiEquiv) ↔ IsCase3 K := by
  simp only [IsCase2, IsCase3, nonempty_mapAntiEquiv_star_iff,
    hasRowLowerBound_mapAntiEquiv_star_iff, hasColLowerBound_mapAntiEquiv_star_iff, and_comm]

/-- Star-duality swaps Case (3) (Lower Half Plane) and Case (2) (Right Half Plane). -/
theorem isCase3_mapAntiEquiv_star_iff_isCase2 {K : Subsemiheap E} :
    IsCase3 (K.mapAntiEquiv starAntiEquiv) ↔ IsCase2 K := by
  simp only [IsCase2, IsCase3, nonempty_mapAntiEquiv_star_iff,
    hasRowLowerBound_mapAntiEquiv_star_iff, hasColLowerBound_mapAntiEquiv_star_iff, and_comm]

/-- `starAntiEquiv` preserves Case (4) (Full Plane). -/
theorem isCase4_mapAntiEquiv_star_iff {K : Subsemiheap E} :
    IsCase4 (K.mapAntiEquiv starAntiEquiv) ↔ IsCase4 K := by
  simp only [IsCase4, nonempty_mapAntiEquiv_star_iff, hasRowLowerBound_mapAntiEquiv_star_iff,
    hasColLowerBound_mapAntiEquiv_star_iff, and_comm]

/-! ### Section 3.1: Remark 3.1 (`rem:0308221`), Erratum 4 Counterexample, and Sharp Repair -/

/-- Row cut $K_{(\alpha)} = K \cap \{a_{i, j} : i \ge \alpha\}$ (`main.tex:1091`). -/
def rowCut (K : Subsemiheap E) (α : ℤ) : Subsemiheap E :=
  K ⊓ leftIdempotentCut (a α α) (a_mem_idempotents α)

/-- Column cut $K^{(\beta)} = K \cap \{a_{i, j} : j \ge \beta\}$ (`main.tex:1094`). -/
def colCut (K : Subsemiheap E) (β : ℤ) : Subsemiheap E :=
  K ⊓ rightIdempotentCut (a β β) (a_mem_idempotents β)

/-- Quadrant cut $K \cap K_{\alpha, \beta} = K \cap \{a_{i, j} : i \ge \alpha \land j \ge \beta\}$
(`main.tex:1082, 1086`). -/
def quadrantCut (K : Subsemiheap E) (α β : ℤ) : Subsemiheap E :=
  K ⊓ quadrantSubsemiheap α β

@[simp] theorem mem_rowCut_iff {K : Subsemiheap E} {α : ℤ} {x : E} :
    x ∈ rowCut K α ↔ x ∈ K ∧ α ≤ x.left :=
  and_congr_right fun _ ↦ by rw [coe_leftIdempotentCut_a]; rfl

@[simp] theorem mem_colCut_iff {K : Subsemiheap E} {β : ℤ} {x : E} :
    x ∈ colCut K β ↔ x ∈ K ∧ β ≤ x.right :=
  and_congr_right fun _ ↦ by rw [coe_rightIdempotentCut_a]; rfl

@[simp] theorem mem_quadrantCut_iff {K : Subsemiheap E} {α β : ℤ} {x : E} :
    x ∈ quadrantCut K α β ↔ x ∈ K ∧ α ≤ x.left ∧ β ≤ x.right := Iff.rfl

theorem quadrantCut_eq_rowCut_inf_colCut (K : Subsemiheap E) (α β : ℤ) :
    quadrantCut K α β = rowCut K α ⊓ colCut K β :=
  Subsemiheap.ext_mem fun x ↦ by
    simp only [mem_quadrantCut_iff, Subsemiheap.mem_inf, mem_rowCut_iff, mem_colCut_iff]; tauto

/-- Every Case (2) subsemiheap is unbounded above in its row index. -/
theorem case2_unbounded_above_row {K : Subsemiheap E} (h2 : IsCase2 K) (α : ℤ) :
    ∃ i j : ℤ, α ≤ i ∧ a i j ∈ K := by
  rcases h2.nonempty with ⟨x₀, hx₀⟩
  set i₀ := x₀.left
  set j₀ := x₀.right
  have hx₀a : a i₀ j₀ ∈ K := by rwa [a_eta]
  set β₀ := colMin K h2.nonempty h2.hasColLowerBound
  have hj₀ : β₀ ≤ j₀ := colMin_le K h2.nonempty h2.hasColLowerBound hx₀a
  set M := min i₀ (min (i₀ - (j₀ - β₀)) (2 * i₀ - (j₀ - β₀) - α))
  have hex : ∃ p q : ℤ, a p q ∈ K ∧ p < M := by
    by_contra hno; push Not at hno; exact h2.2.1 ⟨M, hno⟩
  rcases hex with ⟨p, q, hpq, hpM⟩
  have hq : β₀ ≤ q := colMin_le K h2.nonempty h2.hasColLowerBound hpq
  have hp_le : p ≤ i₀ := le_of_lt (lt_of_lt_of_le hpM (min_le_left _ _))
  have hp_gap : p < i₀ - (j₀ - β₀) :=
    lt_of_lt_of_le hpM (le_trans (min_le_right _ _) (min_le_left _ _))
  have hp_big : p < 2 * i₀ - (j₀ - β₀) - α :=
    lt_of_lt_of_le hpM (le_trans (min_le_right _ _) (min_le_right _ _))
  rcases le_total q j₀ with hqj | hjq
  · exact ⟨i₀ + (i₀ - p) - (j₀ - q), j₀, by omega,
      (lem_two_points_le hpq hx₀a hp_le hqj).2.2.2.2 (by omega)⟩
  · exact ⟨i₀ + (q - j₀) + (i₀ - p), j₀, by omega, (lem_two_points_ge hpq hx₀a hp_le hjq).2.2.2⟩

/-- Remark 3.1 (Case 2): for every $\alpha \in \mathbb{Z}$, $K \cap K_{\alpha, \beta_0}$ is
nonempty and lies in Case (1). -/
theorem isCase1_quadrantCut_of_isCase2 {K : Subsemiheap E} (h2 : IsCase2 K) (α : ℤ) :
    IsCase1 (quadrantCut K α (colMin K h2.nonempty h2.hasColLowerBound)) := by
  obtain ⟨i, j, hαi, hij⟩ := case2_unbounded_above_row h2 α
  exact ⟨⟨a i j, hij, hαi, colMin_le K h2.nonempty h2.hasColLowerBound hij⟩,
    ⟨α, fun _ _ h ↦ h.2.1⟩, ⟨colMin K h2.nonempty h2.hasColLowerBound, fun _ _ h ↦ h.2.2⟩⟩

theorem directed_quadrantCut_row (K : Subsemiheap E) (β : ℤ) :
    Directed (· ≤ ·) (fun α : ℤ ↦ quadrantCut K α β) := fun α₁ α₂ ↦
  ⟨min α₁ α₂, fun _ hx ↦ ⟨hx.1, le_trans (min_le_left _ _) hx.2.1, hx.2.2⟩,
   fun _ hx ↦ ⟨hx.1, le_trans (min_le_right _ _) hx.2.1, hx.2.2⟩⟩

/-- Remark 3.1 (Case 2): $K = \bigvee_{\alpha \in \mathbb{Z}} (K \cap K_{\alpha, \beta_0})$. -/
theorem iSup_quadrantCut_row_of_isCase2 {K : Subsemiheap E} (h2 : IsCase2 K) :
    (⨆ α : ℤ, quadrantCut K α (colMin K h2.nonempty h2.hasColLowerBound)) = K :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [Subsemiheap.mem_iSup_of_directed (directed_quadrantCut_row K _)]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.1,
      fun hx ↦ ⟨x.left, hx, le_rfl, colMin_le_right K h2.nonempty h2.hasColLowerBound hx⟩⟩

/-- Every Case (3) subsemiheap is unbounded above in its column index (dual to Case (2)). -/
theorem case3_unbounded_above_col {K : Subsemiheap E} (h3 : IsCase3 K) (β : ℤ) :
    ∃ i j : ℤ, β ≤ j ∧ a i j ∈ K := by
  obtain ⟨j, i, hβj, hji⟩ :=
    case2_unbounded_above_row (isCase2_mapAntiEquiv_star_iff_isCase3.mpr h3) β
  exact ⟨i, j, hβj, mem_mapAntiEquiv_star_a_iff.mp hji⟩

/-- Remark 3.1 (Case 3): for every $\beta \in \mathbb{Z}$, $K \cap K_{\alpha_0, \beta}$ is
nonempty and lies in Case (1). -/
theorem isCase1_quadrantCut_of_isCase3 {K : Subsemiheap E} (h3 : IsCase3 K) (β : ℤ) :
    IsCase1 (quadrantCut K (rowMin K h3.nonempty h3.hasRowLowerBound) β) := by
  obtain ⟨i, j, hβj, hij⟩ := case3_unbounded_above_col h3 β
  exact ⟨⟨a i j, hij, rowMin_le K h3.nonempty h3.hasRowLowerBound hij, hβj⟩,
    ⟨rowMin K h3.nonempty h3.hasRowLowerBound, fun _ _ h ↦ h.2.1⟩, ⟨β, fun _ _ h ↦ h.2.2⟩⟩

theorem directed_quadrantCut_col (K : Subsemiheap E) (α : ℤ) :
    Directed (· ≤ ·) (fun β : ℤ ↦ quadrantCut K α β) := fun β₁ β₂ ↦
  ⟨min β₁ β₂, fun _ hx ↦ ⟨hx.1, hx.2.1, le_trans (min_le_left _ _) hx.2.2⟩,
   fun _ hx ↦ ⟨hx.1, hx.2.1, le_trans (min_le_right _ _) hx.2.2⟩⟩

/-- Remark 3.1 (Case 3): $K = \bigvee_{\beta \in \mathbb{Z}} (K \cap K_{\alpha_0, \beta})$. -/
theorem iSup_quadrantCut_col_of_isCase3 {K : Subsemiheap E} (h3 : IsCase3 K) :
    (⨆ β : ℤ, quadrantCut K (rowMin K h3.nonempty h3.hasRowLowerBound) β) = K :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [Subsemiheap.mem_iSup_of_directed (directed_quadrantCut_col K _)]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.1,
      fun hx ↦ ⟨x.right, hx, rowMin_le_left K h3.nonempty h3.hasRowLowerBound hx, le_rfl⟩⟩

/-- Erratum 4 counterexample to Remark 3.1 (`rem:0308221`, `main.tex:1091, 1094`):
for the negative diagonal $K = \{a_{k, k} : k \le 0\}$, $K$ lies in Case (4), yet for every
$\alpha \in \mathbb{Z}$ the row cut $K_{(\alpha)}$ fails to lie in Case (3) (empty for
$\alpha > 0$, Case (1) for $\alpha \le 0$), and symmetrically every $K^{(\beta)}$ fails to lie
in Case (2). -/
theorem remark31_counterexample :
    let K := diagSubsemiheap 0 0 {k : ℤ | k ≤ 0}
    IsCase4 K ∧
      (∀ α : ℤ, ¬ IsCase3 (rowCut K α)) ∧
      (∀ α : ℤ, 0 < α → rowCut K α = ⊥) ∧
      (∀ α : ℤ, α ≤ 0 → IsCase1 (rowCut K α)) ∧
      (∀ β : ℤ, ¬ IsCase2 (colCut K β)) ∧
      (∀ β : ℤ, 0 < β → colCut K β = ⊥) ∧
      (∀ β : ℤ, β ≤ 0 → IsCase1 (colCut K β)) := by
  intro K
  have hmemK : ∀ x : E, x ∈ K ↔ ∃ k : ℤ, k ≤ 0 ∧ x = a k k := fun x ↦ by
    simp only [K, mem_diagSubsemiheap_iff, Set.mem_ofPred_eq, zero_add]
  have hmem0 : a 0 0 ∈ K := (hmemK (a 0 0)).mpr ⟨0, le_rfl, rfl⟩
  have hnoRow : ¬ HasRowLowerBound K := by
    rintro ⟨α, hα⟩
    have := hα (min α 0 - 1) (min α 0 - 1) ((hmemK _).mpr ⟨min α 0 - 1, by omega, rfl⟩)
    omega
  have hnoCol : ¬ HasColLowerBound K := by
    rintro ⟨β, hβ⟩
    have := hβ (min β 0 - 1) (min β 0 - 1) ((hmemK _).mpr ⟨min β 0 - 1, by omega, rfl⟩)
    omega
  have hrowColBdd : ∀ α : ℤ, HasColLowerBound (rowCut K α) := fun α ↦ ⟨α, fun i j hij ↦ by
    rw [mem_rowCut_iff, hmemK, a_left] at hij
    rcases hij with ⟨⟨k, _, hEq⟩, hαi⟩
    rw [a_inj] at hEq; omega⟩
  have hcolRowBdd : ∀ β : ℤ, HasRowLowerBound (colCut K β) := fun β ↦ ⟨β, fun i j hij ↦ by
    rw [mem_colCut_iff, hmemK, a_right] at hij
    rcases hij with ⟨⟨k, _, hEq⟩, hβj⟩
    rw [a_inj] at hEq; omega⟩
  refine ⟨⟨⟨a 0 0, hmem0⟩, hnoRow, hnoCol⟩, fun α h3 ↦ h3.2.2 (hrowColBdd α), ?_, ?_,
    fun β h2 ↦ h2.2.1 (hcolRowBdd β), ?_, ?_⟩
  · intro α hα
    refine Subsemiheap.ext_mem fun x ↦ ?_
    simp only [mem_rowCut_iff, hmemK, Subsemiheap.notMem_bot, iff_false]
    rintro ⟨⟨k, hk, rfl⟩, hle⟩
    rw [a_left] at hle; omega
  · intro α hα
    exact ⟨⟨a 0 0, mem_rowCut_iff.mpr ⟨hmem0, hα⟩⟩,
      ⟨α, fun _ _ h ↦ (mem_rowCut_iff.mp h).2⟩, hrowColBdd α⟩
  · intro β hβ
    refine Subsemiheap.ext_mem fun x ↦ ?_
    simp only [mem_colCut_iff, hmemK, Subsemiheap.notMem_bot, iff_false]
    rintro ⟨⟨k, hk, rfl⟩, hle⟩
    rw [a_right] at hle; omega
  · intro β hβ
    exact ⟨⟨a 0 0, mem_colCut_iff.mpr ⟨hmem0, hβ⟩⟩,
      hcolRowBdd β, ⟨β, fun _ _ h ↦ (mem_colCut_iff.mp h).2⟩⟩

/-- Monotonicity of the expanding quadrant cuts $n \mapsto K \cap K_{-n, -n}$. -/
theorem monotone_quadrantCut_neg (K : Subsemiheap E) :
    Monotone (fun n : ℕ ↦ quadrantCut K (-(n : ℤ)) (-(n : ℤ))) := by
  intro m n hmn x hx
  rw [mem_quadrantCut_iff] at hx ⊢
  exact ⟨hx.1, by omega, by omega⟩

/-- Sharp repair of Remark 3.1: every subsemiheap $K \le E$ is the monotone supremum
$\bigvee_{n \in \mathbb{N}} (K \cap K_{-n, -n})$. -/
theorem iSup_quadrantCut_neg_eq (K : Subsemiheap E) :
    (⨆ n : ℕ, quadrantCut K (-(n : ℤ)) (-(n : ℤ))) = K :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [Subsemiheap.mem_iSup_of_monotone (monotone_quadrantCut_neg K)]
    refine ⟨fun ⟨_, hx⟩ ↦ hx.1, fun hx ↦ ⟨max (-x.left).toNat (-x.right).toNat, hx, ?_, ?_⟩⟩
    · have := Int.self_le_toNat (-x.left)
      have : (-x.left).toNat ≤ max (-x.left).toNat (-x.right).toNat := le_max_left _ _
      omega
    · have := Int.self_le_toNat (-x.right)
      have : (-x.right).toNat ≤ max (-x.left).toNat (-x.right).toNat := le_max_right _ _
      omega

theorem coe_iSup_quadrantCut_neg (K : Subsemiheap E) :
    (⋃ n : ℕ, (quadrantCut K (-(n : ℤ)) (-(n : ℤ)) : Set E)) = (K : Set E) := by
  rw [← Subsemiheap.coe_iSup_of_directed (monotone_quadrantCut_neg K).directed_le,
    iSup_quadrantCut_neg_eq]

/-- For every nonempty subsemiheap $K \le E$, all sufficiently large quadrant cuts
$K \cap K_{-n, -n}$ lie in Case (1). -/
theorem exists_tail_isCase1_quadrantCut {K : Subsemiheap E} (hne : (K : Set E).Nonempty) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → IsCase1 (quadrantCut K (-(n : ℤ)) (-(n : ℤ))) := by
  rcases hne with ⟨x, hx⟩
  refine ⟨max (-x.left).toNat (-x.right).toNat, fun n hn ↦ ?_⟩
  have hl : -(n : ℤ) ≤ x.left := by
    have := Int.self_le_toNat (-x.left); have := le_trans (le_max_left _ _) hn; omega
  have hr : -(n : ℤ) ≤ x.right := by
    have := Int.self_le_toNat (-x.right); have := le_trans (le_max_right _ _) hn; omega
  exact ⟨⟨x, hx, hl, hr⟩, ⟨-(n : ℤ), fun _ _ h ↦ h.2.1⟩, ⟨-(n : ℤ), fun _ _ h ↦ h.2.2⟩⟩

/-- Sharp Remark 3.1 inductive-limit theorem: every nonempty subsemiheap $K \le E$ is the
monotone supremum (hence elementary inductive limit along inclusions) of a sequence of Case (1)
subsemiheaps. -/
theorem exists_monotone_isCase1_iSup_eq {K : Subsemiheap E} (hne : (K : Set E).Nonempty) :
    ∃ H : ℕ → Subsemiheap E, Monotone H ∧ (∀ n : ℕ, IsCase1 (H n)) ∧ (⨆ n : ℕ, H n) = K := by
  obtain ⟨N₀, hN₀⟩ := exists_tail_isCase1_quadrantCut hne
  let H : ℕ → Subsemiheap E := fun n ↦ quadrantCut K (-((N₀ + n : ℕ) : ℤ)) (-((N₀ + n : ℕ) : ℤ))
  refine ⟨H, fun m n hmn ↦ monotone_quadrantCut_neg K (Nat.add_le_add_left hmn N₀),
    fun n ↦ hN₀ (N₀ + n) (Nat.le_add_right N₀ n), le_antisymm (iSup_le fun _ _ hx ↦ hx.1) ?_⟩
  conv_lhs => rw [← iSup_quadrantCut_neg_eq K]
  exact iSup_le fun n ↦ le_trans (monotone_quadrantCut_neg K (Nat.le_add_left n N₀)) (le_iSup H n)

/-! ### Section 3.2: Case (1) Parameters ($\overline{\beta}, \overline{\alpha}, \overline{\gamma}$)
and 27-Subcase Taxonomy -/

/-- A subsemiheap $K \le E$ lies in Case (1) with exact coordinate minima $(\alpha_0, \beta_0)$. -/
def IsQuadrantWithMin (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  (∀ i j : ℤ, a i j ∈ K → α₀ ≤ i ∧ β₀ ≤ j) ∧
  (∃ j : ℤ, a α₀ j ∈ K) ∧
  (∃ i : ℤ, a i β₀ ∈ K)

theorem isQuadrantWithMin_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsQuadrantWithMin K α₀ β₀ ↔
      (∀ i j : ℤ, a i j ∈ K → α₀ ≤ i ∧ β₀ ≤ j) ∧
      (∃ j : ℤ, a α₀ j ∈ K) ∧ (∃ i : ℤ, a i β₀ ∈ K) := Iff.rfl

theorem IsQuadrantWithMin.nonempty {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) : (K : Set E).Nonempty :=
  let ⟨j, hj⟩ := h.2.1; ⟨a α₀ j, hj⟩

theorem IsQuadrantWithMin.isCase1 {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) : IsCase1 K :=
  ⟨h.nonempty, ⟨α₀, fun i j hij ↦ (h.1 i j hij).1⟩, ⟨β₀, fun i j hij ↦ (h.1 i j hij).2⟩⟩

theorem IsQuadrantWithMin.le_quadrant {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) : K ≤ quadrantSubsemiheap α₀ β₀ :=
  fun x hx ↦ h.1 x.left x.right (by rwa [a_eta])

theorem IsQuadrantWithMin.rowMin_eq {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) : rowMin K h.nonempty h.isCase1.hasRowLowerBound = α₀ :=
  (rowMin_eq_iff K h.nonempty h.isCase1.hasRowLowerBound).mpr
    ⟨h.2.1, fun i j hij ↦ (h.1 i j hij).1⟩

theorem IsQuadrantWithMin.colMin_eq {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) : colMin K h.nonempty h.isCase1.hasColLowerBound = β₀ :=
  (colMin_eq_iff K h.nonempty h.isCase1.hasColLowerBound).mpr
    ⟨h.2.2, fun i j hij ↦ (h.1 i j hij).2⟩

theorem IsQuadrantWithMin.unique {K : Subsemiheap E} {α₀ β₀ α₁ β₁ : ℤ}
    (h₀ : IsQuadrantWithMin K α₀ β₀) (h₁ : IsQuadrantWithMin K α₁ β₁) :
    α₀ = α₁ ∧ β₀ = β₁ :=
  ⟨h₀.rowMin_eq.symm.trans h₁.rowMin_eq, h₀.colMin_eq.symm.trans h₁.colMin_eq⟩

theorem isQuadrantWithMin_rowMin_colMin {K : Subsemiheap E} (h1 : IsCase1 K) :
    IsQuadrantWithMin K (rowMin K h1.nonempty h1.hasRowLowerBound)
      (colMin K h1.nonempty h1.hasColLowerBound) :=
  ⟨fun _ _ h ↦ ⟨rowMin_le K h1.nonempty h1.hasRowLowerBound h,
      colMin_le K h1.nonempty h1.hasColLowerBound h⟩,
   exists_mem_rowMin K h1.nonempty h1.hasRowLowerBound,
   exists_mem_colMin K h1.nonempty h1.hasColLowerBound⟩

theorem isCase1_iff_exists_isQuadrantWithMin {K : Subsemiheap E} :
    IsCase1 K ↔ ∃ α₀ β₀ : ℤ, IsQuadrantWithMin K α₀ β₀ :=
  ⟨fun h1 ↦ ⟨_, _, isQuadrantWithMin_rowMin_colMin h1⟩, fun ⟨_, _, h⟩ ↦ h.isCase1⟩

theorem isQuadrantWithMin_mapAntiEquiv_star_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsQuadrantWithMin (K.mapAntiEquiv starAntiEquiv) β₀ α₀ ↔ IsQuadrantWithMin K α₀ β₀ :=
  ⟨fun ⟨hbdd, ⟨i, hi⟩, ⟨j, hj⟩⟩ ↦
    ⟨fun p q hpq ↦ (hbdd q p (mem_mapAntiEquiv_star_a_iff.mpr hpq)).symm,
     ⟨j, mem_mapAntiEquiv_star_a_iff.mp hj⟩, ⟨i, mem_mapAntiEquiv_star_a_iff.mp hi⟩⟩,
   fun ⟨hbdd, ⟨j, hj⟩, ⟨i, hi⟩⟩ ↦
    ⟨fun p q hpq ↦ (hbdd q p (mem_mapAntiEquiv_star_a_iff.mp hpq)).symm,
     ⟨i, mem_mapAntiEquiv_star_a_iff.mpr hi⟩, ⟨j, mem_mapAntiEquiv_star_a_iff.mpr hj⟩⟩⟩

theorem mem_map_translate_a_iff {K : Subsemiheap E} {δ₁ δ₂ i j : ℤ} :
    a i j ∈ K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom ↔ a (i - δ₁) (j - δ₂) ∈ K := by
  rw [Subsemiheap.mem_map]
  constructor
  · rintro ⟨x, hx, hEq⟩
    simp only [SemiheapEquiv.coe_toSemiheapHom, translateSemiheapEquiv_apply] at hEq
    have h1 := congrArg ExtendedBicyclic.left hEq
    have h2 := congrArg ExtendedBicyclic.right hEq
    simp only [ExtendedBicyclic.translate_left, ExtendedBicyclic.translate_right,
      a_left, a_right] at h1 h2
    have hxEq : x = a (i - δ₁) (j - δ₂) := by ext <;> simp only [a_left, a_right] <;> omega
    rwa [← hxEq]
  · intro h
    refine ⟨a (i - δ₁) (j - δ₂), h, ?_⟩
    simp only [SemiheapEquiv.coe_toSemiheapHom, translateSemiheapEquiv_apply, translate_a]
    congr 1 <;> omega

theorem isQuadrantWithMin_map_translate_iff {K : Subsemiheap E} {α₀ β₀ δ₁ δ₂ : ℤ} :
    IsQuadrantWithMin (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom)
      (α₀ + δ₁) (β₀ + δ₂) ↔ IsQuadrantWithMin K α₀ β₀ := by
  constructor
  · rintro ⟨hbdd, ⟨j, hj⟩, ⟨i, hi⟩⟩
    rw [mem_map_translate_a_iff, add_sub_cancel_right] at hj hi
    refine ⟨fun p q hpq ↦ ?_, ⟨j - δ₂, hj⟩, ⟨i - δ₁, hi⟩⟩
    have := hbdd (p + δ₁) (q + δ₂)
      (by rw [mem_map_translate_a_iff]; simpa only [add_sub_cancel_right] using hpq)
    omega
  · rintro ⟨hbdd, ⟨j, hj⟩, ⟨i, hi⟩⟩
    refine ⟨fun p q hpq ↦ ?_,
      ⟨j + δ₂, by rw [mem_map_translate_a_iff]; simpa only [add_sub_cancel_right] using hj⟩,
      ⟨i + δ₁, by rw [mem_map_translate_a_iff]; simpa only [add_sub_cancel_right] using hi⟩⟩
    rw [mem_map_translate_a_iff] at hpq
    have := hbdd (p - δ₁) (q - δ₂) hpq; omega

/-- Nonnegative horizontal shifts along row $\alpha_0$:
$\{n \in \mathbb{N} : a_{\alpha_0, \beta_0 + n} \in K\}$. -/
def rowShiftSet (K : Subsemiheap E) (α₀ β₀ : ℤ) : Set ℕ :=
  {n : ℕ | a α₀ (β₀ + n) ∈ K}

/-- Nonnegative vertical shifts along column $\beta_0$:
$\{m \in \mathbb{N} : a_{\alpha_0 + m, \beta_0} \in K\}$. -/
def colShiftSet (K : Subsemiheap E) (α₀ β₀ : ℤ) : Set ℕ :=
  {m : ℕ | a (α₀ + m) β₀ ∈ K}

/-- Nonnegative diagonal shifts from $(\alpha_0, \beta_0)$:
$\{k \in \mathbb{N} : a_{\alpha_0 + k, \beta_0 + k} \in K\}$. -/
def diagShiftSet (K : Subsemiheap E) (α₀ β₀ : ℤ) : Set ℕ :=
  {k : ℕ | a (α₀ + k) (β₀ + k) ∈ K}

@[simp] theorem mem_rowShiftSet_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} {n : ℕ} :
    n ∈ rowShiftSet K α₀ β₀ ↔ a α₀ (β₀ + n) ∈ K := Iff.rfl

@[simp] theorem mem_colShiftSet_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} {m : ℕ} :
    m ∈ colShiftSet K α₀ β₀ ↔ a (α₀ + m) β₀ ∈ K := Iff.rfl

@[simp] theorem mem_diagShiftSet_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} {k : ℕ} :
    k ∈ diagShiftSet K α₀ β₀ ↔ a (α₀ + k) (β₀ + k) ∈ K := Iff.rfl

/-- Supremum $\overline{\beta} - \beta_0 \in \mathbb{N}_\infty$ along row $\alpha_0$. -/
noncomputable def rowSpread (K : Subsemiheap E) (α₀ β₀ : ℤ) : ℕ∞ :=
  ⨆ n ∈ rowShiftSet K α₀ β₀, (n : ℕ∞)

/-- Supremum $\overline{\alpha} - \alpha_0 \in \mathbb{N}_\infty$ along column $\beta_0$. -/
noncomputable def colSpread (K : Subsemiheap E) (α₀ β₀ : ℤ) : ℕ∞ :=
  ⨆ m ∈ colShiftSet K α₀ β₀, (m : ℕ∞)

/-- Diagonal parameter $\overline{\gamma} = \sup\{k \in \mathbb{N}_0 :
a_{\alpha_0 + k, \beta_0 + k} \in K\} \in \mathbb{N}_\infty$ (`main.tex:1113`). -/
noncomputable def gammaBar (K : Subsemiheap E) (α₀ β₀ : ℤ) : ℕ∞ :=
  ⨆ k ∈ diagShiftSet K α₀ β₀, (k : ℕ∞)

/-- Top-row parameter $\overline{\beta} = \sup\{\beta \in \mathbb{Z} :
a_{\alpha_0, \beta} \in K\} \in \mathbb{Z} \cup \{\infty\}$ (`main.tex:1107`). -/
noncomputable def betaBar (K : Subsemiheap E) (α₀ β₀ : ℤ) : WithTop ℤ :=
  if rowSpread K α₀ β₀ = ⊤ then ⊤ else ((β₀ + ((rowSpread K α₀ β₀).toNat : ℤ) : ℤ) : WithTop ℤ)

/-- Left-column parameter $\overline{\alpha} = \sup\{\alpha \in \mathbb{Z} :
a_{\alpha, \beta_0} \in K\} \in \mathbb{Z} \cup \{\infty\}$ (`main.tex:1110`). -/
noncomputable def alphaBar (K : Subsemiheap E) (α₀ β₀ : ℤ) : WithTop ℤ :=
  if colSpread K α₀ β₀ = ⊤ then ⊤ else ((α₀ + ((colSpread K α₀ β₀).toNat : ℤ) : ℤ) : WithTop ℤ)

private lemma natSup_le_coe_iff {S : Set ℕ} {M : ℕ} :
    (⨆ n ∈ S, (n : ℕ∞)) ≤ (M : ℕ∞) ↔ ∀ n ∈ S, n ≤ M := by
  simp only [iSup_le_iff, Nat.cast_le]

private lemma natSup_eq_zero_iff {S : Set ℕ} :
    (⨆ n ∈ S, (n : ℕ∞)) = 0 ↔ ∀ n ∈ S, n = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, natSup_le_coe_iff]
  simp only [Nat.le_zero]

private lemma natSup_lt_top_iff {S : Set ℕ} :
    (⨆ n ∈ S, (n : ℕ∞)) < ⊤ ↔ ∃ M : ℕ, ∀ n ∈ S, n ≤ M :=
  ⟨fun hlt ↦ let ⟨M, hM⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hlt)
     ⟨M, natSup_le_coe_iff.mp (le_of_eq hM.symm)⟩,
   fun ⟨M, hM⟩ ↦ lt_of_le_of_lt (natSup_le_coe_iff.mpr hM) (ENat.natCast_lt_top M)⟩

private lemma natSup_eq_top_iff {S : Set ℕ} :
    (⨆ n ∈ S, (n : ℕ∞)) = ⊤ ↔ ∀ M : ℕ, ∃ n ∈ S, M ≤ n := by
  constructor
  · intro htop M; by_contra hno; push Not at hno
    exact ne_of_lt (natSup_lt_top_iff.mpr ⟨M, fun n hn ↦ le_of_lt (hno n hn)⟩) htop
  · intro hunb; by_contra hne
    obtain ⟨M, hM⟩ := natSup_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne)
    obtain ⟨n, hnS, hnM⟩ := hunb (M + 1); have := hM n hnS; omega

private lemma natSup_pos_and_lt_top_iff {S : Set ℕ} :
    0 < (⨆ n ∈ S, (n : ℕ∞)) ∧ (⨆ n ∈ S, (n : ℕ∞)) < ⊤ ↔
      ∃ γ : ℕ, 0 < γ ∧ (⨆ n ∈ S, (n : ℕ∞)) = (γ : ℕ∞) ∧ γ ∈ S ∧ ∀ n ∈ S, n ≤ γ := by
  constructor
  · rintro ⟨hpos, hlt⟩
    obtain ⟨γ, hγ⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hlt)
    have hγpos : 0 < γ := by exact_mod_cast (hγ ▸ hpos : (0 : ℕ∞) < (γ : ℕ∞))
    have hle : ∀ n ∈ S, n ≤ γ := natSup_le_coe_iff.mp (le_of_eq hγ.symm)
    have hγmem : γ ∈ S := by
      by_contra hnot
      have hsup : (⨆ n ∈ S, (n : ℕ∞)) ≤ ((γ - 1 : ℕ) : ℕ∞) :=
        natSup_le_coe_iff.mpr fun n hn ↦ by
          have := hle n hn; have : n ≠ γ := fun heq ↦ hnot (heq ▸ hn); omega
      rw [← hγ, Nat.cast_le] at hsup; omega
    exact ⟨γ, hγpos, hγ.symm, hγmem, hle⟩
  · rintro ⟨γ, hγpos, hEq, _, _⟩; rw [hEq]
    exact ⟨by exact_mod_cast hγpos, ENat.natCast_lt_top γ⟩

theorem rowSpread_eq_zero_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    rowSpread K α₀ β₀ = 0 ↔ ∀ n : ℕ, a α₀ (β₀ + n) ∈ K → n = 0 := natSup_eq_zero_iff

theorem colSpread_eq_zero_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    colSpread K α₀ β₀ = 0 ↔ ∀ m : ℕ, a (α₀ + m) β₀ ∈ K → m = 0 := natSup_eq_zero_iff

theorem gammaBar_eq_zero_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    gammaBar K α₀ β₀ = 0 ↔ ∀ k : ℕ, 0 < k → a (α₀ + k) (β₀ + k) ∉ K := by
  rw [gammaBar, natSup_eq_zero_iff]
  exact ⟨fun h k hk hm ↦ by have := h k hm; omega,
    fun h k hm ↦ by by_contra hk; exact h k (Nat.pos_of_ne_zero hk) hm⟩

theorem rowSpread_lt_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    rowSpread K α₀ β₀ < ⊤ ↔ ∃ M : ℕ, ∀ n : ℕ, a α₀ (β₀ + n) ∈ K → n ≤ M := natSup_lt_top_iff

theorem colSpread_lt_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    colSpread K α₀ β₀ < ⊤ ↔ ∃ M : ℕ, ∀ m : ℕ, a (α₀ + m) β₀ ∈ K → m ≤ M := natSup_lt_top_iff

theorem gammaBar_lt_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    gammaBar K α₀ β₀ < ⊤ ↔ ∃ M : ℕ, ∀ k : ℕ, a (α₀ + k) (β₀ + k) ∈ K → k ≤ M := natSup_lt_top_iff

theorem rowSpread_eq_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    rowSpread K α₀ β₀ = ⊤ ↔ ∀ M : ℕ, ∃ n : ℕ, a α₀ (β₀ + n) ∈ K ∧ M ≤ n := natSup_eq_top_iff

theorem colSpread_eq_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    colSpread K α₀ β₀ = ⊤ ↔ ∀ M : ℕ, ∃ m : ℕ, a (α₀ + m) β₀ ∈ K ∧ M ≤ m := natSup_eq_top_iff

theorem gammaBar_eq_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    gammaBar K α₀ β₀ = ⊤ ↔ ∀ M : ℕ, ∃ k : ℕ, a (α₀ + k) (β₀ + k) ∈ K ∧ M ≤ k := natSup_eq_top_iff

theorem rowSpread_pos_and_lt_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ↔
      ∃ p : ℕ, 0 < p ∧ rowSpread K α₀ β₀ = (p : ℕ∞) ∧
        a α₀ (β₀ + p) ∈ K ∧ ∀ n : ℕ, a α₀ (β₀ + n) ∈ K → n ≤ p :=
  natSup_pos_and_lt_top_iff

theorem colSpread_pos_and_lt_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤ ↔
      ∃ r : ℕ, 0 < r ∧ colSpread K α₀ β₀ = (r : ℕ∞) ∧
        a (α₀ + r) β₀ ∈ K ∧ ∀ m : ℕ, a (α₀ + m) β₀ ∈ K → m ≤ r :=
  natSup_pos_and_lt_top_iff

theorem gammaBar_pos_and_lt_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    0 < gammaBar K α₀ β₀ ∧ gammaBar K α₀ β₀ < ⊤ ↔
      ∃ γ : ℕ, 0 < γ ∧ gammaBar K α₀ β₀ = (γ : ℕ∞) ∧
        a (α₀ + γ) (β₀ + γ) ∈ K ∧ ∀ k : ℕ, a (α₀ + k) (β₀ + k) ∈ K → k ≤ γ :=
  natSup_pos_and_lt_top_iff

private lemma shiftWithTop_eq_coe_iff (c : ℤ) (s : ℕ∞) :
    (if s = ⊤ then (⊤ : WithTop ℤ) else ((c + (s.toNat : ℤ) : ℤ) : WithTop ℤ)) =
      (c : WithTop ℤ) ↔ s = 0 := by
  split_ifs with hs
  · simp [hs]
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hs
    simp only [ENat.toNat_natCast, WithTop.coe_inj, Nat.cast_eq_zero]
    omega

private lemma shiftWithTop_finite_iff (c : ℤ) (s : ℕ∞) :
    ((c : WithTop ℤ) < (if s = ⊤ then ⊤ else ((c + (s.toNat : ℤ) : ℤ) : WithTop ℤ)) ∧
     (if s = ⊤ then (⊤ : WithTop ℤ) else ((c + (s.toNat : ℤ) : ℤ) : WithTop ℤ)) < ⊤) ↔
      0 < s ∧ s < ⊤ := by
  split_ifs with hs
  · simp [hs]
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hs
    simp only [ENat.toNat_natCast, WithTop.coe_lt_coe, WithTop.coe_lt_top, and_true,
      ENat.natCast_lt_top, Nat.cast_pos]
    omega

theorem betaBar_eq_coe_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    betaBar K α₀ β₀ = (β₀ : WithTop ℤ) ↔ rowSpread K α₀ β₀ = 0 :=
  shiftWithTop_eq_coe_iff β₀ (rowSpread K α₀ β₀)

theorem betaBar_eq_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    betaBar K α₀ β₀ = ⊤ ↔ rowSpread K α₀ β₀ = ⊤ := by
  unfold betaBar; split_ifs with h <;> simp [h]

theorem betaBar_finite_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    ((β₀ : WithTop ℤ) < betaBar K α₀ β₀ ∧ betaBar K α₀ β₀ < ⊤) ↔
      (0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤) :=
  shiftWithTop_finite_iff β₀ (rowSpread K α₀ β₀)

theorem alphaBar_eq_coe_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    alphaBar K α₀ β₀ = (α₀ : WithTop ℤ) ↔ colSpread K α₀ β₀ = 0 :=
  shiftWithTop_eq_coe_iff α₀ (colSpread K α₀ β₀)

theorem alphaBar_eq_top_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    alphaBar K α₀ β₀ = ⊤ ↔ colSpread K α₀ β₀ = ⊤ := by
  unfold alphaBar; split_ifs with h <;> simp [h]

theorem alphaBar_finite_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    ((α₀ : WithTop ℤ) < alphaBar K α₀ β₀ ∧ alphaBar K α₀ β₀ < ⊤) ↔
      (0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤) :=
  shiftWithTop_finite_iff α₀ (colSpread K α₀ β₀)

theorem rowSpread_mapAntiEquiv_star (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    rowSpread (K.mapAntiEquiv starAntiEquiv) β₀ α₀ = colSpread K α₀ β₀ := by
  simp only [rowSpread, colSpread, rowShiftSet, colShiftSet, mem_mapAntiEquiv_star_a_iff]

theorem colSpread_mapAntiEquiv_star (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    colSpread (K.mapAntiEquiv starAntiEquiv) β₀ α₀ = rowSpread K α₀ β₀ := by
  simp only [rowSpread, colSpread, rowShiftSet, colShiftSet, mem_mapAntiEquiv_star_a_iff]

theorem gammaBar_mapAntiEquiv_star (K : Subsemiheap E) (α₀ β₀ : ℤ) :
    gammaBar (K.mapAntiEquiv starAntiEquiv) β₀ α₀ = gammaBar K α₀ β₀ := by
  simp only [gammaBar, diagShiftSet, mem_mapAntiEquiv_star_a_iff]

theorem rowSpread_map_translate (K : Subsemiheap E) (α₀ β₀ δ₁ δ₂ : ℤ) :
    rowSpread (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      rowSpread K α₀ β₀ := by
  have hS : rowShiftSet (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      rowShiftSet K α₀ β₀ := Set.ext fun n ↦ by
    simp only [mem_rowShiftSet_iff, mem_map_translate_a_iff, add_sub_cancel_right]
    rw [show β₀ + δ₂ + (n : ℤ) - δ₂ = β₀ + n by omega]
  simp only [rowSpread, hS]

theorem colSpread_map_translate (K : Subsemiheap E) (α₀ β₀ δ₁ δ₂ : ℤ) :
    colSpread (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      colSpread K α₀ β₀ := by
  have hS : colShiftSet (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      colShiftSet K α₀ β₀ := Set.ext fun m ↦ by
    simp only [mem_colShiftSet_iff, mem_map_translate_a_iff, add_sub_cancel_right]
    rw [show α₀ + δ₁ + (m : ℤ) - δ₁ = α₀ + m by omega]
  simp only [colSpread, hS]

theorem gammaBar_map_translate (K : Subsemiheap E) (α₀ β₀ δ₁ δ₂ : ℤ) :
    gammaBar (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      gammaBar K α₀ β₀ := by
  have hS : diagShiftSet (K.map (translateSemiheapEquiv δ₁ δ₂).toSemiheapHom) (α₀ + δ₁) (β₀ + δ₂) =
      diagShiftSet K α₀ β₀ := Set.ext fun k ↦ by
    simp only [mem_diagShiftSet_iff, mem_map_translate_a_iff]
    rw [show α₀ + δ₁ + (k : ℤ) - δ₁ = α₀ + k by omega,
        show β₀ + δ₂ + (k : ℤ) - δ₂ = β₀ + k by omega]
  simp only [gammaBar, hS]

/-- Case 1.1: $\overline{\beta} = \beta_0$ and $\overline{\alpha} = \alpha_0$. -/
def IsCase1_1 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = 0 ∧ colSpread K α₀ β₀ = 0

/-- Case 1.2: $\overline{\beta} = \beta_0$ and $\alpha_0 < \overline{\alpha} < \infty$. -/
def IsCase1_2 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = 0 ∧
    0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤

/-- Case 1.3: $\overline{\beta} = \beta_0$ and $\overline{\alpha} = \infty$. -/
def IsCase1_3 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = 0 ∧ colSpread K α₀ β₀ = ⊤

/-- Case 2.1: $\beta_0 < \overline{\beta} < \infty$ and $\overline{\alpha} = \alpha_0$. -/
def IsCase2_1 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧
    0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ∧ colSpread K α₀ β₀ = 0

/-- Case 2.2: $\beta_0 < \overline{\beta} < \infty$ and $\alpha_0 < \overline{\alpha} < \infty$. -/
def IsCase2_2 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧
    0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ∧
    0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤

/-- Case 2.3: $\beta_0 < \overline{\beta} < \infty$ and $\overline{\alpha} = \infty$. -/
def IsCase2_3 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧
    0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ∧ colSpread K α₀ β₀ = ⊤

/-- Case 3.1: $\overline{\beta} = \infty$ and $\overline{\alpha} = \alpha_0$. -/
def IsCase3_1 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = ⊤ ∧ colSpread K α₀ β₀ = 0

/-- Case 3.2: $\overline{\beta} = \infty$ and $\alpha_0 < \overline{\alpha} < \infty$. -/
def IsCase3_2 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = ⊤ ∧
    0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤

/-- Case 3.3: $\overline{\beta} = \infty$ and $\overline{\alpha} = \infty$. -/
def IsCase3_3 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = ⊤ ∧ colSpread K α₀ β₀ = ⊤

/-- Case 1.1.1: $\overline{\beta} = \beta_0$, $\overline{\alpha} = \alpha_0$,
$\overline{\gamma} = 0$. -/
def IsCase1_1_1 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase1_1 K α₀ β₀ ∧ gammaBar K α₀ β₀ = 0

/-- Case 1.1.2: $\overline{\beta} = \beta_0$, $\overline{\alpha} = \alpha_0$,
$0 < \overline{\gamma} < \infty$. -/
def IsCase1_1_2 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase1_1 K α₀ β₀ ∧ 0 < gammaBar K α₀ β₀ ∧ gammaBar K α₀ β₀ < ⊤

/-- Case 1.1.3: $\overline{\beta} = \beta_0$, $\overline{\alpha} = \alpha_0$,
$\overline{\gamma} = \infty$. -/
def IsCase1_1_3 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase1_1 K α₀ β₀ ∧ gammaBar K α₀ β₀ = ⊤

/-- Case 3.3.1: $\overline{\beta} = \infty$, $\overline{\alpha} = \infty$,
$\overline{\gamma} = 0$. -/
def IsCase3_3_1 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3 K α₀ β₀ ∧ gammaBar K α₀ β₀ = 0

/-- Case 3.3.2: $\overline{\beta} = \infty$, $\overline{\alpha} = \infty$,
$0 < \overline{\gamma} < \infty$. -/
def IsCase3_3_2 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3 K α₀ β₀ ∧ 0 < gammaBar K α₀ β₀ ∧ gammaBar K α₀ β₀ < ⊤

/-- Case 3.3.3: $\overline{\beta} = \infty$, $\overline{\alpha} = \infty$,
$\overline{\gamma} = \infty$. -/
def IsCase3_3_3 (K : Subsemiheap E) (α₀ β₀ : ℤ) : Prop :=
  IsCase3_3 K α₀ β₀ ∧ gammaBar K α₀ β₀ = ⊤

theorem isCase1_1_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_1 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = 0 ∧
      colSpread K α₀ β₀ = 0 := Iff.rfl

theorem isCase1_2_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_2 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = 0 ∧
      0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤ := Iff.rfl

theorem isCase1_3_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_3 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = 0 ∧
      colSpread K α₀ β₀ = ⊤ := Iff.rfl

theorem isCase2_1_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase2_1 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧
      0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ∧ colSpread K α₀ β₀ = 0 := Iff.rfl

theorem isCase2_2_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase2_2 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧
      0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ∧
      0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤ := Iff.rfl

theorem isCase2_3_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase2_3 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧
      0 < rowSpread K α₀ β₀ ∧ rowSpread K α₀ β₀ < ⊤ ∧ colSpread K α₀ β₀ = ⊤ := Iff.rfl

theorem isCase3_1_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_1 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = ⊤ ∧
      colSpread K α₀ β₀ = 0 := Iff.rfl

theorem isCase3_2_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_2 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = ⊤ ∧
      0 < colSpread K α₀ β₀ ∧ colSpread K α₀ β₀ < ⊤ := Iff.rfl

theorem isCase3_3_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3 K α₀ β₀ ↔ IsQuadrantWithMin K α₀ β₀ ∧ rowSpread K α₀ β₀ = ⊤ ∧
      colSpread K α₀ β₀ = ⊤ := Iff.rfl

theorem isCase1_1_1_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_1_1 K α₀ β₀ ↔ IsCase1_1 K α₀ β₀ ∧ gammaBar K α₀ β₀ = 0 := Iff.rfl

theorem isCase1_1_2_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_1_2 K α₀ β₀ ↔ IsCase1_1 K α₀ β₀ ∧ 0 < gammaBar K α₀ β₀ ∧
      gammaBar K α₀ β₀ < ⊤ := Iff.rfl

theorem isCase1_1_3_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase1_1_3 K α₀ β₀ ↔ IsCase1_1 K α₀ β₀ ∧ gammaBar K α₀ β₀ = ⊤ := Iff.rfl

theorem isCase3_3_1_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_1 K α₀ β₀ ↔ IsCase3_3 K α₀ β₀ ∧ gammaBar K α₀ β₀ = 0 := Iff.rfl

theorem isCase3_3_2_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_2 K α₀ β₀ ↔ IsCase3_3 K α₀ β₀ ∧ 0 < gammaBar K α₀ β₀ ∧
      gammaBar K α₀ β₀ < ⊤ := Iff.rfl

theorem isCase3_3_3_iff {K : Subsemiheap E} {α₀ β₀ : ℤ} :
    IsCase3_3_3 K α₀ β₀ ↔ IsCase3_3 K α₀ β₀ ∧ gammaBar K α₀ β₀ = ⊤ := Iff.rfl

private lemma enat_trichotomy (x : ℕ∞) : x = 0 ∨ (0 < x ∧ x < ⊤) ∨ x = ⊤ := by
  by_cases h0 : x = 0
  · exact Or.inl h0
  · by_cases ht : x = ⊤
    · exact Or.inr (Or.inr ht)
    · exact Or.inr (Or.inl ⟨pos_iff_ne_zero.mpr h0, lt_top_iff_ne_top.mpr ht⟩)

/-- Exhaustive partition of every Case (1) subsemiheap into the 9 primary subcases and 3
diagonal regimes, yielding the 27-case classification table (`main.tex:1195-1246`). -/
theorem quadrant_subcases_partition {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) :
    (IsCase1_1 K α₀ β₀ ∨ IsCase1_2 K α₀ β₀ ∨ IsCase1_3 K α₀ β₀ ∨
     IsCase2_1 K α₀ β₀ ∨ IsCase2_2 K α₀ β₀ ∨ IsCase2_3 K α₀ β₀ ∨
     IsCase3_1 K α₀ β₀ ∨ IsCase3_2 K α₀ β₀ ∨ IsCase3_3 K α₀ β₀) ∧
    (gammaBar K α₀ β₀ = 0 ∨ (0 < gammaBar K α₀ β₀ ∧ gammaBar K α₀ β₀ < ⊤) ∨
     gammaBar K α₀ β₀ = ⊤) := by
  refine ⟨?_, enat_trichotomy (gammaBar K α₀ β₀)⟩
  rcases enat_trichotomy (rowSpread K α₀ β₀) with hr0 | ⟨hrp, hrt⟩ | hrt <;>
    rcases enat_trichotomy (colSpread K α₀ β₀) with hc0 | ⟨hcp, hct⟩ | hct
  · exact Or.inl ⟨h, hr0, hc0⟩
  · exact Or.inr (Or.inl ⟨h, hr0, hcp, hct⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, hr0, hct⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrp, hrt, hc0⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrp, hrt, hcp, hct⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrp, hrt, hct⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrt, hc0⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hrt, hcp, hct⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hrt, hct⟩)))))))

/-! ### Section 3.3: Preliminary Boundary-Uniqueness and Diagonal-Projection Lemmas -/

/-- If $\overline{\beta} = \beta_0$, then $a_{\alpha_0, \beta_0} \in K$ (`main.tex:1140`). -/
theorem mem_corner_of_rowSpread_eq_zero {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) (hr : rowSpread K α₀ β₀ = 0) : a α₀ β₀ ∈ K := by
  obtain ⟨j, hj⟩ := h.2.1
  have hle : β₀ ≤ j := (h.1 α₀ j hj).2
  have hn : (j - β₀).toNat ∈ rowShiftSet K α₀ β₀ := by
    rw [mem_rowShiftSet_iff, Int.toNat_of_nonneg (by omega)]
    rwa [show β₀ + (j - β₀) = j by omega]
  have h0 : (j - β₀).toNat = 0 := rowSpread_eq_zero_iff.mp hr _ hn
  rwa [show j = β₀ by omega] at hj

/-- If $\overline{\alpha} = \alpha_0$, then $a_{\alpha_0, \beta_0} \in K$ (`main.tex:1140`). -/
theorem mem_corner_of_colSpread_eq_zero {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsQuadrantWithMin K α₀ β₀) (hc : colSpread K α₀ β₀ = 0) : a α₀ β₀ ∈ K := by
  have h' := mem_corner_of_rowSpread_eq_zero (isQuadrantWithMin_mapAntiEquiv_star_iff.mpr h)
    (by rwa [rowSpread_mapAntiEquiv_star])
  exact mem_mapAntiEquiv_star_a_iff.mp h'

/-- Two distinct elements on row $i$ force arbitrarily large column indices on row $i$
(via Diagram 2, `grid_subset_of_row_pair`). -/
theorem unbounded_row_of_two_in_row {K : Subsemiheap E} {i j₁ j₂ : ℤ}
    (h₁ : a i j₁ ∈ K) (h₂ : a i j₂ ∈ K) (hlt : j₁ < j₂) (M : ℤ) :
    ∃ j : ℤ, M ≤ j ∧ a i j ∈ K := by
  set σ := (j₂ - j₁).toNat
  have hσ : 0 < σ := by omega
  have hσEq : j₁ + (σ : ℤ) = j₂ := by
    have : (σ : ℤ) = j₂ - j₁ := Int.toNat_of_nonneg (by omega); omega
  have hgrid : gridSubsemiheap i j₁ σ hσ ≤ K :=
    grid_subset_of_row_pair hσ h₁ (by rwa [hσEq])
  set m := (M - j₁).toNat
  refine ⟨j₁ + (m : ℤ) * σ, ?_, hgrid (mem_gridSubsemiheap_iff.mpr ⟨0, m, by simp⟩)⟩
  have h1 : M - j₁ ≤ (m : ℤ) := Int.self_le_toNat (M - j₁)
  have h2 : (1 : ℤ) ≤ σ := by omega
  nlinarith

/-- Two distinct elements on column $j$ force arbitrarily large row indices on column $j$
(via Diagram 4, `grid_subset_of_col_pair`). -/
theorem unbounded_col_of_two_in_col {K : Subsemiheap E} {i₁ i₂ j : ℤ}
    (h₁ : a i₁ j ∈ K) (h₂ : a i₂ j ∈ K) (hlt : i₁ < i₂) (M : ℤ) :
    ∃ i : ℤ, M ≤ i ∧ a i j ∈ K := by
  obtain ⟨i, hMi, hi⟩ := unbounded_row_of_two_in_row
    (mem_mapAntiEquiv_star_a_iff.mpr h₁) (mem_mapAntiEquiv_star_a_iff.mpr h₂) hlt M
  exact ⟨i, hMi, mem_mapAntiEquiv_star_a_iff.mp hi⟩

/-- If $\overline{\beta} < \infty$, then row $\alpha_0$ contains at most one element of $K$
(`main.tex:1140`). -/
theorem row_unique_of_rowSpread_lt_top {K : Subsemiheap E} {α₀ β₀ β₁ β₂ : ℤ}
    (hr : rowSpread K α₀ β₀ < ⊤) (h₁ : a α₀ β₁ ∈ K) (h₂ : a α₀ β₂ ∈ K) : β₁ = β₂ := by
  by_contra hne
  obtain ⟨M, hM⟩ := rowSpread_lt_top_iff.mp hr
  have hex : ∃ j : ℤ, β₀ + (M + 1 : ℕ) ≤ j ∧ a α₀ j ∈ K := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact unbounded_row_of_two_in_row h₁ h₂ hlt _
    · exact unbounded_row_of_two_in_row h₂ h₁ hgt _
  rcases hex with ⟨j, hjle, hjmem⟩
  have hn : (j - β₀).toNat ≤ M := hM _ (by
    have hEq : β₀ + ((j - β₀).toNat : ℤ) = j := by rw [Int.toNat_of_nonneg (by omega)]; omega
    rwa [hEq])
  omega

/-- If $\overline{\alpha} < \infty$, then column $\beta_0$ contains at most one element of $K$
(`main.tex:1140`). -/
theorem col_unique_of_colSpread_lt_top {K : Subsemiheap E} {α₀ β₀ α₁ α₂ : ℤ}
    (hc : colSpread K α₀ β₀ < ⊤) (h₁ : a α₁ β₀ ∈ K) (h₂ : a α₂ β₀ ∈ K) : α₁ = α₂ :=
  row_unique_of_rowSpread_lt_top (K := K.mapAntiEquiv starAntiEquiv) (α₀ := β₀) (β₀ := α₀)
    (by rwa [rowSpread_mapAntiEquiv_star]) (mem_mapAntiEquiv_star_a_iff.mpr h₁)
    (mem_mapAntiEquiv_star_a_iff.mpr h₂)

/-- Diagonal projection rule (Diagrams 1 and 3 / `lem_two_points_le`): if $K$ contains
$a_{\alpha_0 + k, \beta_0 + k}$ and $a_{\alpha_0 + m, \beta_0 + n}$ with $k \le m, n$, then $K$
contains both $a_{\alpha_0 + m, \beta_0 + m}$ and $a_{\alpha_0 + n, \beta_0 + n}$. -/
theorem diag_mem_of_diag_mem_le {K : Subsemiheap E} {α₀ β₀ k m n : ℤ}
    (hk : a (α₀ + k) (β₀ + k) ∈ K) (hmn : a (α₀ + m) (β₀ + n) ∈ K)
    (hkm : k ≤ m) (hkn : k ≤ n) :
    a (α₀ + m) (β₀ + m) ∈ K ∧ a (α₀ + n) (β₀ + n) ∈ K := by
  have htwo := lem_two_points_le hk hmn (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · have h3 := htwo.2.2.1
    rwa [show β₀ + k + (α₀ + m) - (α₀ + k) = β₀ + m by omega] at h3
  · have h2 := htwo.2.1
    rwa [show α₀ + k + (β₀ + n) - (β₀ + k) = α₀ + n by omega] at h2

/-- Corner diagonal projection rule: if $a_{\alpha_0, \beta_0} \in K$ and
$a_{\alpha_0 + m, \beta_0 + n} \in K$ ($m, n \ge 0$), then both $a_{\alpha_0 + m, \beta_0 + m}$
and $a_{\alpha_0 + n, \beta_0 + n}$ belong to $K$. -/
theorem diag_mem_of_corner_mem {K : Subsemiheap E} {α₀ β₀ m n : ℤ}
    (h₀ : a α₀ β₀ ∈ K) (hmn : a (α₀ + m) (β₀ + n) ∈ K) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    a (α₀ + m) (β₀ + m) ∈ K ∧ a (α₀ + n) (β₀ + n) ∈ K :=
  diag_mem_of_diag_mem_le (k := 0) (by simpa only [add_zero] using h₀) hmn hm hn

/-! ### Section 3.4: Case 1.1.1 — Lemma 3.2 (`lem:1225211`) -/

/-- **Lemma 3.2 (`lem:1225211`, `main.tex:1146`)**: in Case 1.1.1
($\overline{\beta} = \beta_0$, $\overline{\alpha} = \alpha_0$, $\overline{\gamma} = 0$), we have
$K = \{a_{\alpha_0, \beta_0}\}$. -/
theorem lem_case1_1_1 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase1_1_1 K α₀ β₀) :
    (K : Set E) = {a α₀ β₀} := by
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero h.1.1 h.1.2.1
  ext x
  simp only [SetLike.mem_coe, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hEq ↦ hEq ▸ h₀⟩
  have hbdd := h.1.1.1 x.left x.right (by rwa [a_eta])
  set m := (x.left - α₀).toNat
  set n := (x.right - β₀).toNat
  have hmEq : α₀ + (m : ℤ) = x.left := by
    have : (m : ℤ) = x.left - α₀ := Int.toNat_of_nonneg (by omega); omega
  have hnEq : β₀ + (n : ℤ) = x.right := by
    have : (n : ℤ) = x.right - β₀ := Int.toNat_of_nonneg (by omega); omega
  obtain ⟨hdm, hdn⟩ := diag_mem_of_corner_mem h₀ (by rwa [hmEq, hnEq, a_eta])
    (Int.natCast_nonneg m) (Int.natCast_nonneg n)
  have hγ := gammaBar_eq_zero_iff.mp h.2
  have hm0 : m = 0 := by by_contra hne; exact hγ m (Nat.pos_of_ne_zero hne) hdm
  have hn0 : n = 0 := by by_contra hne; exact hγ n (Nat.pos_of_ne_zero hne) hdn
  ext
  · rw [a_left, ← hmEq, hm0, Nat.cast_zero, add_zero]
  · rw [a_right, ← hnEq, hn0, Nat.cast_zero, add_zero]

/-- Bundled `diagSubsemiheap` form of Lemma 3.2: $K = D_{\alpha_0, \beta_0}(\{0\})$. -/
theorem lem_case1_1_1_eq_diagSubsemiheap {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1_1 K α₀ β₀) : K = diagSubsemiheap α₀ β₀ {0} :=
  Subsemiheap.ext_mem fun x ↦ by
    rw [← SetLike.mem_coe, lem_case1_1_1 h, Set.mem_singleton_iff, mem_diagSubsemiheap_iff]
    simp only [Set.mem_singleton_iff, exists_eq_left, add_zero]

/-- Non-vacuity of Case 1.1.1: $D_{\alpha_0, \beta_0}(\{0\})$ lies in Case 1.1.1. -/
theorem isCase1_1_1_diagSubsemiheap_singleton (α₀ β₀ : ℤ) :
    IsCase1_1_1 (diagSubsemiheap α₀ β₀ {0}) α₀ β₀ := by
  have hmem : ∀ i j : ℤ, a i j ∈ diagSubsemiheap α₀ β₀ {0} ↔ i = α₀ ∧ j = β₀ := fun _ _ ↦ by
    simp only [mem_diagSubsemiheap_iff, Set.mem_singleton_iff, exists_eq_left, add_zero, a_inj]
  refine ⟨⟨⟨fun i j hij ↦ by obtain ⟨rfl, rfl⟩ := (hmem i j).mp hij; exact ⟨le_rfl, le_rfl⟩,
      ⟨β₀, (hmem α₀ β₀).mpr ⟨rfl, rfl⟩⟩, ⟨α₀, (hmem α₀ β₀).mpr ⟨rfl, rfl⟩⟩⟩, ?_, ?_⟩, ?_⟩
  · rw [rowSpread_eq_zero_iff]; intro n hn; obtain ⟨_, h2⟩ := (hmem _ _).mp hn; omega
  · rw [colSpread_eq_zero_iff]; intro m hm; obtain ⟨h1, _⟩ := (hmem _ _).mp hm; omega
  · rw [gammaBar_eq_zero_iff]; intro k hk hmk; obtain ⟨h1, _⟩ := (hmem _ _).mp hmk; omega

/-! ### Section 3.5: Case 1.1.2 — Proposition 3.3 (`prop:1225211`) -/

/-- First structural step of Proposition 3.3 (`main.tex:1266-1335`): when
$\overline{\gamma} < \infty$, any row $\alpha_0 + k$ containing $a_{\alpha_0 + k, \beta_0 + k}
\in K$ contains no other element $a_{\alpha_0 + k, \beta_0 + \ell} \in K$ ($\ell \ne k$). -/
theorem no_other_in_diag_row_of_gammaBar_lt_top {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hγ : gammaBar K α₀ β₀ < ⊤) {k ℓ : ℕ}
    (hd : a (α₀ + k) (β₀ + k) ∈ K) (hrow : a (α₀ + k) (β₀ + ℓ) ∈ K) : ℓ = k := by
  by_contra hne
  obtain ⟨M, hM⟩ := gammaBar_lt_top_iff.mp hγ
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · set σ := k - ℓ
    have hσ : 0 < σ := Nat.sub_pos_of_lt hlt
    have hgrid : gridSubsemiheap (α₀ + k) (β₀ + ℓ) σ hσ ≤ K :=
      grid_subset_of_row_pair hσ hrow (by rwa [show β₀ + (ℓ : ℤ) + (σ : ℤ) = β₀ + k by omega])
    set n := M + 1
    have hdiag : a (α₀ + (ℓ + n * σ : ℕ)) (β₀ + (ℓ + n * σ : ℕ)) ∈ K := by
      have hm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨n - 1, n, rfl⟩)
      have hlEq : α₀ + (k : ℤ) + ((n - 1 : ℕ) : ℤ) * (σ : ℤ) =
          α₀ + ((ℓ + n * σ : ℕ) : ℤ) := by
        have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
        have hσz : (σ : ℤ) = (k : ℤ) - ℓ := by omega
        push_cast; rw [hsub, hσz]; ring
      have hrEq : β₀ + (ℓ : ℤ) + (n : ℤ) * (σ : ℤ) = β₀ + ((ℓ + n * σ : ℕ) : ℤ) := by
        push_cast; ring
      rwa [hlEq, hrEq] at hm
    have := hM (ℓ + n * σ) hdiag; have := Nat.le_mul_of_pos_right n hσ; omega
  · set σ := ℓ - k
    have hσ : 0 < σ := Nat.sub_pos_of_lt hgt
    have hgrid : gridSubsemiheap (α₀ + k) (β₀ + k) σ hσ ≤ K :=
      grid_subset_of_row_pair hσ hd (by rwa [show β₀ + (k : ℤ) + (σ : ℤ) = β₀ + ℓ by omega])
    set n := M + 1
    have hdiag : a (α₀ + (k + n * σ : ℕ)) (β₀ + (k + n * σ : ℕ)) ∈ K := by
      have hm := hgrid (mem_gridSubsemiheap_iff.mpr ⟨n, n, rfl⟩)
      have hlEq : α₀ + (k : ℤ) + (n : ℤ) * (σ : ℤ) = α₀ + ((k + n * σ : ℕ) : ℤ) := by
        push_cast; ring
      have hrEq : β₀ + (k : ℤ) + (n : ℤ) * (σ : ℤ) = β₀ + ((k + n * σ : ℕ) : ℤ) := by
        push_cast; ring
      rwa [hlEq, hrEq] at hm
    have := hM (k + n * σ) hdiag; have := Nat.le_mul_of_pos_right n hσ; omega

/-- Second structural step of Proposition 3.3 (`main.tex:1340-1365`): when
$\overline{\gamma} < \infty$, any column $\beta_0 + k$ containing $a_{\alpha_0 + k, \beta_0 + k}
\in K$ contains no other element $a_{\alpha_0 + \ell, \beta_0 + k} \in K$ ($\ell \ne k$). -/
theorem no_other_in_diag_col_of_gammaBar_lt_top {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (hγ : gammaBar K α₀ β₀ < ⊤) {k ℓ : ℕ}
    (hd : a (α₀ + k) (β₀ + k) ∈ K) (hcol : a (α₀ + ℓ) (β₀ + k) ∈ K) : ℓ = k :=
  no_other_in_diag_row_of_gammaBar_lt_top (K := K.mapAntiEquiv starAntiEquiv) (α₀ := β₀)
    (β₀ := α₀) (by rwa [gammaBar_mapAntiEquiv_star]) (mem_mapAntiEquiv_star_a_iff.mpr hd)
    (mem_mapAntiEquiv_star_a_iff.mpr hcol)

/-- Third structural step of Proposition 3.3 (`main.tex:1372-1444`): if $a_{\alpha_0, \beta_0}
\in K$ and $\overline{\gamma} < \infty$, then every $a_{\alpha_0 + m, \beta_0 + n} \in K$
($m, n \in \mathbb{N}$) lies on the diagonal ($m = n$). -/
theorem off_diag_notMem_of_corner_mem_of_gammaBar_lt_top {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h₀ : a α₀ β₀ ∈ K) (hγ : gammaBar K α₀ β₀ < ⊤) {m n : ℕ}
    (hmn : a (α₀ + m) (β₀ + n) ∈ K) : m = n := by
  obtain ⟨hdm, _⟩ := diag_mem_of_corner_mem h₀ hmn (Int.natCast_nonneg m) (Int.natCast_nonneg n)
  exact (no_other_in_diag_row_of_gammaBar_lt_top hγ hdm hmn).symm

/-- `diagSubsemiheap` form of Proposition 3.3: in Case 1.1.2, $K$ is the finite diagonal
subsemiheap determined by `diagShiftSet K α₀ β₀`. -/
theorem case1_1_2_eq_diagSubsemiheap {K : Subsemiheap E} {α₀ β₀ : ℤ}
    (h : IsCase1_1_2 K α₀ β₀) :
    K = diagSubsemiheap α₀ β₀ (Nat.cast '' diagShiftSet K α₀ β₀) ∧
      (diagShiftSet K α₀ β₀).Finite := by
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero h.1.1 h.1.2.1
  obtain ⟨γ, _, _, _, hγmax⟩ := gammaBar_pos_and_lt_top_iff.mp h.2
  refine ⟨Subsemiheap.ext_mem fun x ↦ ?_, (Set.finite_Iic γ).subset fun k hk ↦ hγmax k hk⟩
  rw [mem_diagSubsemiheap_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨_, ⟨k, hk, rfl⟩, hEq⟩ ↦ hEq ▸ hk⟩
  have hbdd := h.1.1.1 x.left x.right (by rwa [a_eta])
  set m := (x.left - α₀).toNat
  set n := (x.right - β₀).toNat
  have hmEq : α₀ + (m : ℤ) = x.left := by
    have : (m : ℤ) = x.left - α₀ := Int.toNat_of_nonneg (by omega); omega
  have hnEq : β₀ + (n : ℤ) = x.right := by
    have : (n : ℤ) = x.right - β₀ := Int.toNat_of_nonneg (by omega); omega
  have hmn : a (α₀ + m) (β₀ + n) ∈ K := by rwa [hmEq, hnEq, a_eta]
  have hEqmn : m = n := off_diag_notMem_of_corner_mem_of_gammaBar_lt_top h₀ h.2.2 hmn
  rw [← hEqmn] at hnEq hmn
  exact ⟨(m : ℤ), ⟨m, hmn, rfl⟩, by ext <;> [rw [a_left, hmEq]; rw [a_right, hnEq]]⟩

/-- **Proposition 3.3 (`prop:1225211`, `main.tex:1256`)**: in Case 1.1.2
($\overline{\beta} = \beta_0$, $\overline{\alpha} = \alpha_0$, $0 < \overline{\gamma} < \infty$),
there exist $n_0 \ge 1$ and strictly increasing $1 \le k_1 < k_2 < \cdots < k_{n_0} =
\overline{\gamma}$ such that
$K = \{a_{\alpha_0, \beta_0}\} \cup \{a_{\alpha_0 + k_j, \beta_0 + k_j} : 1 \le j \le n_0\}$,
and these are precisely the diagonal elements of $K$. -/
theorem prop_case1_1_2 {K : Subsemiheap E} {α₀ β₀ : ℤ} (h : IsCase1_1_2 K α₀ β₀) :
    ∃ (n₀ : ℕ) (hn₀ : 0 < n₀) (k : Fin n₀ → ℕ),
      StrictMono k ∧
      (∀ j : Fin n₀, 1 ≤ k j) ∧
      (k ⟨n₀ - 1, Nat.sub_lt hn₀ Nat.zero_lt_one⟩ : ℕ∞) = gammaBar K α₀ β₀ ∧
      (K : Set E) = {a α₀ β₀} ∪ {x : E | ∃ j : Fin n₀, x = a (α₀ + k j) (β₀ + k j)} ∧
      (∀ m : ℕ, a (α₀ + m) (β₀ + m) ∈ K ↔ m = 0 ∨ ∃ j : Fin n₀, m = k j) := by
  have h₀ : a α₀ β₀ ∈ K := mem_corner_of_rowSpread_eq_zero h.1.1 h.1.2.1
  obtain ⟨hKeq, _⟩ := case1_1_2_eq_diagSubsemiheap h
  obtain ⟨γ, hγpos, hγEq, hγmem, hγmax⟩ := gammaBar_pos_and_lt_top_iff.mp h.2
  let S : Set ℕ := {m : ℕ | 0 < m ∧ a (α₀ + m) (β₀ + m) ∈ K}
  have hSfin : S.Finite := (Set.finite_Iic γ).subset fun m hm ↦ hγmax m hm.2
  let F : Finset ℕ := hSfin.toFinset
  have hFmem : ∀ m : ℕ, m ∈ F ↔ 0 < m ∧ a (α₀ + m) (β₀ + m) ∈ K := fun m ↦ by
    simp only [F, Set.Finite.mem_toFinset, S, Set.mem_ofPred_eq]
  have hγF : γ ∈ F := (hFmem γ).mpr ⟨hγpos, hγmem⟩
  have hFne : F.Nonempty := ⟨γ, hγF⟩
  have hn₀ : 0 < F.card := Finset.card_pos.mpr hFne
  let kEmb : Fin F.card ↪o ℕ := F.orderEmbOfFin rfl
  have hrange : ∀ m : ℕ, (∃ j : Fin F.card, kEmb j = m) ↔ m ∈ F := fun m ↦ by
    simpa only [Set.mem_range, Finset.mem_coe] using
      Set.ext_iff.mp (Finset.range_orderEmbOfFin F rfl) m
  have hlast : kEmb ⟨F.card - 1, Nat.sub_lt hn₀ Nat.zero_lt_one⟩ = γ := by
    rw [Finset.orderEmbOfFin_last (s := F) rfl hn₀]
    exact le_antisymm (Finset.max'_le F hFne γ fun m hm ↦ hγmax m ((hFmem m).mp hm).2)
      (Finset.le_max' F γ hγF)
  have hdiag : ∀ m : ℕ, a (α₀ + m) (β₀ + m) ∈ K ↔ m = 0 ∨ ∃ j : Fin F.card, m = kEmb j := by
    intro m
    refine ⟨fun hm ↦ ?_, ?_⟩
    · by_cases hm0 : m = 0
      · exact Or.inl hm0
      · obtain ⟨j, hj⟩ := (hrange m).mpr ((hFmem m).mpr ⟨Nat.pos_of_ne_zero hm0, hm⟩)
        exact Or.inr ⟨j, hj.symm⟩
    · rintro (rfl | ⟨j, rfl⟩)
      · simpa only [Nat.cast_zero, add_zero] using h₀
      · exact ((hFmem (kEmb j)).mp (F.orderEmbOfFin_mem rfl j)).2
  refine ⟨F.card, hn₀, kEmb, kEmb.strictMono,
    fun j ↦ ((hFmem (kEmb j)).mp (F.orderEmbOfFin_mem rfl j)).1, by rw [hlast, hγEq], ?_, hdiag⟩
  ext x
  rw [SetLike.mem_coe, hKeq, mem_diagSubsemiheap_iff]
  simp only [Set.mem_image, mem_diagShiftSet_iff, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
    rcases (hdiag m).mp hm with rfl | ⟨j, rfl⟩
    · exact Or.inl (by simp only [Nat.cast_zero, add_zero])
    · exact Or.inr ⟨j, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨(0 : ℤ), ⟨0, by simpa only [Nat.cast_zero, add_zero] using h₀, rfl⟩, by simp⟩
    · exact ⟨(kEmb j : ℤ), ⟨kEmb j, ((hFmem _).mp (F.orderEmbOfFin_mem rfl j)).2, rfl⟩, rfl⟩

/-- Non-vacuity of Case 1.1.2: every finite diagonal subsemiheap containing $0$ and a positive
shift $k > 0$ lies in Case 1.1.2. -/
theorem isCase1_1_2_diagSubsemiheap (α₀ β₀ : ℤ) {S : Set ℕ} (h0 : 0 ∈ S)
    (hpos : ∃ k ∈ S, 0 < k) (hfin : S.Finite) :
    IsCase1_1_2 (diagSubsemiheap α₀ β₀ (Nat.cast '' S)) α₀ β₀ := by
  have hmem : ∀ i j : ℤ, a i j ∈ diagSubsemiheap α₀ β₀ (Nat.cast '' S) ↔
      ∃ k ∈ S, i = α₀ + k ∧ j = β₀ + k := fun _ _ ↦ by
    simp only [mem_diagSubsemiheap_iff, Set.mem_image, a_inj]
    exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, h1, h2⟩ ↦ ⟨k, hk, h1, h2⟩,
      fun ⟨k, hk, h1, h2⟩ ↦ ⟨(k : ℤ), ⟨k, hk, rfl⟩, h1, h2⟩⟩
  have h₀ : a α₀ β₀ ∈ diagSubsemiheap α₀ β₀ (Nat.cast '' S) :=
    (hmem α₀ β₀).mpr ⟨0, h0, by simp, by simp⟩
  refine ⟨⟨⟨fun i j hij ↦ by obtain ⟨k, _, rfl, rfl⟩ := (hmem i j).mp hij; omega,
    ⟨β₀, h₀⟩, ⟨α₀, h₀⟩⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [rowSpread_eq_zero_iff]; intro n hn; obtain ⟨k, _, h1, h2⟩ := (hmem _ _).mp hn; omega
  · rw [colSpread_eq_zero_iff]; intro m hm; obtain ⟨k, _, h1, h2⟩ := (hmem _ _).mp hm; omega
  · rcases hpos with ⟨k, hkS, hkpos⟩
    have hle : (k : ℕ∞) ≤ gammaBar (diagSubsemiheap α₀ β₀ (Nat.cast '' S)) α₀ β₀ :=
      le_iSup₂ (f := fun k (_ : k ∈ diagShiftSet _ α₀ β₀) ↦ (k : ℕ∞)) k
        ((hmem _ _).mpr ⟨k, hkS, rfl, rfl⟩)
    exact lt_of_lt_of_le (by exact_mod_cast hkpos) hle
  · rw [gammaBar_lt_top_iff]
    refine ⟨hfin.toFinset.sup id, fun k hk ↦ ?_⟩
    obtain ⟨k', hk'S, h1, _⟩ := (hmem _ _).mp hk
    rw [show k = k' by omega]
    exact Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hk'S)

end Papers.arxiv_2203_06564

end
