module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kritzer, Onyekachi Osisiogu, "On a
   reduced digit-by-digit component-by-component construction of lattice point sets",
   arXiv:2211.12237, https://arxiv.org/abs/2211.12237v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12237.KorobovSpace
public import Mathlib.Data.Finset.Interval

import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Truncation Boxes, Quality Measures, and Truncation Error Bound (`arXiv:2211.12237`, Subsect. 2.1)

Formalization of Subsection 2.1 of Peter Kritzer and Onyekachi Osisiogu, *"On a reduced
digit-by-digit component-by-component construction of lattice point sets"* (`arXiv:2211.12237`,
`v1`, 2022-11-22), using standard Lean axioms.

## Main declarations

- Reduction indices and effective dimension: `effectiveDim`, `effectiveDim_def`,
  `effectiveDim_le`, `effectiveDim_eq_of_forall_lt`, `lt_effectiveDim_iff`,
  `effectiveDim_pos`, `effectiveDim_eq_min`.
- Truncation boxes: `truncCoordBox`, `mem_truncCoordBox`, `zero_mem_truncCoordBox`,
  `neg_mem_truncCoordBox`, `truncCoordBoxNonzero`, `mem_truncCoordBoxNonzero`,
  `truncCoordBoxNonzero_eq_empty_of_le`, `truncBox`, `mem_truncBox`, `zero_mem_truncBox`.
- Truncated quality measures: `truncQualityT`, `truncQualityT_nonneg`,
  `truncQualityTAlpha`, `truncQualityTAlpha_nonneg`, `truncQualityTAlpha_one_eq_truncQualityT`.
- Support decomposition over nonempty subsets: `extendSupport`, `truncProjBox`,
  `truncProjBoxNonzero`, `sum_truncBox_erase_zero_eq_sum_powerset`,
  `sum_truncBox_erase_zero_eq_sum_powerset_filter`, `truncQualityT_eq_sum_powerset_charInd`,
  `truncQualityT_eq_sum_powerset_complex`, `truncQualityT_eq_sum_powerset`.
- Truncation error bound (`\label{prop:trunc_error}`, Proposition 1): `prop_trunc_error`.

## Source correspondence

- `arXiv:2211.12237` Subsection 2.1 (before `\label{eq:qual_meas}`): reduction indices `w_j`,
  effective reduced dimension `d^*` (`effectiveDim`), and truncation sets `M_{N, j, w_j}`,
  `M_{N, j, w_j}^*`, `M_{N, d, w}`.
- `arXiv:2211.12237` `\label{eq:qual_meas}`: truncated quality measures `T_γ(N, z, w)`
  (`truncQualityT`) and `T_{α, γ}(N, z, w)` (`truncQualityTAlpha`).
- `arXiv:2211.12237` `\label{prop:trunc_error}` (Proposition 1): `prop_trunc_error`, which
  generalizes the printed statement slightly by omitting unused hypotheses (`w 0 = 0`,
  `Monotone w`, `1 ≤ m`, and upper bounds on `z_j`).

## Formalization Notes

None in Subsection 2.1 (see `KorobovSpace.lean` for the exponent convention in
`\eqref{eq:decay_func}`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2211_12237

/-! ### 1. Reduction Indices and Effective Dimension -/

/-- Effective reduced dimension `min d d*`, counting coordinates `j < d` with `w j < m`.
Equals `min d d*` when `d*` exists, and remains total even if `w` is bounded below `m`. -/
def effectiveDim (d m : ℕ) (w : ℕ → ℕ) : ℕ :=
  ((Finset.range d).filter (fun j ↦ w j < m)).card

lemma effectiveDim_def (d m : ℕ) (w : ℕ → ℕ) :
    effectiveDim d m w = ((Finset.range d).filter (fun j ↦ w j < m)).card := rfl

lemma effectiveDim_le (d m : ℕ) (w : ℕ → ℕ) : effectiveDim d m w ≤ d := by
  rw [effectiveDim_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range d)

lemma effectiveDim_eq_of_forall_lt {d m : ℕ} {w : ℕ → ℕ} (h : ∀ j < d, w j < m) :
    effectiveDim d m w = d := by
  rw [effectiveDim_def, Finset.filter_eq_self.mpr fun j hj ↦ h j (Finset.mem_range.mp hj),
    Finset.card_range]

theorem lt_effectiveDim_iff {d m : ℕ} {w : ℕ → ℕ} (hw : Monotone w) (j : Fin d) :
    j.1 < effectiveDim d m w ↔ w j.1 < m := by
  rw [effectiveDim_def]
  set S := (Finset.range d).filter (fun i ↦ w i < m)
  constructor
  · intro hj
    by_contra! hle
    have hsub : S ⊆ Finset.range j.1 := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      by_contra! hji
      exact absurd (lt_of_le_of_lt (hle.trans (hw hji)) hi.2) (lt_irrefl _)
    have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_range j.1)
    omega
  · intro hj
    have hsub : Finset.range (j.1 + 1) ⊆ S := by
      intro i hi
      rw [Finset.mem_range] at hi
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), lt_of_le_of_lt (hw (by omega)) hj⟩
    have hcard := (Finset.card_range (j.1 + 1)).symm.trans_le (Finset.card_le_card hsub)
    omega

lemma effectiveDim_pos {d m : ℕ} (hd : 0 < d) {w : ℕ → ℕ} (hw0 : w 0 < m) :
    0 < effectiveDim d m w := by
  rw [effectiveDim_def, Finset.card_pos]
  exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd, hw0⟩⟩

theorem effectiveDim_eq_min {d m dStar : ℕ} {w : ℕ → ℕ} (hw : Monotone w)
    (hlt : ∀ j < dStar, w j < m) (hle : m ≤ w dStar) :
    effectiveDim d m w = min d dStar := by
  rcases le_or_gt d dStar with hd | hd
  · rw [min_eq_left hd]
    exact effectiveDim_eq_of_forall_lt fun j hj ↦ hlt j (lt_of_lt_of_le hj hd)
  · rw [min_eq_right hd.le, effectiveDim_def]
    have hset : (Finset.range d).filter (fun j ↦ w j < m) = Finset.range dStar := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hwj⟩
        by_contra! hge
        exact absurd (lt_of_le_of_lt (hle.trans (hw hge)) hwj) (lt_irrefl _)
      · intro hj
        exact ⟨lt_trans hj hd, hlt j hj⟩
    rw [hset, Finset.card_range]

/-! ### 2. Truncation Boxes `M_{N, j, w_j}`, `M_{N, j, w_j}^*`, and `M_{N, d, w}` -/

/-- One-dimensional truncation interval
`M_{N, j, w_j} := {-(2^(m - w_j) - 1), ..., 2^(m - w_j) - 1}`. -/
def truncCoordBox (m w_j : ℕ) : Finset ℤ :=
  Finset.Icc (-((2 ^ (m - w_j) : ℤ) - 1)) ((2 ^ (m - w_j) : ℤ) - 1)

lemma truncCoordBox_def (m w_j : ℕ) :
    truncCoordBox m w_j = Finset.Icc (-((2 ^ (m - w_j) : ℤ) - 1)) ((2 ^ (m - w_j) : ℤ) - 1) :=
  rfl

@[simp, grind =]
lemma mem_truncCoordBox {m w_j : ℕ} {ℓ : ℤ} :
    ℓ ∈ truncCoordBox m w_j ↔
      -((2 ^ (m - w_j) : ℤ) - 1) ≤ ℓ ∧ ℓ ≤ (2 ^ (m - w_j) : ℤ) - 1 := by
  simp [truncCoordBox_def]

lemma mem_truncCoordBox_iff_abs_lt {m w_j : ℕ} {ℓ : ℤ} :
    ℓ ∈ truncCoordBox m w_j ↔ |ℓ| < (2 ^ (m - w_j) : ℤ) := by
  rw [mem_truncCoordBox, abs_lt]
  omega

lemma zero_mem_truncCoordBox (m w_j : ℕ) : (0 : ℤ) ∈ truncCoordBox m w_j := by
  have h1 : (1 : ℤ) ≤ (2 ^ (m - w_j) : ℤ) := by
    exact_mod_cast Nat.one_le_two_pow (n := m - w_j)
  rw [mem_truncCoordBox]
  omega

lemma neg_mem_truncCoordBox {m w_j : ℕ} {ℓ : ℤ} (h : ℓ ∈ truncCoordBox m w_j) :
    -ℓ ∈ truncCoordBox m w_j := by
  rw [mem_truncCoordBox] at h ⊢
  omega

/-- Punctured one-dimensional truncation set `M_{N, j, w_j}^* := M_{N, j, w_j} \ {0}`. -/
def truncCoordBoxNonzero (m w_j : ℕ) : Finset ℤ :=
  (truncCoordBox m w_j).erase 0

lemma truncCoordBoxNonzero_def (m w_j : ℕ) :
    truncCoordBoxNonzero m w_j = (truncCoordBox m w_j).erase 0 := rfl

@[simp, grind =]
lemma mem_truncCoordBoxNonzero {m w_j : ℕ} {ℓ : ℤ} :
    ℓ ∈ truncCoordBoxNonzero m w_j ↔
      ℓ ≠ 0 ∧ -((2 ^ (m - w_j) : ℤ) - 1) ≤ ℓ ∧ ℓ ≤ (2 ^ (m - w_j) : ℤ) - 1 := by
  simp [truncCoordBoxNonzero_def]

lemma mem_truncCoordBoxNonzero_iff {m w_j : ℕ} {ℓ : ℤ} :
    ℓ ∈ truncCoordBoxNonzero m w_j ↔ ℓ ≠ 0 ∧ ℓ ∈ truncCoordBox m w_j := by
  simp

lemma mem_truncCoordBoxNonzero_iff_abs {m w_j : ℕ} {ℓ : ℤ} :
    ℓ ∈ truncCoordBoxNonzero m w_j ↔ ℓ ≠ 0 ∧ |ℓ| < (2 ^ (m - w_j) : ℤ) := by
  rw [mem_truncCoordBoxNonzero_iff, mem_truncCoordBox_iff_abs_lt]

lemma neg_mem_truncCoordBoxNonzero {m w_j : ℕ} {ℓ : ℤ} (h : ℓ ∈ truncCoordBoxNonzero m w_j) :
    -ℓ ∈ truncCoordBoxNonzero m w_j := by
  rw [mem_truncCoordBoxNonzero_iff] at h ⊢
  exact ⟨neg_ne_zero.mpr h.1, neg_mem_truncCoordBox h.2⟩

lemma truncCoordBoxNonzero_eq_empty_of_le {m w_j : ℕ} (h : m ≤ w_j) :
    truncCoordBoxNonzero m w_j = ∅ := by
  ext ℓ
  rw [mem_truncCoordBoxNonzero, Nat.sub_eq_zero_of_le h]
  simp only [pow_zero, sub_self, neg_zero, Finset.notMem_empty, iff_false]
  omega

/-- Multidimensional truncation box `M_{N, d, w} := ∏_{j=0}^{d-1} M_{N, j, w_j}`. -/
def truncBox {d : ℕ} (m : ℕ) (w : ℕ → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun j ↦ truncCoordBox m (w j.1)

lemma truncBox_def {d : ℕ} (m : ℕ) (w : ℕ → ℕ) :
    truncBox (d := d) m w = Fintype.piFinset fun j : Fin d ↦ truncCoordBox m (w j.1) := rfl

lemma mem_truncBox {d m : ℕ} {w : ℕ → ℕ} {ℓ : Fin d → ℤ} :
    ℓ ∈ truncBox m w ↔ ∀ j : Fin d, ℓ j ∈ truncCoordBox m (w j.1) := by
  rw [truncBox_def, Fintype.mem_piFinset]

lemma zero_mem_truncBox {d : ℕ} (m : ℕ) (w : ℕ → ℕ) : (0 : Fin d → ℤ) ∈ truncBox m w :=
  mem_truncBox.mpr fun j ↦ zero_mem_truncCoordBox m (w j.1)

/-! ### 3. Truncated Quality Measures `T_γ` and `T_{α, γ}` -/

/-- Quality measure `T_γ(N, z, w) := ∑_{0 ≠ ℓ ∈ M_{N, d, w}} δ_N(ℓ · z) / r_{1, γ}(ℓ)`
(`\eqref{eq:qual_meas}`). -/
noncomputable def truncQualityT (N d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : Fin d → ℤ) : ℝ :=
  ∑ ℓ ∈ (truncBox (d := d) m w).erase 0,
    charInd N (∑ j, ℓ j * z j) / decayWeight 1 γ ℓ

lemma truncQualityT_def (N d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : Fin d → ℤ) :
    truncQualityT N d m γ w z =
      ∑ ℓ ∈ (truncBox (d := d) m w).erase 0,
        charInd N (∑ j, ℓ j * z j) / decayWeight 1 γ ℓ := rfl

lemma truncQualityT_nonneg (N d m : ℕ) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (w : ℕ → ℕ)
    (z : Fin d → ℤ) : 0 ≤ truncQualityT N d m γ w z :=
  Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (charInd_nonneg _ _) (decayWeight_pos 1 hγ ℓ).le

/-- Auxiliary truncated quality measure
`T_{α, γ}(N, z, w) := ∑_{0 ≠ ℓ ∈ M_{N, d, w}} δ_N(ℓ · z) / r_{α, γ}(ℓ)`. -/
noncomputable def truncQualityTAlpha (N d m : ℕ) (α : ℝ) (γ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : Fin d → ℤ) : ℝ :=
  ∑ ℓ ∈ (truncBox (d := d) m w).erase 0,
    charInd N (∑ j, ℓ j * z j) / decayWeight α γ ℓ

lemma truncQualityTAlpha_def (N d m : ℕ) (α : ℝ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (z : Fin d → ℤ) :
    truncQualityTAlpha N d m α γ w z =
      ∑ ℓ ∈ (truncBox (d := d) m w).erase 0,
        charInd N (∑ j, ℓ j * z j) / decayWeight α γ ℓ := rfl

lemma truncQualityTAlpha_nonneg (N d m : ℕ) (α : ℝ) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (w : ℕ → ℕ) (z : Fin d → ℤ) : 0 ≤ truncQualityTAlpha N d m α γ w z :=
  Finset.sum_nonneg fun ℓ _ ↦ div_nonneg (charInd_nonneg _ _) (decayWeight_pos α hγ ℓ).le

lemma truncQualityTAlpha_one_eq_truncQualityT (N d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ)
    (z : Fin d → ℤ) :
    truncQualityTAlpha N d m 1 γ w z = truncQualityT N d m γ w z := rfl

/-! ### 4. Support Decomposition over Nonempty Subsets -/

/-- Zero-extension of a projected vector `ℓ : u → ℤ` to `Fin d → ℤ`. -/
def extendSupport {d : ℕ} (u : Finset (Fin d)) (ℓ : u → ℤ) : Fin d → ℤ :=
  fun j ↦ if hj : j ∈ u then ℓ ⟨j, hj⟩ else 0

lemma extendSupport_def {d : ℕ} (u : Finset (Fin d)) (ℓ : u → ℤ) :
    extendSupport u ℓ = fun j ↦ if hj : j ∈ u then ℓ ⟨j, hj⟩ else 0 := rfl

@[simp, grind =]
lemma extendSupport_apply_mem {d : ℕ} (u : Finset (Fin d)) (ℓ : u → ℤ) {j : Fin d}
    (hj : j ∈ u) : extendSupport u ℓ j = ℓ ⟨j, hj⟩ := by
  simp [extendSupport_def, hj]

@[simp, grind =]
lemma extendSupport_apply_notMem {d : ℕ} (u : Finset (Fin d)) (ℓ : u → ℤ) {j : Fin d}
    (hj : j ∉ u) : extendSupport u ℓ j = 0 := by
  simp [extendSupport_def, hj]

lemma extendSupport_injective {d : ℕ} (u : Finset (Fin d)) :
    Function.Injective (extendSupport u) := by
  intro ℓ₁ ℓ₂ h
  ext j
  have hj := congrFun h j.1
  simpa [extendSupport_apply_mem u _ j.2] using hj

lemma ellSupp_extendSupport {d : ℕ} (u : Finset (Fin d)) (ℓ : u → ℤ) (hℓ : ∀ j : u, ℓ j ≠ 0) :
    ellSupp (extendSupport u ℓ) = u := by
  ext j
  rw [mem_ellSupp]
  by_cases hj : j ∈ u
  · simp [hj, hℓ ⟨j, hj⟩]
  · simp [hj]

lemma sum_mul_extendSupport {d : ℕ} (u : Finset (Fin d)) (ℓ : u → ℤ) (z : Fin d → ℤ) :
    ∑ j : Fin d, extendSupport u ℓ j * z j = ∑ j : u, ℓ j * z j.1 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d)) (· ∈ u)]
  have hzero :
      ∑ j ∈ (Finset.univ : Finset (Fin d)).filter (fun j ↦ j ∉ u),
        extendSupport u ℓ j * z j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    simp [hj.2]
  rw [hzero, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort u]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

lemma decayWeight_extendSupport {d : ℕ} (α : ℝ) (γ : ℕ → ℝ) (u : Finset (Fin d)) (ℓ : u → ℤ)
    (hℓ : ∀ j : u, ℓ j ≠ 0) :
    decayWeight α γ (extendSupport u ℓ) = ∏ j : u, (γ j.1.1)⁻¹ * |(ℓ j : ℝ)| ^ α := by
  rw [decayWeight_def, ellSupp_extendSupport u ℓ hℓ, ← Finset.prod_coe_sort u]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

lemma inv_decayWeight_extendSupport {d : ℕ} (α : ℝ) (γ : ℕ → ℝ) (u : Finset (Fin d)) (ℓ : u → ℤ)
    (hℓ : ∀ j : u, ℓ j ≠ 0) :
    (decayWeight α γ (extendSupport u ℓ))⁻¹ =
      productWeight γ u / ∏ j : u, |(ℓ j : ℝ)| ^ α := by
  rw [inv_decayWeight_eq_productWeight_div, ellSupp_extendSupport u ℓ hℓ,
    ← Finset.prod_coe_sort u]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Projected full truncation box `M_{N, |u|, w_u}` on coordinates `u : Finset (Fin d)`. -/
def truncProjBox {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (u : Finset (Fin d)) : Finset (u → ℤ) :=
  Fintype.piFinset fun j ↦ truncCoordBox m (w j.1.1)

lemma truncProjBox_def {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (u : Finset (Fin d)) :
    truncProjBox m w u = Fintype.piFinset fun j ↦ truncCoordBox m (w j.1.1) := rfl

lemma mem_truncProjBox {d m : ℕ} {w : ℕ → ℕ} {u : Finset (Fin d)} {ℓ : u → ℤ} :
    ℓ ∈ truncProjBox m w u ↔ ∀ j : u, ℓ j ∈ truncCoordBox m (w j.1.1) := by
  rw [truncProjBox_def, Fintype.mem_piFinset]

/-- Projected nonzero truncation box `M_{N, |u|, w_u}^*` on coordinates `u : Finset (Fin d)`. -/
def truncProjBoxNonzero {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (u : Finset (Fin d)) : Finset (u → ℤ) :=
  Fintype.piFinset fun j ↦ truncCoordBoxNonzero m (w j.1.1)

lemma truncProjBoxNonzero_def {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (u : Finset (Fin d)) :
    truncProjBoxNonzero m w u = Fintype.piFinset fun j ↦ truncCoordBoxNonzero m (w j.1.1) := rfl

lemma mem_truncProjBoxNonzero {d m : ℕ} {w : ℕ → ℕ} {u : Finset (Fin d)} {ℓ : u → ℤ} :
    ℓ ∈ truncProjBoxNonzero m w u ↔ ∀ j : u, ℓ j ∈ truncCoordBoxNonzero m (w j.1.1) := by
  rw [truncProjBoxNonzero_def, Fintype.mem_piFinset]

lemma truncProjBoxNonzero_subset_truncProjBox_erase_zero {d m : ℕ} {w : ℕ → ℕ}
    {u : Finset (Fin d)} (hu : u.Nonempty) :
    truncProjBoxNonzero m w u ⊆ (truncProjBox m w u).erase 0 := by
  intro ℓ hℓ
  rw [mem_truncProjBoxNonzero] at hℓ
  refine Finset.mem_erase.mpr ⟨?_, mem_truncProjBox.mpr fun j ↦ ?_⟩
  · rcases hu with ⟨j₀, hj₀⟩
    intro h0
    have hne := (mem_truncCoordBoxNonzero_iff.mp (hℓ ⟨j₀, hj₀⟩)).1
    exact hne (congrFun h0 ⟨j₀, hj₀⟩)
  · exact (mem_truncCoordBoxNonzero_iff.mp (hℓ j)).2

lemma truncProjBoxNonzero_eq_empty_of_exists {d m : ℕ} {w : ℕ → ℕ} {u : Finset (Fin d)}
    (h : ∃ j ∈ u, m ≤ w j.1) : truncProjBoxNonzero m w u = ∅ := by
  rcases h with ⟨j, hj, hmj⟩
  rw [truncProjBoxNonzero_def, Fintype.piFinset_eq_empty]
  exact ⟨⟨j, hj⟩, truncCoordBoxNonzero_eq_empty_of_le hmj⟩

/-- Decomposition of a sum over `M_{N, d, w} \ {0}` into sums over nonempty subsets
`u ⊆ Finset.univ` and `M_{N, |u|, w_u}^*`. -/
theorem sum_truncBox_erase_zero_eq_sum_powerset {M : Type*} [AddCommMonoid M]
    {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (F : (Fin d → ℤ) → M) :
    ∑ ℓ ∈ (truncBox (d := d) m w).erase 0, F ℓ =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        ∑ ℓ ∈ truncProjBoxNonzero m w u, F (extendSupport u ℓ) := by
  have hmaps : ∀ ℓ ∈ (truncBox (d := d) m w).erase 0,
      ellSupp ℓ ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅ := by
    intro ℓ hℓ
    exact Finset.mem_erase.mpr
      ⟨ellSupp_nonempty_iff.mpr (Finset.ne_of_mem_erase hℓ) |>.ne_empty,
       Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu_ne : u ≠ ∅ := Finset.ne_of_mem_erase hu
  refine (Finset.sum_bij (fun ℓ _ ↦ extendSupport u ℓ) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro ℓ hℓ
    rw [mem_truncProjBoxNonzero] at hℓ
    have hnz : ∀ j : u, ℓ j ≠ 0 := fun j ↦ (mem_truncCoordBoxNonzero_iff.mp (hℓ j)).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, mem_truncBox.mpr fun j ↦ ?_⟩, ?_⟩
    · intro h0
      have hsupp : ellSupp (extendSupport u ℓ) = ∅ := h0 ▸ ellSupp_zero
      rw [ellSupp_extendSupport u ℓ hnz] at hsupp
      exact hu_ne hsupp
    · by_cases hj : j ∈ u
      · simpa [extendSupport_apply_mem u ℓ hj] using
          (mem_truncCoordBoxNonzero_iff.mp (hℓ ⟨j, hj⟩)).2
      · simpa [extendSupport_apply_notMem u ℓ hj] using zero_mem_truncCoordBox m (w j.1)
    · exact ellSupp_extendSupport u ℓ hnz
  · intro _ _ _ _ h
    exact extendSupport_injective u h
  · intro ℓ hℓ
    rw [Finset.mem_filter, Finset.mem_erase, mem_truncBox] at hℓ
    rcases hℓ with ⟨⟨_, hbox⟩, hsupp⟩
    refine ⟨fun j ↦ ℓ j.1, mem_truncProjBoxNonzero.mpr fun j ↦ ?_, ?_⟩
    · have hj_supp : j.1 ∈ ellSupp ℓ := hsupp ▸ j.2
      exact mem_truncCoordBoxNonzero_iff.mpr ⟨mem_ellSupp.mp hj_supp, hbox j.1⟩
    · ext j
      by_cases hj : j ∈ u
      · simp [extendSupport_apply_mem u _ hj]
      · have h0 : ℓ j = 0 := by
          by_contra hne
          exact hj (hsupp ▸ (mem_ellSupp.mpr hne))
        simp [extendSupport_apply_notMem u _ hj, h0]

/-- Filtered powerset decomposition dropping subsets `u` containing an index `j` with `m ≤ w j`. -/
theorem sum_truncBox_erase_zero_eq_sum_powerset_filter {M : Type*} [AddCommMonoid M]
    {d : ℕ} (m : ℕ) (w : ℕ → ℕ) (F : (Fin d → ℤ) → M) :
    ∑ ℓ ∈ (truncBox (d := d) m w).erase 0, F ℓ =
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        ∑ ℓ ∈ truncProjBoxNonzero m w u, F (extendSupport u ℓ) := by
  rw [sum_truncBox_erase_zero_eq_sum_powerset]
  refine (Finset.sum_filter_of_ne fun u _ hne ↦ ?_).symm
  by_contra! hnot
  rcases hnot with ⟨j, hj, hmj⟩
  exact hne (by simp [truncProjBoxNonzero_eq_empty_of_exists ⟨j, hj, hmj⟩])

/-- Character-sum powerset decomposition of `truncQualityT`. -/
theorem truncQualityT_eq_sum_powerset_charInd (N d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ)
    (Z : Fin d → ℤ) :
    truncQualityT N d m γ w Z =
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        productWeight γ u *
          ∑ ℓ ∈ truncProjBoxNonzero m w u,
            charInd N (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| := by
  rw [truncQualityT_def, sum_truncBox_erase_zero_eq_sum_powerset_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hnz : ∀ j : u, ℓ j ≠ 0 := fun j ↦
    (mem_truncCoordBoxNonzero_iff.mp (mem_truncProjBoxNonzero.mp hℓ j)).1
  rw [sum_mul_extendSupport, div_eq_mul_inv, inv_decayWeight_extendSupport 1 γ u ℓ hnz]
  simp only [Real.rpow_one]
  ring

private lemma sum_truncCoordBoxNonzero_cexp_div_abs_eq_ofReal (m w_j k N : ℕ) (z_j : ℤ) :
    ∑ ℓ ∈ truncCoordBoxNonzero m w_j,
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (z_j : ℂ) / (N : ℂ)) /
          Complex.ofReal |(ℓ : ℝ)| =
      Complex.ofReal
        (∑ ℓ ∈ truncCoordBoxNonzero m w_j,
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (z_j : ℂ) /
            (N : ℂ))).re / |(ℓ : ℝ)|) := by
  let f : ℤ → ℂ := fun ℓ ↦
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (z_j : ℂ) / (N : ℂ)) /
      Complex.ofReal |(ℓ : ℝ)|
  have hconj_s :
      (starRingEnd ℂ) (∑ ℓ ∈ truncCoordBoxNonzero m w_j, f ℓ) =
        ∑ ℓ ∈ truncCoordBoxNonzero m w_j, f ℓ := by
    rw [map_sum]
    refine Finset.sum_bij (fun ℓ _ ↦ -ℓ) (fun ℓ hℓ ↦ neg_mem_truncCoordBoxNonzero hℓ)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun ℓ hℓ ↦ ⟨-ℓ, neg_mem_truncCoordBoxNonzero hℓ, neg_neg ℓ⟩)
      fun ℓ _ ↦ ?_
    simp only [f, map_div₀, ← Complex.exp_conj, map_mul, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, map_natCast, map_intCast, Int.cast_neg]
    congr 1
    · congr 1
      ring
    · simp
  have hreal := (Complex.conj_eq_iff_re.mp hconj_s).symm
  refine hreal.trans (congrArg Complex.ofReal ?_)
  rw [← Complex.reCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp [f, Complex.reCLM_apply]

/-- Complex exponential powerset decomposition of `truncQualityT (2 ^ m)`. -/
theorem truncQualityT_eq_sum_powerset_complex (d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ)
    (Z : Fin d → ℤ) :
    ((truncQualityT (2 ^ m) d m γ w Z : ℝ) : ℂ) =
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        ((productWeight γ u / (2 ^ m : ℝ) : ℝ) : ℂ) *
          ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
            ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)| := by
  have hN : 0 < 2 ^ m := Nat.two_pow_pos m
  rw [truncQualityT_eq_sum_powerset_charInd, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hterm :
      (∑ ℓ ∈ truncProjBoxNonzero m w u,
        ((charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| : ℝ) : ℂ)) =
        (1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
          ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
              (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)| := by
    calc (∑ ℓ ∈ truncProjBoxNonzero m w u,
            ((charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| : ℝ) : ℂ))
        = ∑ ℓ ∈ truncProjBoxNonzero m w u,
            ((1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m),
              ∏ j : u, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ j : ℂ) *
                (Z j.1 : ℂ) / ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal |(ℓ j : ℝ)|) := by
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Complex.ofReal_div, charInd_eq_avg_cexp hN, Complex.ofReal_prod]
          have hsum_k :
              (∑ k ∈ Finset.range (2 ^ m),
                Complex.exp (2 * Real.pi * Complex.I * ((∑ j : u, ℓ j * Z j.1 : ℤ) : ℂ) *
                  (k : ℂ) / ((2 ^ m : ℕ) : ℂ))) / ∏ j : u, Complex.ofReal |(ℓ j : ℝ)| =
                ∑ k ∈ Finset.range (2 ^ m),
                  ∏ j : u, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ j : ℂ) *
                    (Z j.1 : ℂ) / ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal |(ℓ j : ℝ)| := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.prod_div_distrib, ← Complex.exp_sum]
            congr 1; congr 1; push_cast
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, hsum_k]
      _ = (1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m),
            ∑ ℓ ∈ truncProjBoxNonzero m w u,
              ∏ j : u, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ j : ℂ) *
                (Z j.1 : ℂ) / ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal |(ℓ j : ℝ)| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (1 / ((2 ^ m : ℕ) : ℂ)) * ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
            ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)| := by
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [truncProjBoxNonzero_def]
          have hps := (Finset.prod_univ_sum (t := fun j : u ↦ truncCoordBoxNonzero m (w j.1))
            (f := fun j ℓ ↦
              Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j.1 : ℂ) /
                ((2 ^ m : ℕ) : ℂ)) / Complex.ofReal |(ℓ : ℝ)|)).symm
          rw [hps, ← Finset.prod_coe_sort u]
          push_cast
          rfl
  rw [Complex.ofReal_mul, Complex.ofReal_sum, hterm, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  push_cast
  ring

/-- Real-valued powerset decomposition of `truncQualityT (2 ^ m)` into `u ⊆ {j | w j < m}`. -/
theorem truncQualityT_eq_sum_powerset (d m : ℕ) (γ : ℕ → ℝ) (w : ℕ → ℕ) (Z : Fin d → ℤ) :
    truncQualityT (2 ^ m) d m γ w Z =
      ∑ u ∈ ((Finset.univ : Finset (Fin d)).powerset.erase ∅).filter
          (fun u ↦ ∀ j ∈ u, w j.1 < m),
        (productWeight γ u / (2 ^ m : ℝ)) *
          ∑ k ∈ Finset.range (2 ^ m), ∏ j ∈ u,
            ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
              (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
                (2 ^ m : ℂ))).re / |(ℓ : ℝ)| := by
  have hre := congrArg Complex.re (truncQualityT_eq_sum_powerset_complex d m γ w Z)
  rw [Complex.ofReal_re] at hre
  refine hre.trans ?_
  rw [← Complex.reCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hprod_cast : ∀ k ∈ Finset.range (2 ^ m),
      (∏ j ∈ u, ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
          (2 ^ m : ℂ)) / Complex.ofReal |(ℓ : ℝ)|) =
        Complex.ofReal (∏ j ∈ u, ∑ ℓ ∈ truncCoordBoxNonzero m (w j.1),
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ℓ : ℂ) * (Z j : ℂ) /
            (2 ^ m : ℂ))).re / |(ℓ : ℝ)|) := by
    intro k _
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simpa using sum_truncCoordBoxNonzero_cexp_div_abs_eq_ofReal m (w j.1) k (2 ^ m) (Z j)
  rw [Complex.reCLM_apply, Finset.sum_congr rfl hprod_cast, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### 5. Truncation Error Bound (`\label{prop:trunc_error}`, Proposition 1) -/

private lemma hasSum_int_nonzero_rpow_neg {α : ℝ} (hα : 1 < α) :
    HasSum (fun m : ℤ ↦ if m ≠ 0 then |(m : ℝ)| ^ (-α) else 0) (2 * (riemannZeta α).re) := by
  let g : ℤ → ℝ := fun m ↦ if m ≠ 0 then |(m : ℝ)| ^ (-α) else 0
  have hzeta := TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hα
  have hpos : HasSum (fun n : ℕ ↦ g ((n : ℤ) + 1)) (riemannZeta α).re := by
    refine hzeta.congr_fun fun n ↦ ?_
    have hn0 : (n : ℤ) + 1 ≠ 0 := by omega
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp only [g, hn0, ne_eq, not_false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_natCast,
      Int.cast_one, abs_of_nonneg hnn]
  have hneg : HasSum (fun n : ℕ ↦ g (-((n : ℤ) + 1))) (riemannZeta α).re := by
    refine hzeta.congr_fun fun n ↦ ?_
    have hn0 : -((n : ℤ) + 1) ≠ 0 := by omega
    have hnn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp only [g, hn0, ne_eq, not_false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, abs_neg, abs_of_nonneg hnn]
  simpa [g, two_mul] using HasSum.of_add_one_of_neg_add_one hpos hneg

private lemma summable_norm_int_nonzero_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable (fun m : ℤ ↦ ‖if m ≠ 0 then |(m : ℝ)| ^ (-α) else 0‖) := by
  refine (hasSum_int_nonzero_rpow_neg hα).summable.congr fun m ↦ ?_
  have hnn : 0 ≤ if m ≠ 0 then |(m : ℝ)| ^ (-α) else 0 := by
    split_ifs <;> positivity
  exact (Real.norm_of_nonneg hnn).symm

private lemma summable_proj_rpow_neg {d : ℕ} (u : Finset (Fin d)) {α : ℝ} (hα : 1 < α) :
    Summable (fun ℓ : u → ℤ ↦
      if ∀ j : u, ℓ j ≠ 0 then 1 / ∏ j : u, |(ℓ j : ℝ)| ^ α else 0) := by
  let g : u → ℤ → ℝ := fun _ m ↦ if m ≠ 0 then |(m : ℝ)| ^ (-α) else 0
  have hg : ∀ j : u, Summable fun m : ℤ ↦ ‖g j m‖ := fun _ ↦
    summable_norm_int_nonzero_rpow_neg hα
  refine (TauCeti.summable_norm_prod_of_summable_norm hg).of_norm.congr fun ℓ ↦ ?_
  by_cases hnz : ∀ j : u, ℓ j ≠ 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
    simp [g, hnz, Real.rpow_neg (abs_nonneg _), Finset.prod_inv_distrib, one_div]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz]
    rcases not_forall.mp hnz with ⟨j₀, hj₀⟩
    rw [not_not] at hj₀
    have hg0 : g j₀ (ℓ j₀) = 0 := by simp [g, hj₀]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) hg0

private lemma tsum_proj_rpow_neg {d : ℕ} (u : Finset (Fin d)) {α : ℝ} (hα : 1 < α) :
    (∑' ℓ : u → ℤ, if ∀ j : u, ℓ j ≠ 0 then 1 / ∏ j : u, |(ℓ j : ℝ)| ^ α else 0) =
      (2 * (riemannZeta α).re) ^ u.card := by
  let g : u → ℤ → ℝ := fun _ m ↦ if m ≠ 0 then |(m : ℝ)| ^ (-α) else 0
  have hg : ∀ j : u, Summable fun m : ℤ ↦ ‖g j m‖ := fun _ ↦
    summable_norm_int_nonzero_rpow_neg hα
  have hcongr :
      (fun ℓ : u → ℤ ↦ if ∀ j : u, ℓ j ≠ 0 then 1 / ∏ j : u, |(ℓ j : ℝ)| ^ α else 0) =
        fun ℓ : u → ℤ ↦ ∏ j : u, g j (ℓ j) := by
    ext ℓ
    by_cases hnz : ∀ j : u, ℓ j ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
      simp [g, hnz, Real.rpow_neg (abs_nonneg _), Finset.prod_inv_distrib, one_div]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz]
      rcases not_forall.mp hnz with ⟨j₀, hj₀⟩
      rw [not_not] at hj₀
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [g, hj₀])).symm
  rw [hcongr, ← TauCeti.prod_tsum_of_summable_norm hg]
  have hcoord : ∀ j : u, (∑' m : ℤ, g j m) = 2 * (riemannZeta α).re :=
    fun _ ↦ (hasSum_int_nonzero_rpow_neg hα).tsum_eq
  simp [hcoord]

private lemma two_pow_dvd_mul_two_pow_mul_iff {m w_i : ℕ} {ℓ z_i : ℤ} (hz : Odd z_i) :
    ((2 ^ m : ℕ) : ℤ) ∣ ℓ * ((2 ^ w_i : ℤ) * z_i) ↔ ((2 ^ (m - w_i) : ℕ) : ℤ) ∣ ℓ := by
  rcases le_or_gt m w_i with hmw | hwm
  · rw [Nat.sub_eq_zero_of_le hmw]
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ (2 ^ w_i : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hmw
    have hmul : ((2 ^ m : ℕ) : ℤ) ∣ ℓ * ((2 ^ w_i : ℤ) * z_i) :=
      dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd z_i) ℓ
    exact iff_of_true hmul (by norm_num)
  · have hm : m = w_i + (m - w_i) := by omega
    have hpow : ((2 ^ m : ℕ) : ℤ) = (2 ^ w_i : ℤ) * ((2 ^ (m - w_i) : ℕ) : ℤ) := by
      conv_lhs => rw [hm, pow_add]
      push_cast; rfl
    have h2w : (2 ^ w_i : ℤ) ≠ 0 := by positivity
    rw [hpow, show ℓ * ((2 ^ w_i : ℤ) * z_i) = (2 ^ w_i : ℤ) * (ℓ * z_i) by ring,
      Int.mul_dvd_mul_iff_left h2w]
    have hcop2 : IsCoprime z_i 2 := by
      rcases hz with ⟨t, rfl⟩
      exact ⟨1, -t, by ring⟩
    have hcop : IsCoprime ((2 ^ (m - w_i) : ℕ) : ℤ) z_i := by
      simpa using (hcop2.pow_right (n := m - w_i)).symm
    exact ⟨fun hdvd ↦ hcop.dvd_of_dvd_mul_right hdvd, fun hdvd ↦ dvd_mul_of_dvd_left hdvd z_i⟩

private lemma sum_block_charInd_le_one {m w_i : ℕ} {z_i : ℤ} (hz : Odd z_i) (b : ℤ) (t : ℕ) :
    ∑ r : Fin (2 ^ (m - w_i)),
      charInd (2 ^ m) ((((t * 2 ^ (m - w_i) + r.1 : ℕ) : ℤ)) *
        ((2 ^ w_i : ℤ) * z_i) + b) ≤ 1 := by
  set B : ℕ := 2 ^ (m - w_i)
  let cond : Fin B → Prop := fun r ↦
    ((2 ^ m : ℕ) : ℤ) ∣ (((t * B + r.1 : ℕ) : ℤ)) * ((2 ^ w_i : ℤ) * z_i) + b
  by_cases h : ∃ r₀ : Fin B, cond r₀
  · rcases h with ⟨r₀, hr₀⟩
    have huniq : ∀ r : Fin B, cond r → r = r₀ := by
      intro r hr
      have hdiff : ((2 ^ m : ℕ) : ℤ) ∣
          ((r.1 : ℤ) - (r₀.1 : ℤ)) * ((2 ^ w_i : ℤ) * z_i) := by
        have hsub := dvd_sub hr hr₀
        have heq :
            ((((t * B + r.1 : ℕ) : ℤ)) * ((2 ^ w_i : ℤ) * z_i) + b) -
              ((((t * B + r₀.1 : ℕ) : ℤ)) * ((2 ^ w_i : ℤ) * z_i) + b) =
              ((r.1 : ℤ) - (r₀.1 : ℤ)) * ((2 ^ w_i : ℤ) * z_i) := by
          push_cast; ring
        rwa [heq] at hsub
      have hdvdB : (B : ℤ) ∣ (r.1 : ℤ) - (r₀.1 : ℤ) :=
        (two_pow_dvd_mul_two_pow_mul_iff hz).mp hdiff
      rcases hdvdB with ⟨q, hq⟩
      have hrB : (r.1 : ℤ) < (B : ℤ) := by exact_mod_cast r.isLt
      have hr0B : (r₀.1 : ℤ) < (B : ℤ) := by exact_mod_cast r₀.isLt
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      exact Fin.ext (Nat.cast_inj.mp (sub_eq_zero.mp hq))
    rw [Finset.sum_eq_single r₀]
    · exact charInd_le_one _ _
    · intro r _ hne
      exact charInd_of_not_dvd fun hcr ↦ hne (huniq r hcr)
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ r₀))
  · push Not at h
    calc ∑ r : Fin B,
          charInd (2 ^ m) ((((t * B + r.1 : ℕ) : ℤ)) * ((2 ^ w_i : ℤ) * z_i) + b)
        = ∑ _r : Fin B, (0 : ℝ) :=
          Finset.sum_congr rfl fun r _ ↦ charInd_of_not_dvd (h r)
      _ ≤ 1 := by simp

private lemma tsum_pos_block_charInd_le {m w_i : ℕ} {z_i : ℤ} (hz : Odd z_i) (b : ℤ)
    {α : ℝ} (hα : 1 < α) :
    ∑' p : ℕ × Fin (2 ^ (m - w_i)),
      charInd (2 ^ m) ((((p.1 + 1) * 2 ^ (m - w_i) + p.2.1 : ℕ) : ℤ) *
        ((2 ^ w_i : ℤ) * z_i) + b) /
        |((((p.1 + 1) * 2 ^ (m - w_i) + p.2.1 : ℕ) : ℤ) : ℝ)| ^ α ≤
      (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
  set B : ℕ := 2 ^ (m - w_i)
  have hB_pos : 0 < B := Nat.two_pow_pos (m - w_i)
  let g : ℕ × Fin B → ℝ := fun p ↦
    charInd (2 ^ m) ((((p.1 + 1) * B + p.2.1 : ℕ) : ℤ) * ((2 ^ w_i : ℤ) * z_i) + b) /
      |((((p.1 + 1) * B + p.2.1 : ℕ) : ℤ) : ℝ)| ^ α
  let φ : ℕ × Fin B → ℕ := fun p ↦ (p.1 + 1) * B + p.2.1
  have hφ_inj : Function.Injective φ := by
    intro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ heq
    have hd : (n₁ + 1) * B + r₁.1 = (n₂ + 1) * B + r₂.1 := heq
    have hr₁ := r₁.isLt
    have hr₂ := r₂.isLt
    have hq1 : ((n₁ + 1) * B + r₁.1) / B = n₁ + 1 := by
      rw [add_comm ((n₁ + 1) * B), mul_comm (n₁ + 1) B, Nat.add_mul_div_left _ _ hB_pos,
        Nat.div_eq_of_lt hr₁, zero_add]
    have hq2 : ((n₂ + 1) * B + r₂.1) / B = n₂ + 1 := by
      rw [add_comm ((n₂ + 1) * B), mul_comm (n₂ + 1) B, Nat.add_mul_div_left _ _ hB_pos,
        Nat.div_eq_of_lt hr₂, zero_add]
    have hm1 : ((n₁ + 1) * B + r₁.1) % B = r₁.1 := by
      rw [mul_comm (n₁ + 1) B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
    have hm2 : ((n₂ + 1) * B + r₂.1) % B = r₂.1 := by
      rw [mul_comm (n₂ + 1) B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
    have hn : n₁ = n₂ := Nat.succ_inj.mp (hq1.symm.trans (congrArg (· / B) hd |>.trans hq2))
    have hr : r₁ = r₂ := Fin.ext (hm1.symm.trans (congrArg (· % B) hd |>.trans hm2))
    exact Prod.ext hn hr
  have hg_nn : ∀ p, 0 ≤ g p := fun p ↦ div_nonneg (charInd_nonneg _ _) (by positivity)
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le hg_nn (fun p ↦ ?_)
      ((TauCeti.hasSum_nat_rpow_neg_riemannZeta_re hα).summable.comp_injective hφ_inj)
    have hnn : (0 : ℝ) ≤ (φ p : ℝ) := by positivity
    calc g p
        ≤ 1 / |(((φ p : ℕ) : ℤ) : ℝ)| ^ α := by
          dsimp only [g, φ]
          gcongr
          exact charInd_le_one _ _
      _ = (φ p : ℝ) ^ (-α) := by
          rw [Int.cast_natCast, abs_of_nonneg hnn, one_div, Real.rpow_neg hnn]
  have hrow_le (n : ℕ) :
      (∑ r : Fin B, g (n, r)) ≤
        ((n : ℝ) + 1) ^ (-α) / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
    have hBpow : (B : ℝ) ^ α = (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
      simp only [B, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m - w_i),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ α * (B : ℝ) ^ α := by positivity
    calc ∑ r : Fin B, g (n, r)
        ≤ ∑ r : Fin B,
            charInd (2 ^ m) ((((n + 1) * B + r.1 : ℕ) : ℤ) * ((2 ^ w_i : ℤ) * z_i) + b) /
              (((n : ℝ) + 1) ^ α * (B : ℝ) ^ α) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hbase_pos : (0 : ℝ) < ((n : ℝ) + 1) * (B : ℝ) := by positivity
          have hbase_le : ((n : ℝ) + 1) * (B : ℝ) ≤
              |((((n + 1) * B + r.1 : ℕ) : ℤ) : ℝ)| := by
            rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
            exact_mod_cast (show (n + 1) * B ≤ (n + 1) * B + r.1 by omega)
          have hrpow : ((n : ℝ) + 1) ^ α * (B : ℝ) ^ α ≤
              |((((n + 1) * B + r.1 : ℕ) : ℤ) : ℝ)| ^ α := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
            exact Real.rpow_le_rpow hbase_pos.le hbase_le (by linarith)
          exact div_le_div_of_nonneg_left (charInd_nonneg _ _) hden_pos hrpow
      _ = (∑ r : Fin B,
            charInd (2 ^ m) ((((n + 1) * B + r.1 : ℕ) : ℤ) * ((2 ^ w_i : ℤ) * z_i) + b)) /
              (((n : ℝ) + 1) ^ α * (B : ℝ) ^ α) := (Finset.sum_div _ _ _).symm
      _ ≤ 1 / (((n : ℝ) + 1) ^ α * (B : ℝ) ^ α) := by
          gcongr
          exact sum_block_charInd_le_one hz b (n + 1)
      _ = ((n : ℝ) + 1) ^ (-α) / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
          rw [hBpow, Real.rpow_neg (by positivity), div_mul_eq_div_div, one_div]
  have hrhs_sum :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α) / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ))) :=
    (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hα).summable.div_const _
  calc ∑' p : ℕ × Fin B, g p
      = ∑' n : ℕ, ∑' r : Fin B, g (n, r) := hg_sum.tsum_prod
    _ = ∑' n : ℕ, ∑ r : Fin B, g (n, r) := tsum_congr fun n ↦ tsum_fintype _
    _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-α) / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) :=
        (hg_sum.prod.congr fun n ↦ tsum_fintype _).tsum_le_tsum hrow_le hrhs_sum
    _ = (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
        rw [tsum_div_const, (TauCeti.hasSum_nat_add_one_rpow_neg_riemannZeta_re hα).tsum_eq]

private lemma tsum_int_tail_charInd_le {m w_i : ℕ} {z_i : ℤ} (hz : Odd z_i) (b : ℤ)
    {α : ℝ} (hα : 1 < α) :
    (∑' k : ℤ,
      if (2 ^ (m - w_i) : ℤ) ≤ |k| then
        charInd (2 ^ m) (k * ((2 ^ w_i : ℤ) * z_i) + b) / |(k : ℝ)| ^ α
      else 0) ≤
      2 * (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
  set B : ℕ := 2 ^ (m - w_i)
  have hB_pos : 0 < B := Nat.two_pow_pos (m - w_i)
  have hB1 : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB_pos
  let f : ℤ → ℝ := fun k ↦
    if (B : ℤ) ≤ |k| then
      charInd (2 ^ m) (k * ((2 ^ w_i : ℤ) * z_i) + b) / |(k : ℝ)| ^ α
    else 0
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by
    dsimp only [f]
    split_ifs
    · exact div_nonneg (charInd_nonneg _ _) (by positivity)
    · exact le_rfl
  let fPos : ℤ → ℝ := fun k ↦ if (B : ℤ) ≤ k then f k else 0
  let fNeg : ℤ → ℝ := fun k ↦ if k ≤ -(B : ℤ) then f k else 0
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun k ↦ ?_) (hasSum_int_nonzero_rpow_neg hα).summable
    dsimp only [f]
    split_ifs with hk hk0
    · rw [Real.rpow_neg (abs_nonneg _), div_eq_mul_inv]
      exact mul_le_of_le_one_left (by positivity) (charInd_le_one _ _)
    · exact False.elim (hk0 (by
        intro hk_eq
        rw [hk_eq, abs_zero] at hk
        linarith))
    · positivity
    · exact le_rfl
  have hfPos_sum : Summable fPos :=
    Summable.of_nonneg_of_le
      (fun k ↦ by dsimp only [fPos]; split_ifs <;> [exact hf_nn k; exact le_rfl])
      (fun k ↦ by dsimp only [fPos]; split_ifs <;> [exact le_rfl; exact hf_nn k]) hf_sum
  have hfNeg_sum : Summable fNeg :=
    Summable.of_nonneg_of_le
      (fun k ↦ by dsimp only [fNeg]; split_ifs <;> [exact hf_nn k; exact le_rfl])
      (fun k ↦ by dsimp only [fNeg]; split_ifs <;> [exact le_rfl; exact hf_nn k]) hf_sum
  have hf_split : f = fun k ↦ fPos k + fNeg k := by
    ext k
    dsimp only [fPos, fNeg, f]
    by_cases h1 : (B : ℤ) ≤ k <;> by_cases h2 : k ≤ -(B : ℤ)
    · exfalso; linarith
    · have hBabs : (B : ℤ) ≤ |k| := le_abs.mpr (Or.inl h1)
      simp [h1, h2, hBabs]
    · have hBabs : (B : ℤ) ≤ |k| := le_abs.mpr (Or.inr (by linarith))
      simp [h1, h2, hBabs]
    · have hBabs : ¬ (B : ℤ) ≤ |k| := by rw [not_le, abs_lt]; constructor <;> linarith
      simp [h1, h2, hBabs]
  let posIdx : ℕ × Fin B → ℤ := fun p ↦ ((p.1 + 1) * B + p.2.1 : ℕ)
  let negIdx : ℕ × Fin B → ℤ := fun p ↦ -((p.1 + 1) * B + p.2.1 : ℕ)
  have hpos_inj : Function.Injective posIdx := by
    intro ⟨n₁, r₁⟩ ⟨n₂, r₂⟩ heq
    have hd : (n₁ + 1) * B + r₁.1 = (n₂ + 1) * B + r₂.1 := Int.ofNat.inj heq
    have hr₁ := r₁.isLt
    have hr₂ := r₂.isLt
    have hq1 : ((n₁ + 1) * B + r₁.1) / B = n₁ + 1 := by
      rw [add_comm ((n₁ + 1) * B), mul_comm (n₁ + 1) B, Nat.add_mul_div_left _ _ hB_pos,
        Nat.div_eq_of_lt hr₁, zero_add]
    have hq2 : ((n₂ + 1) * B + r₂.1) / B = n₂ + 1 := by
      rw [add_comm ((n₂ + 1) * B), mul_comm (n₂ + 1) B, Nat.add_mul_div_left _ _ hB_pos,
        Nat.div_eq_of_lt hr₂, zero_add]
    have hm1 : ((n₁ + 1) * B + r₁.1) % B = r₁.1 := by
      rw [mul_comm (n₁ + 1) B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₁]
    have hm2 : ((n₂ + 1) * B + r₂.1) % B = r₂.1 := by
      rw [mul_comm (n₂ + 1) B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr₂]
    have hn : n₁ = n₂ := Nat.succ_inj.mp (hq1.symm.trans (congrArg (· / B) hd |>.trans hq2))
    have hr : r₁ = r₂ := Fin.ext (hm1.symm.trans (congrArg (· % B) hd |>.trans hm2))
    exact Prod.ext hn hr
  have hneg_inj : Function.Injective negIdx := fun p₁ p₂ h ↦ hpos_inj (neg_inj.mp h)
  have hpos_supp : Function.support fPos ⊆ Set.range posIdx := by
    intro k hk
    have hBk : (B : ℤ) ≤ k := by
      by_contra hnot
      exact hk (by simp [fPos, hnot])
    have hk_nat : B ≤ k.toNat := by omega
    refine ⟨⟨k.toNat / B - 1, ⟨k.toNat % B, Nat.mod_lt _ hB_pos⟩⟩, ?_⟩
    have hq : 1 ≤ k.toNat / B := Nat.div_pos hk_nat hB_pos
    have hdiv := Nat.div_add_mod k.toNat B
    dsimp only [posIdx]
    have h1 : (k.toNat / B - 1 + 1) * B + k.toNat % B = k.toNat := by
      rw [Nat.sub_add_cancel hq, mul_comm]; exact hdiv
    omega
  have hneg_supp : Function.support fNeg ⊆ Set.range negIdx := by
    intro k hk
    have hBk : k ≤ -(B : ℤ) := by
      by_contra hnot
      exact hk (by simp [fNeg, hnot])
    have hk_nat : B ≤ (-k).toNat := by omega
    refine ⟨⟨(-k).toNat / B - 1, ⟨(-k).toNat % B, Nat.mod_lt _ hB_pos⟩⟩, ?_⟩
    have hq : 1 ≤ (-k).toNat / B := Nat.div_pos hk_nat hB_pos
    have hdiv := Nat.div_add_mod (-k).toNat B
    dsimp only [negIdx]
    have h1 : ((-k).toNat / B - 1 + 1) * B + (-k).toNat % B = (-k).toNat := by
      rw [Nat.sub_add_cancel hq, mul_comm]; exact hdiv
    omega
  have hpos_eq :
      (∑' k : ℤ, fPos k) =
        ∑' p : ℕ × Fin B,
          charInd (2 ^ m) ((((p.1 + 1) * B + p.2.1 : ℕ) : ℤ) * ((2 ^ w_i : ℤ) * z_i) + b) /
            |((((p.1 + 1) * B + p.2.1 : ℕ) : ℤ) : ℝ)| ^ α := by
    rw [← hpos_inj.tsum_eq hpos_supp]
    refine tsum_congr fun p ↦ ?_
    have hge : (B : ℤ) ≤ posIdx p := by
      dsimp only [posIdx]
      exact_mod_cast Nat.le_add_right_of_le (Nat.le_mul_of_pos_left B (by omega))
    have hge_abs : (B : ℤ) ≤ |posIdx p| := hge.trans (le_abs_self _)
    dsimp only [fPos, f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hge h, ite_eq_left_iff.mpr fun h ↦ absurd hge_abs h]
  have hneg_eq :
      (∑' k : ℤ, fNeg k) =
        ∑' p : ℕ × Fin B,
          charInd (2 ^ m) ((((p.1 + 1) * B + p.2.1 : ℕ) : ℤ) * ((2 ^ w_i : ℤ) * z_i) + (-b)) /
            |((((p.1 + 1) * B + p.2.1 : ℕ) : ℤ) : ℝ)| ^ α := by
    rw [← hneg_inj.tsum_eq hneg_supp]
    refine tsum_congr fun p ↦ ?_
    have hge : (B : ℤ) ≤ ((p.1 + 1) * B + p.2.1 : ℕ) := by
      exact_mod_cast Nat.le_add_right_of_le (Nat.le_mul_of_pos_left B (by omega))
    have hle : negIdx p ≤ -(B : ℤ) := by dsimp only [negIdx]; omega
    have hge_abs : (B : ℤ) ≤ |negIdx p| := by
      dsimp only [negIdx]; rw [abs_neg]; exact hge.trans (le_abs_self _)
    dsimp only [fNeg, f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hle h, ite_eq_left_iff.mpr fun h ↦ absurd hge_abs h]
    simp only [negIdx, Int.cast_neg, abs_neg]
    congr 1
    rw [← charInd_neg]
    congr 1
    ring
  calc ∑' k : ℤ, f k
      = (∑' k : ℤ, fPos k) + ∑' k : ℤ, fNeg k := by
          rw [← hfPos_sum.tsum_add hfNeg_sum, ← hf_split]
    _ ≤ (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) +
          (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by
          rw [hpos_eq, hneg_eq]
          exact add_le_add
            (tsum_pos_block_charInd_le hz b hα) (tsum_pos_block_charInd_le hz (-b) hα)
    _ = 2 * (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w_i : ℕ) : ℝ)) := by ring

private lemma tsum_worstCaseError_proj_eq {d : ℕ} (N m : ℕ) {α : ℝ} (hα : 1 < α)
    {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j) (w : ℕ → ℕ) (Z : Fin d → ℤ) :
    worstCaseError N d α γ Z - truncQualityTAlpha N d m α γ w Z =
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        productWeight γ u *
          ∑' ℓ : u → ℤ,
            if (∀ j : u, ℓ j ≠ 0) ∧ ℓ ∉ truncProjBoxNonzero m w u then
              charInd N (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α
            else 0 := by
  let wceTerm : (Fin d → ℤ) → ℝ := fun ℓ ↦
    if ℓ ≠ 0 then charInd N (∑ j : Fin d, ℓ j * Z j) / decayWeight α γ ℓ else 0
  let wcePart : Finset (Fin d) → (Fin d → ℤ) → ℝ := fun u ℓ ↦
    if ellSupp ℓ = u then charInd N (∑ j : Fin d, ℓ j * Z j) / decayWeight α γ ℓ else 0
  have hwce_nn : ∀ ℓ, 0 ≤ wceTerm ℓ := fun ℓ ↦ by
    dsimp only [wceTerm]
    split_ifs
    · exact div_nonneg (charInd_nonneg _ _) (decayWeight_pos α hγ ℓ).le
    · exact le_rfl
  have hwce_sum : Summable wceTerm := summable_worstCaseError N d hα hγ Z
  have hpart_sum (u : Finset (Fin d)) (hu : u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅) :
      Summable (wcePart u) := by
    have hu_ne : u ≠ ∅ := Finset.ne_of_mem_erase hu
    refine Summable.of_nonneg_of_le
      (fun ℓ ↦ by dsimp only [wcePart]; split_ifs <;>
        [exact div_nonneg (charInd_nonneg _ _) (decayWeight_pos α hγ ℓ).le; rfl])
      (fun ℓ ↦ ?_) hwce_sum
    dsimp only [wcePart, wceTerm]
    by_cases h1 : ellSupp ℓ = u
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      by_cases h2 : ℓ = 0
      · exfalso; exact hu_ne (by rw [← h1, h2, ellSupp_zero])
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
      by_cases h2 : ℓ = 0
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h2 h]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact div_nonneg (charInd_nonneg _ _) (decayWeight_pos α hγ ℓ).le
  have hpointwise : ∀ ℓ : Fin d → ℤ,
      wceTerm ℓ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, wcePart u ℓ := by
    intro ℓ
    by_cases h0 : ℓ = 0
    · simp only [wceTerm, h0, ne_eq, not_true_eq_false, ↓reduceIte, wcePart]
      refine (Finset.sum_eq_zero fun u hu ↦ ?_).symm
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (Finset.ne_of_mem_erase hu (h ▸ ellSupp_zero))
    · have hmem : ellSupp ℓ ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅ :=
        Finset.mem_erase.mpr
          ⟨(ellSupp_nonempty_iff.mpr h0).ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
      simp only [wceTerm, h0, ne_eq, not_false_eq_true, ↓reduceIte, wcePart]
      have hite := Finset.sum_ite_eq' ((Finset.univ : Finset (Fin d)).powerset.erase ∅)
        (ellSupp ℓ) (fun _ ↦ charInd N (∑ j : Fin d, ℓ j * Z j) / decayWeight α γ ℓ)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at hite
      refine hite.symm.trans (Finset.sum_congr rfl fun u _ ↦ ?_)
      by_cases h : u = ellSupp ℓ
      · simp [h]
      · simp [h, eq_comm]
  have hwce_pow :
      worstCaseError N d α γ Z =
        ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          productWeight γ u *
            ∑' ℓ : u → ℤ,
              if ∀ j : u, ℓ j ≠ 0 then
                charInd N (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α
              else 0 := by
    rw [worstCaseError_def]
    calc ∑' ℓ : Fin d → ℤ, wceTerm ℓ
        = ∑' ℓ : Fin d → ℤ,
            ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, wcePart u ℓ :=
          tsum_congr hpointwise
      _ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅, ∑' ℓ : Fin d → ℤ, wcePart u ℓ :=
          Summable.tsum_finsetSum fun u hu ↦ hpart_sum u hu
      _ = ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
            productWeight γ u *
              ∑' ℓ : u → ℤ,
                if ∀ j : u, ℓ j ≠ 0 then
                  charInd N (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α
                else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hsupp : Function.support (wcePart u) ⊆ Set.range (extendSupport u) := by
            intro ℓ hℓ
            have hsu : ellSupp ℓ = u := by
              by_contra hne
              exact hℓ (by simp [wcePart, hne])
            refine ⟨fun j ↦ ℓ j.1, ?_⟩
            ext j
            by_cases hj : j ∈ u
            · simp [extendSupport_apply_mem u _ hj]
            · have h0 : ℓ j = 0 := by
                by_contra hne
                exact hj (hsu ▸ mem_ellSupp.mpr hne)
              simp [extendSupport_apply_notMem u _ hj, h0]
          rw [← (extendSupport_injective u).tsum_eq hsupp, ← tsum_mul_left]
          refine tsum_congr fun ℓ ↦ ?_
          by_cases hnz : ∀ j : u, ℓ j ≠ 0
          · have hsu : ellSupp (extendSupport u ℓ) = u := ellSupp_extendSupport u ℓ hnz
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
            simp only [wcePart, hsu, ↓reduceIte, sum_mul_extendSupport, div_eq_mul_inv,
              inv_decayWeight_extendSupport α γ u ℓ hnz]
            ring
          · have hsu : ellSupp (extendSupport u ℓ) ≠ u := by
              rcases not_forall.mp hnz with ⟨j₀, hj₀⟩
              intro heq
              have hmem : j₀.1 ∈ ellSupp (extendSupport u ℓ) := by rw [heq]; exact j₀.2
              rw [mem_ellSupp, extendSupport_apply_mem u ℓ j₀.2] at hmem
              exact hj₀ hmem
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz]
            simp [wcePart, hsu]
  have ht_pow :
      truncQualityTAlpha N d m α γ w Z =
        ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
          productWeight γ u *
            ∑ ℓ ∈ truncProjBoxNonzero m w u,
              if ∀ j : u, ℓ j ≠ 0 then
                charInd N (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α
              else 0 := by
    rw [truncQualityTAlpha_def, sum_truncBox_erase_zero_eq_sum_powerset]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hnz : ∀ j : u, ℓ j ≠ 0 := fun j ↦
      (mem_truncCoordBoxNonzero_iff.mp (mem_truncProjBoxNonzero.mp hℓ j)).1
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
    simp only [sum_mul_extendSupport, div_eq_mul_inv, inv_decayWeight_extendSupport α γ u ℓ hnz]
    ring
  rw [hwce_pow, ht_pow, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_sub]
  congr 1
  let f : (u → ℤ) → ℝ := fun ℓ ↦
    if ∀ j : u, ℓ j ≠ 0 then charInd N (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α else 0
  have hf_nn : ∀ ℓ, 0 ≤ f ℓ := fun ℓ ↦ by
    dsimp only [f]
    split_ifs
    · exact div_nonneg (charInd_nonneg _ _) (by positivity)
    · exact le_rfl
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun ℓ ↦ ?_) (summable_proj_rpow_neg u hα)
    dsimp only [f]
    split_ifs
    · rw [div_eq_mul_inv, one_div]
      exact mul_le_of_le_one_left (by positivity) (charInd_le_one _ _)
    · exact le_rfl
  let fIn : (u → ℤ) → ℝ := fun ℓ ↦ if ℓ ∈ truncProjBoxNonzero m w u then f ℓ else 0
  let fOut : (u → ℤ) → ℝ := fun ℓ ↦ if ℓ ∉ truncProjBoxNonzero m w u then f ℓ else 0
  have hfIn_sum : Summable fIn :=
    summable_of_ne_finset_zero (s := truncProjBoxNonzero m w u) fun ℓ hℓ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hℓ
  have hfOut_sum : Summable fOut :=
    Summable.of_nonneg_of_le
      (fun ℓ ↦ by by_cases h : ℓ ∈ truncProjBoxNonzero m w u <;> simp [fOut, h, hf_nn ℓ])
      (fun ℓ ↦ by by_cases h : ℓ ∈ truncProjBoxNonzero m w u <;> simp [fOut, h, hf_nn ℓ]) hf_sum
  have hfIn_eq : (∑ ℓ ∈ truncProjBoxNonzero m w u, f ℓ) = ∑' ℓ : u → ℤ, fIn ℓ := by
    rw [tsum_eq_sum (s := truncProjBoxNonzero m w u) fun ℓ hℓ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h hℓ]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hℓ h).symm
  have hf_add : f = fun ℓ ↦ fIn ℓ + fOut ℓ := by
    ext ℓ; dsimp only [fIn, fOut]; by_cases h : ℓ ∈ truncProjBoxNonzero m w u <;> simp [h]
  change (∑' ℓ : u → ℤ, f ℓ) - ∑ ℓ ∈ truncProjBoxNonzero m w u, f ℓ = _
  rw [hfIn_eq, hf_add, hfIn_sum.tsum_add hfOut_sum, add_sub_cancel_left]
  refine tsum_congr fun ℓ ↦ ?_
  dsimp only [fOut, f]
  by_cases h1 : ∀ j : u, ℓ j ≠ 0 <;> by_cases h2 : ℓ ∈ truncProjBoxNonzero m w u <;>
    simp [h1, h2]

private lemma prop_trunc_error_card_one {d : ℕ} (m : ℕ) {α : ℝ} (hα : 1 < α)
    (w : ℕ → ℕ) {z : Fin d → ℤ} (hz : ∀ j : Fin d, Odd (z j)) (j₀ : Fin d) :
    (∑' ℓ : ({j₀} : Finset (Fin d)) → ℤ,
      if (∀ j : ({j₀} : Finset (Fin d)), ℓ j ≠ 0) ∧ ℓ ∉ truncProjBoxNonzero m w {j₀} then
        charInd (2 ^ m) (∑ j : ({j₀} : Finset (Fin d)), ℓ j * ((2 ^ w j.1.1 : ℤ) * z j.1)) /
          ∏ j : ({j₀} : Finset (Fin d)), |(ℓ j : ℝ)| ^ α
      else 0) ≤
      (4 * (riemannZeta α).re) ^ ({j₀} : Finset (Fin d)).card /
        (2 : ℝ) ^ (α * ((m - ({j₀} : Finset (Fin d)).sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
  let Z : Fin d → ℤ := fun j ↦ (2 ^ w j.1 : ℤ) * z j
  have hzeta_pos : 0 < (riemannZeta α).re := riemannZeta_re_pos_of_one_lt hα
  have hj₀ : j₀ ∈ ({j₀} : Finset (Fin d)) := Finset.mem_singleton_self j₀
  let e : (({j₀} : Finset (Fin d)) → ℤ) ≃ ℤ :=
    { toFun := fun ℓ ↦ ℓ ⟨j₀, hj₀⟩
      invFun := fun k _ ↦ k
      left_inv := fun ℓ ↦ by
        funext ⟨j, hj⟩
        rw [Finset.mem_singleton] at hj
        subst hj
        rfl
      right_inv := fun _ ↦ rfl }
  have hreidx :
      (∑' ℓ : ({j₀} : Finset (Fin d)) → ℤ,
        if (∀ j : ({j₀} : Finset (Fin d)), ℓ j ≠ 0) ∧
            ℓ ∉ truncProjBoxNonzero m w {j₀} then
          charInd (2 ^ m) (∑ j : ({j₀} : Finset (Fin d)), ℓ j * Z j.1) /
            ∏ j : ({j₀} : Finset (Fin d)), |(ℓ j : ℝ)| ^ α
        else 0) =
        ∑' k : ℤ,
          if k ≠ 0 ∧ k ∉ truncCoordBoxNonzero m (w j₀.1) then
            charInd (2 ^ m) (k * Z j₀) / |(k : ℝ)| ^ α
          else 0 := by
    rw [← e.symm.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    have hcond :
        ((∀ j : ({j₀} : Finset (Fin d)), e.symm k j ≠ 0) ∧
            e.symm k ∉ truncProjBoxNonzero m w {j₀}) ↔
          k ≠ 0 ∧ k ∉ truncCoordBoxNonzero m (w j₀.1) := by
      simp [e, mem_truncProjBoxNonzero]
    have huniq : ∀ x : ({j₀} : Finset (Fin d)), x = ⟨j₀, hj₀⟩ := fun x ↦
      Subtype.ext (Finset.mem_singleton.mp x.2)
    have hsum : (∑ j : ({j₀} : Finset (Fin d)), e.symm k j * Z j.1) = k * Z j₀ := by
      rw [Fintype.sum_eq_single ⟨j₀, hj₀⟩ (fun x hx ↦ absurd (huniq x) hx)]; rfl
    have hprod : (∏ j : ({j₀} : Finset (Fin d)), |(e.symm k j : ℝ)| ^ α) = |(k : ℝ)| ^ α := by
      rw [Fintype.prod_eq_single ⟨j₀, hj₀⟩ (fun x hx ↦ absurd (huniq x) hx)]; rfl
    by_cases hc : k ≠ 0 ∧ k ∉ truncCoordBoxNonzero m (w j₀.1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hc) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h, hsum, hprod]
    · have hnc : ¬ ((∀ j : ({j₀} : Finset (Fin d)), e.symm k j ≠ 0) ∧
          e.symm k ∉ truncProjBoxNonzero m w {j₀}) := fun h ↦ hc (hcond.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc]
  let B : ℕ := 2 ^ (m - w j₀.1)
  let mulB : ℤ → ℤ := fun t ↦ t * (B : ℤ)
  have hmulB_inj : Function.Injective mulB := fun _ _ h ↦
    mul_right_cancel₀ (by positivity : (B : ℤ) ≠ 0) h
  have hsupp1 :
      Function.support (fun k : ℤ ↦
        if k ≠ 0 ∧ k ∉ truncCoordBoxNonzero m (w j₀.1) then
          charInd (2 ^ m) (k * Z j₀) / |(k : ℝ)| ^ α
        else 0) ⊆ Set.range mulB := by
    intro k hk
    by_contra hnot
    have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ k * Z j₀ := by
      by_contra hndvd
      exact hk (by simp [charInd_of_not_dvd hndvd])
    rcases (two_pow_dvd_mul_two_pow_mul_iff (hz j₀)).mp hdvd with ⟨t, ht⟩
    exact hnot ⟨t, by dsimp only [mulB]; rw [ht, mul_comm]⟩
  have hcase1_eq :
      (∑' k : ℤ,
        if k ≠ 0 ∧ k ∉ truncCoordBoxNonzero m (w j₀.1) then
          charInd (2 ^ m) (k * Z j₀) / |(k : ℝ)| ^ α
        else 0) =
        (2 * (riemannZeta α).re) / (2 : ℝ) ^ (α * ((m - w j₀.1 : ℕ) : ℝ)) := by
    rw [← hmulB_inj.tsum_eq hsupp1]
    have hcongr :
        (fun t : ℤ ↦
          if mulB t ≠ 0 ∧ mulB t ∉ truncCoordBoxNonzero m (w j₀.1) then
            charInd (2 ^ m) (mulB t * Z j₀) / |(mulB t : ℝ)| ^ α
          else 0) =
          fun t : ℤ ↦
            ((2 : ℝ) ^ (α * ((m - w j₀.1 : ℕ) : ℝ)))⁻¹ *
              (if t ≠ 0 then |(t : ℝ)| ^ (-α) else 0) := by
      ext t
      by_cases ht : t = 0
      · simp [mulB, ht]
      · have hm0 : mulB t ≠ 0 := mul_ne_zero ht (by positivity)
        have hnot_mem : mulB t ∉ truncCoordBoxNonzero m (w j₀.1) := by
          rw [mem_truncCoordBoxNonzero_iff_abs, not_and, not_lt]
          intro _
          dsimp only [mulB]
          rw [abs_mul, show |(B : ℤ)| = (B : ℤ) from abs_of_nonneg (Nat.cast_nonneg B)]
          have ht1 : 1 ≤ |t| := Int.one_le_abs ht
          calc (B : ℤ) = 1 * (B : ℤ) := (one_mul _).symm
            _ ≤ |t| * (B : ℤ) := by gcongr
        have hdvd : ((2 ^ m : ℕ) : ℤ) ∣ mulB t * Z j₀ := by
          rw [two_pow_dvd_mul_two_pow_mul_iff (hz j₀)]
          exact ⟨t, mul_comm _ _⟩
        have hBpow : (B : ℝ) ^ α = (2 : ℝ) ^ (α * ((m - w j₀.1 : ℕ) : ℝ)) := by
          simp only [B, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (m - w j₀.1),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        simp only [hm0, hnot_mem, not_false_eq_true, and_self, ↓reduceIte, charInd_of_dvd hdvd,
          ht, ne_eq, div_eq_mul_inv, one_mul, mulB, Int.cast_mul, Int.cast_natCast, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ)),
          Real.mul_rpow (abs_nonneg _) (by positivity : (0 : ℝ) ≤ (B : ℝ)), mul_inv_rev,
          ← Real.rpow_neg (abs_nonneg (t : ℝ)), hBpow]
    rw [hcongr, tsum_mul_left, (hasSum_int_nonzero_rpow_neg hα).tsum_eq, ← div_eq_inv_mul]
  rw [hreidx, hcase1_eq]
  simp only [Finset.card_singleton, pow_one, Finset.sup_singleton]
  gcongr
  linarith

private noncomputable def tailBound {d : ℕ} (m : ℕ) (α : ℝ) (w : ℕ → ℕ) (Z : Fin d → ℤ)
    (u : Finset (Fin d)) (i : u) (ℓ : u → ℤ) : ℝ :=
  if (∀ j : u, ℓ j ≠ 0) ∧ (2 ^ (m - w i.1.1) : ℤ) ≤ |ℓ i| then
    charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α
  else 0

private lemma tailBound_nonneg {d : ℕ} (m : ℕ) (α : ℝ) (w : ℕ → ℕ) (Z : Fin d → ℤ)
    (u : Finset (Fin d)) (i : u) (ℓ : u → ℤ) : 0 ≤ tailBound m α w Z u i ℓ := by
  dsimp only [tailBound]
  split_ifs
  · exact div_nonneg (charInd_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  · exact le_rfl

private lemma tailBound_summable {d : ℕ} (m : ℕ) {α : ℝ} (hα : 1 < α) (w : ℕ → ℕ)
    (Z : Fin d → ℤ) (u : Finset (Fin d)) (i : u) : Summable (tailBound m α w Z u i) := by
  refine Summable.of_nonneg_of_le (tailBound_nonneg m α w Z u i) (fun ℓ ↦ ?_)
    (summable_proj_rpow_neg u hα)
  by_cases hc : (∀ j : u, ℓ j ≠ 0) ∧ (2 ^ (m - w i.1.1) : ℤ) ≤ |ℓ i|
  · have h1 : tailBound m α w Z u i ℓ =
        charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α :=
      ite_eq_left_iff.mpr fun h ↦ absurd hc h
    have h2 : (if ∀ j : u, ℓ j ≠ 0 then 1 / ∏ j : u, |(ℓ j : ℝ)| ^ α else 0) =
        1 / ∏ j : u, |(ℓ j : ℝ)| ^ α :=
      ite_eq_left_iff.mpr fun h ↦ absurd hc.1 h
    rw [h1, h2, div_eq_mul_inv, one_div]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Finset.prod_nonneg fun _ _ ↦ by positivity))
      (charInd_le_one _ _)
  · have h1 : tailBound m α w Z u i ℓ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hc
    rw [h1]
    by_cases hnz : ∀ j : u, ℓ j ≠ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnz h]
      exact div_nonneg zero_le_one (Finset.prod_nonneg fun _ _ ↦ by positivity)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz]

private def coordSplitEquiv {d : ℕ} (u : Finset (Fin d)) (i : u) :
    ℤ × (u.erase i.1 → ℤ) ≃ (u → ℤ) where
  toFun p j :=
    if hj : j = i then p.1
    else p.2 ⟨j.1, Finset.mem_erase.mpr ⟨fun h ↦ hj (Subtype.ext h), j.2⟩⟩
  invFun ℓ := (ℓ i, fun j ↦ ℓ ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
  left_inv p := Prod.ext (by simp) (by
    funext ⟨j, hj⟩
    have hne : (⟨j, Finset.mem_of_mem_erase hj⟩ : u) ≠ i := fun heq ↦
      (Finset.mem_erase.mp hj).1 (congrArg Subtype.val heq)
    simp [hne])
  right_inv ℓ := by
    funext ⟨j, hj⟩
    by_cases hji : (⟨j, hj⟩ : u) = i
    · subst hji; simp
    · simp [hji]

private lemma prop_trunc_error_bound_i {d : ℕ} (m : ℕ) {α : ℝ} (hα : 1 < α)
    (w : ℕ → ℕ) {z : Fin d → ℤ} (hz : ∀ j : Fin d, Odd (z j))
    (u : Finset (Fin d)) (hu_ne : u.Nonempty) (i : u) :
    (∑' ℓ : u → ℤ, tailBound m α w (fun j ↦ (2 ^ w j.1 : ℤ) * z j) u i ℓ) ≤
      (2 * (riemannZeta α).re) ^ u.card / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ)) := by
  let Z : Fin d → ℤ := fun j ↦ (2 ^ w j.1 : ℤ) * z j
  let u' : Finset (Fin d) := u.erase i.1
  let splitEq : ℤ × (u' → ℤ) ≃ (u → ℤ) := coordSplitEquiv u i
  have hprod_eq (k : ℤ) (ℓ' : u' → ℤ) :
      (∏ j : u, |(splitEq (k, ℓ') j : ℝ)| ^ α) =
        |(k : ℝ)| ^ α * ∏ j : u', |(ℓ' j : ℝ)| ^ α := by
    rw [← Finset.mul_prod_erase (Finset.univ : Finset u)
      (fun j : u ↦ |(splitEq (k, ℓ') j : ℝ)| ^ α) (Finset.mem_univ i)]
    congr 1
    · simp [splitEq, coordSplitEquiv]
    · refine Finset.prod_bij (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨?_, j.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro hj; exact (Finset.mem_erase.mp (by assumption)).1 (Subtype.ext hj)
      · intro j₁ _ j₂ _ h; exact Subtype.ext (congrArg (Subtype.val : u' → Fin d) h)
      · intro j' _
        have hne : (⟨j'.1, Finset.mem_of_mem_erase j'.2⟩ : u) ≠ i := fun h ↦
          (Finset.mem_erase.mp j'.2).1 (congrArg Subtype.val h)
        exact ⟨⟨j'.1, Finset.mem_of_mem_erase j'.2⟩,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, by ext; rfl⟩
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [splitEq, coordSplitEquiv, hne]
  have hsum_eq (k : ℤ) (ℓ' : u' → ℤ) :
      (∑ j : u, splitEq (k, ℓ') j * Z j.1) = k * Z i.1 + ∑ j : u', ℓ' j * Z j.1 := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset u)
      (fun j : u ↦ splitEq (k, ℓ') j * Z j.1) (Finset.mem_univ i)]
    congr 1
    · simp [splitEq, coordSplitEquiv]
    · refine Finset.sum_bij (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨?_, j.2⟩⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro hj; exact (Finset.mem_erase.mp (by assumption)).1 (Subtype.ext hj)
      · intro j₁ _ j₂ _ h; exact Subtype.ext (congrArg (Subtype.val : u' → Fin d) h)
      · intro j' _
        have hne : (⟨j'.1, Finset.mem_of_mem_erase j'.2⟩ : u) ≠ i := fun h ↦
          (Finset.mem_erase.mp j'.2).1 (congrArg Subtype.val h)
        exact ⟨⟨j'.1, Finset.mem_of_mem_erase j'.2⟩,
          Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, by ext; rfl⟩
      · intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [splitEq, coordSplitEquiv, hne]
  have hnz_eq (k : ℤ) (ℓ' : u' → ℤ) :
      ((∀ j : u, splitEq (k, ℓ') j ≠ 0) ∧ (2 ^ (m - w i.1.1) : ℤ) ≤ |splitEq (k, ℓ') i|) ↔
        ((2 ^ (m - w i.1.1) : ℤ) ≤ |k|) ∧ (∀ j : u', ℓ' j ≠ 0) := by
    have hk_ge : (2 ^ (m - w i.1.1) : ℤ) ≤ |k| → k ≠ 0 := by
      have h2 : (1 : ℤ) ≤ (2 ^ (m - w i.1.1) : ℤ) := by
        exact_mod_cast Nat.one_le_two_pow (n := m - w i.1.1)
      intro hle hk0
      rw [hk0, abs_zero] at hle
      linarith
    constructor
    · rintro ⟨hnz, hle⟩
      refine ⟨by simpa [splitEq, coordSplitEquiv] using hle, fun j ↦ ?_⟩
      have hne : (⟨j.1, Finset.mem_of_mem_erase j.2⟩ : u) ≠ i := fun heq ↦
        (Finset.mem_erase.mp j.2).1 (congrArg Subtype.val heq)
      simpa [splitEq, coordSplitEquiv, hne] using hnz ⟨j.1, Finset.mem_of_mem_erase j.2⟩
    · rintro ⟨hle, hnz'⟩
      refine ⟨fun j ↦ ?_, by simpa [splitEq, coordSplitEquiv] using hle⟩
      by_cases hji : j = i
      · subst hji; simpa [splitEq, coordSplitEquiv] using hk_ge hle
      · simpa [splitEq, coordSplitEquiv, hji] using
          hnz' ⟨j.1, Finset.mem_erase.mpr ⟨fun h ↦ hji (Subtype.ext h), j.2⟩⟩
  let tail1D : (u' → ℤ) → ℤ → ℝ := fun ℓ' k ↦
    if (2 ^ (m - w i.1.1) : ℤ) ≤ |k| then
      charInd (2 ^ m) (k * Z i.1 + ∑ j : u', ℓ' j * Z j.1) / |(k : ℝ)| ^ α
    else 0
  let outer : (u' → ℤ) → ℝ := fun ℓ' ↦
    if ∀ j : u', ℓ' j ≠ 0 then 1 / ∏ j : u', |(ℓ' j : ℝ)| ^ α else 0
  have hpoint (ℓ' : u' → ℤ) (k : ℤ) :
      tailBound m α w Z u i (splitEq (k, ℓ')) = outer ℓ' * tail1D ℓ' k := by
    dsimp only [tailBound, outer, tail1D]
    have heqc := hnz_eq k ℓ'
    by_cases h1 : (2 ^ (m - w i.1.1) : ℤ) ≤ |k| <;> by_cases h2 : ∀ j : u', ℓ' j ≠ 0
    · have hc := heqc.mpr ⟨h1, h2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
        ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd h1 h, hsum_eq, hprod_eq]
      ring
    · have hnc : ¬ ((∀ j : u, splitEq (k, ℓ') j ≠ 0) ∧
          (2 ^ (m - w i.1.1) : ℤ) ≤ |splitEq (k, ℓ') i|) := fun h ↦ h2 (heqc.mp h).2
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]
    · have hnc : ¬ ((∀ j : u, splitEq (k, ℓ') j ≠ 0) ∧
          (2 ^ (m - w i.1.1) : ℤ) ≤ |splitEq (k, ℓ') i|) := fun h ↦ h1 (heqc.mp h).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
        ite_eq_right_iff.mpr fun h ↦ absurd h h1, mul_zero]
    · have hnc : ¬ ((∀ j : u, splitEq (k, ℓ') j ≠ 0) ∧
          (2 ^ (m - w i.1.1) : ℤ) ≤ |splitEq (k, ℓ') i|) := fun h ↦ h1 (heqc.mp h).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc,
        ite_eq_right_iff.mpr fun h ↦ absurd h h2, zero_mul]
  let e' : (u' → ℤ) × ℤ ≃ (u → ℤ) := (Equiv.prodComm (u' → ℤ) ℤ).trans splitEq
  have hcomm_sum : Summable (fun p : (u' → ℤ) × ℤ ↦ outer p.1 * tail1D p.1 p.2) :=
    ((e'.summable_iff (f := tailBound m α w Z u i)).mpr
      (tailBound_summable m hα w Z u i)).congr fun ⟨ℓ', k⟩ ↦ hpoint ℓ' k
  have hreidx_split :
      (∑' ℓ : u → ℤ, tailBound m α w Z u i ℓ) =
        ∑' p : (u' → ℤ) × ℤ, outer p.1 * tail1D p.1 p.2 := by
    rw [← e'.tsum_eq]
    exact tsum_congr fun ⟨ℓ', k⟩ ↦ hpoint ℓ' k
  have hinner_le (ℓ' : u' → ℤ) :
      (∑' k : ℤ, outer ℓ' * tail1D ℓ' k) ≤
        outer ℓ' * (2 * (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ))) := by
    rw [tsum_mul_left]
    have houter_nn : 0 ≤ outer ℓ' := by dsimp only [outer]; split_ifs <;> positivity
    refine mul_le_mul_of_nonneg_left ?_ houter_nn
    exact tsum_int_tail_charInd_le (hz i.1) (∑ j : u', ℓ' j * Z j.1) hα
  have hu'_card : u'.card = u.card - 1 := Finset.card_erase_of_mem i.2
  have hprod_le :
      (∑' ℓ' : u' → ℤ,
          outer ℓ' * (2 * (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ)))) =
        (2 * (riemannZeta α).re) ^ u.card / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ)) := by
    rw [tsum_mul_right, tsum_proj_rpow_neg u' hα, hu'_card]
    have hpow : (2 * (riemannZeta α).re) ^ (u.card - 1) * (2 * (riemannZeta α).re) =
        (2 * (riemannZeta α).re) ^ u.card := by
      have hcard1 : 1 ≤ u.card := hu_ne.card_pos
      conv_rhs => rw [← Nat.sub_add_cancel hcard1, pow_succ]
    rw [mul_div_assoc', hpow]
  calc ∑' ℓ : u → ℤ, tailBound m α w Z u i ℓ
      = ∑' ℓ' : u' → ℤ, ∑' k : ℤ, outer ℓ' * tail1D ℓ' k := by
          rw [hreidx_split, hcomm_sum.tsum_prod]
    _ ≤ ∑' ℓ' : u' → ℤ,
          outer ℓ' * (2 * (riemannZeta α).re / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ))) :=
        hcomm_sum.prod.tsum_le_tsum hinner_le ((summable_proj_rpow_neg u' hα).mul_right _)
    _ = (2 * (riemannZeta α).re) ^ u.card / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ)) := hprod_le

private lemma prop_trunc_error_card_gt_one {d : ℕ} (m : ℕ) {α : ℝ} (hα : 1 < α)
    (w : ℕ → ℕ) {z : Fin d → ℤ} (hz : ∀ j : Fin d, Odd (z j))
    (u : Finset (Fin d)) (hu_ne : u.Nonempty) :
    (∑' ℓ : u → ℤ,
      if (∀ j : u, ℓ j ≠ 0) ∧ ℓ ∉ truncProjBoxNonzero m w u then
        charInd (2 ^ m) (∑ j : u, ℓ j * ((2 ^ w j.1.1 : ℤ) * z j.1)) /
          ∏ j : u, |(ℓ j : ℝ)| ^ α
      else 0) ≤
      (4 * (riemannZeta α).re) ^ u.card /
        (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
  let Z : Fin d → ℤ := fun j ↦ (2 ^ w j.1 : ℤ) * z j
  let term : (u → ℤ) → ℝ := fun ℓ ↦
    if (∀ j : u, ℓ j ≠ 0) ∧ ℓ ∉ truncProjBoxNonzero m w u then
      charInd (2 ^ m) (∑ j : u, ℓ j * Z j.1) / ∏ j : u, |(ℓ j : ℝ)| ^ α
    else 0
  have hzeta_pos : 0 < (riemannZeta α).re := riemannZeta_re_pos_of_one_lt hα
  have hterm_nn : ∀ ℓ : u → ℤ, 0 ≤ term ℓ := fun ℓ ↦ by
    dsimp only [term]
    split_ifs
    · exact div_nonneg (charInd_nonneg _ _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    · exact le_rfl
  have hpt_le : ∀ ℓ : u → ℤ, term ℓ ≤ ∑ i : u, tailBound m α w Z u i ℓ := by
    intro ℓ
    by_cases hc : (∀ j : u, ℓ j ≠ 0) ∧ ℓ ∉ truncProjBoxNonzero m w u
    · have hex : ∃ i : u, (2 ^ (m - w i.1.1) : ℤ) ≤ |ℓ i| := by
        by_contra! hlt
        apply hc.2
        rw [mem_truncProjBoxNonzero]
        exact fun j ↦ mem_truncCoordBoxNonzero_iff_abs.mpr ⟨hc.1 j, hlt j⟩
      rcases hex with ⟨i₀, hi₀⟩
      have hbi : term ℓ = tailBound m α w Z u i₀ ℓ := by simp [term, tailBound, hc, hi₀]
      rw [hbi]
      exact Finset.single_le_sum (f := fun i : u ↦ tailBound m α w Z u i ℓ)
        (fun i _ ↦ tailBound_nonneg m α w Z u i ℓ) (Finset.mem_univ i₀)
    · simp only [term, hc, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ ↦ tailBound_nonneg m α w Z u i ℓ
  have hterm_sum : Summable term :=
    Summable.of_nonneg_of_le hterm_nn hpt_le
      (summable_sum fun i _ ↦ tailBound_summable m hα w Z u i)
  have htsum_le : (∑' ℓ : u → ℤ, term ℓ) ≤ ∑ i : u, ∑' ℓ : u → ℤ, tailBound m α w Z u i ℓ := by
    calc ∑' ℓ : u → ℤ, term ℓ
        ≤ ∑' ℓ : u → ℤ, ∑ i : u, tailBound m α w Z u i ℓ :=
          hterm_sum.tsum_le_tsum hpt_le (summable_sum fun i _ ↦ tailBound_summable m hα w Z u i)
      _ = ∑ i : u, ∑' ℓ : u → ℤ, tailBound m α w Z u i ℓ :=
          Summable.tsum_finsetSum fun i _ ↦ tailBound_summable m hα w Z u i
  have hcard_le : (u.card : ℝ) ≤ (2 : ℝ) ^ u.card :=
    mod_cast (Nat.lt_two_pow_self (n := u.card)).le
  calc ∑' ℓ : u → ℤ, term ℓ
      ≤ ∑ i : u, ∑' ℓ : u → ℤ, tailBound m α w Z u i ℓ := htsum_le
    _ ≤ ∑ i : u, (2 * (riemannZeta α).re) ^ u.card / (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ prop_trunc_error_bound_i m hα w hz u hu_ne i
    _ ≤ ∑ _i : u,
          (2 * (riemannZeta α).re) ^ u.card /
            (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hwi : w i.1.1 ≤ u.sup (fun j ↦ w j.1) :=
          Finset.le_sup (f := fun j ↦ w j.1) i.2
        have hsub : m - u.sup (fun j ↦ w j.1) ≤ m - w i.1.1 := Nat.sub_le_sub_left hwi m
        have hexp : α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ) ≤
            α * ((m - w i.1.1 : ℕ) : ℝ) := by
          gcongr
        have hpow : (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (α * ((m - w i.1.1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = (u.card : ℝ) * (2 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_div_assoc']
    _ ≤ (2 : ℝ) ^ u.card * (2 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
        gcongr
    _ = (4 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
        rw [← mul_pow]; ring

/-- **Proposition 1**: truncation error bound for
`e_{N, d, α, γ}(z) - T_{α, γ}(N, z, w)` when `N = 2 ^ m`, `1 < α`, `γ > 0`, and all `z_j`
are odd. -/
theorem prop_trunc_error (d m : ℕ) {α : ℝ} (hα : 1 < α) {γ : ℕ → ℝ} (hγ : ∀ j, 0 < γ j)
    (w : ℕ → ℕ) {z : Fin d → ℤ} (hz : ∀ j : Fin d, Odd (z j)) :
    worstCaseError (2 ^ m) d α γ (fun j ↦ (2 ^ w j.1 : ℤ) * z j) -
        truncQualityTAlpha (2 ^ m) d m α γ w (fun j ↦ (2 ^ w j.1 : ℤ) * z j) ≤
      ∑ u ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅,
        productWeight γ u * (4 * (riemannZeta α).re) ^ u.card /
          (2 : ℝ) ^ (α * ((m - u.sup (fun j ↦ w j.1) : ℕ) : ℝ)) := by
  rw [tsum_worstCaseError_proj_eq (2 ^ m) m hα hγ w (fun j ↦ (2 ^ w j.1 : ℤ) * z j)]
  refine Finset.sum_le_sum fun u hu ↦ ?_
  have hγu_pos : 0 < productWeight γ u := productWeight_pos hγ u
  have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hu)
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hγu_pos.le
  rcases eq_or_ne u.card 1 with hcard1 | _
  · rcases Finset.card_eq_one.mp hcard1 with ⟨j₀, rfl⟩
    exact prop_trunc_error_card_one m hα w hz j₀
  · exact prop_trunc_error_card_gt_one m hα w hz u hu_ne

end Papers.arxiv_2211_12237
