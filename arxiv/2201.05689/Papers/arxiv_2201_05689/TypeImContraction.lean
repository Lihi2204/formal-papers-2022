module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "New
   fixed point theorems for (\phi, F)-contraction on rectangular b-metric spaces",
   arXiv:2201.05689 (v1), https://arxiv.org/abs/2201.05689. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05689.Defs

import Mathlib.Tactic

/-!
# Fixed-Point Theorem for Type $(\Im)$ $(\phi, F)$-Contractions

This module formalizes Theorem 3.5 of Mohamed Rossafi and Abdelkarim Kari, *New fixed point
theorems for $(\phi, F)$-contraction on rectangular $b$-metric spaces* (`arXiv:2201.05689v1`),
together with the shared $s > 1$ and $s = 1$ contraction engines reused by Corollary 3.6,
Kannan-type, Reich-type, and linear contractions in `KannanReich.lean`, under standard Lean axioms:

1. **Shared contraction principles**: `sq_mul_dist_apply_lt_brecImMax_of_mono`,
   `eq_of_sq_mul_lt_brecImMax`, `existsUnique_fixedPt_of_sq_mul_lt_brecImMax` (for $s > 1$),
   `existsUnique_fixedPt_one_of_pos_orbit` (orbit-reduction principle at $s = 1$), and
   `tendsto_dist_of_convergesTo_one` (direct convergence $d(x_n, y) \to d(z, y)$ for $z \ne y$ along
   injective asymptotically regular convergent sequences in $1$-rectangular metric spaces).
2. **Theorem 3.5 ($s > 1$)**: `IsBRecImContractionWith.existsUnique_fixedPt`,
   `IsBRecImContraction.existsUnique_fixedPt`, `IsBRecImContraction.fixedPoint`, and
   `IsBRecImContraction.tendsto_iterate`. The strict inequality $1 < s$ (from Definition 3.1) is
   sharp for Theorem 3.5, as witnessed by `erratum_theorem35_one_counterexample` in `Errata.lean`.

## Main declarations

- `Papers.arxiv_2201_05689.sq_mul_dist_apply_lt_brecImMax_of_mono`,
  `Papers.arxiv_2201_05689.eq_of_sq_mul_lt_brecImMax`,
  `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_sq_mul_lt_brecImMax`,
  `Papers.arxiv_2201_05689.existsUnique_fixedPt_one_of_pos_orbit`,
  `Papers.arxiv_2201_05689.tendsto_dist_of_convergesTo_one`.
- `Papers.arxiv_2201_05689.IsBRecImContractionWith.existsUnique_fixedPt`,
  `Papers.arxiv_2201_05689.IsBRecImContraction.existsUnique_fixedPt`,
  `Papers.arxiv_2201_05689.IsBRecImContraction.fixedPoint`,
  `Papers.arxiv_2201_05689.IsBRecImContraction.isFixedPt_fixedPoint`,
  `Papers.arxiv_2201_05689.IsBRecImContraction.eq_fixedPoint_of_isFixedPt`,
  `Papers.arxiv_2201_05689.IsBRecImContraction.tendsto_iterate`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Section 3:
  - Theorem 3.5 (`lines 639–866`, ):
    `Papers.arxiv_2201_05689.IsBRecImContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecImContraction.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecImContraction.fixedPoint`,
    `Papers.arxiv_2201_05689.IsBRecImContraction.tendsto_iterate`.

## Formalization Notes

See `README.md#formalization-notes` (Theorem 3.5 requires the standing parameter $s > 1$ of
Definition 3.1 and fails at $s = 1$).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function RectangularBMetric Set
open scoped Topology

/-! ### Shared Contraction Principles for $s > 1$ and $s = 1$ -/

section CommonEngine

variable {X : Type*} {s : ℝ} {d : X → X → ℝ} {F φ : ℝ → ℝ} {T : X → X}

/-- Strict monotonicity of $F$ on $(0, \infty)$ and positivity of $\phi \in \Phi$ convert the
functional inequality $F(s^2 d(Tx, Ty)) + \phi(d(x, y)) \le F(M(x, y))$ into the strict distance
bound $s^2 d(Tx, Ty) < M(x, y)$ whenever $d(Tx, Ty) > 0$. -/
theorem sq_mul_dist_apply_lt_brecImMax_of_mono (hd : IsRectangularBMetric s d)
    (hmono : StrictMonoOn F (Ioi 0)) (hφ : IsPhiControl φ)
    (hT : ∀ x y : X, 0 < d (T x) (T y) →
      F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F (brecImMax d T x y)) :
    ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y := by
  intro x y hpos
  have hxy : x ≠ y := by
    rintro rfl
    rw [hd.self] at hpos
    exact lt_irrefl _ hpos
  have hlhs_pos : 0 < s ^ 2 * d (T x) (T y) := mul_pos (sq_pos_of_pos hd.pos) hpos
  have hrhs_pos : 0 < brecImMax d T x y := brecImMax_pos_of_apply_pos hd hpos
  have hF_lt : F (s ^ 2 * d (T x) (T y)) < F (brecImMax d T x y) := by
    linarith [hT x y hpos, hφ.pos (hd.pos_of_ne hxy)]
  exact (hmono.lt_iff_lt hlhs_pos hrhs_pos).mp hF_lt

private lemma dist_apply_le_sq_inv_mul_brecImMax (hd : IsRectangularBMetric s d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x y : X) : d (T x) (T y) ≤ s⁻¹ ^ 2 * brecImMax d T x y := by
  rcases eq_or_lt_of_le (hd.nonneg (T x) (T y)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) 2) (brecImMax_nonneg hd T x y)
  · have hlt := (hcontr x y hpos).le
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hd.pos), mul_comm]
    exact hlt

/-- Fixed points of any mapping satisfying $d(Tx, Ty) > 0 \implies s^2 d(Tx, Ty) < M(x, y)$ on a
$b$-rectangular metric space $(X, d)$ (for any $s \ge 1$) are unique. -/
theorem eq_of_sq_mul_lt_brecImMax (hd : IsRectangularBMetric s d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    {z u : X} (hz : IsFixedPt T z) (hu : IsFixedPt T u) : z = u := by
  by_contra hne
  have hpos : 0 < d (T z) (T u) := by
    rw [hz.eq, hu.eq]
    exact hd.pos_of_ne hne
  have hlt := hcontr z u hpos
  rw [brecImMax_of_isFixedPt hd hz hu, hz.eq, hu.eq] at hlt
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hd.one_le
  have hle : d z u ≤ s ^ 2 * d z u := le_mul_of_one_le_left (hd.pos_of_ne hne).le hs2
  linarith

/-- Along a Picard orbit, `brecImMax d T (T^[n] x₀) (T^[n + 1] x₀)` collapses to the maximum of two
consecutive step distances. -/
lemma brecImMax_succ (hd : IsRectangularBMetric s d) (T : X → X) (x₀ : X) (n : ℕ) :
    brecImMax d T (T^[n] x₀) (T^[n + 1] x₀) =
      max (d (T^[n] x₀) (T^[n + 1] x₀)) (d (T^[n + 1] x₀) (T^[n + 2] x₀)) := by
  rw [brecImMax_apply, ← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀,
    hd.self]
  have hnn : 0 ≤ d (T^[n + 1] x₀) (T^[n + 2] x₀) := hd.nonneg _ _
  rw [max_eq_left hnn, ← max_assoc, max_self]

private lemma step_strict_dec_of_sq_mul_lt (hd : IsRectangularBMetric s d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) (hstep_pos : ∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) (n : ℕ) :
    d (T^[n + 1] x₀) (T^[n + 2] x₀) < d (T^[n] x₀) (T^[n + 1] x₀) := by
  have hpos' : 0 < d (T (T^[n] x₀)) (T (T^[n + 1] x₀)) := by
    rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀]
    exact hstep_pos (n + 1)
  have hlt := hcontr (T^[n] x₀) (T^[n + 1] x₀) hpos'
  rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀,
    brecImMax_succ hd T x₀ n] at hlt
  have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hd.one_le
  have hle : d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ s ^ 2 * d (T^[n + 1] x₀) (T^[n + 2] x₀) :=
    le_mul_of_one_le_left (hstep_pos (n + 1)).le hs2
  have hlt_max := hle.trans_lt hlt
  rcases max_cases (d (T^[n] x₀) (T^[n + 1] x₀)) (d (T^[n + 1] x₀) (T^[n + 2] x₀)) with
    ⟨h, _⟩ | ⟨h, _⟩
  · rwa [h] at hlt_max
  · exact absurd h (ne_of_gt hlt_max)

private lemma iterate_injective_of_sq_mul_lt (hd : IsRectangularBMetric s d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) (hstep_pos : ∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) :
    Function.Injective (fun n ↦ T^[n] x₀) := by
  have hstep_dec := step_strict_dec_of_sq_mul_lt hd hcontr x₀ hstep_pos
  have hstep_strict : ∀ {p q : ℕ}, p < q →
      d (T^[q] x₀) (T^[q + 1] x₀) < d (T^[p] x₀) (T^[p + 1] x₀) := by
    intro p q hpq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    induction k with
    | zero => simpa using hstep_dec p
    | succ m ih =>
      have h1 : d (T^[p + (m + 1) + 1] x₀) (T^[p + (m + 1) + 2] x₀) <
          d (T^[p + m + 1] x₀) (T^[p + m + 2] x₀) := by
        simpa only [Nat.add_assoc] using hstep_dec (p + m + 1)
      exact h1.trans (ih (by omega))
  intro m n hmn
  dsimp only at hmn
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso
    have h1 := hstep_strict hlt
    have h2 : T^[m + 1] x₀ = T^[n + 1] x₀ := by
      rw [iterate_succ_apply' T m x₀, iterate_succ_apply' T n x₀, hmn]
    rw [hmn, h2] at h1
    exact lt_irrefl _ h1
  · rfl
  · exfalso
    have h1 := hstep_strict hgt
    have h2 : T^[m + 1] x₀ = T^[n + 1] x₀ := by
      rw [iterate_succ_apply' T m x₀, iterate_succ_apply' T n x₀, hmn]
    rw [hmn, h2] at h1
    exact lt_irrefl _ h1

private lemma iterate_succ_dist_le_sq_inv (hd : IsRectangularBMetric s d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) (n : ℕ) :
    d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ s⁻¹ ^ 2 * d (T^[n] x₀) (T^[n + 1] x₀) := by
  rcases eq_or_lt_of_le (hd.nonneg (T^[n + 1] x₀) (T^[n + 2] x₀)) with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) 2) (hd.nonneg _ _)
  · have hpos' : 0 < d (T (T^[n] x₀)) (T (T^[n + 1] x₀)) := by
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀]
      exact hpos
    have hlt := hcontr (T^[n] x₀) (T^[n + 1] x₀) hpos'
    rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀,
      brecImMax_succ hd T x₀ n] at hlt
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hd.one_le
    have hle : d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ s ^ 2 * d (T^[n + 1] x₀) (T^[n + 2] x₀) :=
      le_mul_of_one_le_left hpos.le hs2
    have hlt_max := hle.trans_lt hlt
    have hmax_eq : max (d (T^[n] x₀) (T^[n + 1] x₀)) (d (T^[n + 1] x₀) (T^[n + 2] x₀)) =
        d (T^[n] x₀) (T^[n + 1] x₀) := by
      rcases max_cases (d (T^[n] x₀) (T^[n + 1] x₀)) (d (T^[n + 1] x₀) (T^[n + 2] x₀)) with
        ⟨h, _⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (ne_of_gt hlt_max)
    rw [hmax_eq] at hlt
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hd.pos), mul_comm]
    exact hlt.le

private lemma iterate_succ_dist_le_pow_of_sq_mul_lt (hd : IsRectangularBMetric s d) (hs : 1 < s)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) (n : ℕ) :
    d (T^[n] x₀) (T^[n + 1] x₀) ≤ s⁻¹ ^ n * d x₀ (T x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hinv_le : s⁻¹ ^ 2 ≤ s⁻¹ := by
      have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hd.s_nonneg
      have h1 : s⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hs).le
      nlinarith
    have h1 := iterate_succ_dist_le_sq_inv hd hcontr x₀ k
    have h2 : s⁻¹ ^ 2 * d (T^[k] x₀) (T^[k + 1] x₀) ≤ s⁻¹ * d (T^[k] x₀) (T^[k + 1] x₀) :=
      mul_le_mul_of_nonneg_right hinv_le (hd.nonneg _ _)
    calc
      d (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ s⁻¹ * d (T^[k] x₀) (T^[k + 1] x₀) := h1.trans h2
      _ ≤ s⁻¹ * (s⁻¹ ^ k * d x₀ (T x₀)) :=
        mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hd.s_nonneg)
      _ = s⁻¹ ^ (k + 1) * d x₀ (T x₀) := by rw [pow_succ', mul_assoc]

private lemma iterate_add_two_dist_le_pow_of_sq_mul_lt (hd : IsRectangularBMetric s d) (hs : 1 < s)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) (n : ℕ) :
    d (T^[n] x₀) (T^[n + 2] x₀) ≤ s⁻¹ ^ n * max (d x₀ (T^[2] x₀)) (d x₀ (T x₀)) := by
  let m : ℕ → ℝ := fun k ↦ max (d (T^[k] x₀) (T^[k + 2] x₀)) (d (T^[k] x₀) (T^[k + 1] x₀))
  have hm_step : ∀ k : ℕ, m (k + 1) ≤ s⁻¹ ^ 2 * m k := by
    intro k
    have ha : d (T^[k + 1] x₀) (T^[k + 3] x₀) ≤ s⁻¹ ^ 2 * m k := by
      have hdist := dist_apply_le_sq_inv_mul_brecImMax hd hcontr (T^[k] x₀) (T^[k + 2] x₀)
      rw [← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 2) x₀] at hdist
      have hmax_le : brecImMax d T (T^[k] x₀) (T^[k + 2] x₀) ≤ m k := by
        rw [brecImMax_apply, ← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 2) x₀,
          hd.symm (T^[k + 2] x₀) (T^[k + 1] x₀)]
        have hs2 : s⁻¹ ^ 2 ≤ 1 := by
          have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hd.s_nonneg
          have h1 : s⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hs).le
          nlinarith
        have hb1 : d (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ d (T^[k] x₀) (T^[k + 1] x₀) :=
          (iterate_succ_dist_le_sq_inv hd hcontr x₀ k).trans
            (mul_le_of_le_one_left (hd.nonneg _ _) hs2)
        have hb2 : d (T^[k + 2] x₀) (T^[k + 3] x₀) ≤ d (T^[k] x₀) (T^[k + 1] x₀) :=
          ((iterate_succ_dist_le_sq_inv hd hcontr x₀ (k + 1)).trans
            (mul_le_of_le_one_left (hd.nonneg _ _) hs2)).trans hb1
        exact max_le (le_max_left _ _)
          (max_le (le_max_right _ _) (max_le (hb2.trans (le_max_right _ _))
            (hb1.trans (le_max_right _ _))))
      exact hdist.trans
        (mul_le_mul_of_nonneg_left hmax_le (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) 2))
    have hb : d (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ s⁻¹ ^ 2 * m k :=
      (iterate_succ_dist_le_sq_inv hd hcontr x₀ k).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _)
          (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) 2))
    exact max_le ha hb
  have hm_pow : ∀ k : ℕ, m k ≤ s⁻¹ ^ k * m 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ r ih =>
      have hinv_le : s⁻¹ ^ 2 ≤ s⁻¹ := by
        have h0 : 0 ≤ s⁻¹ := inv_nonneg.mpr hd.s_nonneg
        have h1 : s⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ hs).le
        nlinarith
      have hmk_nn : 0 ≤ m r := (hd.nonneg _ _).trans (le_max_left _ _)
      calc
        m (r + 1) ≤ s⁻¹ ^ 2 * m r := hm_step r
        _ ≤ s⁻¹ * m r := mul_le_mul_of_nonneg_right hinv_le hmk_nn
        _ ≤ s⁻¹ * (s⁻¹ ^ r * m 0) :=
          mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hd.s_nonneg)
        _ = s⁻¹ ^ (r + 1) * m 0 := by rw [pow_succ', mul_assoc]
  exact (le_max_left _ _).trans (hm_pow n)

private lemma iterate_gap_dist_bound_of_sq_mul_lt (hd : IsRectangularBMetric s d) (hs : 1 < s)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) (hstep_pos : ∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) :
    ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ,
      d (T^[n] x₀) (T^[n + r] x₀) ≤
        s⁻¹ ^ n * (max (d x₀ (T x₀)) (d x₀ (T^[2] x₀)) * (s * (s + 1) / (s - 1))) := by
  let M : ℝ := max (d x₀ (T x₀)) (d x₀ (T^[2] x₀))
  let C : ℝ := M * (s * (s + 1) / (s - 1))
  have hinj : Function.Injective (fun k ↦ T^[k] x₀) :=
    iterate_injective_of_sq_mul_lt hd hcontr x₀ hstep_pos
  have hs_pos : 0 < s := hd.pos
  have hs_sub : 0 < s - 1 := sub_pos.mpr hs
  have hM_nn : 0 ≤ M := le_max_of_le_left (hd.nonneg _ _)
  have hM_le_C : M ≤ C := by
    have h1 : 1 ≤ s * (s + 1) / (s - 1) := by
      rw [le_div_iff₀ hs_sub]
      nlinarith
    calc M = M * 1 := (mul_one M).symm
      _ ≤ M * (s * (s + 1) / (s - 1)) := mul_le_mul_of_nonneg_left h1 hM_nn
  have hkey : s * (s⁻¹ ^ 0 + s⁻¹ ^ 1) + s⁻¹ ^ 1 * (s * (s + 1) / (s - 1)) =
      s * (s + 1) / (s - 1) := by
    have hs0 : s ≠ 0 := hs_pos.ne'
    have hsub0 : s - 1 ≠ 0 := hs_sub.ne'
    field_simp [hs0, hsub0]
    ring
  have hstep_r : ∀ n r : ℕ, 1 ≤ r →
      d (T^[n] x₀) (T^[n + r] x₀) ≤ s⁻¹ ^ n * C := by
    intro n r hr
    induction r using Nat.strong_induction_on generalizing n with
    | ind r ih =>
      rcases lt_trichotomy r 2 with hr1 | rfl | hr3
      · have hr_eq : r = 1 := by omega
        subst hr_eq
        exact (iterate_succ_dist_le_pow_of_sq_mul_lt hd hs hcontr x₀ n).trans
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hM_le_C)
            (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) n))
      · have hmax_eq : max (d x₀ (T^[2] x₀)) (d x₀ (T x₀)) = M := max_comm _ _
        have h2 := iterate_add_two_dist_le_pow_of_sq_mul_lt hd hs hcontr x₀ n
        rw [hmax_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hM_le_C
          (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) n))
      · have hquad := hd.quadrilateral (x := T^[n] x₀) (y := T^[n + r] x₀)
          (u := T^[n + 1] x₀) (v := T^[n + 2] x₀)
          (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hinj.ne (by omega))
        have h1 : d (T^[n] x₀) (T^[n + 1] x₀) ≤ s⁻¹ ^ n * M :=
          (iterate_succ_dist_le_pow_of_sq_mul_lt hd hs hcontr x₀ n).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _)
              (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) n))
        have h2 : d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ s⁻¹ ^ (n + 1) * M :=
          (iterate_succ_dist_le_pow_of_sq_mul_lt hd hs hcontr x₀ (n + 1)).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _)
              (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) (n + 1)))
        have h3 : d (T^[n + 2] x₀) (T^[n + r] x₀) ≤ s⁻¹ ^ (n + 2) * C := by
          have hr2 : n + r = (n + 2) + (r - 2) := by omega
          rw [hr2]
          exact ih (r - 2) (by omega) (n + 2) (by omega)
        have hpow_add : ∀ k : ℕ, s⁻¹ ^ (n + k) = s⁻¹ ^ n * s⁻¹ ^ k := fun k ↦ pow_add _ n k
        calc
          d (T^[n] x₀) (T^[n + r] x₀)
            ≤ s * (d (T^[n] x₀) (T^[n + 1] x₀) + d (T^[n + 1] x₀) (T^[n + 2] x₀) +
                d (T^[n + 2] x₀) (T^[n + r] x₀)) := hquad
          _ ≤ s * (s⁻¹ ^ n * M + s⁻¹ ^ (n + 1) * M + s⁻¹ ^ (n + 2) * C) :=
            mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hd.s_nonneg
          _ = s⁻¹ ^ n * M * (s * (s⁻¹ ^ 0 + s⁻¹ ^ 1) + s⁻¹ ^ 1 * (s * (s + 1) / (s - 1))) := by
            simp only [C, hpow_add, pow_two]
            have hs0 : s ≠ 0 := hs_pos.ne'
            field_simp [hs0]
          _ = s⁻¹ ^ n * C := by
            rw [hkey]
            simp only [C, mul_assoc]
  exact fun r hr n ↦ hstep_r n r hr

private lemma isCauchySeq_iterate_of_sq_mul_lt (hd : IsRectangularBMetric s d) (hs : 1 < s)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (x₀ : X) : BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀) := by
  by_cases hzero : ∃ n₀ : ℕ, d (T^[n₀] x₀) (T^[n₀ + 1] x₀) = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    have hfix : T (T^[n₀] x₀) = T^[n₀] x₀ := by
      simpa only [iterate_succ_apply'] using (hd.eq_zero_iff.mp hn₀).symm
    have hconst : ∀ k : ℕ, T^[n₀ + k] x₀ = T^[n₀] x₀ := fun k ↦ by
      induction k with
      | zero => rfl
      | succ m ih =>
        rw [show n₀ + (m + 1) = (n₀ + m) + 1 by omega, iterate_succ_apply', ih, hfix]
    rw [BMetric.isCauchySeq_iff]
    intro ε hε
    refine ⟨n₀, fun m hm n hn ↦ ?_⟩
    have hm' : T^[m] x₀ = T^[n₀] x₀ := by
      simpa only [Nat.add_sub_of_le hm] using hconst (m - n₀)
    have hn' : T^[n] x₀ = T^[n₀] x₀ := by
      simpa only [Nat.add_sub_of_le hn] using hconst (n - n₀)
    rw [hm', hn', hd.self]
    exact hε
  · push Not at hzero
    have hstep_pos : ∀ n : ℕ, 0 < d (T^[n] x₀) (T^[n + 1] x₀) :=
      fun n ↦ lt_of_le_of_ne (hd.nonneg _ _) (Ne.symm (hzero n))
    let C : ℝ := max (d x₀ (T x₀)) (d x₀ (T^[2] x₀)) * (s * (s + 1) / (s - 1))
    have hbound : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, d (T^[n] x₀) (T^[n + r] x₀) ≤ s⁻¹ ^ n * C :=
      iterate_gap_dist_bound_of_sq_mul_lt hd hs hcontr x₀ hstep_pos
    have htend_geom : Tendsto (fun n : ℕ ↦ s⁻¹ ^ n * C) atTop (nhds 0) := by
      have hgeom : Tendsto (fun n : ℕ ↦ s⁻¹ ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hd.s_nonneg)
          (inv_lt_one_of_one_lt₀ hs)
      simpa only [zero_mul] using hgeom.mul_const C
    rw [BMetric.isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_geom ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · have hdist : d (T^[m] x₀) (T^[n] x₀) ≤ s⁻¹ ^ m * C := by
        have heq : n = m + (n - m) := by omega
        rw [heq]
        exact hbound (n - m) (by omega) m
      have hC_nn : 0 ≤ s⁻¹ ^ m * C :=
        (hd.nonneg (T^[m] x₀) (T^[n] x₀)).trans hdist
      have hlt_eps : s⁻¹ ^ m * C < ε := by
        have h := hN m hm
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hC_nn] at h
      exact hdist.trans_lt hlt_eps
    · simpa [hd.self] using hε
    · have hdist : d (T^[n] x₀) (T^[m] x₀) ≤ s⁻¹ ^ n * C := by
        have heq : m = n + (m - n) := by omega
        rw [heq]
        exact hbound (m - n) (by omega) n
      have hC_nn : 0 ≤ s⁻¹ ^ n * C :=
        (hd.nonneg (T^[n] x₀) (T^[m] x₀)).trans hdist
      have hlt_eps : s⁻¹ ^ n * C < ε := by
        have h := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hC_nn] at h
      rw [hd.symm]
      exact hdist.trans_lt hlt_eps

private lemma step_pos_of_convergesTo_not_fixedPt (hd : IsRectangularBMetric s d)
    {x₀ z : X} (hz : BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z) (hne : ¬ IsFixedPt T z) :
    ∀ n : ℕ, 0 < d (T^[n] x₀) (T^[n + 1] x₀) := by
  let x : ℕ → X := fun n ↦ T^[n] x₀
  intro n
  by_contra! hnonpos
  have h0 : d (x n) (x (n + 1)) = 0 := le_antisymm hnonpos (hd.nonneg _ _)
  have hfix : T (x n) = x n := by
    simpa only [x, iterate_succ_apply'] using (hd.eq_zero_iff.mp h0).symm
  have hconst : ∀ k : ℕ, x (n + k) = x n := fun k ↦ by
    induction k with
    | zero => rfl
    | succ m ih =>
      dsimp only [x] at ih ⊢
      rw [show n + (m + 1) = (n + m) + 1 by omega, iterate_succ_apply', ih]
      exact hfix
  have hxz : x n = z := by
    by_contra hxn_ne
    have hx_pos : 0 < d (x n) z := hd.pos_of_ne hxn_ne
    obtain ⟨M, hM⟩ := (hd.convergesTo_iff_eps.mp hz) (d (x n) z) hx_pos
    have hlt := hM (n + M) (Nat.le_add_left M n)
    change d (x (n + M)) z < d (x n) z at hlt
    rw [hconst M] at hlt
    exact lt_irrefl _ hlt
  exact hne (hxz ▸ hfix)

private lemma isFixedPt_of_tendsto_iterate_of_sq_mul_lt (hd : IsRectangularBMetric s d) (hs : 1 < s)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y)
    {x₀ z : X} (hcauchy : BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀))
    (hz : BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z) : IsFixedPt T z := by
  let x : ℕ → X := fun n ↦ T^[n] x₀
  by_contra hne
  have hpos : 0 < d z (T z) := hd.pos_of_ne (Ne.symm hne)
  have hstep_pos := step_pos_of_convergesTo_not_fixedPt hd hz hne
  have hinj : Function.Injective x := iterate_injective_of_sq_mul_lt hd hcontr x₀ hstep_pos
  have hx_ne_z : ∃ N₀a : ℕ, ∀ n ≥ N₀a, x n ≠ z := by
    by_cases hhit : ∃ n₀, x n₀ = z
    · obtain ⟨n₀, rfl⟩ := hhit
      exact ⟨n₀ + 1, fun n hn heq ↦ by have := hinj heq; omega⟩
    · push Not at hhit
      exact ⟨0, fun n _ ↦ hhit n⟩
  obtain ⟨N₀a, hN₀a⟩ := hx_ne_z
  obtain ⟨N₀b, hN₀b⟩ := (hd.convergesTo_iff_eps.mp hz) (d z (T z)) hpos
  let N₀ := max N₀a N₀b
  have hN₀ : ∀ n ≥ N₀, x n ≠ z ∧ x n ≠ T z := by
    intro n hn
    refine ⟨hN₀a n ((le_max_left _ _).trans hn), fun heq ↦ ?_⟩
    have hlt := hN₀b n ((le_max_right _ _).trans hn)
    change d (x n) z < d z (T z) at hlt
    rw [heq, hd.symm] at hlt
    exact lt_irrefl _ hlt
  have htend_step : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
    hd.tendsto_succ_of_isCauchySeq hcauchy
  have hgap_pos : 0 < (1 - s⁻¹) * d z (T z) :=
    mul_pos (sub_pos.mpr (inv_lt_one_of_one_lt₀ hs)) hpos
  have hε_pos : 0 < ((1 - s⁻¹) * d z (T z)) / (2 * s) :=
    div_pos hgap_pos (mul_pos (by norm_num) hd.pos)
  obtain ⟨N₁, hN₁⟩ := (hd.convergesTo_iff_eps.mp hz) (d z (T z)) hpos
  obtain ⟨N₂, hN₂⟩ := (hd.convergesTo_iff_eps.mp (hz.shift 1)) (d z (T z)) hpos
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp htend_step (d z (T z)) hpos
  obtain ⟨N₄, hN₄⟩ := (hd.convergesTo_iff_eps.mp hz) (((1 - s⁻¹) * d z (T z)) / (2 * s)) hε_pos
  obtain ⟨N₅, hN₅⟩ := Metric.tendsto_atTop.mp htend_step (((1 - s⁻¹) * d z (T z)) / (2 * s)) hε_pos
  let N := max (max N₀ (max N₁ N₂)) (max N₃ (max N₄ N₅))
  have hN_0 : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN_1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hN_2 : N₂ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hN_3 : N₃ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_4 : N₄ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN_5 : N₅ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hm1 : d (x N) z < d z (T z) := hN₁ N hN_1
  have hm2 : d (x N) (T (x N)) < d z (T z) := by
    have h := hN₃ N hN_3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
    simpa only [x, iterate_succ_apply'] using h
  have hm3 : d z (T (x N)) < d z (T z) := by
    have h := hN₂ N hN_2
    rw [hd.symm] at h
    simpa only [x, iterate_succ_apply'] using h
  have hmax_eq : brecImMax d T (x N) z = d z (T z) := by
    rw [brecImMax_apply]
    have hm23 : max (d z (T z)) (d z (T (x N))) = d z (T z) := max_eq_left hm3.le
    rw [hm23]
    have hm12 : max (d (x N) (T (x N))) (d z (T z)) = d z (T z) := max_eq_right hm2.le
    rw [hm12]
    exact max_eq_right hm1.le
  have hT_le : d (x (N + 1)) (T z) ≤ s⁻¹ ^ 2 * d z (T z) := by
    have hle := dist_apply_le_sq_inv_mul_brecImMax hd hcontr (x N) z
    rw [hmax_eq] at hle
    simpa only [x, iterate_succ_apply'] using hle
  have hquad : d z (T z) ≤ s * (d z (x N) + d (x N) (x (N + 1)) + d (x (N + 1)) (T z)) :=
    hd.quadrilateral (hN₀ N hN_0).1 (hN₀ N hN_0).2
      (hN₀ (N + 1) (Nat.le_succ_of_le hN_0)).1 (hN₀ (N + 1) (Nat.le_succ_of_le hN_0)).2
      (hinj.ne (Nat.lt_succ_self N).ne)
  rw [hd.symm z (x N)] at hquad
  have hstep1 : d (x N) z < ((1 - s⁻¹) * d z (T z)) / (2 * s) := hN₄ N hN_4
  have hstep2 : d (x N) (x (N + 1)) < ((1 - s⁻¹) * d z (T z)) / (2 * s) := by
    have h := hN₅ N hN_5
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
  have hsum_lt : s * (d (x N) z + d (x N) (x (N + 1))) < (1 - s⁻¹) * d z (T z) := by
    have h2 : d (x N) z + d (x N) (x (N + 1)) < 2 * (((1 - s⁻¹) * d z (T z)) / (2 * s)) := by
      linarith
    have hsne : s ≠ 0 := hd.pos.ne'
    have hmul : s * (2 * (((1 - s⁻¹) * d z (T z)) / (2 * s))) = (1 - s⁻¹) * d z (T z) := by
      field_simp [hsne]
    nlinarith [mul_lt_mul_of_pos_left h2 hd.pos]
  have hs_mul_inv : s * s⁻¹ ^ 2 = s⁻¹ := by
    rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hd.pos.ne', one_mul]
  have hmul3 : s * d (x (N + 1)) (T z) ≤ s⁻¹ * d z (T z) := by
    calc
      s * d (x (N + 1)) (T z) ≤ s * (s⁻¹ ^ 2 * d z (T z)) :=
        mul_le_mul_of_nonneg_left hT_le hd.s_nonneg
      _ = s⁻¹ * d z (T z) := by rw [← mul_assoc, hs_mul_inv]
  linarith

/-- On a nonempty complete $b$-rectangular metric space $(X, d)$ with constant $s > 1$, every
self-mapping $T : X \to X$ satisfying $d(Tx, Ty) > 0 \implies s^2 d(Tx, Ty) < M(x, y)$ has a unique
fixed point. -/
theorem existsUnique_fixedPt_of_sq_mul_lt_brecImMax [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → s ^ 2 * d (T x) (T y) < brecImMax d T x y) :
    ∃! z : X, IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcauchy : BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀) :=
    isCauchySeq_iterate_of_sq_mul_lt hd hs hcontr x₀
  obtain ⟨z, hz⟩ := hc _ hcauchy
  have hfp : IsFixedPt T z := isFixedPt_of_tendsto_iterate_of_sq_mul_lt hd hs hcontr hcauchy hz
  exact ⟨z, hfp, fun w hw ↦ eq_of_sq_mul_lt_brecImMax hd hcontr hw hfp⟩

/-- Orbit-reduction principle at $s = 1$: if $T$ satisfies
$d(Tx, Ty) > 0 \implies 1^2 d(Tx, Ty) < M(x, y)$ on a nonempty $1$-rectangular metric space and
every strictly step-positive Picard orbit produces a fixed point of $T$, then $T$ admits a unique
fixed point. -/
theorem existsUnique_fixedPt_one_of_pos_orbit [Nonempty X] (hd : IsRectangularBMetric 1 d)
    (hcontr : ∀ x y : X, 0 < d (T x) (T y) → 1 ^ 2 * d (T x) (T y) < brecImMax d T x y)
    (horbit : ∀ x₀ : X, (∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) →
      Function.Injective (fun n ↦ T^[n] x₀) →
      (∀ n, d (T^[n + 1] x₀) (T^[n + 2] x₀) < d (T^[n] x₀) (T^[n + 1] x₀)) →
      ∃ z : X, IsFixedPt T z) :
    ∃! z : X, IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  by_cases hzero : ∃ n₀ : ℕ, d (T^[n₀] x₀) (T^[n₀ + 1] x₀) = 0
  · obtain ⟨n₀, hn₀⟩ := hzero
    have hfp : IsFixedPt T (T^[n₀] x₀) := by
      simpa only [IsFixedPt, iterate_succ_apply'] using (hd.eq_zero_iff.mp hn₀).symm
    exact ⟨T^[n₀] x₀, hfp, fun w hw ↦ eq_of_sq_mul_lt_brecImMax hd hcontr hw hfp⟩
  · push Not at hzero
    have hb_pos : ∀ n : ℕ, 0 < d (T^[n] x₀) (T^[n + 1] x₀) :=
      fun n ↦ lt_of_le_of_ne (hd.nonneg _ _) (Ne.symm (hzero n))
    obtain ⟨z, hfp⟩ := horbit x₀ hb_pos (iterate_injective_of_sq_mul_lt hd hcontr x₀ hb_pos)
      (step_strict_dec_of_sq_mul_lt hd hcontr x₀ hb_pos)
    exact ⟨z, hfp, fun w hw ↦ eq_of_sq_mul_lt_brecImMax hd hcontr hw hfp⟩

/-- In a $1$-rectangular metric space, along any injective sequence $(x_n)$ converging to $z$ with
$d(x_n, x_{n+1}) \to 0$, distances to any point $y \ne z$ converge directly to $d(z, y)$. -/
theorem tendsto_dist_of_convergesTo_one (hd : IsRectangularBMetric 1 d)
    {x : ℕ → X} (hinj : Function.Injective x)
    (hstep : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0))
    {z y : X} (hz : BMetric.ConvergesTo d x z) (hzy : z ≠ y) :
    Tendsto (fun n ↦ d (x n) y) atTop (nhds (d z y)) := by
  have hev_z : ∀ᶠ n in atTop, x n ≠ z := by
    by_cases h : ∃ k, x k = z
    · rcases h with ⟨k, rfl⟩
      exact eventually_atTop.mpr ⟨k + 1, fun n hn heq ↦ by have := hinj heq; omega⟩
    · push Not at h; exact Eventually.of_forall h
  have hev_y : ∀ᶠ n in atTop, x n ≠ y := by
    by_cases h : ∃ k, x k = y
    · rcases h with ⟨k, rfl⟩
      exact eventually_atTop.mpr ⟨k + 1, fun n hn heq ↦ by have := hinj heq; omega⟩
    · push Not at h; exact Eventually.of_forall h
  have hev_z1 : ∀ᶠ n in atTop, x (n + 1) ≠ z := (tendsto_add_atTop_nat 1).eventually hev_z
  have hev_y1 : ∀ᶠ n in atTop, x (n + 1) ≠ y := (tendsto_add_atTop_nat 1).eventually hev_y
  have hz1 : Tendsto (fun n ↦ d (x (n + 1)) z) atTop (nhds 0) := hz.shift 1
  have hlb : ∀ᶠ n in atTop, d z y - d (x (n + 1)) z - d (x n) (x (n + 1)) ≤ d (x n) y := by
    filter_upwards [hev_z, hev_y, hev_z1, hev_y1] with n hnz hny hnz1 hny1
    have hquad := hd.quadrilateral (x := z) (y := y) (u := x (n + 1)) (v := x n)
      hnz1 hny1 hnz hny (hinj.ne (Nat.lt_succ_self n).ne')
    rw [one_mul, hd.symm z (x (n + 1)), hd.symm (x (n + 1)) (x n)] at hquad
    linarith
  have hub : ∀ᶠ n in atTop, d (x n) y ≤ d z y + d (x n) (x (n + 1)) + d (x (n + 1)) z := by
    filter_upwards [hev_z, hev_y, hev_z1, hev_y1] with n hnz hny hnz1 hny1
    have hquad := hd.quadrilateral (x := x n) (y := y) (u := x (n + 1)) (v := z)
      (hinj.ne (Nat.lt_succ_self n).ne') hny1 hnz.symm hzy hnz1
    rw [one_mul] at hquad
    linarith
  have hlhs : Tendsto (fun n ↦ d z y - d (x (n + 1)) z - d (x n) (x (n + 1)))
      atTop (nhds (d z y)) := by
    simpa using (tendsto_const_nhds.sub hz1).sub hstep
  have hrhs : Tendsto (fun n ↦ d z y + d (x n) (x (n + 1)) + d (x (n + 1)) z)
      atTop (nhds (d z y)) := by
    simpa using (tendsto_const_nhds.add hstep).add hz1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlhs hrhs hlb hub

end CommonEngine

/-! ### Theorem 3.5 -/

section Theorem35

variable {X : Type*} {s : ℝ} {d : X → X → ℝ} {F φ : ℝ → ℝ} {T : X → X}

/-- Every type-$(\Im)$ $(\phi, F)$-contraction (witnessed explicitly by $(F, \phi)$) on a nonempty
complete $b$-rectangular metric space $(X, d)$ with parameter $s > 1$ admits a unique fixed
point. -/
theorem IsBRecImContractionWith.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContractionWith s d F φ T) : ∃! z : X, IsFixedPt T z :=
  existsUnique_fixedPt_of_sq_mul_lt_brecImMax hd hs hc
    (sq_mul_dist_apply_lt_brecImMax_of_mono hd hT.isPiriKumamFunction.strictMonoOn
      hT.isPhiControl hT.2)

/-- Existential form: every type-$(\Im)$ $(\phi, F)$-contraction $T : X \to X$ on a nonempty
complete $b$-rectangular metric space $(X, d)$ with parameter $s > 1$ admits a unique fixed
point. -/
theorem IsBRecImContraction.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContraction s d T) : ∃! z : X, IsFixedPt T z :=
  let ⟨_, _, h⟩ := hT
  h.existsUnique_fixedPt hd hs hc

/-- Distinguished fixed point of a type-$(\Im)$ $(\phi, F)$-contraction on a nonempty complete
$b$-rectangular metric space with parameter $s > 1$. -/
noncomputable def IsBRecImContraction.fixedPoint [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContraction s d T) : X :=
  (hT.existsUnique_fixedPt hd hs hc).choose

/-- Definitional unfolding of `IsBRecImContraction.fixedPoint`. -/
lemma IsBRecImContraction.fixedPoint_def [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContraction s d T) :
    hT.fixedPoint hd hs hc = (hT.existsUnique_fixedPt hd hs hc).choose := rfl

/-- `IsBRecImContraction.fixedPoint` is fixed by $T$. -/
theorem IsBRecImContraction.isFixedPt_fixedPoint [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContraction s d T) : IsFixedPt T (hT.fixedPoint hd hs hc) :=
  (hT.existsUnique_fixedPt hd hs hc).choose_spec.1

/-- Every fixed point of $T$ equals `IsBRecImContraction.fixedPoint`. -/
theorem IsBRecImContraction.eq_fixedPoint_of_isFixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContraction s d T) {w : X} (hw : IsFixedPt T w) :
    w = hT.fixedPoint hd hs hc :=
  (hT.existsUnique_fixedPt hd hs hc).choose_spec.2 w hw

/-- Global Picard convergence: every orbit $n \mapsto T^{[n]}(x_0)$ of a type-$(\Im)$
$(\phi, F)$-contraction on a nonempty complete $b$-rectangular metric space with parameter $s > 1$
converges to `hT.fixedPoint`. -/
theorem IsBRecImContraction.tendsto_iterate [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hT : IsBRecImContraction s d T) (x₀ : X) :
    BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) (hT.fixedPoint hd hs hc) := by
  obtain ⟨F, φ, h⟩ := hT
  have hcontr := sq_mul_dist_apply_lt_brecImMax_of_mono hd
    h.isPiriKumamFunction.strictMonoOn h.isPhiControl h.2
  have hcauchy := isCauchySeq_iterate_of_sq_mul_lt hd hs hcontr x₀
  obtain ⟨z, hz⟩ := hc _ hcauchy
  have hfp := isFixedPt_of_tendsto_iterate_of_sq_mul_lt hd hs hcontr hcauchy hz
  have heq : z = IsBRecImContraction.fixedPoint hd hs hc ⟨F, φ, h⟩ :=
    IsBRecImContraction.eq_fixedPoint_of_isFixedPt hd hs hc ⟨F, φ, h⟩ hfp
  rwa [heq] at hz

end Theorem35

end Papers.arxiv_2201_05689
