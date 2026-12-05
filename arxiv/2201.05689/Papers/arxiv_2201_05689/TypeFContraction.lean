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

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic

/-!
# Fixed-Point Theorems for Type $(\mathbb{F})$ $(\phi, F)$-Contractions

This module formalizes Theorem 3.2 and Corollary 3.3 of Mohamed Rossafi and Abdelkarim Kari, *New
fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric spaces*
(`arXiv:2201.05689v1`), under standard Lean axioms:

1. **Contractive and uniqueness properties**: `IsBRecPhiFContractionWith.mul_dist_apply_lt`,
   `IsBRecPhiFContractionWith.dist_apply_le`, and `IsBRecPhiFContractionWith.eq_of_isFixedPt` for
   all quadrilateral constants $s \ge 1$.
2. **Cauchyness of Picard orbits for all $s \ge 1$**:
   `IsBRecPhiFContractionWith.isCauchySeq_iterate` combines geometric decay at rate $s^{-1}$ when
   $s > 1$ with a $1$-rectangular minimal-overshoot continuity-point argument when $s = 1$,
   establishing Theorem 3.2 in full generality without any $s > 1$ restriction beyond
   `IsRectangularBMetric s d`.
3. **Theorem 3.2 and Corollary 3.3**: `IsBRecPhiFContractionWith.existsUnique_fixedPt`,
   `IsBRecPhiFContraction.existsUnique_fixedPt`, `IsBRecPhiFContraction.fixedPoint`,
   `IsBRecPhiFContraction.tendsto_iterate`, and `existsUnique_fixedPt_of_exp_contraction`.

## Main declarations

- `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.mul_dist_apply_lt`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.dist_apply_le`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.eq_of_isFixedPt`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.isCauchySeq_iterate`.
- `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.existsUnique_fixedPt`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContraction.existsUnique_fixedPt`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContraction.fixedPoint`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContraction.isFixedPt_fixedPoint`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContraction.eq_fixedPoint_of_isFixedPt`,
  `Papers.arxiv_2201_05689.IsBRecPhiFContraction.tendsto_iterate`.
- `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_exp_contraction`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Section 3:
  - Theorem 3.2 (`lines 283–289`):
    `Papers.arxiv_2201_05689.IsBRecPhiFContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecPhiFContraction.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecPhiFContraction.fixedPoint`,
    `Papers.arxiv_2201_05689.IsBRecPhiFContraction.tendsto_iterate`.
  - Corollary 3.3 (`lines 529–535`):
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_exp_contraction`.

## Formalization Notes

None (both Theorem 3.2 and Corollary 3.3 hold for every $b$-rectangular metric constant $s \ge 1$).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function RectangularBMetric Set
open scoped Topology

section TypeFContraction

variable {X : Type*} {s : ℝ} {d : X → X → ℝ} {F φ : ℝ → ℝ} {T : X → X}

/-- Contractive distance inequality: if $(X, d)$ is a $b$-rectangular metric space with constant
$s$ and $T$ satisfies `IsBRecPhiFContractionWith s d F φ T`, then $s\,d(Tx, Ty) < d(x, y)$ whenever
$d(Tx, Ty) > 0$. -/
theorem IsBRecPhiFContractionWith.mul_dist_apply_lt (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) {x y : X} (hpos : 0 < d (T x) (T y)) :
    s * d (T x) (T y) < d x y := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hd.self] at hpos
    exact lt_irrefl _ hpos
  have hdxy : 0 < d x y := hd.pos_of_ne hxy
  have hs_pos : 0 < s * d (T x) (T y) := mul_pos hd.pos hpos
  exact hT.isWardowskiFunction.lt_of_add_le (hT.isPhiControl.pos hdxy)
    (by linarith [hT.apply_add_phi_le hpos]) hs_pos hdxy

/-- Every type-$(\mathbb{F})$ $(\phi, F)$-contraction is nonexpansive: $d(Tx, Ty) \le d(x, y)$. -/
theorem IsBRecPhiFContractionWith.dist_apply_le (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) (x y : X) :
    d (T x) (T y) ≤ d x y := by
  rcases eq_or_lt_of_le (hd.nonneg (T x) (T y)) with h0 | hpos
  · rw [← h0]; exact hd.nonneg x y
  · have hlt := hT.mul_dist_apply_lt hd hpos
    have hle : d (T x) (T y) ≤ s * d (T x) (T y) :=
      le_mul_of_one_le_left hpos.le hd.one_le
    exact (hle.trans_lt hlt).le

/-- Fixed points of a type-$(\mathbb{F})$ $(\phi, F)$-contraction are unique. -/
theorem IsBRecPhiFContractionWith.eq_of_isFixedPt (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) {z u : X}
    (hz : IsFixedPt T z) (hu : IsFixedPt T u) : z = u := by
  by_contra hne
  have hpos : 0 < d (T z) (T u) := by
    rw [hz.eq, hu.eq]
    exact hd.pos_of_ne hne
  have hlt := hT.mul_dist_apply_lt hd hpos
  have hle : d (T z) (T u) ≤ s * d (T z) (T u) := le_mul_of_one_le_left hpos.le hd.one_le
  rw [hz.eq, hu.eq] at hle hlt
  linarith

private lemma iterate_succ_dist_le_pow (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) (x₀ : X) (n : ℕ) :
    d (T^[n] x₀) (T^[n + 1] x₀) ≤ s⁻¹ ^ n * d x₀ (T x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : d (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ s⁻¹ * d (T^[k] x₀) (T^[k + 1] x₀) := by
      rcases eq_or_lt_of_le (hd.nonneg (T^[k + 1] x₀) (T^[k + 2] x₀)) with h0 | hpos
      · rw [← h0]
        exact mul_nonneg (inv_nonneg.mpr hd.s_nonneg) (hd.nonneg _ _)
      · have hpos' : 0 < d (T (T^[k] x₀)) (T (T^[k + 1] x₀)) := by
          rw [← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 1) x₀]
          exact hpos
        have hlt := hT.mul_dist_apply_lt hd hpos'
        rw [← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 1) x₀] at hlt
        rw [inv_mul_eq_div, le_div_iff₀ hd.pos, mul_comm]
        exact hlt.le
    calc
      d (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ s⁻¹ * d (T^[k] x₀) (T^[k + 1] x₀) := hstep
      _ ≤ s⁻¹ * (s⁻¹ ^ k * d x₀ (T x₀)) :=
        mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hd.s_nonneg)
      _ = s⁻¹ ^ (k + 1) * d x₀ (T x₀) := by rw [pow_succ', mul_assoc]

private lemma iterate_add_two_dist_le_pow (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) (x₀ : X) (n : ℕ) :
    d (T^[n] x₀) (T^[n + 2] x₀) ≤ s⁻¹ ^ n * d x₀ (T^[2] x₀) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : d (T^[k + 1] x₀) (T^[k + 3] x₀) ≤ s⁻¹ * d (T^[k] x₀) (T^[k + 2] x₀) := by
      rcases eq_or_lt_of_le (hd.nonneg (T^[k + 1] x₀) (T^[k + 3] x₀)) with h0 | hpos
      · rw [← h0]
        exact mul_nonneg (inv_nonneg.mpr hd.s_nonneg) (hd.nonneg _ _)
      · have hpos' : 0 < d (T (T^[k] x₀)) (T (T^[k + 2] x₀)) := by
          rw [← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 2) x₀]
          exact hpos
        have hlt := hT.mul_dist_apply_lt hd hpos'
        rw [← iterate_succ_apply' T k x₀, ← iterate_succ_apply' T (k + 2) x₀] at hlt
        rw [inv_mul_eq_div, le_div_iff₀ hd.pos, mul_comm]
        exact hlt.le
    calc
      d (T^[k + 1] x₀) (T^[k + 3] x₀) ≤ s⁻¹ * d (T^[k] x₀) (T^[k + 2] x₀) := hstep
      _ ≤ s⁻¹ * (s⁻¹ ^ k * d x₀ (T^[2] x₀)) :=
        mul_le_mul_of_nonneg_left ih (inv_nonneg.mpr hd.s_nonneg)
      _ = s⁻¹ ^ (k + 1) * d x₀ (T^[2] x₀) := by rw [pow_succ', mul_assoc]

private lemma iterate_injective_of_step_pos (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) (x₀ : X)
    (hstep_pos : ∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) :
    Function.Injective (fun n ↦ T^[n] x₀) := by
  have hstep_dec : ∀ n, d (T^[n + 1] x₀) (T^[n + 2] x₀) < d (T^[n] x₀) (T^[n + 1] x₀) := by
    intro n
    have hpos : 0 < d (T (T^[n] x₀)) (T (T^[n + 1] x₀)) := by
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀]
      exact hstep_pos (n + 1)
    have hlt := hT.mul_dist_apply_lt hd hpos
    have hle : d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ s * d (T^[n + 1] x₀) (T^[n + 2] x₀) :=
      le_mul_of_one_le_left (hstep_pos (n + 1)).le hd.one_le
    rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀] at hlt
    exact hle.trans_lt hlt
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

private lemma iterate_gap_dist_bound (hd : IsRectangularBMetric s d) (hs : 1 < s)
    (hT : IsBRecPhiFContractionWith s d F φ T) (x₀ : X)
    (hstep_pos : ∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) :
    ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ,
      d (T^[n] x₀) (T^[n + r] x₀) ≤
        s⁻¹ ^ n * (max (d x₀ (T x₀)) (d x₀ (T^[2] x₀)) * (s * (s + 1) / (s - 1))) := by
  let M : ℝ := max (d x₀ (T x₀)) (d x₀ (T^[2] x₀))
  let C : ℝ := M * (s * (s + 1) / (s - 1))
  have hinj : Function.Injective (fun k ↦ T^[k] x₀) :=
    iterate_injective_of_step_pos hd hT x₀ hstep_pos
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
        exact (iterate_succ_dist_le_pow hd hT x₀ n).trans
          (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hM_le_C)
            (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) n))
      · exact (iterate_add_two_dist_le_pow hd hT x₀ n).trans
          (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hM_le_C)
            (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) n))
      · have hquad := hd.quadrilateral (x := T^[n] x₀) (y := T^[n + r] x₀)
          (u := T^[n + 1] x₀) (v := T^[n + 2] x₀)
          (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
          (hinj.ne (by omega)) (hinj.ne (by omega))
        have h1 : d (T^[n] x₀) (T^[n + 1] x₀) ≤ s⁻¹ ^ n * M :=
          (iterate_succ_dist_le_pow hd hT x₀ n).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _)
              (pow_nonneg (inv_nonneg.mpr hd.s_nonneg) n))
        have h2 : d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ s⁻¹ ^ (n + 1) * M :=
          (iterate_succ_dist_le_pow hd hT x₀ (n + 1)).trans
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

private lemma exists_continuousAt_Ioo_of_monotoneOn {G : ℝ → ℝ}
    (hmono : MonotoneOn G (Ioi 0)) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, ContinuousAt G ε := by
  by_contra! hnc
  have hsub : Ioo 0 ε₀ ⊆ {x ∈ Ioi 0 | ¬ ContinuousWithinAt G (Ioi 0) x} := by
    intro ε hε
    refine ⟨hε.1, fun hcw ↦ hnc ε hε ?_⟩
    exact (continuousWithinAt_iff_continuousAt (Ioi_mem_nhds hε.1)).mp hcw
  have hcnt : (Ioo 0 ε₀).Countable := hmono.countable_not_continuousWithinAt.mono hsub
  have hnotcnt : ¬ (Ioo 0 ε₀).Countable := by
    simp [Cardinal.Real.Ioo_countable_iff, not_le.mpr hε₀]
  exact hnotcnt hcnt

private lemma isCauchySeq_iterate_one (hd : IsRectangularBMetric 1 d)
    (hT : IsBRecPhiFContractionWith 1 d F φ T) (x₀ : X)
    (hstep_pos : ∀ n, 0 < d (T^[n] x₀) (T^[n + 1] x₀)) :
    BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀) := by
  let x : ℕ → X := fun n ↦ T^[n] x₀
  let u : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1))
  let w : ℕ → ℝ := fun n ↦ d (x n) (x (n + 2))
  have hinj : Function.Injective x := iterate_injective_of_step_pos hd hT x₀ hstep_pos
  have hu_step : ∀ n : ℕ, φ (u n) + F (u (n + 1)) ≤ F (u n) := fun n ↦ by
    have hpos : 0 < d (T (x n)) (T (x (n + 1))) := by
      simpa only [x, iterate_succ_apply'] using hstep_pos (n + 1)
    have hle := hT.apply_add_phi_le hpos
    have heq_u : 1 * d (T (x n)) (T (x (n + 1))) = u (n + 1) := by
      simp only [one_mul, u, x, iterate_succ_apply']
    rw [heq_u] at hle
    linarith
  have hu_tend : Tendsto u atTop (nhds 0) :=
    hT.isWardowskiBRecPair.isWardowskiPhiPair.tendsto_zero_of_phi_add_le hstep_pos hu_step
  have hw_pos : ∀ n : ℕ, 0 < w n := fun n ↦ hd.pos_of_ne (hinj.ne (by omega))
  have hw_step : ∀ n : ℕ, φ (w n) + F (w (n + 1)) ≤ F (w n) := fun n ↦ by
    have hpos : 0 < d (T (x n)) (T (x (n + 2))) := by
      dsimp only [x]
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 2) x₀]
      exact hw_pos (n + 1)
    have hle := hT.apply_add_phi_le hpos
    have heq_w : 1 * d (T (x n)) (T (x (n + 2))) = w (n + 1) := by
      dsimp only [w, x]
      rw [one_mul, ← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 2) x₀]
    rw [heq_w] at hle
    linarith
  have hw_tend : Tendsto w atTop (nhds 0) :=
    hT.isWardowskiBRecPair.isWardowskiPhiPair.tendsto_zero_of_phi_add_le hw_pos hw_step
  by_contra hnotc
  have hpair₀ : ∃ ε₀ > 0, ∀ N : ℕ, ∃ m ≥ N, ∃ n > m, ε₀ ≤ d (x m) (x n) := by
    rw [BMetric.isCauchySeq_iff] at hnotc
    push Not at hnotc
    obtain ⟨ε₀, hε₀, hN⟩ := hnotc
    refine ⟨ε₀, hε₀, fun N ↦ ?_⟩
    obtain ⟨m, hm, n, hn, hge⟩ := hN N
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact ⟨m, hm, n, hlt, hge⟩
    · rw [hd.self] at hge; linarith
    · exact ⟨n, hn, m, hgt, hd.symm (x m) (x n) ▸ hge⟩
  obtain ⟨ε₀, hε₀, hpair₀⟩ := hpair₀
  obtain ⟨ε, ⟨hε, hε_lt⟩, hcontF⟩ :=
    exists_continuousAt_Ioo_of_monotoneOn hT.isWardowskiFunction.strictMonoOn.monotoneOn hε₀
  have hpair : ∀ N : ℕ, ∃ m ≥ N, ∃ n, m < n ∧ ε ≤ d (x m) (x n) := fun N ↦ by
    obtain ⟨m, hm, n, hmn, hge⟩ := hpair₀ N
    exact ⟨m, hm, n, hmn, hε_lt.le.trans hge⟩
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hu_tend ε hε
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hw_tend ε hε
  let K₀ := max K₁ K₂
  have hu_small : ∀ i ≥ K₀, u i < ε := fun i hi ↦ by
    have h := hK₁ i ((le_max_left _ _).trans hi)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hstep_pos i)] at h
  have hw_small : ∀ i ≥ K₀, w i < ε := fun i hi ↦ by
    have h := hK₂ i ((le_max_right _ _).trans hi)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hw_pos i)] at h
  classical
  let m : ℕ → ℕ := fun k ↦ (hpair (max k K₀)).choose
  have hm_ge : ∀ k : ℕ, max k K₀ ≤ m k := fun k ↦ (hpair (max k K₀)).choose_spec.1
  have hn_ex : ∀ k : ℕ, ∃ n, m k < n ∧ ε ≤ d (x (m k)) (x n) :=
    fun k ↦ (hpair (max k K₀)).choose_spec.2
  let n : ℕ → ℕ := fun k ↦ Nat.find (hn_ex k)
  have hmn : ∀ k : ℕ, m k < n k := fun k ↦ (Nat.find_spec (hn_ex k)).1
  have hd_ge : ∀ k : ℕ, ε ≤ d (x (m k)) (x (n k)) := fun k ↦ (Nat.find_spec (hn_ex k)).2
  have hmn3 : ∀ k : ℕ, m k + 3 ≤ n k := fun k ↦ by
    have hlt := hmn k
    have hmK : K₀ ≤ m k := (le_max_right k K₀).trans (hm_ge k)
    by_contra hlt3
    have hcases : n k = m k + 1 ∨ n k = m k + 2 := by omega
    rcases hcases with heq1 | heq2
    · have hge1 : ε ≤ u (m k) := by simpa [u, heq1] using hd_ge k
      linarith [hu_small (m k) hmK]
    · have hge2 : ε ≤ w (m k) := by simpa [w, heq2] using hd_ge k
      linarith [hw_small (m k) hmK]
  have hd_pred2_lt : ∀ k : ℕ, d (x (m k)) (x (n k - 2)) < ε := fun k ↦ by
    have h3 := hmn3 k
    have hmin := Nat.find_min (hn_ex k) (show n k - 2 < n k by omega)
    exact not_le.mp fun hle ↦ hmin ⟨by omega, hle⟩
  let seqD : ℕ → ℝ := fun k ↦ d (x (m k)) (x (n k))
  let seqD' : ℕ → ℝ := fun k ↦ d (x (m k + 1)) (x (n k + 1))
  have hpred2_atTop : Tendsto (fun k ↦ n k - 2) atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ by
        dsimp only [id]
        have := (le_max_left k K₀).trans (hm_ge k)
        have := hmn3 k
        omega)
      tendsto_id
  have hpred1_atTop : Tendsto (fun k ↦ n k - 1) atTop atTop :=
    tendsto_atTop_mono
      (fun k ↦ by
        dsimp only [id]
        have := (le_max_left k K₀).trans (hm_ge k)
        have := hmn3 k
        omega)
      tendsto_id
  have hm_atTop : Tendsto m atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (le_max_left k K₀).trans (hm_ge k)) tendsto_id
  have hn_atTop : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ ((le_max_left k K₀).trans (hm_ge k)).trans (hmn k).le) tendsto_id
  have hd_tend : Tendsto seqD atTop (nhds ε) := by
    have hub : ∀ k : ℕ, seqD k ≤ ε + u (n k - 2) + u (n k - 1) := fun k ↦ by
      have h3 := hmn3 k
      have hquad := hd.quadrilateral (x := x (m k)) (y := x (n k))
        (u := x (n k - 2)) (v := x (n k - 1))
        (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
        (hinj.ne (by omega)) (hinj.ne (by omega))
      have heq1 : d (x (n k - 2)) (x (n k - 1)) = u (n k - 2) := by
        have : n k - 2 + 1 = n k - 1 := by omega
        simp [u, this]
      have heq2 : d (x (n k - 1)) (x (n k)) = u (n k - 1) := by
        have : n k - 1 + 1 = n k := by omega
        simp [u, this]
      rw [one_mul, heq1, heq2] at hquad
      linarith [hd_pred2_lt k]
    have hrhs : Tendsto (fun k ↦ ε + u (n k - 2) + u (n k - 1)) atTop (nhds ε) := by
      simpa using (tendsto_const_nhds.add (hu_tend.comp hpred2_atTop)).add
        (hu_tend.comp hpred1_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs hd_ge hub
  have hd'_tend : Tendsto seqD' atTop (nhds ε) := by
    have hlb : ∀ k : ℕ, seqD k - u (m k) - u (n k) ≤ seqD' k := fun k ↦ by
      have h3 := hmn3 k
      have hquad := hd.quadrilateral (x := x (m k)) (y := x (n k))
        (u := x (m k + 1)) (v := x (n k + 1))
        (hinj.ne (by omega)) (hinj.ne (by omega)) (hinj.ne (by omega))
        (hinj.ne (by omega)) (hinj.ne (by omega))
      rw [one_mul, hd.symm (x (n k + 1)) (x (n k))] at hquad
      linarith
    have hub : ∀ k : ℕ, seqD' k ≤ seqD k := fun k ↦ by
      simpa only [seqD', seqD, x, iterate_succ_apply'] using hT.dist_apply_le hd (x (m k)) (x (n k))
    have hlhs : Tendsto (fun k ↦ seqD k - u (m k) - u (n k)) atTop (nhds ε) := by
      simpa using (hd_tend.sub (hu_tend.comp hm_atTop)).sub (hu_tend.comp hn_atTop)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlhs hd_tend hlb hub
  obtain ⟨A, hA, hevA⟩ := hT.isPhiControl.exists_pos_le_of_tendsto_of_eventually_ge
    hε hd_tend (Eventually.of_forall hd_ge)
  have hd'_pos : ∀ᶠ k in atTop, 0 < seqD' k := hd'_tend.eventually (Ioi_mem_nhds hε)
  have hineq : ∀ᶠ k in atTop, F (seqD' k) + A ≤ F (seqD k) := by
    filter_upwards [hd'_pos, hevA] with k hk_pos hkA
    have hpos' : 0 < d (T (x (m k))) (T (x (n k))) := by
      simpa only [seqD', x, iterate_succ_apply'] using hk_pos
    have hle : F (seqD' k) + φ (seqD k) ≤ F (seqD k) := by
      simpa only [one_mul, seqD', seqD, x, iterate_succ_apply'] using hT.apply_add_phi_le hpos'
    linarith
  have hF_lhs : Tendsto (fun k ↦ F (seqD' k) + A) atTop (nhds (F ε + A)) :=
    (hcontF.tendsto.comp hd'_tend).add_const A
  have hF_rhs : Tendsto (fun k ↦ F (seqD k)) atTop (nhds (F ε)) :=
    hcontF.tendsto.comp hd_tend
  linarith [le_of_tendsto_of_tendsto hF_lhs hF_rhs hineq]

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a type-$(\mathbb{F})$ $(\phi, F)$-contraction
on a $b$-rectangular metric space $(X, d)$ (for any constant $s \ge 1$) is a Cauchy sequence. -/
theorem IsBRecPhiFContractionWith.isCauchySeq_iterate (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) (x₀ : X) :
    BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀) := by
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
    rcases eq_or_lt_of_le hd.one_le with hs_one | hs_gt
    · subst hs_one
      exact isCauchySeq_iterate_one hd hT x₀ hstep_pos
    · let C : ℝ := max (d x₀ (T x₀)) (d x₀ (T^[2] x₀)) * (s * (s + 1) / (s - 1))
      have hbound : ∀ r : ℕ, 1 ≤ r → ∀ n : ℕ, d (T^[n] x₀) (T^[n + r] x₀) ≤ s⁻¹ ^ n * C :=
        iterate_gap_dist_bound hd hs_gt hT x₀ hstep_pos
      have htend_geom : Tendsto (fun n : ℕ ↦ s⁻¹ ^ n * C) atTop (nhds 0) := by
        have hgeom : Tendsto (fun n : ℕ ↦ s⁻¹ ^ n) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hd.s_nonneg)
            (inv_lt_one_of_one_lt₀ hs_gt)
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

private lemma isFixedPt_of_tendsto_iterate (hd : IsRectangularBMetric s d)
    (hT : IsBRecPhiFContractionWith s d F φ T) {x₀ z : X}
    (hcauchy : BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀))
    (hz : BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z) : IsFixedPt T z := by
  let x : ℕ → X := fun n ↦ T^[n] x₀
  by_contra hne
  have hpos : 0 < d z (T z) := hd.pos_of_ne (Ne.symm hne)
  have hstep_pos : ∀ n : ℕ, 0 < d (x n) (x (n + 1)) := by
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
  have hinj : Function.Injective x := iterate_injective_of_step_pos hd hT x₀ hstep_pos
  have htend_Tz : Tendsto (fun n ↦ d (T (x n)) (T z)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun n ↦ hd.nonneg _ _) (fun n ↦ hT.dist_apply_le hd (x n) z)
  have htend_step : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
    hd.tendsto_succ_of_isCauchySeq hcauchy
  have hx_ne_z : ∃ N₀ : ℕ, ∀ n ≥ N₀, x n ≠ z := by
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
  have hε : 0 < d z (T z) / (3 * s) := div_pos hpos (mul_pos (by norm_num) hd.pos)
  obtain ⟨N₁, hN₁⟩ := (hd.convergesTo_iff_eps.mp hz) _ hε
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend_step _ hε
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp htend_Tz _ hε
  let N := max (max N₀ N₁) (max N₂ N₃)
  have hN_0 : N₀ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN_1 : N₁ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN_2 : N₂ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hN_3 : N₃ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hne_step : x N ≠ x (N + 1) := hinj.ne (Nat.lt_succ_self N).ne
  have hquad : d z (T z) ≤ s * (d z (x N) + d (x N) (x (N + 1)) + d (x (N + 1)) (T z)) :=
    hd.quadrilateral (hN₀ N hN_0).1 (hN₀ N hN_0).2
      (hN₀ (N + 1) (Nat.le_succ_of_le hN_0)).1 (hN₀ (N + 1) (Nat.le_succ_of_le hN_0)).2 hne_step
  rw [hd.symm z (x N)] at hquad
  have h1 : d (x N) z < d z (T z) / (3 * s) := hN₁ N hN_1
  have h2 : d (x N) (x (N + 1)) < d z (T z) / (3 * s) := by
    have h := hN₂ N hN_2
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
  have h3 : d (x (N + 1)) (T z) < d z (T z) / (3 * s) := by
    have h := hN₃ N hN_3
    change dist (d (T (x N)) (T z)) 0 < d z (T z) / (3 * s) at h
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at h
    simpa only [x, iterate_succ_apply'] using h
  have hmul : s * (d (x N) z + d (x N) (x (N + 1)) + d (x (N + 1)) (T z)) <
      s * (3 * (d z (T z) / (3 * s))) :=
    mul_lt_mul_of_pos_left (by linarith) hd.pos
  have heq : s * (3 * (d z (T z) / (3 * s))) = d z (T z) := by field_simp [hd.pos.ne']
  linarith

/-- Every type-$(\mathbb{F})$ $(\phi, F)$-contraction (witnessed explicitly by $(F, \phi)$) on a
nonempty complete $b$-rectangular metric space $(X, d)$ with constant $s \ge 1$ admits a unique
fixed point in $X$. -/
theorem IsBRecPhiFContractionWith.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContractionWith s d F φ T) : ∃! z : X, IsFixedPt T z := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hcauchy : BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀) :=
    hT.isCauchySeq_iterate hd x₀
  obtain ⟨z, hz⟩ := hc _ hcauchy
  exact ⟨z, isFixedPt_of_tendsto_iterate hd hT hcauchy hz,
    fun w hw ↦ hT.eq_of_isFixedPt hd hw (isFixedPt_of_tendsto_iterate hd hT hcauchy hz)⟩

/-- Existential form: every type-$(\mathbb{F})$ $(\phi, F)$-contraction $T : X \to X$ on a nonempty
complete $b$-rectangular metric space $(X, d)$ with constant $s \ge 1$ admits a unique fixed point
in $X$. -/
theorem IsBRecPhiFContraction.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContraction s d T) : ∃! z : X, IsFixedPt T z :=
  let ⟨_, _, h⟩ := hT
  h.existsUnique_fixedPt hd hc

/-- Distinguished fixed point of a type-$(\mathbb{F})$ $(\phi, F)$-contraction on a nonempty
complete $b$-rectangular metric space. -/
noncomputable def IsBRecPhiFContraction.fixedPoint [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContraction s d T) : X :=
  (hT.existsUnique_fixedPt hd hc).choose

/-- Definitional unfolding of `IsBRecPhiFContraction.fixedPoint`. -/
lemma IsBRecPhiFContraction.fixedPoint_def [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContraction s d T) :
    hT.fixedPoint hd hc = (hT.existsUnique_fixedPt hd hc).choose := rfl

/-- `IsBRecPhiFContraction.fixedPoint` is fixed by $T$. -/
theorem IsBRecPhiFContraction.isFixedPt_fixedPoint [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContraction s d T) : IsFixedPt T (hT.fixedPoint hd hc) :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.1

/-- Every fixed point of $T$ equals `IsBRecPhiFContraction.fixedPoint`. -/
theorem IsBRecPhiFContraction.eq_fixedPoint_of_isFixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContraction s d T) {w : X} (hw : IsFixedPt T w) :
    w = hT.fixedPoint hd hc :=
  (hT.existsUnique_fixedPt hd hc).choose_spec.2 w hw

/-- Global Picard convergence: every orbit $n \mapsto T^{[n]}(x_0)$ of a type-$(\mathbb{F})$
$(\phi, F)$-contraction on a nonempty complete $b$-rectangular metric space converges to
`hT.fixedPoint`. -/
theorem IsBRecPhiFContraction.tendsto_iterate [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecPhiFContraction s d T) (x₀ : X) :
    BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) (hT.fixedPoint hd hc) := by
  obtain ⟨F, φ, h⟩ := hT
  have hcauchy := h.isCauchySeq_iterate hd x₀
  obtain ⟨z, hz⟩ := hc _ hcauchy
  have hfp := isFixedPt_of_tendsto_iterate hd h hcauchy hz
  have heq : z = IsBRecPhiFContraction.fixedPoint hd hc ⟨F, φ, h⟩ :=
    IsBRecPhiFContraction.eq_fixedPoint_of_isFixedPt hd hc ⟨F, φ, h⟩ hfp
  rwa [heq] at hz

/-- Exponential contraction fixed-point theorem: on a nonempty complete $b$-rectangular metric space
$(X, d)$ with parameter $s \ge 1$, any self-map $T : X \to X$ satisfying
$d(Tx, Ty) > 0 \implies s\,d(Tx, Ty) \le e^{-1/(1 + d(x, y))} d(x, y)$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_exp_contraction [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : ∀ x y : X, 0 < d (T x) (T y) →
      s * d (T x) (T y) ≤ Real.exp (-1 / (1 + d x y)) * d x y) :
    ∃! z : X, IsFixedPt T z := by
  refine IsBRecPhiFContractionWith.existsUnique_fixedPt (F := Real.log)
    (φ := fun t ↦ 1 / (1 + t)) hd hc
    ⟨isWardowskiBRecPair_log hd.one_le isPhiControl_inv_one_add, fun x y hpos ↦ ?_⟩
  have hle := hT x y hpos
  have hsl : 0 < s * d (T x) (T y) := mul_pos hd.pos hpos
  have hexp_pos : 0 < Real.exp (-1 / (1 + d x y)) := Real.exp_pos _
  have hdxy_pos : 0 < d x y := by
    by_contra! hnonpos
    have hmul : Real.exp (-1 / (1 + d x y)) * d x y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp_pos.le hnonpos
    linarith
  have hlog := Real.log_le_log hsl hle
  rw [Real.log_mul hexp_pos.ne' hdxy_pos.ne', Real.log_exp, neg_div] at hlog
  dsimp only
  linarith

end TypeFContraction

end Papers.arxiv_2201_05689
