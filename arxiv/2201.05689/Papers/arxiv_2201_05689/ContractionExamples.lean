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

public import Papers.arxiv_2201_05689.HybridSpace
public import Papers.arxiv_2201_05689.KannanReich
public import Papers.arxiv_2201_05689.TypeFContraction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Concrete $(\phi, F)$-Contractions on Non-Metric Rectangular $b$-Metric Spaces

This module formalizes Example 3.4 and Example 3.10 of Mohamed Rossafi and Abdelkarim Kari, *New
fixed point theorems for $(\phi, F)$-contraction on rectangular $b$-metric spaces*
(`arXiv:2201.05689v1`), together with an explicit non-constant witness simultaneously inhabiting the
hypotheses of Theorems 3.7 and 3.8 and Corollaries 3.6 and 3.9 on `(Example34Set, example34Dist)`,
under standard Lean axioms:

1. **Example 3.4 (type-$(\mathbb{F})$ witness for Theorem 3.2)**: `example34Map`, `example34F`,
   `isWardowskiBRecPair_example34F`, `isBRecPhiFContractionWith_example34`,
   `isFixedPt_example34Map_one`, and `eq_one_of_isFixedPt_example34Map` on
   `(Example34Set, example34Dist)` with $s = 7/2$.
2. **Example 3.10 (type-$(\Im)$ witness for Theorem 3.5)**: `example310Map`, `example310F`,
   `isImFunction_example310F`, `isBRecImContractionWith_example310`,
   `isFixedPt_example310Map_one`, and `eq_one_of_isFixedPt_example310Map` on
   `(Example310Set, example310Dist)` with $s = 7/2$.
3. **Joint non-degenerate witness for Kannan, Reich, and linear contractions ($s = 7/2$)**:
   `kannanReichExampleMap` on `(Example34Set, example34Dist)` simultaneously inhabits
   `IsBRecKannanContractionWith` (Theorem 3.7), `IsBRecReichContractionWith` (Theorem 3.8), and
   `existsUnique_fixedPt_of_linear_contraction_of_pos` (Corollary 3.9).

## Main declarations

- `Papers.arxiv_2201_05689.example34Map`, `Papers.arxiv_2201_05689.example34F`,
  `Papers.arxiv_2201_05689.isWardowskiBRecPair_example34F`,
  `Papers.arxiv_2201_05689.isBRecPhiFContractionWith_example34`,
  `Papers.arxiv_2201_05689.isFixedPt_example34Map_one`,
  `Papers.arxiv_2201_05689.eq_one_of_isFixedPt_example34Map`.
- `Papers.arxiv_2201_05689.example310Map`, `Papers.arxiv_2201_05689.example310F`,
  `Papers.arxiv_2201_05689.isImFunction_example310F`,
  `Papers.arxiv_2201_05689.isBRecImContractionWith_example310`,
  `Papers.arxiv_2201_05689.isFixedPt_example310Map_one`,
  `Papers.arxiv_2201_05689.eq_one_of_isFixedPt_example310Map`.
- `Papers.arxiv_2201_05689.kannanReichExampleMap`,
  `Papers.arxiv_2201_05689.isBRecKannanContractionWith_kannanReichExample`,
  `Papers.arxiv_2201_05689.isBRecReichContractionWith_kannanReichExample`,
  `Papers.arxiv_2201_05689.existsUnique_fixedPt_kannanReichExample_linear`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Section 3:
  - Example 3.4 (`lines 548–636`): `Papers.arxiv_2201_05689.example34Map`,
    `Papers.arxiv_2201_05689.example34F`,
    `Papers.arxiv_2201_05689.isBRecPhiFContractionWith_example34`.
  - Example 3.10 (`lines 917–999`): `Papers.arxiv_2201_05689.example310Map`,
    `Papers.arxiv_2201_05689.example310F`,
    `Papers.arxiv_2201_05689.isBRecImContractionWith_example310`.

## Formalization Notes

See `README.md#formalization-notes` (Examples 3.4 and 3.10 use the valid quadrilateral constant
$s = 7/2$ on `HybridSet34`, for which all contractive inequalities in the paper's calculations
continue to hold).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function RectangularBMetric Set
open scoped Topology

/-! ### Example 3.4: Type-$(\mathbb{F})$ Contraction on `Example34Set` -/

section Example34

/-- Self-map of Example 3.4: $T(x) = x^{1/4}$ for $x \in [1, 2]$ and $T(x) = 1$ on
`Example34Fin`. -/
noncomputable def example34Map (x : Example34Set) : Example34Set :=
  ⟨if 1 ≤ (x : ℝ) then (x : ℝ) ^ (1 / 4 : ℝ) else 1, by
    split_ifs with h
    · right
      have hx_le : (x : ℝ) ≤ 2 := ((mem_hybridSet34.mp x.2).resolve_left fun hf ↦
        by linarith [(example34Fin_bounds hf).2]).2
      exact ⟨Real.one_le_rpow h (by norm_num),
        (Real.rpow_le_rpow (by linarith) hx_le (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1) |>.trans
            (by norm_num))⟩
    · exact Or.inr ⟨le_rfl, by norm_num⟩⟩

/-- Definitional unfolding of `example34Map`. -/
lemma example34Map_def (x : Example34Set) :
    example34Map x = ⟨if 1 ≤ (x : ℝ) then (x : ℝ) ^ (1 / 4 : ℝ) else 1, (example34Map x).2⟩ := rfl

@[simp, grind =]
lemma example34Map_coe (x : Example34Set) :
    (example34Map x : ℝ) = if 1 ≤ (x : ℝ) then (x : ℝ) ^ (1 / 4 : ℝ) else 1 := rfl

/-- Auxiliary Wardowski function $F(t) = \ln t + \sqrt{t}$ used in Example 3.4. -/
noncomputable def example34F (t : ℝ) : ℝ := Real.log t + Real.sqrt t

/-- Definitional unfolding of `example34F`. -/
lemma example34F_def (t : ℝ) : example34F t = Real.log t + Real.sqrt t := rfl

@[simp, grind =]
lemma example34F_apply (t : ℝ) : example34F t = Real.log t + Real.sqrt t := rfl

/-- `example34F` ($t \mapsto \ln t + \sqrt{t}$) belongs to Wardowski's family $\mathcal{F}$. -/
theorem isWardowskiFunction_example34F : IsWardowskiFunction example34F := by
  refine isWardowskiFunction_of_strictMonoOn ?_ ?_ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · intro a ha b _ hab
    exact add_lt_add (Real.log_lt_log ha hab) (Real.sqrt_lt_sqrt (mem_Ioi.mp ha).le hab)
  · exact Real.tendsto_log_nhdsGT_zero.atBot_add Real.continuous_sqrt.continuousWithinAt.tendsto
  · have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      continuousWithinAt_id.tendsto
    have h1 : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ) * Real.log α)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [mul_comm] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 2)
    have hmul : Tendsto (fun α : ℝ ↦ α ^ (1 / 2 : ℝ) * Real.log α + α)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa only [add_zero] using h1.add hid
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hsq : α ^ (1 / 2 : ℝ) * Real.sqrt α = α := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hα.le]
    simp only [example34F_apply, mul_add, hsq]

/-- For every $s \ge 1$ and $\phi \in \Phi$, `(example34F, φ)` satisfies
`IsWardowskiBRecPair s example34F φ`. -/
theorem isWardowskiBRecPair_example34F {s : ℝ} (hs : 1 ≤ s) {φ : ℝ → ℝ} (hφ : IsPhiControl φ) :
    IsWardowskiBRecPair s example34F φ := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  refine isWardowskiBRecPair_of_sub_le hs_pos isWardowskiFunction_example34F hφ
    fun n {x y} hx hxy ↦ ?_
  have hy : 0 < y := hx.trans_le hxy
  have hsn_ge : 1 ≤ s ^ n := one_le_pow₀ hs
  have hsn_pos : 0 < s ^ n := zero_lt_one.trans_le hsn_ge
  simp only [example34F_apply, Real.log_mul hsn_pos.ne' hx.ne', Real.log_mul hsn_pos.ne' hy.ne',
    Real.sqrt_mul hsn_pos.le]
  have hsqrt_ge : 1 ≤ Real.sqrt (s ^ n) := by simpa using Real.sqrt_le_sqrt hsn_ge
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  nlinarith

private lemma example34_ineq_of_gt {u v x y : ℝ} (hu : 1 ≤ u) (hv : u < v) (hxy : v - u ≤ y - x)
    (h1 : 4 * (v ^ (1 / 4 : ℝ) - u ^ (1 / 4 : ℝ)) ≤ v - u) :
    example34F ((7 / 2 : ℝ) * (v ^ (1 / 4 : ℝ) - u ^ (1 / 4 : ℝ)) ^ 2) + 1 / (1 + (y - x) ^ 2) ≤
      example34F ((y - x) ^ 2) := by
  let a := v ^ (1 / 4 : ℝ)
  let b := u ^ (1 / 4 : ℝ)
  have hba : b < a := Real.rpow_lt_rpow (by linarith) hv (by norm_num)
  have hd_pos : 0 < a - b := sub_pos.mpr hba
  have h4_le : 4 * (a - b) ≤ y - x := h1.trans hxy
  have hyx_pos : 0 < y - x := by linarith
  have hsqrt_72 : Real.sqrt (7 / 2) < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsqrt_le : Real.sqrt ((7 / 2 : ℝ) * (a - b) ^ 2) ≤ 2 * (a - b) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hd_pos.le]
    nlinarith
  have hsqrt_yx : Real.sqrt ((y - x) ^ 2) = y - x := Real.sqrt_sq hyx_pos.le
  have hlin_diff : Real.sqrt ((7 / 2 : ℝ) * (a - b) ^ 2) ≤ Real.sqrt ((y - x) ^ 2) := by linarith
  have he_lt : Real.exp 1 < 32 / 7 := Real.exp_one_lt_d9.trans (by norm_num)
  have h1_lt_log : 1 < Real.log (32 / 7) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) he_lt
  have hphi_le : 1 / (1 + (y - x) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg (y - x)])
    (by positivity)
  have hratio : (7 / 2 : ℝ) * (a - b) ^ 2 * (32 / 7) ≤ (y - x) ^ 2 := by
    have h16 : (16 : ℝ) * (a - b) ^ 2 ≤ (y - x) ^ 2 := by nlinarith
    linarith
  have hlog_le : Real.log ((7 / 2 : ℝ) * (a - b) ^ 2) + 1 ≤ Real.log ((y - x) ^ 2) := by
    have hlog_prod : Real.log ((7 / 2 : ℝ) * (a - b) ^ 2 * (32 / 7)) ≤ Real.log ((y - x) ^ 2) :=
      Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by positivity) (by norm_num)] at hlog_prod
    linarith
  simp only [example34F_apply]
  linarith

private lemma four_mul_rpow_quarter_sub_le {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    4 * (v ^ (1 / 4 : ℝ) - u ^ (1 / 4 : ℝ)) ≤ v - u := by
  let a := v ^ (1 / 4 : ℝ)
  let b := u ^ (1 / 4 : ℝ)
  have hb1 : 1 ≤ b := Real.one_le_rpow hu (by norm_num)
  have hba : b ≤ a := Real.rpow_le_rpow (by linarith) hv (by norm_num)
  have ha4 : a ^ 4 = v := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hb4 : b ^ 4 = u := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hfac : v - u = (a - b) * ((a + b) * (a ^ 2 + b ^ 2)) := by
    rw [← ha4, ← hb4]
    ring
  have hge4 : 4 ≤ (a + b) * (a ^ 2 + b ^ 2) := by nlinarith
  rw [hfac, mul_comm 4 _]
  exact mul_le_mul_of_nonneg_left hge4 (sub_nonneg.mpr hba)

/-- `example34Map` is a type-$(\mathbb{F})$ $(\phi, F)$-contraction on
`(Example34Set, example34Dist)` with $s = 7/2$, $F(t) = \ln t + \sqrt{t}$, and
$\phi(t) = 1 / (1 + t)$. -/
theorem isBRecPhiFContractionWith_example34 :
    IsBRecPhiFContractionWith (7 / 2) example34Dist example34F (fun t ↦ 1 / (1 + t))
      example34Map := by
  refine ⟨isWardowskiBRecPair_example34F (by norm_num) isPhiControl_inv_one_add, fun x y hpos ↦ ?_⟩
  have h_wlog : ∀ p q : Example34Set, 1 ≤ (p : ℝ) →
      0 < example34Dist (example34Map p) (example34Map q) →
      example34F (7 / 2 * example34Dist (example34Map p) (example34Map q)) +
        1 / (1 + example34Dist p q) ≤ example34F (example34Dist p q) := by
    intro p q hp hpq_pos
    have hp_not : (p : ℝ) ∉ Example34Fin := fun h ↦ by linarith [(example34Fin_bounds h).2]
    have hTp1 : 1 ≤ (example34Map p : ℝ) := by
      simp only [example34Map_coe, hp, ↓reduceIte]
      exact Real.one_le_rpow hp (by norm_num)
    have hTp_not : (example34Map p : ℝ) ∉ Example34Fin :=
      fun h ↦ by linarith [(example34Fin_bounds h).2]
    simp only [example34Dist_apply]
    rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hTp_not h.1,
      hybridDist34_eq_sq_of_not_fin fun h ↦ hp_not h.1]
    by_cases hq1 : 1 ≤ (q : ℝ)
    · have hpq_ne : (p : ℝ) ≠ (q : ℝ) := by
        intro heq
        have heq' : example34Map p = example34Map q := Subtype.ext (by simp [example34Map_coe, heq])
        rw [heq', isRectangularBMetric_example34Dist.self] at hpq_pos
        exact lt_irrefl _ hpq_pos
      have hTp_coe : (example34Map p : ℝ) = (p : ℝ) ^ (1 / 4 : ℝ) := by simp [example34Map_coe, hp]
      have hTq_coe : (example34Map q : ℝ) = (q : ℝ) ^ (1 / 4 : ℝ) := by simp [example34Map_coe, hq1]
      rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
      · rw [hTp_coe, hTq_coe, show ((p : ℝ) ^ (1 / 4 : ℝ) - (q : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
            ((q : ℝ) ^ (1 / 4 : ℝ) - (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 by ring,
          show ((p : ℝ) - (q : ℝ)) ^ 2 = ((q : ℝ) - (p : ℝ)) ^ 2 by ring]
        exact example34_ineq_of_gt hp hlt le_rfl (four_mul_rpow_quarter_sub_le hp hlt.le)
      · rw [hTp_coe, hTq_coe]
        exact example34_ineq_of_gt hq1 hgt le_rfl (four_mul_rpow_quarter_sub_le hq1 hgt.le)
    · have hp_gt : 1 < (p : ℝ) := by
        rcases eq_or_lt_of_le hp with heq | hgt
        · exfalso
          have hTpeq : (example34Map p : ℝ) = 1 := by simp [example34Map_coe, ← heq]
          have hTqeq : (example34Map q : ℝ) = 1 := by simp [example34Map_coe, hq1]
          have heq' : example34Map p = example34Map q := Subtype.ext (hTpeq.trans hTqeq.symm)
          rw [heq', isRectangularBMetric_example34Dist.self] at hpq_pos
          exact lt_irrefl _ hpq_pos
        · exact hgt
      have hq_fin : (q : ℝ) ∈ Example34Fin := (mem_hybridSet34.mp q.2).resolve_right
        fun h ↦ hq1 h.1
      have hq_half : (q : ℝ) ≤ 1 / 2 := (example34Fin_bounds hq_fin).2
      have hTp_coe : (example34Map p : ℝ) = (p : ℝ) ^ (1 / 4 : ℝ) := by simp [example34Map_coe, hp]
      have hTq_coe : (example34Map q : ℝ) = 1 := by simp [example34Map_coe, hq1]
      rw [hTp_coe, hTq_coe]
      simpa only [Real.one_rpow] using
        example34_ineq_of_gt (u := 1) (v := (p : ℝ)) (x := (q : ℝ)) (y := (p : ℝ))
          le_rfl hp_gt (by linarith) (four_mul_rpow_quarter_sub_le le_rfl hp_gt.le)
  by_cases hx1 : 1 ≤ (x : ℝ)
  · exact h_wlog x y hx1 hpos
  · by_cases hy1 : 1 ≤ (y : ℝ)
    · rw [isRectangularBMetric_example34Dist.symm (example34Map x) (example34Map y)] at hpos
      rw [isRectangularBMetric_example34Dist.symm (example34Map x) (example34Map y),
        isRectangularBMetric_example34Dist.symm x y]
      exact h_wlog y x hy1 hpos
    · exfalso
      have hx_coe : (example34Map x : ℝ) = 1 := by simp [example34Map_coe, hx1]
      have hy_coe : (example34Map y : ℝ) = 1 := by simp [example34Map_coe, hy1]
      have heq : example34Map x = example34Map y := Subtype.ext (hx_coe.trans hy_coe.symm)
      rw [heq, isRectangularBMetric_example34Dist.self] at hpos
      exact lt_irrefl _ hpos

/-- `1` is a fixed point of `example34Map`. -/
theorem isFixedPt_example34Map_one :
    IsFixedPt example34Map ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩ := by
  apply Subtype.ext
  simp [example34Map_coe]

/-- `1` is the unique fixed point of `example34Map` in `Example34Set`. -/
theorem eq_one_of_isFixedPt_example34Map {z : Example34Set} (hz : IsFixedPt example34Map z) :
    z = ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩ :=
  isBRecPhiFContractionWith_example34.eq_of_isFixedPt isRectangularBMetric_example34Dist
    hz isFixedPt_example34Map_one

end Example34

/-! ### Example 3.10: Type-$(\Im)$ Contraction on `Example310Set` -/

section Example310

/-- Self-map of Example 3.10: $T(x) = x^{1/6}$ for $x \in [1, 5/2]$ and $T(x) = 1$ on
`Example34Fin`. -/
noncomputable def example310Map (x : Example310Set) : Example310Set :=
  ⟨if 1 ≤ (x : ℝ) then (x : ℝ) ^ (1 / 6 : ℝ) else 1, by
    split_ifs with h
    · right
      have hx_le : (x : ℝ) ≤ 5 / 2 := ((mem_hybridSet34.mp x.2).resolve_left fun hf ↦
        by linarith [(example34Fin_bounds hf).2]).2
      exact ⟨Real.one_le_rpow h (by norm_num),
        (Real.rpow_le_rpow (by linarith) hx_le (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 6 : ℝ) ≤ 1) |>.trans
            (by norm_num))⟩
    · exact Or.inr ⟨le_rfl, by norm_num⟩⟩

/-- Definitional unfolding of `example310Map`. -/
lemma example310Map_def (x : Example310Set) :
    example310Map x = ⟨if 1 ≤ (x : ℝ) then (x : ℝ) ^ (1 / 6 : ℝ) else 1, (example310Map x).2⟩ := rfl

@[simp, grind =]
lemma example310Map_coe (x : Example310Set) :
    (example310Map x : ℝ) = if 1 ≤ (x : ℝ) then (x : ℝ) ^ (1 / 6 : ℝ) else 1 := rfl

/-- Auxiliary Piri–Kumam function $F(t) = \ln(\sqrt{t})$ used in Example 3.10. -/
noncomputable def example310F (t : ℝ) : ℝ := Real.log (Real.sqrt t)

/-- Definitional unfolding of `example310F`. -/
lemma example310F_def (t : ℝ) : example310F t = Real.log (Real.sqrt t) := rfl

@[simp, grind =]
lemma example310F_apply (t : ℝ) : example310F t = Real.log (Real.sqrt t) := rfl

/-- `example310F` ($t \mapsto \ln(\sqrt{t})$) belongs to the Piri–Kumam family $\Im$. -/
theorem isImFunction_example310F : IsImFunction example310F := by
  refine isPiriKumamFunction_of_strictMonoOn ?_ ?_ ?_
  · intro a ha b _ hab
    exact Real.log_lt_log (Real.sqrt_pos.mpr ha) (Real.sqrt_lt_sqrt (mem_Ioi.mp ha).le hab)
  · refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within Real.sqrt ?_ ?_
    · simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
      exact Real.sqrt_pos.mpr hx
  · refine Real.continuousOn_log.comp Real.continuous_sqrt.continuousOn fun x (hx : 0 < x) ↦ ?_
    exact (Real.sqrt_pos.mpr hx).ne'

private lemma six_mul_rpow_sixth_sub_le {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    6 * (v ^ (1 / 6 : ℝ) - u ^ (1 / 6 : ℝ)) ≤ v - u := by
  let a := v ^ (1 / 6 : ℝ)
  let b := u ^ (1 / 6 : ℝ)
  have hb1 : 1 ≤ b := Real.one_le_rpow hu (by norm_num)
  have hba : b ≤ a := Real.rpow_le_rpow (by linarith) hv (by norm_num)
  have ha6 : a ^ 6 = v := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hb6 : b ^ 6 = u := by
    dsimp [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show (1 / 6 : ℝ) * ((6 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hfac : v - u = (a - b) * (a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 +
      a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5) := by
    rw [← ha6, ← hb6]
    ring
  have hge6 : 6 ≤ a ^ 5 + a ^ 4 * b + a ^ 3 * b ^ 2 + a ^ 2 * b ^ 3 + a * b ^ 4 + b ^ 5 := by
    have h1a : 1 ≤ a := hb1.trans hba
    nlinarith [one_le_pow₀ (n := 5) h1a, one_le_pow₀ (n := 4) h1a, one_le_pow₀ (n := 3) h1a,
      one_le_pow₀ (n := 2) h1a, one_le_pow₀ (n := 5) hb1, one_le_pow₀ (n := 4) hb1,
      one_le_pow₀ (n := 3) hb1, one_le_pow₀ (n := 2) hb1]
  rw [hfac, mul_comm 6 _]
  exact mul_le_mul_of_nonneg_left hge6 (sub_nonneg.mpr hba)

private lemma example310_ineq_of_gt {u v x y : ℝ} (hu : 1 ≤ u) (hv : u < v) (hxy : v - u ≤ y - x)
    (h1 : 6 * (v ^ (1 / 6 : ℝ) - u ^ (1 / 6 : ℝ)) ≤ v - u) :
    example310F ((7 / 2 : ℝ) ^ 2 * (v ^ (1 / 6 : ℝ) - u ^ (1 / 6 : ℝ)) ^ 2) +
        1 / (2 + (y - x) ^ 2) ≤ example310F ((y - x) ^ 2) := by
  let a := v ^ (1 / 6 : ℝ)
  let b := u ^ (1 / 6 : ℝ)
  have hba : b < a := Real.rpow_lt_rpow (by linarith) hv (by norm_num)
  have hd_pos : 0 < a - b := sub_pos.mpr hba
  have h6_le : 6 * (a - b) ≤ y - x := h1.trans hxy
  have hyx_pos : 0 < y - x := by linarith
  have hsqrt_lhs : Real.sqrt ((7 / 2 : ℝ) ^ 2 * (a - b) ^ 2) = 7 / 2 * (a - b) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num), Real.sqrt_sq hd_pos.le]
  have hsqrt_rhs : Real.sqrt ((y - x) ^ 2) = y - x := Real.sqrt_sq hyx_pos.le
  have hexp_half_lt : Real.exp (1 / 2) < 12 / 7 := by
    have hsq_lt : Real.exp (1 / 2) ^ 2 < (12 / 7 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
      exact Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos (1 / 2)]
  have hhalf_lt : 1 / 2 < Real.log (12 / 7) := by
    rw [← Real.log_exp (1 / 2)]
    exact Real.log_lt_log (Real.exp_pos (1 / 2)) hexp_half_lt
  have hratio : (7 / 2 : ℝ) * (a - b) * (12 / 7) ≤ y - x := by linarith
  have hlog_le : Real.log ((7 / 2 : ℝ) * (a - b)) + 1 / 2 ≤ Real.log (y - x) := by
    have hlog_prod := Real.log_le_log (by positivity) hratio
    rw [Real.log_mul (by positivity) (by norm_num)] at hlog_prod
    linarith
  have hphi_le : 1 / (2 + (y - x) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (y - x)]
  simp only [example310F_apply]
  rw [hsqrt_lhs, hsqrt_rhs]
  linarith

/-- `example310Map` is a type-$(\Im)$ $(\phi, F)$-contraction on
`(Example310Set, example310Dist)` with $s = 7/2$, $F(t) = \ln(\sqrt{t})$, and
$\phi(t) = 1 / (2 + t)$. -/
theorem isBRecImContractionWith_example310 :
    IsBRecImContractionWith (7 / 2) example310Dist example310F (fun t ↦ 1 / (2 + t))
      example310Map := by
  refine ⟨⟨isImFunction_example310F, isPhiControl_inv_two_add⟩, fun x y hpos ↦ ?_⟩
  have hxy_pos : 0 < example310Dist x y := by
    apply isRectangularBMetric_example310Dist.pos_of_ne
    rintro rfl
    rw [isRectangularBMetric_example310Dist.self] at hpos
    exact lt_irrefl _ hpos
  have hF_mono : example310F (example310Dist x y) ≤
      example310F (brecImMax example310Dist example310Map x y) :=
    (isImFunction_example310F.le_iff_le hxy_pos
      (brecImMax_pos_of_apply_pos isRectangularBMetric_example310Dist hpos)).mpr
      (le_brecImMax_self _ _ x y)
  suffices hbase : ∀ a b : Example310Set, 0 < example310Dist (example310Map a) (example310Map b) →
      example310F ((7 / 2 : ℝ) ^ 2 * example310Dist (example310Map a) (example310Map b)) +
        1 / (2 + example310Dist a b) ≤ example310F (example310Dist a b) from
    (hbase x y hpos).trans hF_mono
  have h_wlog : ∀ p q : Example310Set, 1 ≤ (p : ℝ) →
      0 < example310Dist (example310Map p) (example310Map q) →
      example310F ((7 / 2 : ℝ) ^ 2 * example310Dist (example310Map p) (example310Map q)) +
        1 / (2 + example310Dist p q) ≤ example310F (example310Dist p q) := by
    intro p q hp hpq_pos
    have hp_not : (p : ℝ) ∉ Example34Fin := fun h ↦ by linarith [(example34Fin_bounds h).2]
    have hTp1 : 1 ≤ (example310Map p : ℝ) := by
      simp only [example310Map_coe, hp, ↓reduceIte]
      exact Real.one_le_rpow hp (by norm_num)
    have hTp_not : (example310Map p : ℝ) ∉ Example34Fin :=
      fun h ↦ by linarith [(example34Fin_bounds h).2]
    simp only [example310Dist_apply]
    rw [hybridDist34_eq_sq_of_not_fin fun h ↦ hTp_not h.1,
      hybridDist34_eq_sq_of_not_fin fun h ↦ hp_not h.1]
    by_cases hq1 : 1 ≤ (q : ℝ)
    · have hpq_ne : (p : ℝ) ≠ (q : ℝ) := by
        intro heq
        have heq' : example310Map p = example310Map q :=
          Subtype.ext (by simp [example310Map_coe, heq])
        rw [heq', isRectangularBMetric_example310Dist.self] at hpq_pos
        exact lt_irrefl _ hpq_pos
      have hTp_coe : (example310Map p : ℝ) = (p : ℝ) ^ (1 / 6 : ℝ) := by
        simp [example310Map_coe, hp]
      have hTq_coe : (example310Map q : ℝ) = (q : ℝ) ^ (1 / 6 : ℝ) := by
        simp [example310Map_coe, hq1]
      rcases lt_or_gt_of_ne hpq_ne with hlt | hgt
      · rw [hTp_coe, hTq_coe, show ((p : ℝ) ^ (1 / 6 : ℝ) - (q : ℝ) ^ (1 / 6 : ℝ)) ^ 2 =
            ((q : ℝ) ^ (1 / 6 : ℝ) - (p : ℝ) ^ (1 / 6 : ℝ)) ^ 2 by ring,
          show ((p : ℝ) - (q : ℝ)) ^ 2 = ((q : ℝ) - (p : ℝ)) ^ 2 by ring]
        exact example310_ineq_of_gt hp hlt le_rfl (six_mul_rpow_sixth_sub_le hp hlt.le)
      · rw [hTp_coe, hTq_coe]
        exact example310_ineq_of_gt hq1 hgt le_rfl (six_mul_rpow_sixth_sub_le hq1 hgt.le)
    · have hp_gt : 1 < (p : ℝ) := by
        rcases eq_or_lt_of_le hp with heq | hgt
        · exfalso
          have hTpeq : (example310Map p : ℝ) = 1 := by simp [example310Map_coe, ← heq]
          have hTqeq : (example310Map q : ℝ) = 1 := by simp [example310Map_coe, hq1]
          have heq' : example310Map p = example310Map q := Subtype.ext (hTpeq.trans hTqeq.symm)
          rw [heq', isRectangularBMetric_example310Dist.self] at hpq_pos
          exact lt_irrefl _ hpq_pos
        · exact hgt
      have hq_fin : (q : ℝ) ∈ Example34Fin := (mem_hybridSet34.mp q.2).resolve_right
        fun h ↦ hq1 h.1
      have hq_half : (q : ℝ) ≤ 1 / 2 := (example34Fin_bounds hq_fin).2
      have hTp_coe : (example310Map p : ℝ) = (p : ℝ) ^ (1 / 6 : ℝ) := by
        simp [example310Map_coe, hp]
      have hTq_coe : (example310Map q : ℝ) = 1 := by simp [example310Map_coe, hq1]
      rw [hTp_coe, hTq_coe]
      simpa only [Real.one_rpow] using
        example310_ineq_of_gt (u := 1) (v := (p : ℝ)) (x := (q : ℝ)) (y := (p : ℝ))
          le_rfl hp_gt (by linarith) (six_mul_rpow_sixth_sub_le le_rfl hp_gt.le)
  intro a b hab
  by_cases ha1 : 1 ≤ (a : ℝ)
  · exact h_wlog a b ha1 hab
  · by_cases hb1 : 1 ≤ (b : ℝ)
    · rw [isRectangularBMetric_example310Dist.symm (example310Map a) (example310Map b)] at hab
      rw [isRectangularBMetric_example310Dist.symm (example310Map a) (example310Map b),
        isRectangularBMetric_example310Dist.symm a b]
      exact h_wlog b a hb1 hab
    · exfalso
      have ha_coe : (example310Map a : ℝ) = 1 := by simp [example310Map_coe, ha1]
      have hb_coe : (example310Map b : ℝ) = 1 := by simp [example310Map_coe, hb1]
      have heq : example310Map a = example310Map b := Subtype.ext (ha_coe.trans hb_coe.symm)
      rw [heq, isRectangularBMetric_example310Dist.self] at hab
      exact lt_irrefl _ hab

/-- `1` is a fixed point of `example310Map`. -/
theorem isFixedPt_example310Map_one :
    IsFixedPt example310Map ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩ := by
  apply Subtype.ext
  simp [example310Map_coe]

/-- `1` is the unique fixed point of `example310Map` in `Example310Set`. -/
theorem eq_one_of_isFixedPt_example310Map {z : Example310Set} (hz : IsFixedPt example310Map z) :
    z = ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩ :=
  eq_of_sq_mul_lt_brecImMax isRectangularBMetric_example310Dist
    (sq_mul_dist_apply_lt_brecImMax_of_mono isRectangularBMetric_example310Dist
      isImFunction_example310F.strictMonoOn isPhiControl_inv_two_add
      isBRecImContractionWith_example310.2)
    hz isFixedPt_example310Map_one

end Example310

/-! ### Non-Degenerate Witness for Kannan, Reich, and Linear Contractions -/

section KannanReichLinearWitness

/-- Non-constant self-map on `Example34Set` sending $2 \mapsto 101/100$ and every $x \ne 2$ to $1$.
On the non-$b$-metric $b$-rectangular space `(Example34Set, example34Dist)` with $s = 7/2$, this
mapping simultaneously inhabits Theorems 3.7 and 3.8 and Corollary 3.9. -/
noncomputable def kannanReichExampleMap (x : Example34Set) : Example34Set :=
  if (x : ℝ) = 2 then ⟨101 / 100, Or.inr ⟨by norm_num, by norm_num⟩⟩
  else ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩

/-- Definitional unfolding of `kannanReichExampleMap`. -/
lemma kannanReichExampleMap_def (x : Example34Set) :
    kannanReichExampleMap x =
      if (x : ℝ) = 2 then ⟨101 / 100, Or.inr ⟨by norm_num, by norm_num⟩⟩
      else ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩ := rfl

@[simp, grind =]
lemma kannanReichExampleMap_coe (x : Example34Set) :
    (kannanReichExampleMap x : ℝ) = if (x : ℝ) = 2 then 101 / 100 else 1 := by
  simp only [kannanReichExampleMap_def]
  split_ifs <;> rfl

/-- `kannanReichExampleMap` is non-constant on `Example34Set`. -/
theorem kannanReichExampleMap_ne :
    kannanReichExampleMap ⟨2, Or.inr ⟨by norm_num, le_rfl⟩⟩ ≠
      kannanReichExampleMap ⟨1, Or.inr ⟨le_rfl, by norm_num⟩⟩ := by
  intro h
  have hval := congr_arg Subtype.val h
  norm_num [kannanReichExampleMap_coe] at hval

private lemma kannanReichExampleMap_bounds {x y : Example34Set}
    (hpos : 0 < example34Dist (kannanReichExampleMap x) (kannanReichExampleMap y)) :
    example34Dist (kannanReichExampleMap x) (kannanReichExampleMap y) = 1 / 10000 ∧
      9801 / 10000 ≤ example34Dist x (kannanReichExampleMap x) +
        example34Dist y (kannanReichExampleMap y) := by
  have hTx_not : (kannanReichExampleMap x : ℝ) ∉ Example34Fin := fun h ↦ by
    have hb := (example34Fin_bounds h).2
    rw [kannanReichExampleMap_coe] at hb
    split_ifs at hb <;> linarith
  have hd_img : example34Dist (kannanReichExampleMap x) (kannanReichExampleMap y) =
      ((kannanReichExampleMap x : ℝ) - (kannanReichExampleMap y : ℝ)) ^ 2 := by
    rw [example34Dist_apply, hybridDist34_eq_sq_of_not_fin fun h ↦ hTx_not h.1]
  have hcases : ((x : ℝ) = 2 ∧ (y : ℝ) ≠ 2) ∨ ((x : ℝ) ≠ 2 ∧ (y : ℝ) = 2) := by
    by_cases hx2 : (x : ℝ) = 2 <;> by_cases hy2 : (y : ℝ) = 2
    · exfalso
      simp only [hd_img, kannanReichExampleMap_coe, hx2, hy2, ↓reduceIte] at hpos
      norm_num at hpos
    · exact Or.inl ⟨hx2, hy2⟩
    · exact Or.inr ⟨hx2, hy2⟩
    · exfalso
      simp only [hd_img, kannanReichExampleMap_coe, hx2, hy2, ↓reduceIte] at hpos
      norm_num at hpos
  have hd2 : ∀ z : Example34Set, (z : ℝ) = 2 →
      example34Dist z (kannanReichExampleMap z) = 9801 / 10000 := fun z hz ↦ by
    have hz_not : (z : ℝ) ∉ Example34Fin := fun h ↦ by linarith [(example34Fin_bounds h).2]
    rw [example34Dist_apply, hybridDist34_eq_sq_of_not_fin fun h ↦ hz_not h.1]
    simp only [kannanReichExampleMap_coe, hz, ↓reduceIte]
    norm_num
  rcases hcases with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
  · refine ⟨?_, ?_⟩
    · simp only [hd_img, kannanReichExampleMap_coe, hx2, hy2, ↓reduceIte]
      norm_num
    · linarith [hd2 x hx2, isRectangularBMetric_example34Dist.nonneg y (kannanReichExampleMap y)]
  · refine ⟨?_, ?_⟩
    · simp only [hd_img, kannanReichExampleMap_coe, hx2, hy2, ↓reduceIte]
      norm_num
    · linarith [hd2 y hy2, isRectangularBMetric_example34Dist.nonneg x (kannanReichExampleMap x)]

/-- `kannanReichExampleMap` is a non-constant $(\phi, F)$-Kannan-type $(\Im)$ contraction on the
non-metric complete $b$-rectangular space `(Example34Set, example34Dist)` with $s = 7/2$,
$F = \ln$, and $\phi(t) = \ln 2$ (inhabiting Theorem 3.7). -/
theorem isBRecKannanContractionWith_kannanReichExample :
    IsBRecKannanContractionWith (7 / 2) example34Dist Real.log (fun _ ↦ Real.log 2)
      kannanReichExampleMap := by
  refine ⟨⟨isPiriKumamFunction_real_log, isPhiControl_const (Real.log_pos one_lt_two)⟩,
    fun x y hpos ↦ ?_⟩
  obtain ⟨himg, hsum⟩ := kannanReichExampleMap_bounds hpos
  refine ⟨by linarith, ?_⟩
  rw [himg, ← Real.log_mul (by positivity) two_ne_zero]
  exact Real.log_le_log (by positivity) (by linarith)

/-- `kannanReichExampleMap` is a non-constant $(\phi, F)$-Reich-type contraction on
`(Example34Set, example34Dist)` with $s = 7/2$, $F = \ln$, and $\phi(t) = \ln 2$ (inhabiting
Theorem 3.8). -/
theorem isBRecReichContractionWith_kannanReichExample :
    IsBRecReichContractionWith (7 / 2) example34Dist Real.log (fun _ ↦ Real.log 2)
      kannanReichExampleMap := by
  refine ⟨Or.inl ⟨isWardowskiFunction_real_log, isPhiControl_const (Real.log_pos one_lt_two)⟩,
    fun x y hpos ↦ ?_⟩
  obtain ⟨himg, hsum⟩ := kannanReichExampleMap_bounds hpos
  have hxy_nn := isRectangularBMetric_example34Dist.nonneg x y
  rw [himg, ← Real.log_mul (by positivity) two_ne_zero]
  exact Real.log_le_log (by positivity) (by linarith)

/-- `kannanReichExampleMap` satisfies all hypotheses of Corollary 3.9
(`existsUnique_fixedPt_of_linear_contraction_of_pos`) with $\beta_1 = \beta_2 = \beta_3 = \beta_4 =
1/4 > 0$ on `(Example34Set, example34Dist)`. -/
theorem existsUnique_fixedPt_kannanReichExample_linear :
    ∃! z : Example34Set, IsFixedPt kannanReichExampleMap z := by
  refine existsUnique_fixedPt_of_linear_contraction_of_pos
    isRectangularBMetric_example34Dist (by norm_num) isComplete_example34Dist
    isWardowskiFunction_real_log (isPhiControl_const (Real.log_pos one_lt_two))
    (β₁ := 1 / 4) (β₂ := 1 / 4) (β₃ := 1 / 4) (β₄ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) fun x y hpos ↦ ?_
  obtain ⟨himg, hsum⟩ := kannanReichExampleMap_bounds hpos
  rw [isRectangularBMetric_example34Dist.symm (kannanReichExampleMap x) x,
    isRectangularBMetric_example34Dist.symm (kannanReichExampleMap y) y,
    himg, ← Real.log_mul (by positivity) two_ne_zero]
  exact Real.log_le_log (by positivity)
    (by linarith [isRectangularBMetric_example34Dist.nonneg x y,
      isRectangularBMetric_example34Dist.nonneg y (kannanReichExampleMap x)])

end KannanReichLinearWitness

end Papers.arxiv_2201_05689
