module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_05704.TrigTable
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Secant-Interpolation Integral Bounds for Trigonometric–Quadratic Polynomials

This module establishes Rolle's-theorem chord error bounds and a kernel-reducible integer-scaled
secant-trapezoid integral evaluator (`secantPolyGridSumZ`) for nonnegative parts
`max 0 (trigPolyEval k0 l1 l2 modes x)` of trigonometric–quadratic polynomials
`k_0 + l_1 x + l_2 x^2 + ∑ (c_m cos(f_m π x / 2) + s_m sin(f_m π x / 2))` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2201_05704.hasDerivAt_secant_le`: Rolle's-theorem quadratic chord error bound.
* `Papers.arxiv_2201_05704.trapTermR`, `Papers.arxiv_2201_05704.ceilTrapZ`,
  `Papers.arxiv_2201_05704.trapTermR_le_ceilTrapZ`: piecewise-linear trapezoid integral and
  exact integer ceiling in `10^{-9}` units.
* `Papers.arxiv_2201_05704.trigPolyEval`, `Papers.arxiv_2201_05704.TrigModeEnclosed`,
  `Papers.arxiv_2201_05704.secantPolyGridSumZ`,
  `Papers.arxiv_2201_05704.integral_max_zero_trigPoly_le`: balanced binary-tree trapezoid grid
  evaluator and unconditional real-integral upper bound.
-/

namespace Papers.arxiv_2201_05704

/-! ### Rolle chord error bound and exact piecewise-linear trapezoid integral -/

section SecantIntegral

public section

/-- Rolle's-theorem chord error bound: if `-M₂ ≤ g''(x)` on `[a, b]` with `M₂ ≥ 0`, then
`g(x) ≤ ((b - x)/(b - a)) * g(a) + ((x - a)/(b - a)) * g(b) + M₂ * (b - a)^2 / 8` for all
`x ∈ [a, b]`. -/
theorem hasDerivAt_secant_le {g g' g'' : ℝ → ℝ} {a b M₂ : ℝ} (hab : a < b)
    (hg1 : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hg2 : ∀ x ∈ Set.Icc a b, HasDerivAt g' (g'' x) x)
    (hM₂ : ∀ x ∈ Set.Icc a b, -M₂ ≤ g'' x) (hM₂_nn : 0 ≤ M₂) :
    ∀ x ∈ Set.Icc a b,
      g x ≤ ((b - x) / (b - a)) * g a + ((x - a) / (b - a)) * g b + M₂ * (b - a) ^ 2 / 8 := by
  intro x hx
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases eq_or_lt_of_le hx.1 with hax_eq | hax
  · rw [← hax_eq]
    have hlin : ((b - a) / (b - a)) * g a + ((a - a) / (b - a)) * g b = g a := by
      field_simp [hba.ne']; ring
    rw [hlin]; linarith [show 0 ≤ M₂ * (b - a) ^ 2 / 8 by positivity]
  rcases eq_or_lt_of_le hx.2 with hxb_eq | hxb
  · rw [hxb_eq]
    have hlin : ((b - b) / (b - a)) * g a + ((b - a) / (b - a)) * g b = g b := by
      field_simp [hba.ne']; ring
    rw [hlin]; linarith [show 0 ≤ M₂ * (b - a) ^ 2 / 8 by positivity]
  let L : ℝ → ℝ := fun t ↦ ((b - t) / (b - a)) * g a + ((t - a) / (b - a)) * g b
  let c : ℝ := (g x - L x) / ((x - a) * (b - x))
  let φ : ℝ → ℝ := fun t ↦ g t - L t - c * ((t - a) * (b - t))
  let φ' : ℝ → ℝ := fun t ↦ g' t - (g b - g a) / (b - a) - c * (a + b - 2 * t)
  let φ'' : ℝ → ℝ := fun t ↦ g'' t + 2 * c
  have hL_deriv (t : ℝ) : HasDerivAt L ((g b - g a) / (b - a)) t := by
    have h1 := (((hasDerivAt_const t b).sub (hasDerivAt_id t)).div_const (b - a)).mul_const (g a)
    have h2 := (((hasDerivAt_id t).sub (hasDerivAt_const t a)).div_const (b - a)).mul_const (g b)
    convert h1.add h2 using 1
    · ext s; simp [L]
    · field_simp [hba.ne']; ring
  have hφ_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hq : HasDerivAt (fun s ↦ c * ((s - a) * (b - s))) (c * (a + b - 2 * t)) t := by
      have hm := (((hasDerivAt_id t).sub (hasDerivAt_const t a)).mul
        ((hasDerivAt_const t b).sub (hasDerivAt_id t))).const_mul c
      convert hm using 1
      · ext s; simp
      · dsimp; ring
    exact ((hg1 t ht).sub (hL_deriv t)).sub hq
  have hφ'_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hd := ((hg2 t ht).sub (hasDerivAt_const t ((g b - g a) / (b - a)))).sub
      (((hasDerivAt_const t (a + b)).sub ((hasDerivAt_id t).const_mul 2)).const_mul c)
    convert hd using 1
    · ext s; simp [φ']
    · dsimp [φ'']; ring
  have hφ_cont : ContinuousOn φ (Set.Icc a b) :=
    fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn φ' (Set.Icc a b) :=
    fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt
  have hφa : φ a = 0 := by dsimp [φ, L]; field_simp [hba.ne']; ring
  have hφb : φ b = 0 := by dsimp [φ, L]; field_simp [hba.ne']; ring
  have hden : 0 < (x - a) * (b - x) := mul_pos (sub_pos.mpr hax) (sub_pos.mpr hxb)
  have hφx : φ x = 0 := by
    dsimp [φ, c]; rw [div_mul_cancel₀ _ hden.ne', sub_self]
  obtain ⟨ξ₁, hξ₁, hφ'₁⟩ := exists_hasDerivAt_eq_zero hax
    (hφ_cont.mono (Set.Icc_subset_Icc le_rfl hx.2)) (hφa.trans hφx.symm)
    fun t ht ↦ hφ_deriv t ⟨ht.1.le, ht.2.le.trans hx.2⟩
  obtain ⟨ξ₂, hξ₂, hφ'₂⟩ := exists_hasDerivAt_eq_zero hxb
    (hφ_cont.mono (Set.Icc_subset_Icc hx.1 le_rfl)) (hφx.trans hφb.symm)
    fun t ht ↦ hφ_deriv t ⟨hx.1.trans ht.1.le, ht.2.le⟩
  have hξ12 : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  obtain ⟨ξ, hξ, hφ''ξ⟩ := exists_hasDerivAt_eq_zero hξ12
    (hφ'_cont.mono (Set.Icc_subset_Icc hξ₁.1.le hξ₂.2.le)) (hφ'₁.trans hφ'₂.symm)
    fun t ht ↦ hφ'_deriv t ⟨hξ₁.1.le.trans ht.1.le, ht.2.le.trans hξ₂.2.le⟩
  have hξ_ab : ξ ∈ Set.Icc a b :=
    ⟨hξ₁.1.le.trans hξ.1.le, hξ.2.le.trans hξ₂.2.le⟩
  have hc_le : c ≤ M₂ / 2 := by
    have : φ'' ξ = g'' ξ + 2 * c := rfl
    linarith [hM₂ ξ hξ_ab]
  have hprod_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
    linarith [sq_nonneg (2 * x - a - b)]
  have hdiff : g x - L x = c * ((x - a) * (b - x)) := by
    dsimp [c]; rw [div_mul_cancel₀ _ hden.ne']
  have hbound : c * ((x - a) * (b - x)) ≤ (M₂ / 2) * ((b - a) ^ 2 / 4) := by
    rcases le_or_gt c 0 with hc0 | hc0
    · exact (mul_nonpos_of_nonpos_of_nonneg hc0 hden.le).trans (by positivity)
    · exact mul_le_mul hc_le hprod_le hden.le (by positivity)
  linarith [show (M₂ / 2) * ((b - a) ^ 2 / 4) = M₂ * (b - a) ^ 2 / 8 by ring]

/-- Exact piecewise-linear trapezoid integral of `max 0 (L_{u,v})` on an interval of length `dx`. -/
noncomputable def trapTermR (u v dx : ℝ) : ℝ :=
  if u ≤ 0 ∧ v ≤ 0 then 0
  else if 0 ≤ u ∧ 0 ≤ v then (u + v) * dx / 2
  else (max u v) ^ 2 * dx / (2 * (max u v - min u v))

private lemma trapTermR_nonneg {u v dx : ℝ} (hdx : 0 ≤ dx) : 0 ≤ trapTermR u v dx := by
  unfold trapTermR
  split_ifs with h1 h2
  · exact le_rfl
  · exact div_nonneg (mul_nonneg (add_nonneg h2.1 h2.2) hdx) (by norm_num)
  · have hlt : min u v < max u v := by
      rw [min_lt_max]
      rintro rfl
      by_cases hu : u ≤ 0
      · exact h1 ⟨hu, hu⟩
      · exact h2 ⟨le_of_not_ge hu, le_of_not_ge hu⟩
    exact div_nonneg (mul_nonneg (sq_nonneg _) hdx) (by linarith)

private lemma integral_max_zero_linear_le_trapTermR {a b u v : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, max 0 (((b - t) / (b - a)) * u + ((t - a) / (b - a)) * v) ≤
      trapTermR u v (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp only [intervalIntegral.integral_same, sub_self]
    exact trapTermR_nonneg le_rfl
  have hba : 0 < b - a := sub_pos.mpr hlt
  let L : ℝ → ℝ := fun t ↦ ((b - t) / (b - a)) * u + ((t - a) / (b - a)) * v
  have hLcont : Continuous L := by unfold L; fun_prop
  have hmcont : Continuous (fun t ↦ max 0 (L t)) := continuous_const.max hLcont
  have hL_int (p q : ℝ) :
      ∫ t in p..q, L t = (((b - (p + q) / 2) / (b - a)) * u +
        (((p + q) / 2 - a) / (b - a)) * v) * (q - p) := by
    have hL_eq (t : ℝ) : L t = (b / (b - a) * u - a / (b - a) * v) +
        ((v - u) / (b - a)) * t := by
      unfold L; field_simp [hba.ne']; ring
    simp_rw [hL_eq]
    rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by fun_prop : Continuous fun t : ℝ ↦ ((v - u) / (b - a)) * t).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      smul_eq_mul]
    field_simp [hba.ne']; ring
  unfold trapTermR
  split_ifs with h1 h2
  · have hnonpos : ∀ t ∈ Set.uIcc a b, max 0 (L t) = 0 := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have hLle : L t ≤ 0 := by
        unfold L
        have c1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba.le
        have c2 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
        nlinarith [h1.1, h1.2]
      exact max_eq_left hLle
    rw [intervalIntegral.integral_congr hnonpos, intervalIntegral.integral_zero]
  · have hpos : ∀ t ∈ Set.uIcc a b, max 0 (L t) = L t := fun t ht ↦ by
      rw [Set.uIcc_of_le hab] at ht
      have hLge : 0 ≤ L t := by
        unfold L
        have c1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba.le
        have c2 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
        nlinarith [h2.1, h2.2]
      exact max_eq_right hLge
    rw [intervalIntegral.integral_congr hpos, hL_int]
    exact le_of_eq (by field_simp [hba.ne']; ring)
  · have hmixed : (u < 0 ∧ 0 < v) ∨ (v < 0 ∧ 0 < u) := by
      simp only [not_and_or, not_le] at h1 h2
      rcases h1 with hu | hv <;> rcases h2 with hu' | hv'
      · exact absurd (hu.trans hu') (lt_irrefl _)
      · exact Or.inr ⟨hv', hu⟩
      · exact Or.inl ⟨hu', hv⟩
      · exact absurd (hv.trans hv') (lt_irrefl _)
    rcases hmixed with ⟨hu0, hv0⟩ | ⟨hv0, hu0⟩
    · have hvu : 0 < v - u := by linarith
      let t₀ : ℝ := a + (-u / (v - u)) * (b - a)
      have hat₀ : a ≤ t₀ := by
        dsimp [t₀]
        have : 0 ≤ -u / (v - u) := div_nonneg (by linarith) hvu.le
        nlinarith
      have ht₀b : t₀ ≤ b := by
        dsimp [t₀]
        have : -u / (v - u) ≤ 1 := (div_le_one hvu).mpr (by linarith)
        nlinarith
      have hL_left : ∀ t ∈ Set.uIcc a t₀, max 0 (L t) = 0 := fun t ht ↦ by
        rw [Set.uIcc_of_le hat₀] at ht
        have hle : L t ≤ 0 := by
          have : L t = ((v - u) / (b - a)) * (t - t₀) := by
            unfold L; dsimp [t₀]; field_simp [hba.ne', hvu.ne']; ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hvu.le hba.le) (by linarith [ht.2])
        exact max_eq_left hle
      have hL_right : ∀ t ∈ Set.uIcc t₀ b, max 0 (L t) = L t := fun t ht ↦ by
        rw [Set.uIcc_of_le ht₀b] at ht
        have hge : 0 ≤ L t := by
          have : L t = ((v - u) / (b - a)) * (t - t₀) := by
            unfold L; dsimp [t₀]; field_simp [hba.ne', hvu.ne']; ring
          rw [this]
          exact mul_nonneg (div_nonneg hvu.le hba.le) (by linarith [ht.1])
        exact max_eq_right hge
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hmcont.intervalIntegrable a t₀) (hmcont.intervalIntegrable t₀ b),
        intervalIntegral.integral_congr hL_left, intervalIntegral.integral_zero,
        zero_add, intervalIntegral.integral_congr hL_right, hL_int]
      have hmax : max u v = v := max_eq_right (by linarith)
      have hmin : min u v = u := min_eq_left (by linarith)
      rw [hmax, hmin]; dsimp [t₀]
      exact le_of_eq (by field_simp [hba.ne', hvu.ne']; ring)
    · have huv : 0 < u - v := by linarith
      let t₀ : ℝ := a + (u / (u - v)) * (b - a)
      have hat₀ : a ≤ t₀ := by
        dsimp [t₀]
        have : 0 ≤ u / (u - v) := div_nonneg hu0.le huv.le
        nlinarith
      have ht₀b : t₀ ≤ b := by
        dsimp [t₀]
        have : u / (u - v) ≤ 1 := (div_le_one huv).mpr (by linarith)
        nlinarith
      have hL_left : ∀ t ∈ Set.uIcc a t₀, max 0 (L t) = L t := fun t ht ↦ by
        rw [Set.uIcc_of_le hat₀] at ht
        have hge : 0 ≤ L t := by
          have : L t = ((u - v) / (b - a)) * (t₀ - t) := by
            unfold L; dsimp [t₀]; field_simp [hba.ne', huv.ne']; ring
          rw [this]
          exact mul_nonneg (div_nonneg huv.le hba.le) (by linarith [ht.2])
        exact max_eq_right hge
      have hL_right : ∀ t ∈ Set.uIcc t₀ b, max 0 (L t) = 0 := fun t ht ↦ by
        rw [Set.uIcc_of_le ht₀b] at ht
        have hle : L t ≤ 0 := by
          have : L t = ((u - v) / (b - a)) * (t₀ - t) := by
            unfold L; dsimp [t₀]; field_simp [hba.ne', huv.ne']; ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg huv.le hba.le) (by linarith [ht.1])
        exact max_eq_left hle
      rw [← intervalIntegral.integral_add_adjacent_intervals
          (hmcont.intervalIntegrable a t₀) (hmcont.intervalIntegrable t₀ b),
        intervalIntegral.integral_congr hL_right, intervalIntegral.integral_zero,
        add_zero, intervalIntegral.integral_congr hL_left, hL_int]
      have hmax : max u v = u := max_eq_left (by linarith)
      have hmin : min u v = v := min_eq_right (by linarith)
      rw [hmax, hmin]; dsimp [t₀]
      exact le_of_eq (by field_simp [hba.ne', huv.ne']; ring)

end

@[expose] public section

/-- Ceiling division `(a + d - 1) / d` in `ℤ` for `0 < d`. -/
def ceilDivZ (a : ℤ) (d : ℕ) : ℤ := (a + (d : ℤ) - 1) / (d : ℤ)

/-- Ceiling division `(a + d - 1) / d` in `ℕ`. -/
def ceilDivNat (a d : ℕ) : ℕ := (a + d - 1) / d

/-- Integer-scaled secant trapezoid ceiling in `10^{-9}` units on a subinterval of length
`dxN / dxD`, given endpoint upper bounds `fa14, fb14` in `10^{-14}` units. -/
def ceilTrapZ (fa14 fb14 : ℤ) (dxN dxD : ℕ) : ℕ :=
  let denScale := dxD * 100000
  if fa14 ≤ 0 ∧ fb14 ≤ 0 then 0
  else if 0 ≤ fa14 ∧ 0 ≤ fb14 then
    ceilDivNat ((fa14 + fb14).toNat * dxN) (2 * denScale)
  else
    let hm := max fa14 fb14
    let hn := min fa14 fb14
    ceilDivNat (hm.toNat * hm.toNat * dxN) (2 * (hm - hn).toNat * denScale)

end

public section

theorem real_le_ceilDivZ_mul {a : ℤ} {d : ℕ} (hd : 0 < d) :
    (a : ℝ) ≤ (ceilDivZ a d : ℝ) * (d : ℝ) := by
  have hdZ : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
  have hmod := Int.mul_ediv_add_emod (a + (d : ℤ) - 1) (d : ℤ)
  have hrem := Int.emod_lt_of_pos (a + (d : ℤ) - 1) hdZ
  have hineq : a ≤ (d : ℤ) * ceilDivZ a d := by
    unfold ceilDivZ; omega
  exact_mod_cast hineq.trans_eq (mul_comm (d : ℤ) _)

theorem real_le_ceilDivNat_mul {a d : ℕ} (hd : 0 < d) :
    (a : ℝ) ≤ (ceilDivNat a d : ℝ) * (d : ℝ) := by
  have h : a ≤ d * ceilDivNat a d := by
    unfold ceilDivNat
    have hrem := Nat.mod_lt (a + d - 1) hd
    have hdiv := Nat.div_add_mod (a + d - 1) d
    omega
  exact_mod_cast h.trans_eq (mul_comm d _)

theorem trapTermR_le_ceilTrapZ {fa14 fb14 : ℤ} {dxN dxD : ℕ} (hdxD : 0 < dxD) :
    trapTermR ((fa14 : ℝ) / 10 ^ 14) ((fb14 : ℝ) / 10 ^ 14) ((dxN : ℝ) / (dxD : ℝ)) ≤
      (ceilTrapZ fa14 fb14 dxN dxD : ℝ) / 10 ^ 9 := by
  unfold trapTermR ceilTrapZ
  have hdxD_R : (0 : ℝ) < (dxD : ℝ) := Nat.cast_pos.mpr hdxD
  have h14_0 : (0 : ℝ) < (10 : ℝ) ^ 14 := by positivity
  have h9_0 : (0 : ℝ) < (10 : ℝ) ^ 9 := by positivity
  have hfa_iff : (fa14 : ℝ) / 10 ^ 14 ≤ 0 ↔ fa14 ≤ 0 := by
    rw [div_le_iff₀ h14_0, zero_mul]; exact_mod_cast Iff.rfl
  have hfb_iff : (fb14 : ℝ) / 10 ^ 14 ≤ 0 ↔ fb14 ≤ 0 := by
    rw [div_le_iff₀ h14_0, zero_mul]; exact_mod_cast Iff.rfl
  have hfa_ge : 0 ≤ (fa14 : ℝ) / 10 ^ 14 ↔ 0 ≤ fa14 := by
    rw [le_div_iff₀ h14_0, zero_mul]; exact_mod_cast Iff.rfl
  have hfb_ge : 0 ≤ (fb14 : ℝ) / 10 ^ 14 ↔ 0 ≤ fb14 := by
    rw [le_div_iff₀ h14_0, zero_mul]; exact_mod_cast Iff.rfl
  simp only [hfa_iff, hfb_iff, hfa_ge, hfb_ge]
  split_ifs with h1 h2
  · norm_num
  · have hden_pos : 0 < 2 * (dxD * 100000) := by positivity
    have hceil := real_le_ceilDivNat_mul (a := (fa14 + fb14).toNat * dxN) hden_pos
    have hnn : 0 ≤ fa14 + fb14 := add_nonneg h2.1 h2.2
    have htoNat : ((fa14 + fb14).toNat : ℝ) = (fa14 : ℝ) + (fb14 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [Nat.cast_mul, htoNat] at hceil
    rw [le_div_iff₀ h9_0]
    calc
      ((fa14 : ℝ) / 10 ^ 14 + (fb14 : ℝ) / 10 ^ 14) * ((dxN : ℝ) / (dxD : ℝ)) / 2 * 10 ^ 9
          = ((fa14 : ℝ) + (fb14 : ℝ)) * (dxN : ℝ) / (2 * (dxD : ℝ) * 100000) := by
            field_simp [hdxD_R.ne']; ring
      _ ≤ (ceilDivNat ((fa14 + fb14).toNat * dxN) (2 * (dxD * 100000)) : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            convert hceil using 1; push_cast; ring
  · have hmixed : (fa14 < 0 ∧ 0 < fb14) ∨ (fb14 < 0 ∧ 0 < fa14) := by
      simp only [not_and_or, not_le] at h1 h2
      rcases h1 with ha | hb <;> rcases h2 with ha' | hb'
      · exact absurd (ha.trans ha') (lt_irrefl _)
      · exact Or.inr ⟨hb', ha⟩
      · exact Or.inl ⟨ha', hb⟩
      · exact absurd (hb.trans hb') (lt_irrefl _)
    have hm_pos : 0 < max fa14 fb14 := by rcases hmixed with ⟨_, h⟩ | ⟨_, h⟩ <;> positivity
    have hn_neg : min fa14 fb14 < 0 := by
      rcases hmixed with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact min_lt_of_left_lt h; exact min_lt_of_right_lt h]
    have hdiff_pos : 0 < max fa14 fb14 - min fa14 fb14 := sub_pos.mpr (hn_neg.trans hm_pos)
    have hden_pos : 0 < 2 * (max fa14 fb14 - min fa14 fb14).toNat * (dxD * 100000) :=
      mul_pos (mul_pos (by decide) (Int.lt_toNat.mpr hdiff_pos)) (by positivity)
    have hceil := real_le_ceilDivNat_mul
      (a := (max fa14 fb14).toNat * (max fa14 fb14).toNat * dxN) hden_pos
    have hm_cast : ((max fa14 fb14).toNat : ℝ) = (max fa14 fb14 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_pos.le
    have hd_cast : ((max fa14 fb14 - min fa14 fb14).toNat : ℝ) =
        (max fa14 fb14 : ℝ) - (min fa14 fb14 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hdiff_pos.le
    have hmax_r : max ((fa14 : ℝ) / 10 ^ 14) ((fb14 : ℝ) / 10 ^ 14) =
        (max fa14 fb14 : ℝ) / 10 ^ 14 := by
      rcases le_total fa14 fb14 with h | h
      · have hR : (fa14 : ℝ) ≤ (fb14 : ℝ) := by exact_mod_cast h
        have hr : (fa14 : ℝ) / 10 ^ 14 ≤ (fb14 : ℝ) / 10 ^ 14 :=
          div_le_div_of_nonneg_right hR h14_0.le
        rw [max_eq_right hr, max_eq_right hR]
      · have hR : (fb14 : ℝ) ≤ (fa14 : ℝ) := by exact_mod_cast h
        have hr : (fb14 : ℝ) / 10 ^ 14 ≤ (fa14 : ℝ) / 10 ^ 14 :=
          div_le_div_of_nonneg_right hR h14_0.le
        rw [max_eq_left hr, max_eq_left hR]
    have hmin_r : min ((fa14 : ℝ) / 10 ^ 14) ((fb14 : ℝ) / 10 ^ 14) =
        (min fa14 fb14 : ℝ) / 10 ^ 14 := by
      rcases le_total fa14 fb14 with h | h
      · have hR : (fa14 : ℝ) ≤ (fb14 : ℝ) := by exact_mod_cast h
        have hr : (fa14 : ℝ) / 10 ^ 14 ≤ (fb14 : ℝ) / 10 ^ 14 :=
          div_le_div_of_nonneg_right hR h14_0.le
        rw [min_eq_left hr, min_eq_left hR]
      · have hR : (fb14 : ℝ) ≤ (fa14 : ℝ) := by exact_mod_cast h
        have hr : (fb14 : ℝ) / 10 ^ 14 ≤ (fa14 : ℝ) / 10 ^ 14 :=
          div_le_div_of_nonneg_right hR h14_0.le
        rw [min_eq_right hr, min_eq_right hR]
    rw [hmax_r, hmin_r, le_div_iff₀ h9_0]
    have hdiff_R : (0 : ℝ) < (max fa14 fb14 : ℝ) - (min fa14 fb14 : ℝ) := by
      exact_mod_cast hdiff_pos
    calc
      ((max fa14 fb14 : ℝ) / 10 ^ 14) ^ 2 * ((dxN : ℝ) / (dxD : ℝ)) /
          (2 * ((max fa14 fb14 : ℝ) / 10 ^ 14 - (min fa14 fb14 : ℝ) / 10 ^ 14)) * 10 ^ 9
          = ((max fa14 fb14 : ℝ) * (max fa14 fb14 : ℝ) * (dxN : ℝ)) /
              (2 * ((max fa14 fb14 : ℝ) - (min fa14 fb14 : ℝ)) * ((dxD : ℝ) * 100000)) := by
            field_simp [hdxD_R.ne', hdiff_R.ne']; ring
      _ ≤ (ceilDivNat ((max fa14 fb14).toNat * (max fa14 fb14).toNat * dxN)
            (2 * (max fa14 fb14 - min fa14 fb14).toNat * (dxD * 100000)) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          simp only [Nat.cast_mul, hm_cast, hd_cast] at hceil
          convert hceil using 1

end

end SecantIntegral

/-! ### Balanced binary-tree trapezoid grid evaluation and general polynomial soundness -/

section TrigPolySecant

@[expose] public section

/-- Upper bound (`10^{-14}` scale) on the product `a * b` of intervals `[aLo, aHi] * 10^{-7}`
and `[bLo, bHi] * 10^{-7}`. -/
def mulIntIntervalUB (aLo aHi bLo bHi : ℤ) : ℤ :=
  if aLo = aHi then (if 0 ≤ aLo then aLo * bHi else aLo * bLo)
  else max (max (aLo * bLo) (aLo * bHi)) (max (aHi * bLo) (aHi * bHi))

/-- Integer-interval evaluation (`10^{-14}` scale) of trigonometric modes at grid index `j`. -/
def evalModesUB14 (j r0 rStep : ℕ) : List (ℕ × ℤ × ℤ × ℤ × ℤ) → ℤ
  | [] => 0
  | (f, cLo, cHi, sLo, sHi) :: rest =>
    let r := f * (r0 + j * rStep)
    let cTerm := if cLo = 0 ∧ cHi = 0 then 0 else mulIntIntervalUB cLo cHi (cosLB r) (cosUB r)
    let sTerm := if sLo = 0 ∧ sHi = 0 then 0 else mulIntIntervalUB sLo sHi (sinLB r) (sinUB r)
    cTerm + sTerm + evalModesUB14 j r0 rStep rest

/-- Conservative chord error margin (`10^{-14}` scale) `⌈M_2 dx^2 / 8⌉` from second-derivative
bounds. -/
def secantEps14 (l2Z : ℤ) (dxN dxD : ℕ) (modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)) : ℤ :=
  let piHiZ := 314159266
  let termQuad := ceilDivNat (2 * l2Z.natAbs * 10 ^ 9 * dxN ^ 2) (8 * dxD ^ 2)
  let trigSum := (modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
    f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum
  let termTrig := ceilDivNat (trigSum * piHiZ ^ 2 * dxN ^ 2) (32 * dxD ^ 2 * 10 ^ 9)
  ((termQuad + termTrig : ℕ) : ℤ)

/-- Pointwise upper bound (`10^{-14}` scale) for `trigPolyEval + M_2 dx^2 / 8` at grid index `j`. -/
def polyPointUB14 (x0N : ℤ) (dxN dxD : ℕ) (k0Z l1Z l2Z : ℤ)
    (r0 rStep : ℕ) (modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)) (eps14 : ℤ) (j : ℕ) : ℤ :=
  let xn := x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)
  let pNum := 10 ^ 9 * (k0Z * (dxD : ℤ) ^ 2 + l1Z * xn * (dxD : ℤ) + l2Z * xn ^ 2)
  let p14 := ceilDivZ pNum (dxD ^ 2)
  p14 + evalModesUB14 j r0 rStep modesI + eps14

/-- Balanced binary-tree sum of trapezoid bounds over `2^d - 1` interior subintervals,
returning `(sum, g(lo), g(lo + 2^d - 1))`. -/
def sumTrapPow2 (d lo : ℕ) (g : ℕ → ℤ) (dxN dxD : ℕ) : ℕ × ℤ × ℤ :=
  match d with
  | 0 => let v := g lo; (0, v, v)
  | d + 1 =>
    let L := sumTrapPow2 d lo g dxN dxD
    let R := sumTrapPow2 d (lo + 2 ^ d) g dxN dxD
    (L.1 + ceilTrapZ L.2.2 R.2.1 dxN dxD + R.1, L.2.1, R.2.2)

/-- Integer-scaled secant integral upper bound (`10^{-9}` units) for a trigonometric–quadratic
polynomial on `[x0, x0 + 2^d * (dxN / dxD)]`. -/
def secantPolyGridSumZ (d : ℕ) (x0N : ℤ) (dxN dxD : ℕ) (k0Z l1Z l2Z : ℤ)
    (r0 rStep : ℕ) (modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)) : ℕ :=
  let eps14 := secantEps14 l2Z dxN dxD modesI
  let g := polyPointUB14 x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI eps14
  let res := sumTrapPow2 d 0 g dxN dxD
  res.1 + ceilTrapZ res.2.2 (g (2 ^ d)) dxN dxD

end

public section

/-- Trigonometric–quadratic polynomial
`k_0 + l_1 x + l_2 x^2 + ∑ (c_m cos(f_m π x / 2) + s_m sin(f_m π x / 2))`. -/
noncomputable def trigPolyEval (k0 l1 l2 : ℝ) (modes : List (ℕ × ℝ × ℝ)) (x : ℝ) : ℝ :=
  k0 + l1 * x + l2 * x ^ 2 +
    (modes.map fun m ↦ m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
      m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)).sum

/-- Pointwise evaluation of `trigPolyEval`. -/
@[simp]
theorem trigPolyEval_apply (k0 l1 l2 : ℝ) (modes : List (ℕ × ℝ × ℝ)) (x : ℝ) :
    trigPolyEval k0 l1 l2 modes x = k0 + l1 * x + l2 * x ^ 2 +
      (modes.map fun m ↦ m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
        m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)).sum := by
  rfl

private lemma continuous_trigPolyEval (k0 l1 l2 : ℝ) (modes : List (ℕ × ℝ × ℝ)) :
    Continuous (trigPolyEval k0 l1 l2 modes) := by
  unfold trigPolyEval
  refine Continuous.add (by fun_prop) ?_
  induction modes with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons m ms ih => simp only [List.map_cons, List.sum_cons]; exact Continuous.add (by fun_prop) ih

private lemma hasDerivAt_trigPolyEval (k0 l1 l2 : ℝ) (modes : List (ℕ × ℝ × ℝ)) (x : ℝ) :
    HasDerivAt (trigPolyEval k0 l1 l2 modes)
      (l1 + 2 * l2 * x + (modes.map fun m ↦
        -(m.2.1 * ((m.1 : ℝ) * Real.pi / 2) * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)) +
          m.2.2 * ((m.1 : ℝ) * Real.pi / 2) * Real.cos ((m.1 : ℝ) * Real.pi * x / 2)).sum) x := by
  unfold trigPolyEval
  have hpoly : HasDerivAt (fun t ↦ k0 + l1 * t + l2 * t ^ 2) (l1 + 2 * l2 * x) x := by
    have h := ((hasDerivAt_const x k0).add ((hasDerivAt_id x).const_mul l1)).add
      ((hasDerivAt_pow 2 x).const_mul l2)
    convert h using 1
    · ext s; simp
    · simp; ring
  refine hpoly.add ?_
  induction modes with
  | nil => simp only [List.map_nil, List.sum_nil]; exact hasDerivAt_const x 0
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons]
    have harg : HasDerivAt (fun t ↦ (m.1 : ℝ) * Real.pi * t / 2) ((m.1 : ℝ) * Real.pi / 2) x := by
      convert ((hasDerivAt_id x).const_mul ((m.1 : ℝ) * Real.pi)).div_const 2 using 1
      · ext s; simp
      · ring
    have hc := (harg.cos).const_mul m.2.1
    have hs := (harg.sin).const_mul m.2.2
    have hm : HasDerivAt (fun t ↦ m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * t / 2) +
          m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * t / 2))
        (-(m.2.1 * ((m.1 : ℝ) * Real.pi / 2) * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)) +
          m.2.2 * ((m.1 : ℝ) * Real.pi / 2) * Real.cos ((m.1 : ℝ) * Real.pi * x / 2)) x := by
      convert hc.add hs using 1; ring
    exact hm.add ih

private lemma hasDerivAt_trigPolyEval_snd (_k0 l1 l2 : ℝ) (modes : List (ℕ × ℝ × ℝ)) (x : ℝ) :
    HasDerivAt (fun t ↦ l1 + 2 * l2 * t + (modes.map fun m ↦
        -(m.2.1 * ((m.1 : ℝ) * Real.pi / 2) * Real.sin ((m.1 : ℝ) * Real.pi * t / 2)) +
          m.2.2 * ((m.1 : ℝ) * Real.pi / 2) * Real.cos ((m.1 : ℝ) * Real.pi * t / 2)).sum)
      (2 * l2 - (modes.map fun m ↦ ((m.1 : ℝ) * Real.pi / 2) ^ 2 *
        (m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
          m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2))).sum) x := by
  have hpoly : HasDerivAt (fun t ↦ l1 + 2 * l2 * t) (2 * l2) x := by
    convert (hasDerivAt_const x l1).add ((hasDerivAt_id x).const_mul (2 * l2)) using 1
    · ext s; simp
    · ring
  have hneg : HasDerivAt (fun t ↦ (modes.map fun m ↦
      -(m.2.1 * ((m.1 : ℝ) * Real.pi / 2) * Real.sin ((m.1 : ℝ) * Real.pi * t / 2)) +
        m.2.2 * ((m.1 : ℝ) * Real.pi / 2) * Real.cos ((m.1 : ℝ) * Real.pi * t / 2)).sum)
      (-(modes.map fun m ↦ ((m.1 : ℝ) * Real.pi / 2) ^ 2 *
        (m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
          m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2))).sum) x := by
    induction modes with
    | nil => simp only [List.map_nil, List.sum_nil, neg_zero]; exact hasDerivAt_const x 0
    | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, neg_add_rev]
      have harg : HasDerivAt (fun t ↦ (m.1 : ℝ) * Real.pi * t / 2) ((m.1 : ℝ) * Real.pi / 2) x := by
        convert ((hasDerivAt_id x).const_mul ((m.1 : ℝ) * Real.pi)).div_const 2 using 1
        · ext s; simp
        · ring
      have hc := (harg.sin).const_mul (-(m.2.1 * ((m.1 : ℝ) * Real.pi / 2)))
      have hs := (harg.cos).const_mul (m.2.2 * ((m.1 : ℝ) * Real.pi / 2))
      have hm : HasDerivAt (fun t ↦
            -(m.2.1 * ((m.1 : ℝ) * Real.pi / 2) * Real.sin ((m.1 : ℝ) * Real.pi * t / 2)) +
              m.2.2 * ((m.1 : ℝ) * Real.pi / 2) * Real.cos ((m.1 : ℝ) * Real.pi * t / 2))
          (-(((m.1 : ℝ) * Real.pi / 2) ^ 2 *
            (m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
              m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)))) x := by
        convert hc.add hs using 1
        · ext s; simp
        · ring
      convert hm.add ih using 1; ring
  exact hpoly.add hneg

/-- Predicate asserting that an integer-interval mode `(f, cLoZ, cHiZ, sLoZ, sHiZ)` (`10^{-7}`
scale) encloses a real trig mode `(f, cc, cs)`. -/
def TrigModeEnclosed (m : ℕ × ℝ × ℝ) (mi : ℕ × ℤ × ℤ × ℤ × ℤ) : Prop :=
  m.1 = mi.1 ∧ (mi.2.1 : ℝ) / 10 ^ 7 ≤ m.2.1 ∧ m.2.1 ≤ (mi.2.2.1 : ℝ) / 10 ^ 7 ∧
    (mi.2.2.2.1 : ℝ) / 10 ^ 7 ≤ m.2.2 ∧ m.2.2 ≤ (mi.2.2.2.2 : ℝ) / 10 ^ 7

/-- Equivalence characterization for `TrigModeEnclosed`. -/
theorem trigModeEnclosed_iff (m : ℕ × ℝ × ℝ) (mi : ℕ × ℤ × ℤ × ℤ × ℤ) :
    TrigModeEnclosed m mi ↔
      m.1 = mi.1 ∧ (mi.2.1 : ℝ) / 10 ^ 7 ≤ m.2.1 ∧ m.2.1 ≤ (mi.2.2.1 : ℝ) / 10 ^ 7 ∧
        (mi.2.2.2.1 : ℝ) / 10 ^ 7 ≤ m.2.2 ∧ m.2.2 ≤ (mi.2.2.2.2 : ℝ) / 10 ^ 7 := by
  rfl

private lemma mul_le_mulIntIntervalUB {aLo aHi bLo bHi : ℤ} {a b : ℝ}
    (ha : (aLo : ℝ) / 10 ^ 7 ≤ a ∧ a ≤ (aHi : ℝ) / 10 ^ 7)
    (hb : (bLo : ℝ) / 10 ^ 7 ≤ b ∧ b ≤ (bHi : ℝ) / 10 ^ 7) :
    a * b ≤ (mulIntIntervalUB aLo aHi bLo bHi : ℝ) / 10 ^ 14 := by
  have h7 : (0 : ℝ) < (10 : ℝ) ^ 7 := by positivity
  have h14 : (10 : ℝ) ^ 14 = (10 : ℝ) ^ 7 * (10 : ℝ) ^ 7 := by norm_num
  rw [h14]
  unfold mulIntIntervalUB
  split_ifs with heq h0
  · subst heq
    have ha_eq : a = (aLo : ℝ) / 10 ^ 7 := le_antisymm ha.2 ha.1
    have ha_nn : 0 ≤ (aLo : ℝ) / 10 ^ 7 :=
      div_nonneg (by exact_mod_cast h0 : (0 : ℝ) ≤ (aLo : ℝ)) h7.le
    rw [ha_eq]
    calc
      (aLo : ℝ) / 10 ^ 7 * b ≤ (aLo : ℝ) / 10 ^ 7 * ((bHi : ℝ) / 10 ^ 7) :=
        mul_le_mul_of_nonneg_left hb.2 ha_nn
      _ = ((aLo * bHi : ℤ) : ℝ) / (10 ^ 7 * 10 ^ 7) := by push_cast; rw [div_mul_div_comm]
  · subst heq
    have ha_eq : a = (aLo : ℝ) / 10 ^ 7 := le_antisymm ha.2 ha.1
    have ha_np : (aLo : ℝ) / 10 ^ 7 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (by exact_mod_cast (le_of_not_ge h0) : (aLo : ℝ) ≤ 0) h7.le
    rw [ha_eq]
    calc
      (aLo : ℝ) / 10 ^ 7 * b ≤ (aLo : ℝ) / 10 ^ 7 * ((bLo : ℝ) / 10 ^ 7) :=
        mul_le_mul_of_nonpos_left hb.1 ha_np
      _ = ((aLo * bLo : ℤ) : ℝ) / (10 ^ 7 * 10 ^ 7) := by push_cast; rw [div_mul_div_comm]
  · push_cast
    have h1 : a * b ≤ max ((aLo : ℝ) / 10 ^ 7 * b) ((aHi : ℝ) / 10 ^ 7 * b) := by
      rcases le_or_gt 0 b with hb0 | hb0
      · exact (mul_le_mul_of_nonneg_right ha.2 hb0).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right ha.1 hb0.le).trans (le_max_left _ _)
    have hlo : (aLo : ℝ) / 10 ^ 7 * b ≤
        max (((aLo : ℝ) * (bLo : ℝ)) / (10 ^ 7 * 10 ^ 7))
            (((aLo : ℝ) * (bHi : ℝ)) / (10 ^ 7 * 10 ^ 7)) := by
      rcases le_or_gt 0 aLo with ha0 | ha0
      · have hmul := mul_le_mul_of_nonneg_left hb.2
          (div_nonneg (by exact_mod_cast ha0 : (0 : ℝ) ≤ (aLo : ℝ)) h7.le)
        refine hmul.trans ?_
        rw [div_mul_div_comm]; exact le_max_right _ _
      · have hmul := mul_le_mul_of_nonpos_left hb.1
          (div_nonpos_of_nonpos_of_nonneg
            (by exact_mod_cast ha0.le : (aLo : ℝ) ≤ 0) h7.le)
        refine hmul.trans ?_
        rw [div_mul_div_comm]; exact le_max_left _ _
    have hhi : (aHi : ℝ) / 10 ^ 7 * b ≤
        max (((aHi : ℝ) * (bLo : ℝ)) / (10 ^ 7 * 10 ^ 7))
            (((aHi : ℝ) * (bHi : ℝ)) / (10 ^ 7 * 10 ^ 7)) := by
      rcases le_or_gt 0 aHi with ha0 | ha0
      · have hmul := mul_le_mul_of_nonneg_left hb.2
          (div_nonneg (by exact_mod_cast ha0 : (0 : ℝ) ≤ (aHi : ℝ)) h7.le)
        refine hmul.trans ?_
        rw [div_mul_div_comm]; exact le_max_right _ _
      · have hmul := mul_le_mul_of_nonpos_left hb.1
          (div_nonpos_of_nonpos_of_nonneg
            (by exact_mod_cast ha0.le : (aHi : ℝ) ≤ 0) h7.le)
        refine hmul.trans ?_
        rw [div_mul_div_comm]; exact le_max_left _ _
    have hmax1 : max ((aLo : ℝ) / 10 ^ 7 * b) ((aHi : ℝ) / 10 ^ 7 * b) ≤
        max (max (((aLo : ℝ) * (bLo : ℝ)) / (10 ^ 7 * 10 ^ 7))
            (((aLo : ℝ) * (bHi : ℝ)) / (10 ^ 7 * 10 ^ 7)))
          (max (((aHi : ℝ) * (bLo : ℝ)) / (10 ^ 7 * 10 ^ 7))
            (((aHi : ℝ) * (bHi : ℝ)) / (10 ^ 7 * 10 ^ 7))) := max_le_max hlo hhi
    refine (h1.trans hmax1).trans_eq ?_
    simp only [max_div_div_right (by positivity : (0 : ℝ) ≤ 10 ^ 7 * 10 ^ 7)]

private lemma sumTrapPow2_spec (d lo : ℕ) (g : ℕ → ℤ) (dxN dxD : ℕ) :
    (sumTrapPow2 d lo g dxN dxD).1 =
      ∑ j ∈ Finset.range (2 ^ d - 1), ceilTrapZ (g (lo + j)) (g (lo + j + 1)) dxN dxD ∧
    (sumTrapPow2 d lo g dxN dxD).2.1 = g lo ∧
    (sumTrapPow2 d lo g dxN dxD).2.2 = g (lo + 2 ^ d - 1) := by
  induction d generalizing lo with
  | zero => simp [sumTrapPow2]
  | succ d ih =>
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    have hpow2 : 2 ^ (d + 1) - 1 = (2 ^ d - 1) + 1 + (2 ^ d - 1) := by
      rw [pow_succ]; omega
    obtain ⟨ihL1, ihL2, ihL3⟩ := ih lo
    obtain ⟨ihR1, ihR2, ihR3⟩ := ih (lo + 2 ^ d)
    simp only [sumTrapPow2, ihL1, ihL2, ihL3, ihR1, ihR2, ihR3]
    refine ⟨?_, trivial, by congr 1; rw [pow_succ]; omega⟩
    rw [hpow2, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_one]
    have hmid : lo + (2 ^ d - 1 + 0) = lo + 2 ^ d - 1 := by omega
    rw [hmid]
    have hmid1 : lo + 2 ^ d - 1 + 1 = lo + 2 ^ d := by omega
    rw [hmid1]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq1 : lo + (2 ^ d - 1 + 1 + j) = lo + 2 ^ d + j := by omega
    rw [heq1]

private lemma secantPolyGridSumZ_eq_sum (d : ℕ) (x0N : ℤ) (dxN dxD : ℕ) (k0Z l1Z l2Z : ℤ)
    (r0 rStep : ℕ) (modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)) :
    secantPolyGridSumZ d x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI =
      ∑ j ∈ Finset.range (2 ^ d),
        ceilTrapZ (polyPointUB14 x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI
            (secantEps14 l2Z dxN dxD modesI) j)
          (polyPointUB14 x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI
            (secantEps14 l2Z dxN dxD modesI) (j + 1)) dxN dxD := by
  unfold secantPolyGridSumZ
  dsimp only
  obtain ⟨hs1, _, hs3⟩ := sumTrapPow2_spec d 0
    (polyPointUB14 x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI (secantEps14 l2Z dxN dxD modesI))
    dxN dxD
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  rw [hs1, hs3, show 2 ^ d = (2 ^ d - 1) + 1 by omega, Finset.sum_range_succ]
  simp only [Nat.zero_add]
  rw [show 2 ^ d - 1 + 1 = 2 ^ d by omega]

private lemma evalModesUB14_bound (j r0 rStep : ℕ) (x : ℝ)
    (hx : ∃ q : ℤ, x = ((r0 + j * rStep : ℕ) : ℝ) / 128 + 4 * (q : ℝ))
    {modes : List (ℕ × ℝ × ℝ)} {modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)}
    (hm : List.Forall₂ TrigModeEnclosed modes modesI) :
    (modes.map fun m ↦ m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
      m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)).sum ≤
      (evalModesUB14 j r0 rStep modesI : ℝ) / 10 ^ 14 := by
  obtain ⟨q, hxq⟩ := hx
  induction hm with
  | nil => simp [evalModesUB14]
  | cons h0 hrest ih =>
    rename_i m mi ms mis
    rcases h0 with ⟨hf, hcLo, hcHi, hsLo, hsHi⟩
    simp only [List.map_cons, List.sum_cons, evalModesUB14, Int.cast_add, add_div]
    have harg : (m.1 : ℝ) * Real.pi * x / 2 =
        ((mi.1 * (r0 + j * rStep) : ℕ) : ℝ) * Real.pi / 256 +
          (((m.1 : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hf, hxq]; push_cast; ring
    have htrig := trigRed_real_bounds (mi.1 * (r0 + j * rStep))
    have h10 : (10000000 : ℝ) = 10 ^ 7 := by norm_num
    rw [h10] at htrig
    have hcos_eq : Real.cos ((m.1 : ℝ) * Real.pi * x / 2) =
        Real.cos (((mi.1 * (r0 + j * rStep) : ℕ) : ℝ) * Real.pi / 256) := by
      rw [harg, Real.cos_add_int_mul_two_pi]
    have hsin_eq : Real.sin ((m.1 : ℝ) * Real.pi * x / 2) =
        Real.sin (((mi.1 * (r0 + j * rStep) : ℕ) : ℝ) * Real.pi / 256) := by
      rw [harg, Real.sin_add_int_mul_two_pi]
    have hc_le : m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) ≤
        ((if mi.2.1 = 0 ∧ mi.2.2.1 = 0 then (0 : ℤ)
          else mulIntIntervalUB mi.2.1 mi.2.2.1
            (cosLB (mi.1 * (r0 + j * rStep))) (cosUB (mi.1 * (r0 + j * rStep))) : ℤ) : ℝ) /
          10 ^ 14 := by
      rw [hcos_eq]
      split_ifs with hcz
      · have hcc0 : m.2.1 = 0 := by
          rw [hcz.1] at hcLo; rw [hcz.2] at hcHi; norm_num at hcLo hcHi; linarith
        rw [hcc0, zero_mul]; simp
      · exact mul_le_mulIntIntervalUB ⟨hcLo, hcHi⟩ ⟨htrig.1, htrig.2.1⟩
    have hs_le : m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2) ≤
        ((if mi.2.2.2.1 = 0 ∧ mi.2.2.2.2 = 0 then (0 : ℤ)
          else mulIntIntervalUB mi.2.2.2.1 mi.2.2.2.2
            (sinLB (mi.1 * (r0 + j * rStep))) (sinUB (mi.1 * (r0 + j * rStep))) : ℤ) : ℝ) /
          10 ^ 14 := by
      rw [hsin_eq]
      split_ifs with hsz
      · have hcs0 : m.2.2 = 0 := by
          rw [hsz.1] at hsLo; rw [hsz.2] at hsHi; norm_num at hsLo hsHi; linarith
        rw [hcs0, zero_mul]; simp
      · exact mul_le_mulIntIntervalUB ⟨hsLo, hsHi⟩ ⟨htrig.2.2.1, htrig.2.2.2⟩
    linarith [hc_le, hs_le, ih]

private lemma abs_le_max_natAbs_div {a b : ℤ} {x : ℝ}
    (hlo : (a : ℝ) / 10 ^ 7 ≤ x) (hhi : x ≤ (b : ℝ) / 10 ^ 7) :
    |x| ≤ (max a.natAbs b.natAbs : ℝ) / 10 ^ 7 := by
  have h1 : -((max a.natAbs b.natAbs : ℕ) : ℤ) ≤ a := by omega
  have h2 : b ≤ ((max a.natAbs b.natAbs : ℕ) : ℤ) := by omega
  have h1R : -(max a.natAbs b.natAbs : ℝ) ≤ (a : ℝ) := by
    have := Int.cast_le (R := ℝ).mpr h1; simpa using this
  have h2R : (b : ℝ) ≤ (max a.natAbs b.natAbs : ℝ) := by
    have := Int.cast_le (R := ℝ).mpr h2; simpa using this
  rw [abs_le]
  constructor
  · have := div_le_div_of_nonneg_right h1R (by positivity : (0 : ℝ) ≤ 10 ^ 7)
    linarith
  · have := div_le_div_of_nonneg_right h2R (by positivity : (0 : ℝ) ≤ 10 ^ 7)
    linarith

private lemma second_deriv_trigPolyEval_bound (l2 : ℝ) (l2Z : ℤ) (hl2 : l2 = (l2Z : ℝ) / 10 ^ 5)
    {modes : List (ℕ × ℝ × ℝ)} {modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)}
    (hm : List.Forall₂ TrigModeEnclosed modes modesI) {dxN dxD : ℕ} (hdxD : 0 < dxD) :
    let dx := (dxN : ℝ) / (dxD : ℝ)
    let M₂ := (2 * |l2| + (modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
      ((f : ℝ) * ((314159266 : ℝ) / 10 ^ 8) / 2) ^ 2 *
        ((max cLo.natAbs cHi.natAbs : ℝ) / 10 ^ 7 +
          (max sLo.natAbs sHi.natAbs : ℝ) / 10 ^ 7)).sum)
    (0 ≤ M₂ ∧ M₂ * dx ^ 2 / 8 ≤ (secantEps14 l2Z dxN dxD modesI : ℝ) / 10 ^ 14) ∧
    ∀ x : ℝ, -M₂ ≤ 2 * l2 - (modes.map fun m ↦ ((m.1 : ℝ) * Real.pi / 2) ^ 2 *
      (m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
        m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2))).sum := by
  dsimp only
  set piHi : ℝ := 314159266 / 10 ^ 8
  have hpi_le : Real.pi ≤ piHi := by
    have := Real.pi_lt_d20; dsimp [piHi]; linarith
  have hdxD_pos : (0 : ℝ) < (dxD : ℝ) := Nat.cast_pos.mpr hdxD
  have hsum_nonneg : ∀ (ls : List (ℕ × ℤ × ℤ × ℤ × ℤ)), 0 ≤ (ls.map fun x ↦
      ((x.1 : ℝ) * piHi / 2) ^ 2 * ((max x.2.1.natAbs x.2.2.1.natAbs : ℝ) / 10 ^ 7 +
        (max x.2.2.2.1.natAbs x.2.2.2.2.natAbs : ℝ) / 10 ^ 7)).sum := by
    intro ls; induction ls with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) ih
  have hsum_eq : (modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
      ((f : ℝ) * piHi / 2) ^ 2 * ((max cLo.natAbs cHi.natAbs : ℝ) / 10 ^ 7 +
        (max sLo.natAbs sHi.natAbs : ℝ) / 10 ^ 7)).sum =
      ((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
        f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum : ℝ) *
          (314159266 : ℝ) ^ 2 / (4 * 10 ^ 23) := by
    clear hm modes
    induction modesI with
    | nil => simp
    | cons mi mis ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      push_cast; dsimp only [piHi]; ring
  have hbound : ∀ x : ℝ,
      -(modesI.map fun (f, cLo, cHi, sLo, sHi) ↦ ((f : ℝ) * piHi / 2) ^ 2 *
        ((max cLo.natAbs cHi.natAbs : ℝ) / 10 ^ 7 +
          (max sLo.natAbs sHi.natAbs : ℝ) / 10 ^ 7)).sum ≤
        -(modes.map fun m ↦ ((m.1 : ℝ) * Real.pi / 2) ^ 2 *
          (m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
            m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2))).sum := by
    intro x
    clear hsum_eq
    induction hm with
    | nil => simp
    | cons h0 hrest ih =>
      rename_i m mi ms mis
      rcases h0 with ⟨hf, hcLo, hcHi, hsLo, hsHi⟩
      simp only [List.map_cons, List.sum_cons, neg_add_rev]
      have hc_abs := abs_le_max_natAbs_div hcLo hcHi
      have hs_abs := abs_le_max_natAbs_div hsLo hsHi
      have hterm_abs : |m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
            m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)| ≤
          (max mi.2.1.natAbs mi.2.2.1.natAbs : ℝ) / 10 ^ 7 +
            (max mi.2.2.2.1.natAbs mi.2.2.2.2.natAbs : ℝ) / 10 ^ 7 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hc_abs
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hs_abs
      have hfreq : ((m.1 : ℝ) * Real.pi / 2) ^ 2 ≤ ((mi.1 : ℝ) * piHi / 2) ^ 2 := by
        rw [hf]
        have h0 : 0 ≤ (mi.1 : ℝ) * Real.pi / 2 := by positivity [Real.pi_pos]
        have h1 : (mi.1 : ℝ) * Real.pi / 2 ≤ (mi.1 : ℝ) * piHi / 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpi_le (Nat.cast_nonneg _)) (by norm_num)
        exact pow_le_pow_left₀ h0 h1 2
      have hprod : ((m.1 : ℝ) * Real.pi / 2) ^ 2 *
            |m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
              m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)| ≤
          ((mi.1 : ℝ) * piHi / 2) ^ 2 * ((max mi.2.1.natAbs mi.2.2.1.natAbs : ℝ) / 10 ^ 7 +
            (max mi.2.2.2.1.natAbs mi.2.2.2.2.natAbs : ℝ) / 10 ^ 7) :=
        mul_le_mul hfreq hterm_abs (abs_nonneg _) (sq_nonneg _)
      have hterm : ((m.1 : ℝ) * Real.pi / 2) ^ 2 *
            (m.2.1 * Real.cos ((m.1 : ℝ) * Real.pi * x / 2) +
              m.2.2 * Real.sin ((m.1 : ℝ) * Real.pi * x / 2)) ≤
          ((mi.1 : ℝ) * piHi / 2) ^ 2 * ((max mi.2.1.natAbs mi.2.2.1.natAbs : ℝ) / 10 ^ 7 +
            (max mi.2.2.2.1.natAbs mi.2.2.2.2.natAbs : ℝ) / 10 ^ 7) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact hprod
      have hneg := neg_le_neg hterm
      linarith [ih]
  refine ⟨⟨add_nonneg (by positivity) (hsum_nonneg modesI), ?_⟩, fun x ↦ ?_⟩
  · unfold secantEps14
    have hq_den : 0 < 8 * dxD ^ 2 := by positivity
    have ht_den : 0 < 32 * dxD ^ 2 * 10 ^ 9 := by positivity
    have hq_ceil := real_le_ceilDivNat_mul (a := 2 * l2Z.natAbs * 10 ^ 9 * dxN ^ 2) hq_den
    have ht_ceil := real_le_ceilDivNat_mul
      (a := (modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
        f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum *
          314159266 ^ 2 * dxN ^ 2) ht_den
    have habs_l2 : |l2| = (l2Z.natAbs : ℝ) / 10 ^ 5 := by
      rw [hl2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 10 ^ 5)]
      congr 1
      rcases Int.natAbs_eq l2Z with h | h
      · conv_lhs => rw [h, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_lhs =>
          rw [h, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have hq_le : (2 * |l2|) * ((dxN : ℝ) / (dxD : ℝ)) ^ 2 / 8 ≤
        (ceilDivNat (2 * l2Z.natAbs * 10 ^ 9 * dxN ^ 2) (8 * dxD ^ 2) : ℝ) / 10 ^ 14 := by
      rw [habs_l2, le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 14)]
      calc
        (2 * ((l2Z.natAbs : ℝ) / 10 ^ 5)) * ((dxN : ℝ) / (dxD : ℝ)) ^ 2 / 8 * 10 ^ 14
            = ((2 * (l2Z.natAbs : ℝ) * 10 ^ 9 * (dxN : ℝ) ^ 2)) / (8 * (dxD : ℝ) ^ 2) := by
              field_simp [hdxD_pos.ne']
        _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hq_ceil
    have ht_le : (modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
          ((f : ℝ) * piHi / 2) ^ 2 * ((max cLo.natAbs cHi.natAbs : ℝ) / 10 ^ 7 +
            (max sLo.natAbs sHi.natAbs : ℝ) / 10 ^ 7)).sum *
          ((dxN : ℝ) / (dxD : ℝ)) ^ 2 / 8 ≤
        (ceilDivNat ((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
            f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum *
              314159266 ^ 2 * dxN ^ 2) (32 * dxD ^ 2 * 10 ^ 9) : ℝ) / 10 ^ 14 := by
      rw [hsum_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 14)]
      have hS_nat : (((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
          f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum : ℕ) : ℝ) =
          ((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
            f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum : ℝ) := by
        clear hm modes hbound hsum_eq ht_ceil
        induction modesI with
        | nil => simp
        | cons mi mis ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, ih]
      set S := ((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
        f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum : ℝ)
      have hht_R : (((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
            f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum : ℕ) : ℝ) *
            (314159266 : ℝ) ^ 2 * (dxN : ℝ) ^ 2 ≤
          (ceilDivNat ((modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
              f * f * (max cLo.natAbs cHi.natAbs + max sLo.natAbs sHi.natAbs)).sum *
                314159266 ^ 2 * dxN ^ 2) (32 * dxD ^ 2 * 10 ^ 9) : ℝ) *
            (32 * (dxD : ℝ) ^ 2 * 10 ^ 9) := by
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using ht_ceil
      calc
        S * (314159266 : ℝ) ^ 2 / (4 * 10 ^ 23) * ((dxN : ℝ) / (dxD : ℝ)) ^ 2 / 8 * 10 ^ 14
            = (S * (314159266 : ℝ) ^ 2 * (dxN : ℝ) ^ 2) /
                (32 * (dxD : ℝ) ^ 2 * 10 ^ 9) := by
              field_simp [hdxD_pos.ne']; ring
        _ ≤ _ := by
          rw [div_le_iff₀ (by positivity), ← hS_nat]
          exact hht_R
    push_cast
    linarith [hq_le, ht_le]
  · linarith [neg_abs_le l2, hbound x]

/-- Unconditional integral upper bound for `max 0 (trigPolyEval ...)` on `[a, b]`:
if `a = x0N`, `b = x0N + 2^d * (dxN / dxD)`, `0 < dxN`, `0 < dxD`, the grid points satisfy
angle alignment `r0 + j * rStep`, and `modesI` encloses `modes`, then
`∫ x in a..b, max 0 (trigPolyEval k0 l1 l2 modes x) ≤ secantPolyGridSumZ ... / 10^9`. -/
theorem integral_max_zero_trigPoly_le {a b k0 l1 l2 : ℝ} {d : ℕ} {x0N : ℤ} {dxN dxD : ℕ}
    (hdxN : 0 < dxN) (hdxD : 0 < dxD)
    (ha_eq : a = (x0N : ℝ)) (hb_eq : b = (x0N : ℝ) + ((2 ^ d : ℕ) : ℝ) * ((dxN : ℝ) / (dxD : ℝ)))
    {k0Z l1Z l2Z : ℤ} (hk0 : k0 = (k0Z : ℝ) / 10 ^ 5) (hl1 : l1 = (l1Z : ℝ) / 10 ^ 5)
    (hl2 : l2 = (l2Z : ℝ) / 10 ^ 5)
    {r0 rStep : ℕ} (hr0 : ∃ q : ℤ, (x0N : ℝ) = (r0 : ℝ) / 128 + 4 * (q : ℝ))
    (hrStep : ((dxN : ℝ) / (dxD : ℝ)) = (rStep : ℝ) / 128)
    {modes : List (ℕ × ℝ × ℝ)} {modesI : List (ℕ × ℤ × ℤ × ℤ × ℤ)}
    (hmodes : List.Forall₂ TrigModeEnclosed modes modesI) :
    ∫ x in a..b, max 0 (trigPolyEval k0 l1 l2 modes x) ≤
      (secantPolyGridSumZ d x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI : ℝ) / 10 ^ 9 := by
  let P := trigPolyEval k0 l1 l2 modes
  let dx : ℝ := (dxN : ℝ) / (dxD : ℝ)
  have hdx_pos : 0 < dx := by dsimp [dx]; positivity
  have hPcont : Continuous P := continuous_trigPolyEval k0 l1 l2 modes
  have hMPcont : Continuous (fun x ↦ max 0 (P x)) := continuous_const.max hPcont
  let xPt : ℕ → ℝ := fun j ↦ (x0N : ℝ) + (j : ℝ) * dx
  have hxPt_a : xPt 0 = a := by dsimp [xPt]; rw [ha_eq]; simp
  have hxPt_b : xPt (2 ^ d) = b := by dsimp [xPt, dx]; rw [hb_eq]
  have hsplit : ∫ x in a..b, max 0 (P x) =
      ∑ j ∈ Finset.range (2 ^ d), ∫ x in (xPt j)..(xPt (j + 1)), max 0 (P x) := by
    have hind (n : ℕ) : ∫ x in a..(xPt n), max 0 (P x) =
        ∑ j ∈ Finset.range n, ∫ x in (xPt j)..(xPt (j + 1)), max 0 (P x) := by
      induction n with
      | zero => rw [hxPt_a, intervalIntegral.integral_same, Finset.range_zero, Finset.sum_empty]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← ih,
          intervalIntegral.integral_add_adjacent_intervals
            (hMPcont.intervalIntegrable _ _) (hMPcont.intervalIntegrable _ _)]
    rw [← hxPt_b, hind (2 ^ d)]
  have hM2 := second_deriv_trigPolyEval_bound l2 l2Z hl2 hmodes (dxN := dxN) hdxD
  set M₂ := (2 * |l2| + (modesI.map fun (f, cLo, cHi, sLo, sHi) ↦
    ((f : ℝ) * ((314159266 : ℝ) / 10 ^ 8) / 2) ^ 2 *
      ((max cLo.natAbs cHi.natAbs : ℝ) / 10 ^ 7 +
        (max sLo.natAbs sHi.natAbs : ℝ) / 10 ^ 7)).sum)
  set eps14 := secantEps14 l2Z dxN dxD modesI
  set g := polyPointUB14 x0N dxN dxD k0Z l1Z l2Z r0 rStep modesI eps14
  have hxPt_align (j : ℕ) :
      ∃ q : ℤ, xPt j = ((r0 + j * rStep : ℕ) : ℝ) / 128 + 4 * (q : ℝ) := by
    obtain ⟨q, hq⟩ := hr0
    refine ⟨q, ?_⟩
    dsimp [xPt, dx]; rw [hq, hrStep]; push_cast; ring
  have hpoint (j : ℕ) : P (xPt j) + M₂ * dx ^ 2 / 8 ≤ (g j : ℝ) / 10 ^ 14 := by
    have htrig_j := evalModesUB14_bound j r0 rStep (xPt j) (hxPt_align j) hmodes
    have hpoly_j : k0 + l1 * xPt j + l2 * (xPt j) ^ 2 ≤
        ((ceilDivZ (10 ^ 9 * (k0Z * (dxD : ℤ) ^ 2 +
            l1Z * (x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)) * (dxD : ℤ) +
            l2Z * (x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)) ^ 2)) (dxD ^ 2) : ℝ) / 10 ^ 14) := by
      have hdxD_pos : (0 : ℝ) < (dxD : ℝ) := Nat.cast_pos.mpr hdxD
      have hdxD2_pos : 0 < dxD ^ 2 := by positivity
      have hceil := real_le_ceilDivZ_mul (a := 10 ^ 9 * (k0Z * (dxD : ℤ) ^ 2 +
        l1Z * (x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)) * (dxD : ℤ) +
        l2Z * (x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)) ^ 2)) hdxD2_pos
      have hx_eq : xPt j = ((x0N : ℝ) * (dxD : ℝ) + (j : ℝ) * (dxN : ℝ)) / (dxD : ℝ) := by
        dsimp [xPt, dx]; field_simp [hdxD_pos.ne']
      rw [hk0, hl1, hl2, hx_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 10 ^ 14)]
      calc
        ((k0Z : ℝ) / 10 ^ 5 + ((l1Z : ℝ) / 10 ^ 5) *
              (((x0N : ℝ) * (dxD : ℝ) + (j : ℝ) * (dxN : ℝ)) / (dxD : ℝ)) +
            ((l2Z : ℝ) / 10 ^ 5) *
              (((x0N : ℝ) * (dxD : ℝ) + (j : ℝ) * (dxN : ℝ)) / (dxD : ℝ)) ^ 2) * 10 ^ 14
            = (10 ^ 9 * ((k0Z : ℝ) * (dxD : ℝ) ^ 2 +
                (l1Z : ℝ) * ((x0N : ℝ) * (dxD : ℝ) + (j : ℝ) * (dxN : ℝ)) * (dxD : ℝ) +
                (l2Z : ℝ) * ((x0N : ℝ) * (dxD : ℝ) + (j : ℝ) * (dxN : ℝ)) ^ 2)) /
                  (dxD : ℝ) ^ 2 := by
              field_simp [hdxD_pos.ne']
        _ ≤ _ := by
          rw [div_le_iff₀ (by positivity)]
          simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
            Int.cast_ofNat, Nat.cast_pow] using hceil
    have heps_j := hM2.1.2
    have hid : (g j : ℝ) / 10 ^ 14 =
        ((ceilDivZ (10 ^ 9 * (k0Z * (dxD : ℤ) ^ 2 +
            l1Z * (x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)) * (dxD : ℤ) +
            l2Z * (x0N * (dxD : ℤ) + (j : ℤ) * (dxN : ℤ)) ^ 2)) (dxD ^ 2) : ℝ) / 10 ^ 14) +
          (evalModesUB14 j r0 rStep modesI : ℝ) / 10 ^ 14 + (eps14 : ℝ) / 10 ^ 14 := by
      dsimp [g, polyPointUB14]; push_cast; ring
    rw [hid]
    change (k0 + l1 * xPt j + l2 * (xPt j) ^ 2 + _) + M₂ * dx ^ 2 / 8 ≤ _
    linarith [hpoly_j, htrig_j, heps_j]
  have hsub (j : ℕ) : ∫ x in (xPt j)..(xPt (j + 1)), max 0 (P x) ≤
      (ceilTrapZ (g j) (g (j + 1)) dxN dxD : ℝ) / 10 ^ 9 := by
    have hjlt : xPt j < xPt (j + 1) := by dsimp [xPt]; push_cast; linarith
    have hdiff : xPt (j + 1) - xPt j = dx := by dsimp [xPt]; push_cast; ring
    have hsec : ∀ x ∈ Set.Icc (xPt j) (xPt (j + 1)),
        max 0 (P x) ≤ max 0 (((xPt (j + 1) - x) / dx) * ((g j : ℝ) / 10 ^ 14) +
          ((x - xPt j) / dx) * ((g (j + 1) : ℝ) / 10 ^ 14)) := fun x hx ↦ by
      have hsec0 := hasDerivAt_secant_le hjlt
        (fun t _ ↦ hasDerivAt_trigPolyEval k0 l1 l2 modes t)
        (fun t _ ↦ hasDerivAt_trigPolyEval_snd k0 l1 l2 modes t)
        (fun t _ ↦ hM2.2 t) hM2.1.1 x hx
      rw [hdiff] at hsec0
      have hc1 : 0 ≤ (xPt (j + 1) - x) / dx := div_nonneg (sub_nonneg.mpr hx.2) hdx_pos.le
      have hc2 : 0 ≤ (x - xPt j) / dx := div_nonneg (sub_nonneg.mpr hx.1) hdx_pos.le
      have hc_sum : (xPt (j + 1) - x) / dx + (x - xPt j) / dx = 1 := by
        rw [← add_div, sub_add_sub_cancel, hdiff, div_self hdx_pos.ne']
      have hPj := hpoint j
      have hPj1 := hpoint (j + 1)
      have hlin : P x ≤ ((xPt (j + 1) - x) / dx) * ((g j : ℝ) / 10 ^ 14) +
          ((x - xPt j) / dx) * ((g (j + 1) : ℝ) / 10 ^ 14) := by
        calc
          P x ≤ ((xPt (j + 1) - x) / dx) * P (xPt j) +
                ((x - xPt j) / dx) * P (xPt (j + 1)) + M₂ * dx ^ 2 / 8 := hsec0
          _ = ((xPt (j + 1) - x) / dx) * (P (xPt j) + M₂ * dx ^ 2 / 8) +
                ((x - xPt j) / dx) * (P (xPt (j + 1)) + M₂ * dx ^ 2 / 8) := by
              linear_combination -(M₂ * dx ^ 2 / 8) * hc_sum
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hPj hc1)
              (mul_le_mul_of_nonneg_left hPj1 hc2)
      exact max_le (le_max_left _ _) (hlin.trans (le_max_right _ _))
    have hcontL : Continuous fun x ↦ max 0 (((xPt (j + 1) - x) / dx) * ((g j : ℝ) / 10 ^ 14) +
        ((x - xPt j) / dx) * ((g (j + 1) : ℝ) / 10 ^ 14)) := by fun_prop
    have hint1 : ∫ x in (xPt j)..(xPt (j + 1)), max 0 (P x) ≤
        ∫ x in (xPt j)..(xPt (j + 1)),
          max 0 (((xPt (j + 1) - x) / dx) * ((g j : ℝ) / 10 ^ 14) +
            ((x - xPt j) / dx) * ((g (j + 1) : ℝ) / 10 ^ 14)) :=
      intervalIntegral.integral_mono_on hjlt.le
        (hMPcont.intervalIntegrable _ _) (hcontL.intervalIntegrable _ _) hsec
    have hint2 := integral_max_zero_linear_le_trapTermR
      (a := xPt j) (b := xPt (j + 1)) (u := (g j : ℝ) / 10 ^ 14)
      (v := (g (j + 1) : ℝ) / 10 ^ 14) hjlt.le
    rw [hdiff] at hint2
    have hint3 := trapTermR_le_ceilTrapZ (fa14 := g j) (fb14 := g (j + 1)) (dxN := dxN) hdxD
    exact hint1.trans (hint2.trans hint3)
  rw [hsplit, secantPolyGridSumZ_eq_sum]
  calc
    ∑ j ∈ Finset.range (2 ^ d), ∫ x in (xPt j)..(xPt (j + 1)), max 0 (P x)
        ≤ ∑ j ∈ Finset.range (2 ^ d),
            (ceilTrapZ (g j) (g (j + 1)) dxN dxD : ℝ) / 10 ^ 9 :=
          Finset.sum_le_sum fun j _ ↦ hsub j
    _ = _ := by rw [← Finset.sum_div]; push_cast; rfl

end

end TrigPolySecant

end Papers.arxiv_2201_05704
