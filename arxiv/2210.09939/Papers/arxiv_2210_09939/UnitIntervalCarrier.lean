module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Abdellatif Chahbi,
   Elhoucien Elqorachi, "A variant of Wilson's functional equation on semigroups",
   arXiv:2210.09939 (v1), https://arxiv.org/abs/2210.09939. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2210_09939.SemigroupCharacters

import PaperLib.Analysis.FunctionalEquation.ExponentialCauchy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The Open Unit Interval Topological Semigroup Carrier `((-1, 1), ·)`

This module constructs the multiplicative subsemigroup
`Papers.arxiv_2210_09939.unitIooSubsemigroup = (-1, 1) ⊆ ℝ` from Example 4.4 of Aserrar, Chahbi,
and Elqorachi (*A variant of Wilson's functional equation on semigroups*, `arXiv:2210.09939v1`,
`youssef2.tex`, lines 546–567), proves that `((-1, 1), ·)` is not
generated as a semigroup by its squares
(`Papers.arxiv_2210_09939.unitIoo_not_generated_by_squares`), establishes continuity of the even
and odd power branches (`Papers.arxiv_2210_09939.continuous_unitIoo_even_branch`,
`Papers.arxiv_2210_09939.continuous_unitIoo_odd_branch`), and classifies all nonzero continuous
multiplicative functions on `Papers.arxiv_2210_09939.unitIooSubsemigroup`
(`Papers.arxiv_2210_09939.unitIoo_isMultiplicative_iff_of_continuous`).

## Main declarations

- `Papers.arxiv_2210_09939.unitIooSubsemigroup`,
  `Papers.arxiv_2210_09939.mem_unitIooSubsemigroup_iff`:
  the multiplicative subsemigroup `(-1, 1) ⊆ ℝ`.
- `Papers.arxiv_2210_09939.unitIoo_not_generated_by_squares`:
  `Subsemigroup.closure { x | ∃ y, x = y * y } ≠ ⊤`.
- `Papers.arxiv_2210_09939.continuous_unitIoo_even_branch`,
  `Papers.arxiv_2210_09939.continuous_unitIoo_odd_branch`:
  continuity at `0` and away from `0` for `|x| ^ α` and `|x| ^ α * Real.sign x` (`0 < α.re`).
- `Papers.arxiv_2210_09939.unitIoo_isMultiplicative_iff_of_continuous`:
  three-branch classification of nonzero continuous multiplicative characters on `((-1, 1), ·)`.

## Source correspondence

- `youssef2.tex` (`arXiv:2210.09939v1`, Section 4, Example 4.4, lines 546–567).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09939

section UnitIoo

/-- The open interval `(-1, 1) ⊆ ℝ` as a multiplicative subsemigroup of `ℝ`. -/
def unitIooSubsemigroup : Subsemigroup ℝ where
  carrier := Set.Ioo (-1 : ℝ) 1
  mul_mem' {a b} ha hb := by
    have ha_abs : |a| < 1 := abs_lt.mpr ha
    have hb_abs : |b| < 1 := abs_lt.mpr hb
    rw [Set.mem_Ioo, ← abs_lt, abs_mul]
    calc
      |a| * |b| ≤ |a| * 1 := mul_le_mul_of_nonneg_left hb_abs.le (abs_nonneg a)
      _ = |a| := mul_one |a|
      _ < 1 := ha_abs

/-- Membership characterization for `Papers.arxiv_2210_09939.unitIooSubsemigroup`. -/
@[simp, grind =]
theorem mem_unitIooSubsemigroup_iff {x : ℝ} :
    x ∈ unitIooSubsemigroup ↔ -1 < x ∧ x < 1 :=
  Iff.rfl

/-- The open unit interval `Papers.arxiv_2210_09939.unitIooSubsemigroup` is not generated as a
semigroup by its squares: every element in the subsemigroup closure of `{ x | ∃ y, x = y * y }` is
nonnegative, so `-1 / 2` lies outside it. -/
theorem unitIoo_not_generated_by_squares :
    Subsemigroup.closure { x : unitIooSubsemigroup | ∃ y, x = y * y } ≠ ⊤ := by
  intro htop
  have hnonneg : ∀ x ∈ Subsemigroup.closure { x : unitIooSubsemigroup | ∃ y, x = y * y },
      0 ≤ (x : ℝ) := by
    intro x hx
    refine Subsemigroup.closure_induction ?_ ?_ hx
    · rintro _ ⟨y, rfl⟩
      exact mul_self_nonneg (y : ℝ)
    · intro a b _ _ ha hb
      exact mul_nonneg ha hb
  let xneg : unitIooSubsemigroup := ⟨-1 / 2, by norm_num, by norm_num⟩
  have hmem : xneg ∈ (⊤ : Subsemigroup unitIooSubsemigroup) := Subsemigroup.mem_top xneg
  rw [← htop] at hmem
  have hle := hnonneg xneg hmem
  change (0 : ℝ) ≤ -1 / 2 at hle
  linarith

private theorem real_sign_mul (x y : ℝ) :
    Real.sign (x * y) = Real.sign x * Real.sign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_neg hx, Real.sign_of_neg hy,
        Real.sign_of_pos (mul_pos_of_neg_of_neg hx hy)]
      ring
    · simp
    · rw [Real.sign_of_neg hx, Real.sign_of_pos hy,
        Real.sign_of_neg (mul_neg_of_neg_of_pos hx hy)]
      ring
  · simp
  · rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [Real.sign_of_pos hx, Real.sign_of_neg hy,
        Real.sign_of_neg (mul_neg_of_pos_of_neg hx hy)]
      ring
    · simp
    · rw [Real.sign_of_pos hx, Real.sign_of_pos hy, Real.sign_of_pos (mul_pos hx hy)]
      ring

private theorem norm_cexp_mul_log_abs_eq_rpow (α : ℂ) {x : ℝ} (hx : x ≠ 0) :
    ‖Complex.exp (α * (Real.log |x| : ℂ))‖ = |x| ^ α.re := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Real.rpow_def_of_pos (abs_pos.mpr hx), mul_comm]

private theorem continuousAt_log_abs_unitIoo {x₀ : unitIooSubsemigroup} (hx₀ : (x₀ : ℝ) ≠ 0) :
    ContinuousAt (fun x : unitIooSubsemigroup ↦ Real.log |(x : ℝ)|) x₀ := by
  have habs : Continuous (fun x : unitIooSubsemigroup ↦ |(x : ℝ)|) :=
    continuous_abs.comp continuous_subtype_val
  exact ContinuousAt.comp (f := fun x : unitIooSubsemigroup ↦ |(x : ℝ)|) (g := Real.log)
    (Real.continuousAt_log (abs_ne_zero.mpr hx₀)) habs.continuousAt

private theorem tendsto_abs_rpow_unitIoo_zero {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun x : unitIooSubsemigroup ↦ |(x : ℝ)| ^ p)
      (nhds ⟨0, by norm_num, by norm_num⟩) (nhds 0) := by
  let z0 : unitIooSubsemigroup := ⟨0, by norm_num, by norm_num⟩
  have hc : Continuous (fun x : unitIooSubsemigroup ↦ |(x : ℝ)|) :=
    continuous_abs.comp continuous_subtype_val
  have habs : Filter.Tendsto (fun x : unitIooSubsemigroup ↦ |(x : ℝ)|) (nhds z0) (nhds 0) := by
    have ht := hc.tendsto z0
    simpa [z0] using ht
  exact habs.rpow_const_nhds_zero hp

/-- Continuity on `Papers.arxiv_2210_09939.unitIooSubsemigroup` of the even power branch
`x ↦ if x = 0 then 0 else Complex.exp (α * Real.log |x|)` when `0 < α.re`. -/
theorem continuous_unitIoo_even_branch {α : ℂ} (hα : 0 < α.re) :
    Continuous (fun x : unitIooSubsemigroup ↦
      if (x : ℝ) = 0 then (0 : ℂ) else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hx₀ : (x₀ : ℝ) = 0
  · have hx₀_eq : x₀ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext hx₀
    subst hx₀_eq
    have htend : Filter.Tendsto
        (fun x : unitIooSubsemigroup ↦
          if (x : ℝ) = 0 then (0 : ℂ) else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ)))
        (nhds ⟨0, by norm_num, by norm_num⟩) (nhds 0) := by
      refine squeeze_zero_norm ?_ (tendsto_abs_rpow_unitIoo_zero hα)
      intro x
      by_cases hx : (x : ℝ) = 0
      · simp [hx, Real.zero_rpow hα.ne']
      · rw [ite_eq_right hx, norm_cexp_mul_log_abs_eq_rpow α hx]
    simpa [ContinuousAt] using htend
  · have hcont_at : ContinuousAt
        (fun x : unitIooSubsemigroup ↦ Complex.exp (α * (Real.log |(x : ℝ)| : ℂ))) x₀ := by
      have harg : ContinuousAt
          (fun x : unitIooSubsemigroup ↦ α * (Real.log |(x : ℝ)| : ℂ)) x₀ :=
        continuousAt_const.mul
          (ContinuousAt.comp (f := fun x : unitIooSubsemigroup ↦ Real.log |(x : ℝ)|)
            (g := Complex.ofReal) Complex.continuous_ofReal.continuousAt
            (continuousAt_log_abs_unitIoo hx₀))
      exact ContinuousAt.comp (g := Complex.exp) Complex.continuous_exp.continuousAt harg
    refine hcont_at.congr ?_
    have hne : ∀ᶠ x : unitIooSubsemigroup in nhds x₀, (x : ℝ) ≠ 0 :=
      continuous_subtype_val.continuousAt.eventually_ne hx₀
    filter_upwards [hne] with x hx
    exact (ite_eq_right hx).symm

/-- Continuity on `Papers.arxiv_2210_09939.unitIooSubsemigroup` of the odd signed power branch
`x ↦ if x = 0 then 0 else Complex.exp (α * Real.log |x|) * Real.sign x` when `0 < α.re`. -/
theorem continuous_unitIoo_odd_branch {α : ℂ} (hα : 0 < α.re) :
    Continuous (fun x : unitIooSubsemigroup ↦
      if (x : ℝ) = 0 then (0 : ℂ)
      else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ)) * (Real.sign (x : ℝ) : ℂ)) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases lt_trichotomy (x₀ : ℝ) 0 with hx₀ | hx₀ | hx₀
  · have hcont_at : ContinuousAt
        (fun x : unitIooSubsemigroup ↦ -Complex.exp (α * (Real.log |(x : ℝ)| : ℂ))) x₀ := by
      have harg : ContinuousAt
          (fun x : unitIooSubsemigroup ↦ α * (Real.log |(x : ℝ)| : ℂ)) x₀ :=
        continuousAt_const.mul
          (ContinuousAt.comp (f := fun x : unitIooSubsemigroup ↦ Real.log |(x : ℝ)|)
            (g := Complex.ofReal) Complex.continuous_ofReal.continuousAt
            (continuousAt_log_abs_unitIoo hx₀.ne))
      exact (ContinuousAt.comp (g := Complex.exp) Complex.continuous_exp.continuousAt harg).neg
    refine hcont_at.congr ?_
    have hlt : ∀ᶠ x : unitIooSubsemigroup in nhds x₀, (x : ℝ) < 0 :=
      (isOpen_gt' (0 : ℝ)).preimage continuous_subtype_val |>.mem_nhds hx₀
    filter_upwards [hlt] with x hx
    rw [ite_eq_right hx.ne, Real.sign_of_neg hx]
    push_cast
    ring
  · have hx₀_eq : x₀ = ⟨0, by norm_num, by norm_num⟩ := Subtype.ext hx₀
    subst hx₀_eq
    have htend : Filter.Tendsto
        (fun x : unitIooSubsemigroup ↦
          if (x : ℝ) = 0 then (0 : ℂ)
          else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ)) * (Real.sign (x : ℝ) : ℂ))
        (nhds ⟨0, by norm_num, by norm_num⟩) (nhds 0) := by
      refine squeeze_zero_norm ?_ (tendsto_abs_rpow_unitIoo_zero hα)
      intro x
      by_cases hx : (x : ℝ) = 0
      · simp [hx, Real.zero_rpow hα.ne']
      · have hsgn : ‖(Real.sign (x : ℝ) : ℂ)‖ = 1 := by
          rcases Real.sign_apply_eq_of_ne_zero (x : ℝ) hx with hs | hs <;> simp [hs]
        rw [ite_eq_right hx, norm_mul, norm_cexp_mul_log_abs_eq_rpow α hx, hsgn, mul_one]
    simpa [ContinuousAt] using htend
  · have hcont_at : ContinuousAt
        (fun x : unitIooSubsemigroup ↦ Complex.exp (α * (Real.log |(x : ℝ)| : ℂ))) x₀ := by
      have harg : ContinuousAt
          (fun x : unitIooSubsemigroup ↦ α * (Real.log |(x : ℝ)| : ℂ)) x₀ :=
        continuousAt_const.mul
          (ContinuousAt.comp (f := fun x : unitIooSubsemigroup ↦ Real.log |(x : ℝ)|)
            (g := Complex.ofReal) Complex.continuous_ofReal.continuousAt
            (continuousAt_log_abs_unitIoo hx₀.ne'))
      exact ContinuousAt.comp (g := Complex.exp) Complex.continuous_exp.continuousAt harg
    refine hcont_at.congr ?_
    have hgt : ∀ᶠ x : unitIooSubsemigroup in nhds x₀, 0 < (x : ℝ) :=
      (isOpen_lt' (0 : ℝ)).preimage continuous_subtype_val |>.mem_nhds hx₀
    filter_upwards [hgt] with x hx
    rw [ite_eq_right hx.ne', Real.sign_of_pos hx]
    push_cast
    ring

private theorem unitIoo_pos_ne_zero_of_zero_eq_zero {χ : unitIooSubsemigroup → ℂ}
    (hχ : IsMultiplicative χ) (hne : χ ≠ 0)
    (hz0 : χ ⟨0, by norm_num, by norm_num⟩ = 0)
    (x : unitIooSubsemigroup) (hx : 0 < (x : ℝ)) : χ x ≠ 0 := by
  let z0 : unitIooSubsemigroup := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.mp hne
  have hx₁_ne_zero : (x₁ : ℝ) ≠ 0 := fun h0 ↦
    hx₁ ((show x₁ = z0 from Subtype.ext h0) ▸ hz0)
  have hx₁_sq_pos : 0 < (x₁ * x₁ : unitIooSubsemigroup).1 := mul_self_pos.mpr hx₁_ne_zero
  have hx₁_sq_ne : χ (x₁ * x₁) ≠ 0 := by rw [hχ x₁ x₁]; exact mul_ne_zero hx₁ hx₁
  have hpow_iter : ∀ (u : unitIooSubsemigroup) (k : ℕ),
      ∃ v : unitIooSubsemigroup, (v : ℝ) = (u : ℝ) ^ (k + 1) ∧ χ v = (χ u) ^ (k + 1) := by
    intro u k
    induction k with
    | zero => exact ⟨u, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨v, hv_val, hv_χ⟩ := ih
      refine ⟨v * u, ?_, by rw [hχ v u, hv_χ, ← pow_succ]⟩
      change (v : ℝ) * (u : ℝ) = (u : ℝ) ^ (k + 1 + 1)
      rw [hv_val, ← pow_succ]
  intro h0
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx (x₁ * x₁).2.2
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp at hn; linarith [x.2.2]
    · exact hpos
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  obtain ⟨v, hv_val, hv_χ⟩ := hpow_iter (x₁ * x₁) k
  let yval : ℝ := (v : ℝ) / (x : ℝ)
  have hy_pos : 0 < yval := div_pos (hv_val ▸ pow_pos hx₁_sq_pos (k + 1)) hx
  let y : unitIooSubsemigroup := ⟨yval, by linarith, (div_lt_one hx).mpr (hv_val ▸ hn)⟩
  have hmul_xy : x * y = v := Subtype.ext (mul_div_cancel₀ (v : ℝ) hx.ne')
  have hzero_pow := congrArg χ hmul_xy
  rw [hχ x y, h0, zero_mul, hv_χ] at hzero_pow
  exact pow_ne_zero (k + 1) hx₁_sq_ne hzero_pow.symm

private theorem unitIoo_exists_exp_on_pos {χ : unitIooSubsemigroup → ℂ}
    (hcont : Continuous χ) (hχ : IsMultiplicative χ)
    (hz0 : χ ⟨0, by norm_num, by norm_num⟩ = 0)
    (hpos_ne : ∀ (x : unitIooSubsemigroup), 0 < (x : ℝ) → χ x ≠ 0) :
    ∃ α : ℂ, 0 < α.re ∧ ∀ (x : unitIooSubsemigroup), 0 < (x : ℝ) →
      χ x = Complex.exp (α * (Real.log (x : ℝ) : ℂ)) := by
  let z0 : unitIooSubsemigroup := ⟨0, by norm_num, by norm_num⟩
  let eUnit : ∀ t : ℝ, 0 < t → unitIooSubsemigroup := fun t ht ↦
    ⟨Real.exp (-t), by linarith [Real.exp_pos (-t)], Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
  have heUnit_ne : ∀ t (ht : 0 < t), χ (eUnit t ht) ≠ 0 :=
    fun t ht ↦ hpos_ne (eUnit t ht) (Real.exp_pos (-t))
  have hp1 : ∀ t : ℝ, 0 < t + |t| + 1 := fun t ↦ by linarith [neg_le_abs t]
  have hp2 : ∀ t : ℝ, 0 < |t| + 1 := fun t ↦ by linarith [abs_nonneg t]
  let Ψ : ℝ → ℂ := fun t ↦ χ (eUnit (t + |t| + 1) (hp1 t)) / χ (eUnit (|t| + 1) (hp2 t))
  have hΨ_pos : ∀ t (ht : 0 < t), Ψ t = χ (eUnit t ht) := fun t ht ↦ by
    have hsum : eUnit (t + |t| + 1) (hp1 t) = eUnit t ht * eUnit (|t| + 1) (hp2 t) := by
      ext; change Real.exp (-(t + |t| + 1)) = Real.exp (-t) * Real.exp (-(|t| + 1))
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [Ψ]; rw [hsum, hχ, mul_div_cancel_right₀ _ (heUnit_ne (|t| + 1) (hp2 t))]
  have hΨ_shift : ∀ t r (hr : 0 < r) (htr : 0 < t + r),
      Ψ t = χ (eUnit (t + r) htr) / χ (eUnit r hr) := fun t r hr htr ↦ by
    have h1 : eUnit (t + |t| + 1) (hp1 t) * eUnit r hr =
        eUnit (t + r) htr * eUnit (|t| + 1) (hp2 t) := by
      ext
      change Real.exp (-(t + |t| + 1)) * Real.exp (-r) =
        Real.exp (-(t + r)) * Real.exp (-(|t| + 1))
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 := congrArg χ h1; rw [hχ, hχ] at h2
    dsimp only [Ψ]; rwa [div_eq_div_iff (heUnit_ne (|t| + 1) (hp2 t)) (heUnit_ne r hr)]
  have hΨ_mul : ∀ s t : ℝ, Ψ (s + t) = Ψ s * Ψ t := fun s t ↦ by
    let r : ℝ := |s| + |t| + 1
    have hr : 0 < r := by linarith [abs_nonneg s, abs_nonneg t]
    have hsr : 0 < s + r := by dsimp [r]; linarith [neg_le_abs s, abs_nonneg t]
    have htr : 0 < t + r := by dsimp [r]; linarith [neg_le_abs t, abs_nonneg s]
    have h2r : 0 < 2 * r := by linarith
    have hstr : 0 < (s + t) + 2 * r := by linarith
    rw [hΨ_shift s r hr hsr, hΨ_shift t r hr htr, hΨ_shift (s + t) (2 * r) h2r hstr]
    have hnum : eUnit (s + t + 2 * r) hstr = eUnit (s + r) hsr * eUnit (t + r) htr := by
      ext; change Real.exp (-(s + t + 2 * r)) = Real.exp (-(s + r)) * Real.exp (-(t + r))
      rw [← Real.exp_add]; congr 1; ring
    have hden : eUnit (2 * r) h2r = eUnit r hr * eUnit r hr := by
      ext; change Real.exp (-(2 * r)) = Real.exp (-r) * Real.exp (-r)
      rw [← Real.exp_add]; congr 1; ring
    rw [hnum, hden, hχ, hχ, div_mul_div_comm]
  have hΨ_ne : Ψ ≠ 0 := fun h0 ↦
    heUnit_ne 1 one_pos (by rw [← hΨ_pos 1 one_pos]; exact congrFun h0 1)
  have hΨ_cont : Continuous Ψ := by
    have hc1 : Continuous (fun t : ℝ ↦ χ (eUnit (t + |t| + 1) (hp1 t))) :=
      hcont.comp (Continuous.subtype_mk (by fun_prop) _)
    have hc2 : Continuous (fun t : ℝ ↦ χ (eUnit (|t| + 1) (hp2 t))) :=
      hcont.comp (Continuous.subtype_mk (by fun_prop) _)
    exact hc1.div hc2 fun t ↦ heUnit_ne (|t| + 1) (hp2 t)
  obtain ⟨β, hβ⟩ :=
    (Complex.IsExponentialCauchy.eq_zero_or_exists_eq_exp_of_continuous hΨ_mul hΨ_cont).resolve_left
      (fun h0 ↦ hΨ_ne (funext h0))
  let α : ℂ := -β
  have hχ_on_pos : ∀ (x : unitIooSubsemigroup), 0 < (x : ℝ) →
      χ x = Complex.exp (α * (Real.log (x : ℝ) : ℂ)) := fun x hx ↦ by
    let t : ℝ := -Real.log (x : ℝ)
    have ht : 0 < t := neg_pos.mpr (Real.log_neg hx x.2.2)
    have hx_eq : x = eUnit t ht := Subtype.ext (by dsimp [eUnit, t]; rw [neg_neg, Real.exp_log hx])
    calc
      χ x = χ (eUnit t ht) := congrArg χ hx_eq
      _ = Ψ t := (hΨ_pos t ht).symm
      _ = Complex.exp (β * (t : ℂ)) := hβ t
      _ = Complex.exp (α * (Real.log (x : ℝ) : ℂ)) := by
        dsimp [α, t]; push_cast; congr 1; ring
  refine ⟨α, ?_, hχ_on_pos⟩
  let seq : ℕ → unitIooSubsemigroup := fun n ↦
    ⟨Real.exp (-(n : ℝ) - 1), by linarith [Real.exp_pos (-(n : ℝ) - 1)],
      Real.exp_lt_one_iff.mpr (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
  have htend_seq : Filter.Tendsto seq Filter.atTop (nhds z0) := by
    rw [tendsto_subtype_rng]
    have hsub : Filter.Tendsto (fun n : ℕ ↦ -(n : ℝ) - 1) Filter.atTop Filter.atBot :=
      Filter.tendsto_atTop_atBot.mpr fun b ↦
        ⟨Nat.ceil (-b), fun n hn ↦ by
          linarith [(Nat.le_ceil (-b)).trans (Nat.cast_le.mpr hn)]⟩
    exact Real.tendsto_exp_atBot.comp hsub
  have htend_χ : Filter.Tendsto (fun n : ℕ ↦ ‖χ (seq n)‖) Filter.atTop (nhds 0) := by
    have h := (continuous_norm.comp hcont).tendsto z0
    simp only [Function.comp_apply, z0, hz0, norm_zero] at h
    exact h.comp htend_seq
  have hval_norm : ∀ n : ℕ, ‖χ (seq n)‖ = Real.exp (-α.re * ((n : ℝ) + 1)) := fun n ↦ by
    rw [hχ_on_pos (seq n) (Real.exp_pos _)]
    change ‖Complex.exp (α * (Real.log (Real.exp (-(n : ℝ) - 1)) : ℂ))‖ = _
    rw [Real.log_exp, Complex.norm_exp]; congr 1; simp [Complex.mul_re]; ring
  simp_rw [hval_norm] at htend_χ
  by_contra! hle
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ Real.exp (-α.re * ((n : ℝ) + 1)) := fun n ↦ by
    rw [Real.one_le_exp_iff]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    nlinarith
  linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds htend_χ hge1]

/-- Complete classification of nonzero continuous multiplicative functions on
`Papers.arxiv_2210_09939.unitIooSubsemigroup = ((-1, 1), ·)`: for a nonzero continuous map
`χ : unitIooSubsemigroup → ℂ`, `IsMultiplicative χ` holds if and only if either `χ` is
identically `1`, or `χ` is the even power function `|x| ^ α` vanishing at `0` for some `α : ℂ`
with `0 < α.re`, or `χ` is the odd signed power function `|x| ^ α * Real.sign x` vanishing at `0`
for some `α : ℂ` with `0 < α.re`. -/
theorem unitIoo_isMultiplicative_iff_of_continuous {χ : unitIooSubsemigroup → ℂ}
    (hcont : Continuous χ) (hne : χ ≠ 0) :
    IsMultiplicative χ ↔
      (∀ x, χ x = 1) ∨
      (∃ α : ℂ, 0 < α.re ∧ ∀ x : unitIooSubsemigroup,
        χ x = if (x : ℝ) = 0 then 0 else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ))) ∨
      (∃ α : ℂ, 0 < α.re ∧ ∀ x : unitIooSubsemigroup,
        χ x = if (x : ℝ) = 0 then 0
          else Complex.exp (α * (Real.log |(x : ℝ)| : ℂ)) * (Real.sign (x : ℝ) : ℂ)) := by
  constructor
  · intro hχ
    let z0 : unitIooSubsemigroup := ⟨0, by norm_num, by norm_num⟩
    have hz0_idem : z0 * z0 = z0 := by ext; simp [z0]
    have hz0_or : χ z0 = 0 ∨ χ z0 = 1 := by
      have h := hχ z0 z0
      rw [hz0_idem] at h
      rcases mul_eq_zero.mp (by linear_combination -h : χ z0 * (χ z0 - 1) = 0) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hz0_or with hz0 | hz1
    · right
      have hpos_ne := unitIoo_pos_ne_zero_of_zero_eq_zero hχ hne hz0
      obtain ⟨α, hα_re, hχ_on_pos⟩ := unitIoo_exists_exp_on_pos hcont hχ hz0 hpos_ne
      let mhalf : unitIooSubsemigroup := ⟨-1 / 2, by norm_num, by norm_num⟩
      let phalf : unitIooSubsemigroup := ⟨1 / 2, by norm_num, by norm_num⟩
      have hsq_half : mhalf * mhalf = phalf * phalf := by ext; norm_num [mhalf, phalf]
      have hχ_sq_half : χ mhalf * χ mhalf = χ phalf * χ phalf := by rw [← hχ, ← hχ, hsq_half]
      have hphalf_ne : χ phalf ≠ 0 := hpos_ne phalf (by norm_num [phalf])
      have hneg_mem : ∀ x : unitIooSubsemigroup, (x : ℝ) < 0 →
          -(x : ℝ) ∈ unitIooSubsemigroup := fun x _ ↦
        ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
      have hratio_eq : ∀ (x : unitIooSubsemigroup) (hx : (x : ℝ) < 0),
          χ x = (χ mhalf / χ phalf) * χ ⟨-(x : ℝ), hneg_mem x hx⟩ := fun x hx ↦ by
        have hrel : x * phalf = mhalf * ⟨-(x : ℝ), hneg_mem x hx⟩ := by
          ext; change (x : ℝ) * (1 / 2) = (-1 / 2) * -(x : ℝ); ring
        have hχ_rel := congrArg χ hrel
        rw [hχ, hχ] at hχ_rel
        rw [div_mul_eq_mul_div, eq_div_iff hphalf_ne]
        linear_combination hχ_rel
      have hε_or : χ mhalf / χ phalf = 1 ∨ χ mhalf / χ phalf = -1 :=
        sq_eq_one_iff.mp <| by
          rw [div_pow, sq, sq, hχ_sq_half, div_self (mul_ne_zero hphalf_ne hphalf_ne)]
      rcases hε_or with hε1 | hε_neg1
      · left
        refine ⟨α, hα_re, fun x ↦ ?_⟩
        rcases lt_trichotomy (x : ℝ) 0 with hx | hx | hx
        · rw [ite_eq_right hx.ne, hratio_eq x hx, hε1, one_mul,
            hχ_on_pos ⟨-(x : ℝ), hneg_mem x hx⟩ (neg_pos.mpr hx), abs_of_neg hx]
        · have hx_eq : x = z0 := Subtype.ext hx
          rw [hx_eq, ite_eq_left rfl, hz0]
        · rw [ite_eq_right hx.ne', hχ_on_pos x hx, abs_of_pos hx]
      · right
        refine ⟨α, hα_re, fun x ↦ ?_⟩
        rcases lt_trichotomy (x : ℝ) 0 with hx | hx | hx
        · rw [ite_eq_right hx.ne, hratio_eq x hx, hε_neg1,
            hχ_on_pos ⟨-(x : ℝ), hneg_mem x hx⟩ (neg_pos.mpr hx), abs_of_neg hx,
            Real.sign_of_neg hx]
          push_cast; ring
        · have hx_eq : x = z0 := Subtype.ext hx
          rw [hx_eq, ite_eq_left rfl, hz0]
        · rw [ite_eq_right hx.ne', hχ_on_pos x hx, abs_of_pos hx, Real.sign_of_pos hx]
          push_cast; ring
    · left
      intro x
      have h := congrArg χ (show z0 * x = z0 by ext; simp [z0])
      rwa [hχ, hz1, one_mul] at h
  · rintro (h1 | ⟨α, _, hα⟩ | ⟨α, _, hα⟩)
    · intro x y
      rw [h1, h1, h1, mul_one]
    · intro x y
      rw [hα (x * y), hα x, hα y]
      have hcoe : ((x * y : unitIooSubsemigroup) : ℝ) = (x : ℝ) * (y : ℝ) := rfl
      rw [hcoe]
      by_cases hx : (x : ℝ) = 0
      · simp [hx]
      · by_cases hy : (y : ℝ) = 0
        · simp [hy]
        · have hxy : (x : ℝ) * (y : ℝ) ≠ 0 := mul_ne_zero hx hy
          rw [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy, abs_mul,
            Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy),
            Complex.ofReal_add, mul_add, Complex.exp_add]
    · intro x y
      rw [hα (x * y), hα x, hα y]
      have hcoe : ((x * y : unitIooSubsemigroup) : ℝ) = (x : ℝ) * (y : ℝ) := rfl
      rw [hcoe]
      by_cases hx : (x : ℝ) = 0
      · simp [hx]
      · by_cases hy : (y : ℝ) = 0
        · simp [hy]
        · have hxy : (x : ℝ) * (y : ℝ) ≠ 0 := mul_ne_zero hx hy
          rw [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy, abs_mul,
            Real.log_mul (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hy), real_sign_mul,
            Complex.ofReal_add, Complex.ofReal_mul, mul_add, Complex.exp_add]
          ring

end UnitIoo

end Papers.arxiv_2210_09939
