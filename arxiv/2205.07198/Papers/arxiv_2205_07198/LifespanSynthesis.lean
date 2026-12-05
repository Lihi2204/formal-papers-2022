module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.UpperBounds
public import Papers.arxiv_2205_07198.LowerBoundNonZero
public import Papers.arxiv_2205_07198.LowerBoundZero
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lifespan Synthesis, Exponent Relations, LYZ Comparison, and Non-Vacuity Witnesses

Synthesizes the sharp upper and lower lifespan bounds of `arXiv:2205.07198v3` under standard Lean
axioms:

1. **Remark `rem:relation` and combined-effect equivalences** (`MST_arXiv3.tex:121–178, 494–512`):
   exponent crossing identities and minimum reductions (`rem_relation_eq`, `rem_relation_between`,
   `rem_relation_le`, `combined_exponent_le_min`, `lifespan_zero_min_equiv`).
2. **Main lifespan syntheses**: two-sided bracketing theorems `lifespan_non_zero_synthesis` (for
   `\int g > 0`, matching `lifespan_non-zero`) and `lifespan_zero_synthesis` (for `g ≡ 0` with
   `f ≥ 0`, `f ≢ 0`, `f' < 0` on `(0, R)`, matching `lifespan_zero`).
3. **Section 2 LYZ comparison** (`MST_arXiv3.tex:518–665`): exact `iteratedDeriv` vanishing
   criterion `lyz_vanishing_iff` on `u ↦ u^q`, strict exponent improvements
   `combined_better_exponents` in the combined-effect window `(q + 1)/2 < p < q`, and the
   infinite family `(p, q) = (m, m + 1)` (`m ≥ 3`, `combined_better_family`).
4. **Joint non-vacuity witnesses**: constructs the compactly supported `C^2` bump
   `canonicalBump x = (max 0 (1 - x^2))^3` and verifies jointly that `(0, canonicalBump)`
   satisfies `lifespan_non_zero_synthesis` and `(canonicalBump, 0)` satisfies
   `lifespan_zero_synthesis` for every `A, B > 0` and `p, q > 1`.

## Main declarations

- `Papers.arxiv_2205_07198.rem_relation_eq`, `rem_relation_between`, `rem_relation_le`,
  `combined_exponent_le_min`, `lifespan_zero_min_equiv`: Remark `rem:relation` & L175–178.
- `Papers.arxiv_2205_07198.lifespan_non_zero_synthesis`,
  `Papers.arxiv_2205_07198.lifespan_zero_synthesis`: two-sided lifespan brackets.
- `Papers.arxiv_2205_07198.lyz_nonvanishing_at_q`, `Papers.arxiv_2205_07198.lyz_vanishing_iff`,
  `Papers.arxiv_2205_07198.combined_better_exponents`,
  `Papers.arxiv_2205_07198.combined_better_family`: Section 2 general-theory comparison.
- `Papers.arxiv_2205_07198.canonicalBump`,
  `Papers.arxiv_2205_07198.non_zero_joint_witness_nonvacuous`,
  `Papers.arxiv_2205_07198.zero_joint_witness_nonvacuous`: joint non-vacuity witnesses.

## Source correspondence

- Equations `(1.2)`–`(1.3)` & display L175–178 (L121–178), Remark `rem:relation` (L494–512), and
  Section 2 LYZ comparison (L518–665) in `MST_arXiv3.tex`
  (`arXiv:2205.07198v3`).

## Formalization Notes

None (note that Section 2 of `MST_arXiv3.tex` asserts that `(q + 1)/2 < p < q` improves on LYZ
both for `\int g ≠ 0` and `\int g = 0`; the pure `iteratedDeriv` vanishing criterion and strict
exponent inequalities verified here hold unconditionally).
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Remark `rem:relation` and Combined-Effect Min Equivalences -/

/-- First equivalence in Remark `rem:relation`:
`p - 1 = q(q - 1)/(q + 1) ↔ p = (q^2 + 1)/(q + 1)` for `q > 1`. -/
theorem rem_relation_eq {p q : ℝ} (hq : 1 < q) :
    p - 1 = q * (q - 1) / (q + 1) ↔ p = (q ^ 2 + 1) / (q + 1) := by
  have hq1 : q + 1 ≠ 0 := by linarith
  constructor <;> intro h
  · field_simp [hq1] at h ⊢; linarith
  · field_simp [hq1] at h ⊢; linarith

/-- Ordering in Remark `rem:relation`: `(q + 1)/2 < (q^2 + 1)/(q + 1) < q` for `q > 1`. -/
theorem rem_relation_between {q : ℝ} (hq : 1 < q) :
    (q + 1) / 2 < (q ^ 2 + 1) / (q + 1) ∧ (q ^ 2 + 1) / (q + 1) < q := by
  have hq1 : 0 < q + 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) hq1]
    nlinarith [sq_nonneg (q - 1)]
  · rw [div_lt_iff₀ hq1]
    nlinarith

/-- Second equivalence in Remark `rem:relation`:
`p - 1 ≤ p(q - 1)/(q + 1) ↔ p ≤ (q + 1)/2` for `q > 1`. -/
theorem rem_relation_le {p q : ℝ} (hq : 1 < q) :
    p - 1 ≤ p * (q - 1) / (q + 1) ↔ p ≤ (q + 1) / 2 := by
  have hq1 : 0 < q + 1 := by linarith
  rw [le_div_iff₀ hq1]
  constructor <;> intro h <;> linarith

/-- Combined-effect dominance (`MST_arXiv3.tex:176`): for `(q + 1)/2 ≤ p ≤ q` and `0 < ε ≤ 1`,
`ε^{-p(q-1)/(q+1)} ≤ min (ε^{-(p-1)}) (ε^{-q(q-1)/(q+1)})`. -/
theorem combined_exponent_le_min {p q ε : ℝ} (hq : 1 < q)
    (hp1 : (q + 1) / 2 ≤ p) (hp2 : p ≤ q) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε ^ (-(p * (q - 1) / (q + 1))) ≤
      min (ε ^ (-(p - 1))) (ε ^ (-(q * (q - 1) / (q + 1)))) := by
  have hq1 : 0 < q + 1 := by linarith
  have h_le_p : p * (q - 1) / (q + 1) ≤ p - 1 := by
    rw [div_le_iff₀ hq1]; linarith
  have h_le_q : p * (q - 1) / (q + 1) ≤ q * (q - 1) / (q + 1) := by gcongr
  exact le_min (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith))
    (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith))

/-- Equivalence between the three-branch zero-mass lifespan formula in Theorems
`thm:lower-bound_zero` / `thm:upper-bound_zero` and the two-branch combined-effect display
`(lifespan_zero)` (`MST_arXiv3.tex:130–139`) for all `p, q > 1`, `c > 0`, and `0 < ε ≤ 1`. -/
theorem lifespan_zero_min_equiv {p q c ε : ℝ} (hp : 1 < p) (hq : 1 < q) (hc : 0 < c)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (if p ≤ (q + 1) / 2 then c * ε ^ (-(p - 1))
     else if p ≤ q then c * ε ^ (-(p * (q - 1) / (q + 1)))
     else c * ε ^ (-(q * (q - 1) / (q + 1)))) =
      (if (q + 1) / 2 ≤ p ∧ p ≤ q then c * ε ^ (-(p * (q - 1) / (q + 1)))
       else min (c * ε ^ (-(p - 1))) (c * ε ^ (-(q * (q - 1) / (q + 1))))) := by
  have hq1 : 0 < q + 1 := by linarith
  by_cases h1 : p ≤ (q + 1) / 2
  · by_cases h1eq : p = (q + 1) / 2
    · have hpq : p ≤ q := by linarith
      have hexp : p - 1 = p * (q - 1) / (q + 1) := by
        rw [eq_div_iff (ne_of_gt hq1)]; linarith
      simp only [h1, h1eq.ge, hpq, and_self, ite_true, hexp]
    · have hlt : p < (q + 1) / 2 := lt_of_le_of_ne h1 h1eq
      have hexp : p - 1 ≤ q * (q - 1) / (q + 1) := by
        rw [le_div_iff₀ hq1]; nlinarith
      simp only [h1, not_le.mpr hlt, false_and, ite_true, ite_false]
      exact (min_eq_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)) (le_of_lt hc))).symm
  · push Not at h1
    by_cases h2 : p ≤ q
    · simp only [not_le.mpr h1, h2, le_of_lt h1, and_self, ite_true, ite_false]
    · push Not at h2
      have hexp : q * (q - 1) / (q + 1) ≤ p - 1 := by
        rw [div_le_iff₀ hq1]; nlinarith
      simp only [not_le.mpr h1, not_le.mpr h2, and_false, ite_false]
      exact (min_eq_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)) (le_of_lt hc))).symm

/-! ### Main Two-Sided Lifespan Bracketing Syntheses -/

/-- **Lifespan synthesis (`lifespan_non-zero`)**: combines `thm_lower_bound_non_zero` and
`thm_upper_bound_non_zero` when `\int_{\mathbb{R}} g(x)\,dx > 0`, giving `ε₀ > 0` and
constants `0 < c ≤ C` independent of `ε` bracketing existence vs non-existence of classical `C^2`
solutions to `u_{tt} - u_{xx} = A|u_t|^p + B|u|^q`. -/
theorem lifespan_non_zero_synthesis {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_pos : 0 < ∫ x, g x) :
    ∃ ε₀ > 0, ∃ c > 0, ∃ C > 0, c ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      let Φ := if p ≤ (q + 1) / 2 then ε ^ (-(p - 1)) else ε ^ (-((q - 1) / 2))
      (∀ {T : ℝ}, 0 < T → T ≤ c * Φ →
        ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u) ∧
      (∀ {T : ℝ}, C * Φ ≤ T →
        ∀ u : ℝ × ℝ → ℝ, ¬ IsClassicalWaveSol A B p q f g ε T u) := by
  obtain ⟨ε₁, hε₁, c, hc, hlow⟩ := thm_lower_bound_non_zero hA hB hp hq hR hf hg hsupp
  obtain ⟨ε₃, hε₃, C, hC, hup⟩ := thm_upper_bound_non_zero hA hB hp hq hR hf hg hsupp hg_pos
  refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, min c C, lt_min hc hC, max c C,
    lt_of_lt_of_le hc (le_max_left _ _), le_trans (min_le_left _ _) (le_max_left _ _),
    fun {ε} hε0 hε_le ↦ ?_⟩
  intro Φ
  refine ⟨fun {T} hT hT_le ↦ hlow hε0 (le_trans hε_le (min_le_left _ _)) hT ?_,
    fun {T} hT_ge u hsol ↦ hup hε0 (le_trans hε_le (min_le_right _ _)) ?_ u hsol⟩
  · have hΦ : 0 ≤ Φ := by dsimp only [Φ]; split_ifs <;> positivity
    have hmul : min c C * Φ ≤ c * Φ := mul_le_mul_of_nonneg_right (min_le_left _ _) hΦ
    have hle : T ≤ c * Φ := le_trans hT_le hmul
    dsimp only [Φ] at hle
    split_ifs at hle ⊢ <;> exact hle
  · have hΦ : 0 ≤ Φ := by dsimp only [Φ]; split_ifs <;> positivity
    have hmul : C * Φ ≤ max c C * Φ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ
    have hle : C * Φ ≤ T := le_trans hmul hT_ge
    dsimp only [Φ] at hle
    split_ifs at hle ⊢ <;> exact hle

/-- **Lifespan synthesis (`lifespan_zero`)**: combines `thm_lower_bound_zero` and
`thm_upper_bound_zero` when `f ≥ 0` (`f ≢ 0`), `f' < 0` on `(0, R)`, and `g ≡ 0`, giving
`ε₀ > 0` and constants `0 < c ≤ C` independent of `ε` bracketing existence vs non-existence of
classical `C^2` solutions across all three combined-effect regimes. -/
theorem lifespan_zero_synthesis {A B p q R : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hf_nn : ∀ x, 0 ≤ f x) (hf_ne : ∃ x, f x ≠ 0)
    (hf_deriv_neg : ∀ x ∈ Ioo 0 R, deriv f x < 0) (hg_zero : ∀ x, g x = 0) :
    ∃ ε₀ > 0, ∃ c > 0, ∃ C > 0, c ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      let Φ := if p ≤ (q + 1) / 2 then ε ^ (-(p - 1))
        else if p ≤ q then ε ^ (-(p * (q - 1) / (q + 1)))
        else ε ^ (-(q * (q - 1) / (q + 1)))
      (∀ {T : ℝ}, 0 < T → T ≤ c * Φ →
        ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u) ∧
      (∀ {T : ℝ}, C * Φ ≤ T →
        ∀ u : ℝ × ℝ → ℝ, ¬ IsClassicalWaveSol A B p q f g ε T u) := by
  have hg_int_zero : ∫ x, g x = 0 := by simp [hg_zero]
  obtain ⟨ε₂, hε₂, c, hc, hlow⟩ :=
    thm_lower_bound_zero hA hB hp hq hR hf hg hsupp hg_int_zero
  obtain ⟨ε₄, hε₄, C, hC, hup⟩ :=
    thm_upper_bound_zero hA hB hp hq hR hf hg hsupp hf_nn hf_ne hf_deriv_neg hg_zero
  refine ⟨min ε₂ ε₄, lt_min hε₂ hε₄, min c C, lt_min hc hC, max c C,
    lt_of_lt_of_le hc (le_max_left _ _), le_trans (min_le_left _ _) (le_max_left _ _),
    fun {ε} hε0 hε_le ↦ ?_⟩
  intro Φ
  refine ⟨fun {T} hT hT_le ↦ hlow hε0 (le_trans hε_le (min_le_left _ _)) hT ?_,
    fun {T} hT_ge u hsol ↦ hup hε0 (le_trans hε_le (min_le_right _ _)) ?_ u hsol⟩
  · have hΦ : 0 ≤ Φ := by dsimp only [Φ]; split_ifs <;> positivity
    have hmul : min c C * Φ ≤ c * Φ := mul_le_mul_of_nonneg_right (min_le_left _ _) hΦ
    have hle : T ≤ c * Φ := le_trans hT_le hmul
    dsimp only [Φ] at hle
    split_ifs at hle ⊢ <;> exact hle
  · have hΦ : 0 ≤ Φ := by dsimp only [Φ]; split_ifs <;> positivity
    have hmul : C * Φ ≤ max c C * Φ := mul_le_mul_of_nonneg_right (le_max_right _ _) hΦ
    have hle : C * Φ ≤ T := le_trans hmul hT_ge
    dsimp only [Φ] at hle
    split_ifs at hle ⊢ <;> exact hle

/-! ### Section 2 General Theory (LYZ) Comparison -/

private lemma lyz_vanishing_below_q {β q : ℕ} (hβ : β < q) :
    iteratedDeriv β (fun u : ℝ ↦ u ^ q) 0 = 0 := by
  simpa [ne_of_lt hβ] using (iteratedDeriv_fun_pow_zero (n := β) (m := q) (𝕜 := ℝ))

/-- At order `q`, `iteratedDeriv q (fun u : ℝ ↦ u ^ q) 0 = q! ≠ 0` (`MST_arXiv3.tex:614`). -/
theorem lyz_nonvanishing_at_q (q : ℕ) :
    iteratedDeriv q (fun u : ℝ ↦ u ^ q) 0 ≠ 0 := by
  rw [iteratedDeriv_fun_pow_zero]
  simp [Nat.factorial_ne_zero q]

/-- Exact vanishing characterization of Section 2 (`MST_arXiv3.tex:572–590`): for integers
`2 ≤ p < q`, `∂_u^β (u^q)|_{u=0} = 0` for all `p ≤ β ≤ 2(p - 1)` if and only if
`p ≤ (q + 1) / 2`. -/
theorem lyz_vanishing_iff {p q : ℕ} (hp2 : 2 ≤ p) (hpq : p < q) :
    (∀ β : ℕ, p ≤ β → β ≤ 2 * (p - 1) → iteratedDeriv β (fun u : ℝ ↦ u ^ q) 0 = 0) ↔
      (p : ℝ) ≤ ((q : ℝ) + 1) / 2 := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hq_nat : q + 1 < 2 * p := by exact_mod_cast (by linarith : (q : ℝ) + 1 < 2 * (p : ℝ))
    have hq_le : q ≤ 2 * (p - 1) := by omega
    exact lyz_nonvanishing_at_q q (h q (le_of_lt hpq) hq_le)
  · intro h β _ hβ
    have hpq_nat : 2 * p ≤ q + 1 := by exact_mod_cast (by linarith : 2 * (p : ℝ) ≤ (q : ℝ) + 1)
    have hβ_lt : β < q := by omega
    exact lyz_vanishing_below_q hβ_lt

/-- Strict exponent comparisons in the combined-effect window `(q + 1)/2 < p < q` (`q > 1`,
`MST_arXiv3.tex:641–653`): both the algebraic exponent gaps and the resulting strict lifespan
power improvements for `0 < ε < 1` hold. -/
theorem combined_better_exponents {p q : ℝ} (hq : 1 < q)
    (hp1 : (q + 1) / 2 < p) (hp2 : p < q) :
    (p - 1) / 2 < (q - 1) / 2 ∧
    p * (p - 1) / (p + 1) < p * (q - 1) / (q + 1) ∧
    ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ε ^ (-((p - 1) / 2)) < ε ^ (-((q - 1) / 2)) ∧
      ε ^ (-(p * (p - 1) / (p + 1))) < ε ^ (-(p * (q - 1) / (q + 1))) := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p + 1 := by linarith
  have hq1_pos : 0 < q + 1 := by linarith
  have h1 : (p - 1) / 2 < (q - 1) / 2 := by linarith
  have h2 : p * (p - 1) / (p + 1) < p * (q - 1) / (q + 1) := by
    rw [div_lt_div_iff₀ hp1_pos hq1_pos]
    nlinarith
  refine ⟨h1, h2, fun {ε} hε0 hε1 ↦ ?_⟩
  exact ⟨Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by linarith),
    Real.rpow_lt_rpow_of_exponent_gt hε0 hε1 (by linarith)⟩

/-- The infinite family `(p, q) = (m, m + 1)` (`m ≥ 3`) lies strictly inside the combined-effect
window `(q + 1)/2 < p < q` (`MST_arXiv3.tex:658–662`). -/
theorem combined_better_family (m : ℕ) (hm : 3 ≤ m) :
    (((m + 1 : ℕ) : ℝ) + 1) / 2 < (m : ℝ) ∧ (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by
  have hm_r : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  push_cast
  constructor <;> linarith

/-! ### Joint Non-Vacuity Witnesses -/

private lemma hasDerivAt_maxZeroCube (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ (3 : ℕ)) (3 * (max 0 u) ^ (2 : ℕ)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ (3 : ℕ)) =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with y hy
      rw [max_eq_left (le_of_lt hy)]; norm_num
    rw [max_eq_left (le_of_lt hu)]
    simpa using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, show (3 : ℝ) * (0 : ℝ) ^ (2 : ℕ) = 0 by norm_num]
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one hc)] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hy1 : |y| < 1 := lt_of_lt_of_le hy (min_le_left _ _)
    have hyc : |y| < c := lt_of_lt_of_le hy (min_le_right _ _)
    have hmax_nn : 0 ≤ max 0 y := le_max_left _ _
    have hmax_le : max 0 y ≤ |y| := max_le (abs_nonneg _) (le_abs_self y)
    have hpow3 : (max 0 y) ^ (3 : ℕ) ≤ |y| ^ (3 : ℕ) :=
      pow_le_pow_left₀ hmax_nn hmax_le 3
    have hcub : |y| ^ (3 : ℕ) ≤ c * |y| := by
      have hsq : |y| * |y| ≤ c * 1 := by nlinarith [abs_nonneg y]
      have : |y| ^ (3 : ℕ) = (|y| * |y|) * |y| := by ring
      rw [this]; nlinarith [abs_nonneg y]
    simpa [max_self, Real.norm_eq_abs, abs_of_nonneg hmax_nn] using
      le_trans hpow3 hcub
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ (3 : ℕ)) =ᶠ[nhds u] fun t ↦ t ^ (3 : ℕ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with y hy
      rw [max_eq_right (le_of_lt hy)]
    rw [max_eq_right (le_of_lt hu)]
    simpa using (hasDerivAt_pow 3 u).congr_of_eventuallyEq hev

private lemma hasDerivAt_threeMaxZeroSq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 3 * (max 0 t) ^ (2 : ℕ)) (6 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : (fun t : ℝ ↦ 3 * (max 0 t) ^ (2 : ℕ)) =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with y hy
      rw [max_eq_left (le_of_lt hy)]; norm_num
    rw [max_eq_left (le_of_lt hu), mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc (by norm_num : (0 : ℝ) < 3))] with y hy
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy
    have hmax_nn : 0 ≤ max 0 y := le_max_left _ _
    have hmax_le : max 0 y ≤ |y| := max_le (abs_nonneg _) (le_abs_self y)
    have hsq : 3 * (max 0 y) ^ (2 : ℕ) ≤ 3 * |y| ^ (2 : ℕ) := by gcongr
    have hbd : 3 * |y| ^ (2 : ℕ) ≤ c * |y| := by
      have : 3 * |y| ^ (2 : ℕ) = (3 * |y|) * |y| := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg y)
    simpa [max_self, Real.norm_eq_abs, abs_of_nonneg hmax_nn] using le_trans hsq hbd
  · have hev : (fun t : ℝ ↦ 3 * (max 0 t) ^ (2 : ℕ)) =ᶠ[nhds u] fun t ↦ 3 * t ^ (2 : ℕ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with y hy
      rw [max_eq_right (le_of_lt hy)]
    rw [max_eq_right (le_of_lt hu)]
    have h : HasDerivAt (fun t : ℝ ↦ 3 * t ^ (2 : ℕ)) (6 * u) u :=
      ((hasDerivAt_pow 2 u).const_mul (3 : ℝ)).congr_deriv (by norm_num; ring)
    exact h.congr_of_eventuallyEq hev

private lemma contDiff_maxZeroCube : ContDiff ℝ 2 (fun u : ℝ ↦ (max 0 u) ^ (3 : ℕ)) := by
  have hd1 : Differentiable ℝ (fun u : ℝ ↦ (max 0 u) ^ (3 : ℕ)) :=
    fun u ↦ (hasDerivAt_maxZeroCube u).differentiableAt
  have heq1 : deriv (fun u : ℝ ↦ (max 0 u) ^ (3 : ℕ)) = fun u ↦ 3 * (max 0 u) ^ (2 : ℕ) :=
    funext fun u ↦ (hasDerivAt_maxZeroCube u).deriv
  have hd2 : Differentiable ℝ (fun u : ℝ ↦ 3 * (max 0 u) ^ (2 : ℕ)) :=
    fun u ↦ (hasDerivAt_threeMaxZeroSq u).differentiableAt
  have heq2 : deriv (fun u : ℝ ↦ 3 * (max 0 u) ^ (2 : ℕ)) = fun u ↦ 6 * max 0 u :=
    funext fun u ↦ (hasDerivAt_threeMaxZeroSq u).deriv
  have hc2 : Continuous (fun u : ℝ ↦ 6 * max 0 u) :=
    continuous_const.mul (continuous_const.max continuous_id)
  have hcd1 : ContDiff ℝ 1 (fun u : ℝ ↦ 3 * (max 0 u) ^ (2 : ℕ)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨hd2, fun h ↦ absurd h (by simp), ?_⟩
    rw [heq2]; exact contDiff_zero.mpr hc2
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨hd1, fun h ↦ absurd h (by simp), ?_⟩
  rw [heq1]; exact hcd1

/-- Canonical `C^2` compactly supported bump function `(max 0 (1 - x^2))^3` supported in
`[-1, 1]`. -/
noncomputable def canonicalBump (x : ℝ) : ℝ :=
  (max 0 (1 - x ^ 2)) ^ (3 : ℕ)

theorem canonicalBump_contDiff : ContDiff ℝ 2 canonicalBump :=
  contDiff_maxZeroCube.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem canonicalBump_nonneg (x : ℝ) : 0 ≤ canonicalBump x :=
  pow_nonneg (le_max_left _ _) 3

theorem canonicalBump_zero : canonicalBump 0 = 1 := by
  dsimp only [canonicalBump]; norm_num

theorem canonicalBump_support {x : ℝ} (hx : 1 < |x|) : canonicalBump x = 0 := by
  have hx2 : 1 < x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  dsimp only [canonicalBump]
  rw [max_eq_left (by linarith)]; norm_num

theorem canonicalBump_integral_pos : 0 < ∫ x, canonicalBump x := by
  have hvan : ∀ x, (1 : ℝ) < |x| → canonicalBump x = 0 := fun _ hx ↦ canonicalBump_support hx
  have heq : ∫ x in (-1 : ℝ)..1, canonicalBump x = ∫ x, canonicalBump x :=
    intervalIntegral_eq_integral_of_support zero_le_one hvan
  rw [← heq]
  have hc : Continuous canonicalBump := canonicalBump_contDiff.continuous
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1 : ℝ) (-1 / 2))
    (hc.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) (-1 : ℝ) (1 / 2))
    (hc.intervalIntegrable (μ := volume) (1 / 2) 1)
  have hn1 : 0 ≤ ∫ x in (-1 : ℝ)..(-1 / 2), canonicalBump x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ canonicalBump_nonneg x
  have hn2 : 0 ≤ ∫ x in (1 / 2 : ℝ)..1, canonicalBump x :=
    intervalIntegral.integral_nonneg (by norm_num) fun x _ ↦ canonicalBump_nonneg x
  have hmid_pw : ∀ x ∈ Icc (-1 / 2 : ℝ) (1 / 2), (27 / 64 : ℝ) ≤ canonicalBump x := fun x hx ↦ by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith [hx.1, hx.2]
    have h1x : 3 / 4 ≤ max (0 : ℝ) (1 - x ^ 2) := le_trans (by linarith) (le_max_right _ _)
    dsimp only [canonicalBump]
    calc (27 / 64 : ℝ) = (3 / 4 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ (max 0 (1 - x ^ 2)) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h1x 3
  have hmid := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    intervalIntegrable_const (hc.intervalIntegrable (-1 / 2) (1 / 2)) hmid_pw
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  linarith

theorem canonicalBump_deriv_neg {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv canonicalBump x < 0 := by
  have hx2 : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  have hop : IsOpen {y : ℝ | y ^ 2 < 1} := isOpen_lt (continuous_id.pow 2) continuous_const
  have hev : canonicalBump =ᶠ[nhds x] fun y ↦ (1 - y ^ 2) ^ (3 : ℕ) := by
    filter_upwards [hop.mem_nhds hx2] with y hy
    dsimp only [canonicalBump]
    rw [max_eq_right (by linarith)]
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_pow 2 x).const_sub (1 : ℝ)).congr_deriv (by norm_num)
  have hd : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ (3 : ℕ))
      (3 * (1 - x ^ 2) ^ (2 : ℕ) * (-2 * x)) x := by
    have h3 : HasDerivAt ((fun y : ℝ ↦ y ^ (3 : ℕ)) ∘ fun y : ℝ ↦ 1 - y ^ 2)
        ((↑3 * (1 - x ^ 2) ^ (3 - 1)) * (-2 * x)) x :=
      (hasDerivAt_pow 3 (1 - x ^ 2)).comp x hsub
    exact h3.congr_deriv (by norm_num)
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hx0 : 0 < x := hx.1
  have hpos : 0 < 3 * (1 - x ^ 2) ^ (2 : ℕ) * (2 * x) := by positivity
  linarith

/-- **Joint non-vacuity (`non-zero` initial velocity mass)**: `(0, canonicalBump)` with `R = 1`
jointly satisfies all hypotheses of `lifespan_non_zero_synthesis` (`thm_lower_bound_non_zero` +
`thm_upper_bound_non_zero`) for every `A, B > 0` and `p, q > 1`. -/
theorem non_zero_joint_witness_nonvacuous {A B p q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) :
    ∃ (R : ℝ) (f g : ℝ → ℝ),
      1 ≤ R ∧ ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧ HasInitialSupport f g R ∧ 0 < ∫ x, g x ∧
      (∃ ε₀ > 0, ∃ c > 0, ∃ C > 0, c ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        let Φ := if p ≤ (q + 1) / 2 then ε ^ (-(p - 1)) else ε ^ (-((q - 1) / 2))
        (∀ {T : ℝ}, 0 < T → T ≤ c * Φ →
          ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u) ∧
        (∀ {T : ℝ}, C * Φ ≤ T →
          ∀ u : ℝ × ℝ → ℝ, ¬ IsClassicalWaveSol A B p q f g ε T u)) := by
  have hf : ContDiff ℝ 2 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hg : ContDiff ℝ 1 canonicalBump := canonicalBump_contDiff.of_le (by norm_num)
  have hsupp : HasInitialSupport (fun _ : ℝ ↦ (0 : ℝ)) canonicalBump 1 :=
    hasInitialSupport_iff.mpr ⟨fun _ _ ↦ rfl, fun x hx ↦ canonicalBump_support hx⟩
  exact ⟨1, fun _ ↦ 0, canonicalBump, le_rfl, hf, hg, hsupp, canonicalBump_integral_pos,
    lifespan_non_zero_synthesis hA hB hp hq le_rfl hf hg hsupp canonicalBump_integral_pos⟩

/-- **Joint non-vacuity (`zero` initial velocity mass)**: `(canonicalBump, 0)` with `R = 1`
jointly satisfies all hypotheses of `lifespan_zero_synthesis` (`thm_lower_bound_zero` +
`thm_upper_bound_zero`) for every `A, B > 0` and `p, q > 1`. -/
theorem zero_joint_witness_nonvacuous {A B p q : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) :
    ∃ (R : ℝ) (f g : ℝ → ℝ),
      1 ≤ R ∧ ContDiff ℝ 2 f ∧ ContDiff ℝ 1 g ∧ HasInitialSupport f g R ∧
      (∀ x, 0 ≤ f x) ∧ (∃ x, f x ≠ 0) ∧ (∀ x ∈ Ioo 0 R, deriv f x < 0) ∧ (∀ x, g x = 0) ∧
      (∃ ε₀ > 0, ∃ c > 0, ∃ C > 0, c ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
        let Φ := if p ≤ (q + 1) / 2 then ε ^ (-(p - 1))
          else if p ≤ q then ε ^ (-(p * (q - 1) / (q + 1)))
          else ε ^ (-(q * (q - 1) / (q + 1)))
        (∀ {T : ℝ}, 0 < T → T ≤ c * Φ →
          ∃ u : ℝ × ℝ → ℝ, IsClassicalWaveSol A B p q f g ε T u) ∧
        (∀ {T : ℝ}, C * Φ ≤ T →
          ∀ u : ℝ × ℝ → ℝ, ¬ IsClassicalWaveSol A B p q f g ε T u)) := by
  have hf : ContDiff ℝ 2 canonicalBump := canonicalBump_contDiff
  have hg : ContDiff ℝ 1 (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
  have hsupp : HasInitialSupport canonicalBump (fun _ : ℝ ↦ (0 : ℝ)) 1 :=
    hasInitialSupport_iff.mpr ⟨fun x hx ↦ canonicalBump_support hx, fun _ _ ↦ rfl⟩
  have hf_ne : ∃ x, canonicalBump x ≠ 0 := ⟨0, by rw [canonicalBump_zero]; norm_num⟩
  exact ⟨1, canonicalBump, fun _ ↦ 0, le_rfl, hf, hg, hsupp, canonicalBump_nonneg, hf_ne,
    fun x hx ↦ canonicalBump_deriv_neg hx, fun _ ↦ rfl,
    lifespan_zero_synthesis hA hB hp hq le_rfl hf hg hsupp canonicalBump_nonneg hf_ne
      (fun x hx ↦ canonicalBump_deriv_neg hx) fun _ ↦ rfl⟩

end

end Papers.arxiv_2205_07198
