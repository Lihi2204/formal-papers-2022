module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Dionysis Theodosis,
   Markos Papageorgiou, "Constructing Artificial Traffic Fluids by Designing Cruise
   Controllers", arXiv:2203.02788 (v1), https://arxiv.org/abs/2203.02788. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02788.MacroscopicBridge

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix $O(n^{-p})$ Remainder Estimates and Macroscopic Force Identities (`arXiv:2203.02788`)

Formalizes the Appendix $O(n^{-p})$ difference estimates (`\eqref{A.18}`–`\eqref{A.20}`,
`\eqref{A.31}`) using the repaired auxiliary viscosity function `viscAuxPhi K s = s K s`, the
exact algebraic identification `macroForceTerm_eq_expanded` linking `\eqref{A.21}`/`\eqref{A.31}`
to `macroForceTerm`, and the pointwise error bound `interp_force_error_at_density` replacing
`ρ(t, x_{i+1})` by `ρ(t, x_i)` at order $O(n^{-1})$, all under standard Lean axioms.

## Main declarations

In `namespace Papers.arxiv_2203_02788`:
* `interp_spacing_diff_bound`: `\eqref{A.18}` $O(n^{-3})$ and $O(n^{-2})$ spacing difference
  estimates for `s_i - s_{i+1}`.
* `interp_pressure_diff_bound`: `\eqref{A.19}` $O(n^{-1})$ pressure difference estimate for
  `n Φ'(n s_i) - n Φ'(n s_{i+1})`.
* `interp_viscosity_diff_bound`: `\eqref{A.20}` $O(n^{-1})$ viscosity difference estimate using
  `viscAuxPhi K s = s K s` and `viscAuxTheta K s = s^2 K s`.
* `interp_ncc_force_bound`: `\eqref{A.31}` $O(n^{-1})$ estimate for `microLineForce`.
* `macroForceTerm_eq_expanded`, `interp_force_inv_cube_diff_bound`: algebraic equivalence
  between `\eqref{A.21}` and `macroForceTerm`, plus $O(n^{-1})$ localization from `ρ_{i+1}`
  to `ρ_i`.

## Source correspondence & errata

From `2-D_ACC_SCL.tex` (`arXiv:2203.02788v1`, 2022), Appendix:
* `\eqref{A.18}`–`\eqref{A.22}`, `\eqref{A.30}`–`\eqref{A.31}`. Source discrepancies: uses repaired
  `viscAuxPhi K s = s K s` (`\eqref{A.14}`) and `deriv (deriv (viscAuxPhi K))` (`\eqref{A.17}`,
  `\eqref{A.30}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_02788

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### 1. Intermediate-Value Localization Helper -/

section IntermediateLocalization

private lemma mul_mem_uIcc_of_nonneg {a b c r : ℝ} (hc : 0 ≤ c) (hr : r ∈ uIcc a b) :
    c * r ∈ uIcc (c * a) (c * b) := by
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab] at hr
    rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_left hab hc)]
    exact ⟨mul_le_mul_of_nonneg_left hr.1 hc, mul_le_mul_of_nonneg_left hr.2 hc⟩
  · rw [Set.uIcc_of_ge hba] at hr
    rw [Set.uIcc_of_ge (mul_le_mul_of_nonneg_left hba hc)]
    exact ⟨mul_le_mul_of_nonneg_left hr.1 hc, mul_le_mul_of_nonneg_left hr.2 hc⟩

private lemma mem_uIcc_scaled_of_interp {n : ℕ} {m L vMax t : ℝ} (hm : 0 < m) (hL : 0 ≤ L)
    {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ}
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hρ_cur : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hL_idx))
    (hρ_next : ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      m / ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)))
    (hρ_cont : ContinuousOn (ρ t) (uIcc (x t i) (x t ⟨i.val + 1, hR_idx⟩)))
    (hρ_pos : ∀ r ∈ uIcc (x t i) (x t ⟨i.val + 1, hR_idx⟩), 0 < ρ t r)
    {r : ℝ} (hr : r ∈ uIcc (interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val))
      (interSpacing (x t) i hL_idx)) :
    ∃ ξ ∈ uIcc (x t i) (x t ⟨i.val + 1, hR_idx⟩), m / ρ t ξ = (n : ℝ) * r := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hL_idx i.isLt)
  have hsi_pos : 0 < interSpacing (x t) i hL_idx :=
    interSpacing_pos_of_mem_lineDomain hL hdom i hL_idx
  have hsnext_pos : 0 < interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) :=
    interSpacing_pos_of_mem_lineDomain hL hdom ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hcur_eq : m / ρ t (x t i) = (n : ℝ) * interSpacing (x t) i hL_idx := by
    rw [hρ_cur]; field_simp [hm.ne', hn_pos.ne', hsi_pos.ne']
  have hnext_eq : m / ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      (n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) := by
    rw [hρ_next]; field_simp [hm.ne', hn_pos.ne', hsnext_pos.ne']
  have hcont_div : ContinuousOn (fun ξ ↦ m / ρ t ξ) (uIcc (x t i) (x t ⟨i.val + 1, hR_idx⟩)) :=
    continuousOn_const.div hρ_cont fun ξ hξ ↦ (hρ_pos ξ hξ).ne'
  have hnr_mem : (n : ℝ) * r ∈ uIcc (m / ρ t (x t i)) (m / ρ t (x t ⟨i.val + 1, hR_idx⟩)) := by
    rw [hcur_eq, hnext_eq, Set.uIcc_comm]
    exact mul_mem_uIcc_of_nonneg hn_pos.le hr
  exact intermediate_value_uIcc hcont_div hnr_mem

end IntermediateLocalization

/-! ### 2. Exact `(A.18)`–`(A.20)` and `(A.31)` Order Estimates -/

section OrderEstimates

/-- Exact `(A.18)` estimate for spacing differences:
`s_i(t) - s_{i+1}(t) = -(m^2 / (n^2 ρ_{i+1} ρ_i^2)) ∂_x ρ(t, x_i(t)) + O(n^{-3}) = O(n^{-2})`. -/
theorem interp_spacing_diff_bound {n : ℕ} {m L vMax t M_s M_inv M_r1 M_r2 : ℝ} (hm : 0 < m)
    (hL : 0 ≤ L) (hMinv : 0 ≤ M_inv) (hMr1 : 0 ≤ M_r1) (hMr2 : 0 ≤ M_r2)
    {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hρ_cur : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hL_idx))
    (hρ_next : ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      m / ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)))
    (hU : IsOpen U)
    (hsub : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)) ⊆ U)
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hρ_pos : ∀ r ∈ U, 0 < ρ t r)
    (hs_bd : (n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) ≤ M_s)
    (hinv_bd : ∀ r ∈ U, 1 / ρ t r ≤ M_inv)
    (hr1_bd : ∀ r ∈ U, |deriv (ρ t) r| ≤ M_r1)
    (hr2_bd : ∀ r ∈ U, |deriv (deriv (ρ t)) r| ≤ M_r2) :
    let s_i := interSpacing (x t) i hL_idx
    let s_next := interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
    let main := -(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) *
      deriv (ρ t) (x t i)
    |s_i - s_next - main| ≤
        ((m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2) * (n : ℝ) ^ (-3 : ℝ) ∧
      |s_i - s_next| ≤
        (m ^ 2 * M_inv ^ 3 * M_r1 +
          (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2) *
          (n : ℝ) ^ (-2 : ℝ) := by
  intro s_i s_next main
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hL_idx i.isLt)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (lt_trans hL_idx i.isLt)
  have hsnext_pos : 0 < s_next :=
    interSpacing_pos_of_mem_lineDomain hL hdom ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hid := interp_spacing_diff_identity hm hL hdom i hL_idx hR_idx hρ_cur hρ_next hU hsub
    hρ_reg (fun r hr ↦ (hρ_pos r hr).ne')
  have hd1_reg : ContDiffOn ℝ 1 (deriv (ρ t)) U := hρ_reg.deriv_of_isOpen hU (by norm_num)
  have hd2_reg : ContDiffOn ℝ 0 (deriv (deriv (ρ t))) U := hd1_reg.deriv_of_isOpen hU (by norm_num)
  let f1 : ℝ → ℝ := fun r ↦ (1 / ρ t r ^ 2) * deriv (deriv (ρ t)) r
  let f2 : ℝ → ℝ := fun r ↦ (1 / ρ t r ^ 3) * deriv (ρ t) r ^ 2
  have hc_f1 : ContinuousOn f1 (uIcc (x t i) (x t i - s_next)) :=
    (continuousOn_const.div ((hρ_reg.continuousOn.pow 2).mono hsub)
      fun r hr ↦ pow_ne_zero 2 (hρ_pos r (hsub hr)).ne').mul (hd2_reg.continuousOn.mono hsub)
  have hc_f2 : ContinuousOn f2 (uIcc (x t i) (x t i - s_next)) :=
    (continuousOn_const.div ((hρ_reg.continuousOn.pow 3).mono hsub)
      fun r hr ↦ pow_ne_zero 3 (hρ_pos r (hsub hr)).ne').mul
      ((hd1_reg.continuousOn.pow 2).mono hsub)
  have hbd_f1 : ∀ r ∈ uIcc (x t i) (x t i - s_next), |f1 r| ≤ M_inv ^ 2 * M_r2 := fun r hr ↦ by
    have hρr := hρ_pos r (hsub hr)
    have hinv := hinv_bd r (hsub hr)
    rw [abs_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos hρr)),
      show (1 : ℝ) / ρ t r ^ 2 = (1 / ρ t r) ^ 2 by ring]
    exact mul_le_mul (pow_le_pow_left₀ (one_div_nonneg.mpr hρr.le) hinv 2) (hr2_bd r (hsub hr))
      (abs_nonneg _) (sq_nonneg _)
  have hbd_f2 : ∀ r ∈ uIcc (x t i) (x t i - s_next), |f2 r| ≤ M_inv ^ 3 * M_r1 ^ 2 := fun r hr ↦ by
    have hρr := hρ_pos r (hsub hr)
    have hinv := hinv_bd r (hsub hr)
    rw [abs_mul, abs_of_pos (div_pos one_pos (pow_pos hρr 3)),
      show (1 : ℝ) / ρ t r ^ 3 = (1 / ρ t r) ^ 3 by ring, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (one_div_nonneg.mpr hρr.le) hinv 3)
      (pow_le_pow_left₀ (abs_nonneg _) (hr1_bd r (hsub hr)) 2) (sq_nonneg _) (pow_nonneg hMinv 3)
  have hI1 := bound_double_integral (mul_nonneg (sq_nonneg _) hMr2) hc_f1 hbd_f1
  have hI2 := bound_double_integral
    (mul_nonneg (pow_nonneg hMinv 3) (pow_nonneg hMr1 2)) hc_f2 hbd_f2
  have hgap : |x t i - s_next - x t i| = s_next := by
    rw [show x t i - s_next - x t i = -s_next by ring, abs_neg, abs_of_pos hsnext_pos]
  rw [hgap] at hI1 hI2
  have hsnext_le : s_next ≤ M_s / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hrem_bd : |s_i - s_next - main| ≤
      ((m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2) * (n : ℝ) ^ (-3 : ℝ) := by
    set I1 := ∫ l in (x t i)..(x t i - s_next), ∫ r in (x t i)..l, f1 r
    set I2 := ∫ l in (x t i)..(x t i - s_next), ∫ r in (x t i)..l, f2 r
    have hsplit : s_i - s_next - main = (m / (n : ℝ)) * I1 - (2 * m / (n : ℝ)) * I2 := by
      have := hid.2; dsimp [main, f1, f2, I1, I2]; linarith
    have h3 : (n : ℝ) ^ (-3 : ℝ) = ((n : ℝ) ^ 3)⁻¹ := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast]
    have hs2 : s_next ^ 2 ≤ M_s ^ 2 / (n : ℝ) ^ 2 := by
      calc s_next ^ 2 ≤ (M_s / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hsnext_pos.le hsnext_le 2
        _ = M_s ^ 2 / (n : ℝ) ^ 2 := by ring
    rw [hsplit, h3]
    calc |(m / (n : ℝ)) * I1 - (2 * m / (n : ℝ)) * I2|
        ≤ (m / (n : ℝ)) * |I1| + (2 * m / (n : ℝ)) * |I2| := by
          have hsub_le := abs_sub_le ((m / (n : ℝ)) * I1) 0 ((2 * m / (n : ℝ)) * I2)
          rw [sub_zero, zero_sub, abs_neg, abs_mul, abs_mul,
            abs_of_pos (div_pos hm hn_pos), abs_of_pos (div_pos (by linarith) hn_pos)] at hsub_le
          exact hsub_le
      _ ≤ (m / (n : ℝ)) * ((1 / 2 : ℝ) * (M_inv ^ 2 * M_r2) * s_next ^ 2) +
          (2 * m / (n : ℝ)) * ((1 / 2 : ℝ) * (M_inv ^ 3 * M_r1 ^ 2) * s_next ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hI1 (div_pos hm hn_pos).le)
            (mul_le_mul_of_nonneg_left hI2 (div_pos (by linarith) hn_pos).le)
      _ = (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * s_next ^ 2 / (n : ℝ) := by ring
      _ ≤ (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * (M_s ^ 2 / (n : ℝ) ^ 2) /
            (n : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 ?_) hn_pos.le
          positivity
      _ = _ := by ring
  refine ⟨hrem_bd, ?_⟩
  have hmain_bd : |main| ≤ (m ^ 2 * M_inv ^ 3 * M_r1) * (n : ℝ) ^ (-2 : ℝ) := by
    have hρi_pos : 0 < ρ t (x t i) := hρ_pos _ (hsub Set.left_mem_uIcc)
    have hρnext_pos : 0 < ρ t (x t ⟨i.val + 1, hR_idx⟩) := by
      have hmem : x t ⟨i.val + 1, hR_idx⟩ ∈ uIcc (x t i) (x t i - s_next) := by
        have hx : x t ⟨i.val + 1, hR_idx⟩ = x t i - s_next := by simp [s_next]
        rw [hx]; exact Set.right_mem_uIcc
      exact hρ_pos _ (hsub hmem)
    have hinv_i : 1 / ρ t (x t i) ≤ M_inv := hinv_bd _ (hsub Set.left_mem_uIcc)
    have hinv_next : 1 / ρ t (x t ⟨i.val + 1, hR_idx⟩) ≤ M_inv := by
      have hmem : x t ⟨i.val + 1, hR_idx⟩ ∈ uIcc (x t i) (x t i - s_next) := by
        have hx : x t ⟨i.val + 1, hR_idx⟩ = x t i - s_next := by simp [s_next]
        rw [hx]; exact Set.right_mem_uIcc
      exact hinv_bd _ (hsub hmem)
    have h2 : (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast]
    rw [h2]; dsimp [main]
    rw [abs_mul, abs_neg,
      abs_of_pos (div_pos (sq_pos_of_pos hm)
        (mul_pos (mul_pos (sq_pos_of_pos hn_pos) hρnext_pos) (sq_pos_of_pos hρi_pos))),
      show m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2) =
        m ^ 2 * (1 / ρ t (x t ⟨i.val + 1, hR_idx⟩)) * (1 / ρ t (x t i)) ^ 2 * ((n : ℝ) ^ 2)⁻¹ by
          field_simp [hn_pos.ne', hρnext_pos.ne', hρi_pos.ne']]
    calc m ^ 2 * (1 / ρ t (x t ⟨i.val + 1, hR_idx⟩)) * (1 / ρ t (x t i)) ^ 2 * ((n : ℝ) ^ 2)⁻¹ *
          |deriv (ρ t) (x t i)|
        ≤ m ^ 2 * M_inv * M_inv ^ 2 * ((n : ℝ) ^ 2)⁻¹ * M_r1 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left hinv_next (sq_nonneg m))
              (pow_le_pow_left₀ (one_div_nonneg.mpr hρi_pos.le) hinv_i 2)
              (sq_nonneg _) (mul_nonneg (sq_nonneg m) hMinv))
            (inv_nonneg.mpr (sq_nonneg _))) (hr1_bd _ (hsub Set.left_mem_uIcc))
            (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hn3_le_n2 : (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1n (by norm_num)
  have htri : |s_i - s_next| ≤ |s_i - s_next - main| + |main| := by
    simpa [sub_add_cancel] using abs_add_le (s_i - s_next - main) main
  have hconst_nn : 0 ≤ (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2 := by
    positivity
  calc |s_i - s_next|
      ≤ ((m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2) * (n : ℝ) ^ (-3 : ℝ) +
          (m ^ 2 * M_inv ^ 3 * M_r1) * (n : ℝ) ^ (-2 : ℝ) :=
        htri.trans (add_le_add hrem_bd hmain_bd)
    _ ≤ ((m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2) * (n : ℝ) ^ (-2 : ℝ) +
          (m ^ 2 * M_inv ^ 3 * M_r1) * (n : ℝ) ^ (-2 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hn3_le_n2 hconst_nn) le_rfl
    _ = _ := by ring

/-- Exact `(A.19)` estimate for discrete pressure differences `n Φ'(n s_i) - n Φ'(n s_{i+1})`. -/
theorem interp_pressure_diff_bound {n : ℕ} {m L vMax t M_s M_inv M_r1 M_r2 M_P2 M_P3 : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hMinv : 0 ≤ M_inv) (hMr1 : 0 ≤ M_r1) (hMr2 : 0 ≤ M_r2)
    (hMP2 : 0 ≤ M_P2) (hMP3 : 0 ≤ M_P3) {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ}
    {U UΦ : Set ℝ} (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hρ_cur : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hL_idx))
    (hρ_next : ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      m / ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)))
    (hU : IsOpen U)
    (hsub : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)) ⊆ U)
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hρ_pos : ∀ r ∈ U, 0 < ρ t r)
    (hUΦ : IsOpen UΦ)
    (hsub_Φ : uIcc ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val))
      ((n : ℝ) * interSpacing (x t) i hL_idx) ⊆ UΦ)
    (hΦ_reg : ContDiffOn ℝ 3 Φ UΦ)
    (hs_bd_next : (n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) ≤ M_s)
    (hinv_bd : ∀ r ∈ U, 1 / ρ t r ≤ M_inv)
    (hr1_bd : ∀ r ∈ U, |deriv (ρ t) r| ≤ M_r1)
    (hr2_bd : ∀ r ∈ U, |deriv (deriv (ρ t)) r| ≤ M_r2)
    (hP2_bd : ∀ r ∈ U, |deriv (deriv Φ) (m / ρ t r)| ≤ M_P2)
    (hP3_bd : ∀ r ∈ U, |deriv (deriv (deriv Φ)) (m / ρ t r)| ≤ M_P3) :
    let s_i := interSpacing (x t) i hL_idx
    let s_next := interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
    let C_s := m ^ 2 * M_inv ^ 3 * M_r1 +
      (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let C_rem := (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let target := -deriv (deriv Φ) (m / ρ t (x t i)) *
      (m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i)
    |(n : ℝ) * deriv Φ ((n : ℝ) * s_i) - (n : ℝ) * deriv Φ ((n : ℝ) * s_next) - target| ≤
      (M_P2 * C_rem + (1 / 2 : ℝ) * M_P3 * C_s ^ 2) * (n : ℝ) ^ (-1 : ℝ) := by
  intro s_i s_next C_s C_rem target
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hL_idx i.isLt)
  have hs_pos : 0 < s_i := interSpacing_pos_of_mem_lineDomain hL hdom i hL_idx
  have hcur_eq : (n : ℝ) * s_i = m / ρ t (x t i) := by
    dsimp [s_i]; rw [hρ_cur]; field_simp [hm.ne', hn_pos.ne', hs_pos.ne']
  have hid := interp_pressure_diff_identity hUΦ hsub_Φ hΦ_reg
  have hsp := interp_spacing_diff_bound hm hL hMinv hMr1 hMr2 hdom i hL_idx hR_idx hρ_cur hρ_next
    hU hsub hρ_reg hρ_pos hs_bd_next hinv_bd hr1_bd hr2_bd
  have hx_next : x t i - s_next = x t ⟨i.val + 1, hR_idx⟩ := by simp [s_next]
  have hd3_cont : ContinuousOn (fun r ↦ deriv (deriv (deriv Φ)) ((n : ℝ) * r))
      (uIcc s_next s_i) := by
    have hd1 : ContDiffOn ℝ 2 (deriv Φ) UΦ := hΦ_reg.deriv_of_isOpen hUΦ (m := 2) (by norm_num)
    have hd2 : ContDiffOn ℝ 1 (deriv (deriv Φ)) UΦ := hd1.deriv_of_isOpen hUΦ (m := 1) (by norm_num)
    have hd3 : ContDiffOn ℝ 0 (deriv (deriv (deriv Φ))) UΦ :=
      hd2.deriv_of_isOpen hUΦ (m := 0) (by norm_num)
    exact hd3.continuousOn.comp (continuousOn_const.mul continuousOn_id) fun r hr ↦
      hsub_Φ (mul_mem_uIcc_of_nonneg hn_pos.le hr)
  have hΦ3_bd : ∀ r ∈ uIcc s_next s_i, |deriv (deriv (deriv Φ)) ((n : ℝ) * r)| ≤ M_P3 := by
    intro r hr
    have hsub_seg : uIcc (x t i) (x t ⟨i.val + 1, hR_idx⟩) ⊆ U := by simpa [hx_next] using hsub
    obtain ⟨ξ, hξ, hξ_eq⟩ := mem_uIcc_scaled_of_interp hm hL hdom i hL_idx hR_idx hρ_cur hρ_next
      (hρ_reg.continuousOn.mono hsub_seg) (fun z hz ↦ hρ_pos z (hsub_seg hz)) hr
    rw [← hξ_eq]; exact hP3_bd ξ (hsub_seg hξ)
  have hint_flip : ∫ l in s_next..s_i, ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r) =
      ∫ l in s_i..s_next, ∫ r in s_i..l, deriv (deriv (deriv Φ)) ((n : ℝ) * r) := by
    have h1 : (fun l ↦ ∫ r in l..s_i, deriv (deriv (deriv Φ)) ((n : ℝ) * r)) =
        fun l ↦ -∫ r in s_i..l, deriv (deriv (deriv Φ)) ((n : ℝ) * r) :=
      funext fun l ↦ intervalIntegral.integral_symm s_i l
    rw [h1, intervalIntegral.integral_neg, ← intervalIntegral.integral_symm s_next s_i]
  have hint := bound_double_integral (a := s_i) (b := s_next) hMP3
    (hd3_cont.mono (by rw [Set.uIcc_comm])) fun r hr ↦ hΦ3_bd r (by rwa [Set.uIcc_comm])
  rw [← hint_flip, abs_sub_comm] at hint
  have hsp_rem : |s_i - s_next - -(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) *
      ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i)| ≤ C_rem * (n : ℝ) ^ (-3 : ℝ) := hsp.1
  have hsp_tot : |s_i - s_next| ≤ C_s * (n : ℝ) ^ (-2 : ℝ) := hsp.2
  have hΦ2_bd : |deriv (deriv Φ) ((n : ℝ) * s_i)| ≤ M_P2 := by
    rw [hcur_eq]; exact hP2_bd (x t i) (hsub Set.left_mem_uIcc)
  set t1 := (n : ℝ) ^ 2 * deriv (deriv Φ) ((n : ℝ) * s_i) *
    (s_i - s_next - (-(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) *
      ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i)))
  set t2 := (n : ℝ) ^ 3 * ∫ l in s_next..s_i, ∫ r in l..s_i,
    deriv (deriv (deriv Φ)) ((n : ℝ) * r)
  have hsplit : (n : ℝ) * deriv Φ ((n : ℝ) * s_i) - (n : ℝ) * deriv Φ ((n : ℝ) * s_next) - target =
      t1 - t2 := by
    rw [hid]
    change (n : ℝ) ^ 2 * deriv (deriv Φ) ((n : ℝ) * s_i) * (s_i - s_next) - t2 - target = t1 - t2
    dsimp [target, t1]
    field_simp [hn_pos.ne']
    rw [hcur_eq]; ring
  have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hn_pos]; norm_num
  have h3 : (n : ℝ) ^ 3 * ((n : ℝ) ^ (-2 : ℝ)) ^ 2 = (n : ℝ) ^ (-1 : ℝ) := by
    rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) by norm_cast,
      show ((n : ℝ) ^ (-2 : ℝ)) ^ 2 = (n : ℝ) ^ ((-2 : ℝ) * 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num,
      ← Real.rpow_add hn_pos]; norm_num
  have hterm1 : |t1| ≤ M_P2 * C_rem * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp [t1]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (n : ℝ) ^ 2 * |deriv (deriv Φ) ((n : ℝ) * s_i)| *
          |s_i - s_next - (-(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) *
            ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i))|
        ≤ (n : ℝ) ^ 2 * M_P2 * (C_rem * (n : ℝ) ^ (-3 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΦ2_bd (sq_nonneg _)) hsp_rem (abs_nonneg _)
            (mul_nonneg (sq_nonneg _) hMP2)
      _ = M_P2 * C_rem * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-3 : ℝ)) := by ring
      _ = _ := by rw [h2]
  have hterm2 : |t2| ≤ (1 / 2 : ℝ) * M_P3 * C_s ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
    have hC_nn : 0 ≤ C_s := by dsimp [C_s]; positivity
    dsimp [t2]; rw [abs_mul, abs_of_nonneg (pow_nonneg hn_pos.le 3)]
    calc (n : ℝ) ^ 3 * |∫ l in s_next..s_i, ∫ r in l..s_i,
            deriv (deriv (deriv Φ)) ((n : ℝ) * r)|
        ≤ (n : ℝ) ^ 3 * ((1 / 2 : ℝ) * M_P3 * |s_i - s_next| ^ 2) :=
          mul_le_mul_of_nonneg_left hint (pow_nonneg hn_pos.le 3)
      _ ≤ (n : ℝ) ^ 3 * ((1 / 2 : ℝ) * M_P3 * (C_s * (n : ℝ) ^ (-2 : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hsp_tot 2) (by positivity)) (pow_nonneg hn_pos.le 3)
      _ = (1 / 2 : ℝ) * M_P3 * C_s ^ 2 * ((n : ℝ) ^ 3 * ((n : ℝ) ^ (-2 : ℝ)) ^ 2) := by ring
      _ = _ := by rw [h3]
  rw [hsplit]
  have hsub_le : |t1 - t2| ≤ |t1| + |t2| := by simpa using abs_sub_le t1 0 t2
  exact hsub_le.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Exact `(A.20)` estimate for discrete viscosity differences using the repaired auxiliary
function `viscAuxPhi K s = s K s` and `viscAuxTheta K s = s^2 K s`. -/
theorem interp_viscosity_diff_bound {n : ℕ}
    {m L vMax t M_s M_inv M_r1 M_r2 M_K0 M_p1 M_p2 M_t1 M_w1 M_w2 M_w3 : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hMinv : 0 ≤ M_inv) (hMr1 : 0 ≤ M_r1) (hMr2 : 0 ≤ M_r2)
    (hMK0 : 0 ≤ M_K0) (hMp1 : 0 ≤ M_p1) (hMp2 : 0 ≤ M_p2) (hMt1 : 0 ≤ M_t1)
    (hMw1 : 0 ≤ M_w1) (hMw2 : 0 ≤ M_w2) (hMw3 : 0 ≤ M_w3)
    {x v_vec : ℝ → Fin n → ℝ} {ρ w : ℝ → ℝ → ℝ} {K : ℝ → ℝ} {U UK : Set ℝ}
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hρ_cur : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hL_idx))
    (hρ_next : ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      m / ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)))
    (hU : IsOpen U)
    (hsub_prev : uIcc (x t i) (x t i + interSpacing (x t) i hL_idx) ⊆ U)
    (hsub_next : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)) ⊆ U)
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hρ_pos : ∀ r ∈ U, 0 < ρ t r)
    (hw_reg : ContDiffOn ℝ 3 (w t) U) (hUK : IsOpen UK)
    (hsub_K : uIcc ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val))
      ((n : ℝ) * interSpacing (x t) i hL_idx) ⊆ UK)
    (hK_reg : ContDiffOn ℝ 2 K UK)
    (hs_bd_i : (n : ℝ) * interSpacing (x t) i hL_idx ≤ M_s)
    (hs_bd_next : (n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) ≤ M_s)
    (hinv_bd : ∀ r ∈ U, 1 / ρ t r ≤ M_inv)
    (hr1_bd : ∀ r ∈ U, |deriv (ρ t) r| ≤ M_r1)
    (hr2_bd : ∀ r ∈ U, |deriv (deriv (ρ t)) r| ≤ M_r2)
    (hw1_bd : ∀ r ∈ U, |deriv (w t) r| ≤ M_w1)
    (hw2_bd : ∀ r ∈ U, |deriv (deriv (w t)) r| ≤ M_w2)
    (hw3_bd : ∀ r ∈ U, |deriv (deriv (deriv (w t))) r| ≤ M_w3)
    (hK0_bd : ∀ r ∈ U, |K (m / ρ t r)| ≤ M_K0)
    (hp1_bd : ∀ r ∈ U, |deriv (viscAuxPhi K) (m / ρ t r)| ≤ M_p1)
    (hp2_bd : ∀ r ∈ U, |deriv (deriv (viscAuxPhi K)) (m / ρ t r)| ≤ M_p2)
    (ht1_bd : ∀ r ∈ U, |deriv (viscAuxTheta K) (m / ρ t r)| ≤ M_t1) :
    let s_i := interSpacing (x t) i hL_idx
    let s_next := interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
    let lhs := (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
        (w t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - w t (x t i)) +
      (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * (w t (x t ⟨i.val + 1, hR_idx⟩) - w t (x t i))
    let C_s := m ^ 2 * M_inv ^ 3 * M_r1 +
      (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let C_rem := (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let target := -deriv (viscAuxPhi K) (m / ρ t (x t i)) *
        (m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) *
        deriv (w t) (x t i) * deriv (ρ t) (x t i) +
      viscAuxTheta K (m / ρ t (x t i)) * deriv (deriv (w t)) (x t i)
    |lhs - target| ≤
      (M_w1 * M_p1 * C_rem + (1 / 3 : ℝ) * M_K0 * M_w3 * M_s ^ 3 +
        (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 + (1 / 2 : ℝ) * M_w2 * M_t1 * C_s) *
        (n : ℝ) ^ (-1 : ℝ) := by
  intro s_i s_next lhs C_s C_rem target
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hL_idx i.isLt)
  have hsi_pos : 0 < s_i := interSpacing_pos_of_mem_lineDomain hL hdom i hL_idx
  have hsnext_pos : 0 < s_next :=
    interSpacing_pos_of_mem_lineDomain hL hdom ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hcur_eq : (n : ℝ) * s_i = m / ρ t (x t i) := by
    dsimp [s_i]; rw [hρ_cur]; field_simp [hm.ne', hn_pos.ne', hsi_pos.ne']
  have hid := (interp_viscosity_diff_identity i hL_idx hR_idx hU hsub_prev hsub_next hw_reg hUK
    hsub_K hK_reg).2
  have hsp := interp_spacing_diff_bound hm hL hMinv hMr1 hMr2 hdom i hL_idx hR_idx hρ_cur hρ_next
    hU hsub_next hρ_reg hρ_pos hs_bd_next hinv_bd hr1_bd hr2_bd
  have hx_next : x t i - s_next = x t ⟨i.val + 1, hR_idx⟩ := by simp [s_next]
  have hsub_seg : uIcc (x t i) (x t ⟨i.val + 1, hR_idx⟩) ⊆ U := by simpa [hx_next] using hsub_next
  have hw3_cont_U : ContinuousOn (deriv (deriv (deriv (w t)))) U := by
    have hd1 : ContDiffOn ℝ 2 (deriv (w t)) U := hw_reg.deriv_of_isOpen hU (m := 2) (by norm_num)
    have hd2 : ContDiffOn ℝ 1 (deriv (deriv (w t))) U :=
      hd1.deriv_of_isOpen hU (m := 1) (by norm_num)
    exact (hd2.deriv_of_isOpen hU (m := 0) (by norm_num)).continuousOn
  have hphi_reg : ContDiffOn ℝ 2 (viscAuxPhi K) UK := by
    rw [viscAuxPhi_def]; exact contDiffOn_id.mul hK_reg
  have htheta_reg : ContDiffOn ℝ 2 (viscAuxTheta K) UK := by
    rw [viscAuxTheta_def]; exact (contDiffOn_id.pow 2).mul hK_reg
  have hphi2_cont : ContinuousOn (deriv (deriv (viscAuxPhi K))) (uIcc ((n : ℝ) * s_next)
      ((n : ℝ) * s_i)) :=
    ((hphi_reg.deriv_of_isOpen hUK (m := 1) (by norm_num)).deriv_of_isOpen hUK (m := 0)
      (by norm_num)).continuousOn.mono hsub_K
  have hphi2_bd : ∀ r ∈ uIcc ((n : ℝ) * s_next) ((n : ℝ) * s_i),
      |deriv (deriv (viscAuxPhi K)) r| ≤ M_p2 := fun r hr ↦ by
    have hr_s : r / (n : ℝ) ∈ uIcc s_next s_i := by
      have hmul := mul_mem_uIcc_of_nonneg (inv_nonneg.mpr hn_pos.le) hr
      simpa [inv_mul_cancel_left₀ hn_pos.ne', div_eq_inv_mul] using hmul
    obtain ⟨ξ, hξ, hξ_eq⟩ := mem_uIcc_scaled_of_interp hm hL hdom i hL_idx hR_idx hρ_cur hρ_next
      (hρ_reg.continuousOn.mono hsub_seg) (fun z hz ↦ hρ_pos z (hsub_seg hz)) hr_s
    have hr_eq : r = m / ρ t ξ := by rw [hξ_eq]; field_simp [hn_pos.ne']
    rw [hr_eq]; exact hp2_bd ξ (hsub_seg hξ)
  have htheta1_bd : ∀ r ∈ uIcc ((n : ℝ) * s_i) ((n : ℝ) * s_next),
      |deriv (viscAuxTheta K) r| ≤ M_t1 := fun r hr ↦ by
    rw [Set.uIcc_comm] at hr
    have hr_s : r / (n : ℝ) ∈ uIcc s_next s_i := by
      have hmul := mul_mem_uIcc_of_nonneg (inv_nonneg.mpr hn_pos.le) hr
      simpa [inv_mul_cancel_left₀ hn_pos.ne', div_eq_inv_mul] using hmul
    obtain ⟨ξ, hξ, hξ_eq⟩ := mem_uIcc_scaled_of_interp hm hL hdom i hL_idx hR_idx hρ_cur hρ_next
      (hρ_reg.continuousOn.mono hsub_seg) (fun z hz ↦ hρ_pos z (hsub_seg hz)) hr_s
    have hr_eq : r = m / ρ t ξ := by rw [hξ_eq]; field_simp [hn_pos.ne']
    rw [hr_eq]; exact ht1_bd ξ (hsub_seg hξ)
  have hT3_int := bound_triple_integral hMw3 (hw3_cont_U.mono hsub_prev)
    fun r hr ↦ hw3_bd r (hsub_prev hr)
  rw [show x t i + s_i - x t i = s_i by ring, abs_of_pos hsi_pos] at hT3_int
  have hT4_trip := bound_triple_integral hMw3 (hw3_cont_U.mono hsub_next)
    fun r hr ↦ hw3_bd r (hsub_next hr)
  rw [show x t i - s_next - x t i = -s_next by ring, abs_neg, abs_of_pos hsnext_pos] at hT4_trip
  have hT5_int := bound_double_integral (a := (n : ℝ) * s_i) (b := (n : ℝ) * s_next) hMp2
    (hphi2_cont.mono (by rw [Set.uIcc_comm])) fun r hr ↦ hphi2_bd r (by rwa [Set.uIcc_comm])
  rw [intervalIntegral.integral_symm ((n : ℝ) * s_next) ((n : ℝ) * s_i), abs_neg, abs_sub_comm,
    show (n : ℝ) * s_i - (n : ℝ) * s_next = (n : ℝ) * (s_i - s_next) by ring, abs_mul,
    abs_of_pos hn_pos] at hT5_int
  have hT6_int : |∫ l in ((n : ℝ) * s_i)..((n : ℝ) * s_next), deriv (viscAuxTheta K) l| ≤
      M_t1 * ((n : ℝ) * |s_i - s_next|) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := M_t1)
      (a := (n : ℝ) * s_i) (b := (n : ℝ) * s_next) (f := deriv (viscAuxTheta K)) fun r hr ↦ by
        simpa [Real.norm_eq_abs] using htheta1_bd r (Set.uIoc_subset_uIcc hr)
    simpa [Real.norm_eq_abs, abs_sub_comm, show (n : ℝ) * s_i - (n : ℝ) * s_next =
      (n : ℝ) * (s_i - s_next) by ring, abs_mul, abs_of_pos hn_pos] using hnorm
  have hnext_eq : (n : ℝ) * s_next = m / ρ t (x t ⟨i.val + 1, hR_idx⟩) := by
    dsimp [s_next]; rw [hρ_next]; field_simp [hm.ne', hn_pos.ne', hsnext_pos.ne']
  have hKi : |K ((n : ℝ) * s_i)| ≤ M_K0 := by
    rw [hcur_eq]; exact hK0_bd (x t i) (hsub_prev Set.left_mem_uIcc)
  have hKnext : |K ((n : ℝ) * s_next)| ≤ M_K0 := by
    rw [hnext_eq]; exact hK0_bd _ (hsub_seg Set.right_mem_uIcc)
  have hp1_i : |deriv (viscAuxPhi K) ((n : ℝ) * s_i)| ≤ M_p1 := by
    rw [hcur_eq]; exact hp1_bd (x t i) (hsub_prev Set.left_mem_uIcc)
  have hw1_i : |deriv (w t) (x t i)| ≤ M_w1 := hw1_bd _ (hsub_prev Set.left_mem_uIcc)
  have hw2_i : |deriv (deriv (w t)) (x t i)| ≤ M_w2 := hw2_bd _ (hsub_prev Set.left_mem_uIcc)
  have hsp_rem : |s_i - s_next - -(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) *
      ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i)| ≤ C_rem * (n : ℝ) ^ (-3 : ℝ) := hsp.1
  have hsp_tot : |s_i - s_next| ≤ C_s * (n : ℝ) ^ (-2 : ℝ) := hsp.2
  have hsi_le : s_i ≤ M_s / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
  have hsnext_le : s_next ≤ M_s / (n : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
  set t1 := (n : ℝ) ^ 2 * deriv (w t) (x t i) * deriv (viscAuxPhi K) ((n : ℝ) * s_i) *
    (s_i - s_next - (-(m ^ 2 / ((n : ℝ) ^ 2 * ρ t (x t ⟨i.val + 1, hR_idx⟩) *
      ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i)))
  set t2 := (n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
    (∫ l in (x t i)..(x t i + s_i), ∫ r in (x t i)..l, ∫ ξ in (x t i)..r,
      deriv (deriv (deriv (w t))) ξ)
  set t3 := (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) *
    (∫ l in (x t i)..(x t i - s_next), ∫ r in (x t i)..l, ∫ ξ in (x t i)..r,
      deriv (deriv (deriv (w t))) ξ)
  set t4 := (n : ℝ) * deriv (w t) (x t i) *
    (∫ l in ((n : ℝ) * s_next)..((n : ℝ) * s_i), ∫ r in ((n : ℝ) * s_i)..l,
      deriv (deriv (viscAuxPhi K)) r)
  set t5 := (1 / 2 : ℝ) * deriv (deriv (w t)) (x t i) *
    ∫ l in ((n : ℝ) * s_i)..((n : ℝ) * s_next), deriv (viscAuxTheta K) l
  have hsplit : lhs - target = t1 + t2 + t3 + t4 + t5 := by
    dsimp [lhs]; rw [hid]
    change (n : ℝ) ^ 2 * deriv (w t) (x t i) * deriv (viscAuxPhi K) ((n : ℝ) * s_i) *
        (s_i - s_next) + viscAuxTheta K ((n : ℝ) * s_i) * deriv (deriv (w t)) (x t i) +
        t2 + t3 + t4 + t5 - target = t1 + t2 + t3 + t4 + t5
    dsimp [target, t1]
    field_simp [hn_pos.ne']
    rw [hcur_eq]; ring
  have h_n2_n3 : (n : ℝ) ^ 2 * (n : ℝ) ^ (-3 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
    rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hn_pos]; norm_num
  have h_n2_s3 : ∀ s, 0 ≤ s → s ≤ M_s / (n : ℝ) →
      (n : ℝ) ^ 2 * ((1 / 6 : ℝ) * M_w3 * s ^ 3) ≤
        (1 / 6 : ℝ) * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ) := fun s hs0 hs_le ↦ by
    have hpow : s ^ 3 ≤ M_s ^ 3 / (n : ℝ) ^ 3 := by
      calc s ^ 3 ≤ (M_s / (n : ℝ)) ^ 3 := pow_le_pow_left₀ hs0 hs_le 3
        _ = M_s ^ 3 / (n : ℝ) ^ 3 := by ring
    calc (n : ℝ) ^ 2 * ((1 / 6 : ℝ) * M_w3 * s ^ 3)
        ≤ (n : ℝ) ^ 2 * ((1 / 6 : ℝ) * M_w3 * (M_s ^ 3 / (n : ℝ) ^ 3)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) (sq_nonneg _)
      _ = (1 / 6 : ℝ) * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; field_simp [hn_pos.ne']
  have h_n3_n22 : (n : ℝ) ^ 3 * ((n : ℝ) ^ (-2 : ℝ)) ^ 2 = (n : ℝ) ^ (-1 : ℝ) := by
    rw [show (n : ℝ) ^ 3 = (n : ℝ) ^ (3 : ℝ) by norm_cast,
      show ((n : ℝ) ^ (-2 : ℝ)) ^ 2 = (n : ℝ) ^ ((-2 : ℝ) * 2) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num,
      ← Real.rpow_add hn_pos]; norm_num
  have h_n1_n2 : (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (-1 : ℝ) := by
    rw [show (n : ℝ) * (n : ℝ) ^ (-2 : ℝ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 : ℝ) by
      rw [Real.rpow_one], ← Real.rpow_add hn_pos]; norm_num
  have hb1 : |t1| ≤ M_w1 * M_p1 * C_rem * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp [t1]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (n : ℝ) ^ 2 * |deriv (w t) (x t i)| * |deriv (viscAuxPhi K) ((n : ℝ) * s_i)| *
          |s_i - s_next - _|
        ≤ (n : ℝ) ^ 2 * M_w1 * M_p1 * (C_rem * (n : ℝ) ^ (-3 : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hw1_i (sq_nonneg _)) hp1_i
            (abs_nonneg _) (mul_nonneg (sq_nonneg _) hMw1)) hsp_rem (abs_nonneg _)
            (mul_nonneg (mul_nonneg (sq_nonneg _) hMw1) hMp1)
      _ = M_w1 * M_p1 * C_rem * ((n : ℝ) ^ 2 * (n : ℝ) ^ (-3 : ℝ)) := by ring
      _ = _ := by rw [h_n2_n3]
  have hb2 : |t2| ≤ (1 / 6 : ℝ) * M_K0 * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp [t2]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (n : ℝ) ^ 2 * |K ((n : ℝ) * s_i)| * |∫ l in (x t i)..(x t i + s_i),
            ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ|
        ≤ (n : ℝ) ^ 2 * M_K0 * ((1 / 6 : ℝ) * M_w3 * s_i ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKi (sq_nonneg _)) hT3_int (abs_nonneg _)
            (mul_nonneg (sq_nonneg _) hMK0)
      _ = M_K0 * ((n : ℝ) ^ 2 * ((1 / 6 : ℝ) * M_w3 * s_i ^ 3)) := by ring
      _ ≤ M_K0 * ((1 / 6 : ℝ) * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h_n2_s3 s_i hsi_pos.le hsi_le) hMK0
      _ = _ := by ring
  have hb3 : |t3| ≤ (1 / 6 : ℝ) * M_K0 * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp [t3]; rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (n : ℝ) ^ 2 * |K ((n : ℝ) * s_next)| * |∫ l in (x t i)..(x t i - s_next),
            ∫ r in (x t i)..l, ∫ ξ in (x t i)..r, deriv (deriv (deriv (w t))) ξ|
        ≤ (n : ℝ) ^ 2 * M_K0 * ((1 / 6 : ℝ) * M_w3 * s_next ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hKnext (sq_nonneg _)) hT4_trip (abs_nonneg _)
            (mul_nonneg (sq_nonneg _) hMK0)
      _ = M_K0 * ((n : ℝ) ^ 2 * ((1 / 6 : ℝ) * M_w3 * s_next ^ 3)) := by ring
      _ ≤ M_K0 * ((1 / 6 : ℝ) * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h_n2_s3 s_next hsnext_pos.le hsnext_le) hMK0
      _ = _ := by ring
  have hb4 : |t4| ≤ (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp [t4]; rw [abs_mul, abs_mul, abs_of_nonneg hn_pos.le]
    calc (n : ℝ) * |deriv (w t) (x t i)| * |∫ l in ((n : ℝ) * s_next)..((n : ℝ) * s_i),
            ∫ r in ((n : ℝ) * s_i)..l, deriv (deriv (viscAuxPhi K)) r|
        ≤ (n : ℝ) * M_w1 * ((1 / 2 : ℝ) * M_p2 * ((n : ℝ) * |s_i - s_next|) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw1_i hn_pos.le) hT5_int (abs_nonneg _)
            (mul_nonneg hn_pos.le hMw1)
      _ ≤ (n : ℝ) * M_w1 * ((1 / 2 : ℝ) * M_p2 * ((n : ℝ) * (C_s * (n : ℝ) ^ (-2 : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hsp_tot hn_pos.le) 2) (by positivity))
            (mul_nonneg hn_pos.le hMw1)
      _ = (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 * ((n : ℝ) ^ 3 * ((n : ℝ) ^ (-2 : ℝ)) ^ 2) := by
          ring
      _ = _ := by rw [h_n3_n22]
  have hb5 : |t5| ≤ (1 / 2 : ℝ) * M_w2 * M_t1 * C_s * (n : ℝ) ^ (-1 : ℝ) := by
    dsimp [t5]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |deriv (deriv (w t)) (x t i)| *
          |∫ l in ((n : ℝ) * s_i)..((n : ℝ) * s_next), deriv (viscAuxTheta K) l|
        ≤ (1 / 2 : ℝ) * M_w2 * (M_t1 * ((n : ℝ) * |s_i - s_next|)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw2_i (by norm_num)) hT6_int (abs_nonneg _)
            (by positivity)
      _ ≤ (1 / 2 : ℝ) * M_w2 * (M_t1 * ((n : ℝ) * (C_s * (n : ℝ) ^ (-2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsp_tot hn_pos.le) hMt1) (by positivity)
      _ = (1 / 2 : ℝ) * M_w2 * M_t1 * C_s * ((n : ℝ) * (n : ℝ) ^ (-2 : ℝ)) := by ring
      _ = _ := by rw [h_n1_n2]
  rw [hsplit]
  calc |t1 + t2 + t3 + t4 + t5|
      ≤ |t1| + |t2| + |t3| + |t4| + |t5| := by
        have h1 := abs_add_le (t1 + t2 + t3 + t4) t5
        have h2 := abs_add_le (t1 + t2 + t3) t4
        have h3 := abs_add_le (t1 + t2) t3
        have h4 := abs_add_le t1 t2
        linarith
    _ ≤ M_w1 * M_p1 * C_rem * (n : ℝ) ^ (-1 : ℝ) +
          (1 / 6 : ℝ) * M_K0 * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ) +
          (1 / 6 : ℝ) * M_K0 * M_w3 * M_s ^ 3 * (n : ℝ) ^ (-1 : ℝ) +
          (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 * (n : ℝ) ^ (-1 : ℝ) +
          (1 / 2 : ℝ) * M_w2 * M_t1 * C_s * (n : ℝ) ^ (-1 : ℝ) :=
        add_le_add (add_le_add (add_le_add (add_le_add hb1 hb2) hb3) hb4) hb5
    _ = _ := by ring

/-- Exact `(A.31)` order-$O(n^{-1})$ estimate for the microscopic interaction force
`microLineForce Φ K g (x t) (v_vec t) i`. -/
theorem interp_ncc_force_bound {n : ℕ}
    {m L vMax t M_s M_inv M_r1 M_r2 M_P2 M_P3 M_K0 M_p1 M_p2 M_t1 M_w1 M_w2 M_w3 : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hMinv : 0 ≤ M_inv) (hMr1 : 0 ≤ M_r1) (hMr2 : 0 ≤ M_r2)
    (hMP2 : 0 ≤ M_P2) (hMP3 : 0 ≤ M_P3) (hMK0 : 0 ≤ M_K0) (hMp1 : 0 ≤ M_p1)
    (hMp2 : 0 ≤ M_p2) (hMt1 : 0 ≤ M_t1) (hMw1 : 0 ≤ M_w1) (hMw2 : 0 ≤ M_w2) (hMw3 : 0 ≤ M_w3)
    {x v_vec : ℝ → Fin n → ℝ} {ρ v : ℝ → ℝ → ℝ} {Φ K g : ℝ → ℝ} {U UK : Set ℝ}
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hρ_cur : ρ t (x t i) = m / ((n : ℝ) * interSpacing (x t) i hL_idx))
    (hρ_next : ρ t (x t ⟨i.val + 1, hR_idx⟩) =
      m / ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)))
    (hv_prev : v t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) =
      v_vec t ⟨i.val - 1, by have := i.isLt; omega⟩)
    (hv_cur : v t (x t i) = v_vec t i)
    (hv_next : v t (x t ⟨i.val + 1, hR_idx⟩) = v_vec t ⟨i.val + 1, hR_idx⟩)
    (hU : IsOpen U)
    (hsub_prev : uIcc (x t i) (x t i + interSpacing (x t) i hL_idx) ⊆ U)
    (hsub_next : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)) ⊆ U)
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hρ_pos : ∀ r ∈ U, 0 < ρ t r)
    (hw_reg : ContDiffOn ℝ 3 (fun ξ ↦ g (v t ξ)) U)
    (hUK : IsOpen UK)
    (hsub_K : uIcc ((n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val))
      ((n : ℝ) * interSpacing (x t) i hL_idx) ⊆ UK)
    (hΦ_reg : ContDiffOn ℝ 3 Φ UK) (hK_reg : ContDiffOn ℝ 2 K UK)
    (hs_bd_i : (n : ℝ) * interSpacing (x t) i hL_idx ≤ M_s)
    (hs_bd_next : (n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) ≤ M_s)
    (hinv_bd : ∀ r ∈ U, 1 / ρ t r ≤ M_inv)
    (hr1_bd : ∀ r ∈ U, |deriv (ρ t) r| ≤ M_r1)
    (hr2_bd : ∀ r ∈ U, |deriv (deriv (ρ t)) r| ≤ M_r2)
    (hP2_bd : ∀ r ∈ U, |deriv (deriv Φ) (m / ρ t r)| ≤ M_P2)
    (hP3_bd : ∀ r ∈ U, |deriv (deriv (deriv Φ)) (m / ρ t r)| ≤ M_P3)
    (hw1_bd : ∀ r ∈ U, |deriv (fun ξ ↦ g (v t ξ)) r| ≤ M_w1)
    (hw2_bd : ∀ r ∈ U, |deriv (deriv (fun ξ ↦ g (v t ξ))) r| ≤ M_w2)
    (hw3_bd : ∀ r ∈ U, |deriv (deriv (deriv (fun ξ ↦ g (v t ξ)))) r| ≤ M_w3)
    (hK0_bd : ∀ r ∈ U, |K (m / ρ t r)| ≤ M_K0)
    (hp1_bd : ∀ r ∈ U, |deriv (viscAuxPhi K) (m / ρ t r)| ≤ M_p1)
    (hp2_bd : ∀ r ∈ U, |deriv (deriv (viscAuxPhi K)) (m / ρ t r)| ≤ M_p2)
    (ht1_bd : ∀ r ∈ U, |deriv (viscAuxTheta K) (m / ρ t r)| ≤ M_t1) :
    let w : ℝ → ℝ → ℝ := fun τ ξ ↦ g (v τ ξ)
    let C_s := m ^ 2 * M_inv ^ 3 * M_r1 +
      (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let C_rem := (m / 2 * M_inv ^ 2 * M_r2 + m * M_inv ^ 3 * M_r1 ^ 2) * M_s ^ 2
    let target :=
      -deriv (deriv Φ) (m / ρ t (x t i)) *
          (m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i) -
        deriv (viscAuxPhi K) (m / ρ t (x t i)) *
          (m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) *
          deriv (w t) (x t i) * deriv (ρ t) (x t i) +
        viscAuxTheta K (m / ρ t (x t i)) * deriv (deriv (w t)) (x t i)
    |microLineForce Φ K g (x t) (v_vec t) i - target| ≤
      ((M_P2 * C_rem + (1 / 2 : ℝ) * M_P3 * C_s ^ 2) +
        (M_w1 * M_p1 * C_rem + (1 / 3 : ℝ) * M_K0 * M_w3 * M_s ^ 3 +
          (1 / 2 : ℝ) * M_w1 * M_p2 * C_s ^ 2 + (1 / 2 : ℝ) * M_w2 * M_t1 * C_s)) *
        (n : ℝ) ^ (-1 : ℝ) := by
  intro w C_s C_rem target
  set s_i := interSpacing (x t) i hL_idx
  set s_next := interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hp := interp_pressure_diff_bound hm hL hMinv hMr1 hMr2 hMP2 hMP3 hdom i hL_idx hR_idx
    hρ_cur hρ_next hU hsub_next hρ_reg hρ_pos hUK hsub_K hΦ_reg hs_bd_next hinv_bd hr1_bd hr2_bd
    hP2_bd hP3_bd
  have hv := interp_viscosity_diff_bound (w := w) hm hL hMinv hMr1 hMr2 hMK0 hMp1 hMp2 hMt1
    hMw1 hMw2 hMw3 hdom i hL_idx hR_idx hρ_cur hρ_next hU hsub_prev hsub_next hρ_reg hρ_pos
    hw_reg hUK hsub_K hK_reg hs_bd_i hs_bd_next hinv_bd hr1_bd hr2_bd hw1_bd hw2_bd hw3_bd
    hK0_bd hp1_bd hp2_bd ht1_bd
  have hforce : microLineForce Φ K g (x t) (v_vec t) i =
      ((n : ℝ) * deriv Φ ((n : ℝ) * s_i) - (n : ℝ) * deriv Φ ((n : ℝ) * s_next)) +
      ((n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
          (w t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - w t (x t i)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * (w t (x t ⟨i.val + 1, hR_idx⟩) - w t (x t i))) := by
    rw [microLineForce_interior Φ K g (x t) (v_vec t) i hL_idx hR_idx, ← hv_prev, ← hv_cur,
      ← hv_next]
    dsimp [s_i, s_next, w]; ring
  rw [hforce]
  have hsplit : ((n : ℝ) * deriv Φ ((n : ℝ) * s_i) - (n : ℝ) * deriv Φ ((n : ℝ) * s_next)) +
      ((n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
          (w t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - w t (x t i)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * (w t (x t ⟨i.val + 1, hR_idx⟩) - w t (x t i))) -
      target =
      (((n : ℝ) * deriv Φ ((n : ℝ) * s_i) - (n : ℝ) * deriv Φ ((n : ℝ) * s_next)) -
        (-deriv (deriv Φ) (m / ρ t (x t i)) *
          (m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) * deriv (ρ t) (x t i))) +
      (((n : ℝ) ^ 2 * K ((n : ℝ) * s_i) *
          (w t (x t ⟨i.val - 1, by have := i.isLt; omega⟩) - w t (x t i)) +
        (n : ℝ) ^ 2 * K ((n : ℝ) * s_next) * (w t (x t ⟨i.val + 1, hR_idx⟩) - w t (x t i))) -
        (-deriv (viscAuxPhi K) (m / ρ t (x t i)) *
          (m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2)) *
          deriv (w t) (x t i) * deriv (ρ t) (x t i) +
        viscAuxTheta K (m / ρ t (x t i)) * deriv (deriv (w t)) (x t i))) := by
    dsimp [target]; ring
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hp hv).trans_eq (by ring))

end OrderEstimates

/-! ### 3. Algebraic Force Equivalence (`(A.21)` ↔ `(4.4)`) and Density Localization -/

section MacroscopicForceIdentification

/-- Exact algebraic equivalence between the Appendix macroscopic force terms in `(A.21)` /
`(A.31)` and `macroForceTerm (inducedViscosity m K) (inducedPressure m z Φ) g ρ v t x`. -/
theorem macroForceTerm_eq_expanded {m z L : ℝ} (hm : 0 < m) (hL : 0 < L)
    {Φ K g : ℝ → ℝ} {ρ v : ℝ → ℝ → ℝ} {U : Set ℝ} {t x : ℝ}
    (hU : IsOpen U) (hx : x ∈ U) (hρ_mem : ∀ ξ ∈ U, ρ t ξ ∈ Ioo 0 (m / L))
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hv_reg : ContDiffOn ℝ 2 (v t) U)
    (hg_reg : ContDiff ℝ 1 g) (hw_reg : ContDiffOn ℝ 2 (fun ξ ↦ g (v t ξ)) U)
    (hΦ_reg : ContDiffOn ℝ 3 Φ (Ioi L)) (hK_reg : ContDiffOn ℝ 2 K (Ioi L)) :
    let w : ℝ → ℝ → ℝ := fun τ ξ ↦ g (v τ ξ)
    macroForceTerm (inducedViscosity m K) (inducedPressure m z Φ) g ρ v t x =
      -deriv (deriv Φ) (m / ρ t x) * (m ^ 2 / ρ t x ^ 3) * deriv (ρ t) x -
      deriv (viscAuxPhi K) (m / ρ t x) * (m ^ 2 / ρ t x ^ 3) *
        deriv (w t) x * deriv (ρ t) x +
      viscAuxTheta K (m / ρ t x) * deriv (deriv (w t)) x := by
  intro w
  have hρ_pos : 0 < ρ t x := (hρ_mem x hx).1
  have hρ_ne : ρ t x ≠ 0 := hρ_pos.ne'
  have hmρ_gt : ∀ ξ ∈ U, L < m / ρ t ξ := fun ξ hξ ↦ by
    rw [lt_div_iff₀ (hρ_mem ξ hξ).1]
    have := (lt_div_iff₀ hL).mp (hρ_mem ξ hξ).2; linarith
  have hρ_diff : DifferentiableAt ℝ (ρ t) x :=
    ((hρ_reg.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num))
  have hΦ'_cd : ContDiffOn ℝ 2 (deriv Φ) (Ioi L) := hΦ_reg.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hP_der : deriv (inducedPressure m z Φ) (ρ t x) =
      (m ^ 2 / ρ t x ^ 2) * deriv (deriv Φ) (m / ρ t x) := by
    have hinv_d : HasDerivAt (fun r ↦ m / r) (-m / ρ t x ^ 2) (ρ t x) :=
      ((hasDerivAt_const (ρ t x) m).div (hasDerivAt_id' (ρ t x)) hρ_ne).congr_deriv (by ring)
    have hΦ'_d : HasDerivAt (deriv Φ) (deriv (deriv Φ) (m / ρ t x)) (m / ρ t x) :=
      ((hΦ'_cd.contDiffAt (isOpen_Ioi.mem_nhds (hmρ_gt x hx))).differentiableAt
        (by norm_num)).hasDerivAt
    have hP_d : HasDerivAt (inducedPressure m z Φ)
        (0 - m * (deriv (deriv Φ) (m / ρ t x) * (-m / ρ t x ^ 2))) (ρ t x) := by
      have heq : inducedPressure m z Φ = fun r ↦ z - m * deriv Φ (m / r) :=
        funext (inducedPressure_def m z Φ)
      rw [heq]
      exact (hasDerivAt_const (ρ t x) z).sub ((hΦ'_d.comp (ρ t x) hinv_d).const_mul m)
    rw [hP_d.deriv]; ring
  have hw_eq : (fun ξ ↦ deriv (v t) ξ * deriv g (v t ξ) * inducedViscosity m K (ρ t ξ)) =ᶠ[𝓝 x]
      fun ξ ↦ deriv (w t) ξ * inducedViscosity m K (ρ t ξ) := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ ?_
    have hv_diff : DifferentiableAt ℝ (v t) ξ :=
      ((hv_reg.contDiffAt (hU.mem_nhds hξ)).differentiableAt (by norm_num))
    have hc : HasDerivAt (fun u ↦ g (v t u)) (deriv g (v t ξ) * deriv (v t) ξ) ξ :=
      ((hg_reg.differentiable one_ne_zero (v t ξ)).hasDerivAt).comp ξ hv_diff.hasDerivAt
    have hwx : deriv (w t) ξ = deriv (v t) ξ * deriv g (v t ξ) := by
      rw [show w t = fun u ↦ g (v t u) from rfl, hc.deriv]; ring
    rw [hwx]
  have hvisc_aux : ∀ d ∈ Ioi L, inducedViscosity m K (m / d) = m * viscAuxPhi K d := by
    intro d _
    rw [inducedViscosity_def, viscAuxPhi_apply, div_div_cancel₀ hm.ne']
    field_simp [hm.ne']
  have hφ_cd : ContDiffOn ℝ 2 (viscAuxPhi K) (Ioi L) := by
    rw [viscAuxPhi_def]; exact contDiffOn_id.mul hK_reg
  have hμ_comp_eq : (fun ξ ↦ inducedViscosity m K (ρ t ξ)) =ᶠ[𝓝 x]
      fun ξ ↦ m * viscAuxPhi K (m / ρ t ξ) := by
    refine Filter.eventuallyEq_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ ?_
    have h := hvisc_aux (m / ρ t ξ) (hmρ_gt ξ hξ)
    rwa [div_div_cancel₀ hm.ne'] at h
  have hinv_x : HasDerivAt (fun ξ ↦ m / ρ t ξ) (-m * deriv (ρ t) x / ρ t x ^ 2) x :=
    ((hasDerivAt_const x m).div hρ_diff.hasDerivAt hρ_ne).congr_deriv (by ring)
  have hφ_d : HasDerivAt (viscAuxPhi K) (deriv (viscAuxPhi K) (m / ρ t x)) (m / ρ t x) :=
    ((hφ_cd.contDiffAt (isOpen_Ioi.mem_nhds (hmρ_gt x hx))).differentiableAt
      (by norm_num)).hasDerivAt
  have hμ_d : HasDerivAt (fun ξ ↦ inducedViscosity m K (ρ t ξ))
      (m * (deriv (viscAuxPhi K) (m / ρ t x) * (-m * deriv (ρ t) x / ρ t x ^ 2))) x :=
    ((hφ_d.comp x hinv_x).const_mul m).congr_of_eventuallyEq hμ_comp_eq
  have hdw_d : HasDerivAt (deriv (w t)) (deriv (deriv (w t)) x) x :=
    (((hw_reg.deriv_of_isOpen hU (m := 1) (by norm_num)).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
  have hflux_d : HasDerivAt (fun ξ ↦ deriv (w t) ξ * inducedViscosity m K (ρ t ξ))
      (deriv (deriv (w t)) x * inducedViscosity m K (ρ t x) +
        deriv (w t) x * (m * (deriv (viscAuxPhi K) (m / ρ t x) *
          (-m * deriv (ρ t) x / ρ t x ^ 2)))) x :=
    hdw_d.mul hμ_d
  have hθ_eq : (1 / ρ t x) * inducedViscosity m K (ρ t x) = viscAuxTheta K (m / ρ t x) := by
    rw [inducedViscosity_def, viscAuxTheta_apply]; field_simp [hρ_ne]
  rw [macroForceTerm_def, hP_der, hw_eq.deriv_eq, hflux_d.deriv]
  calc -(m ^ 2 / ρ t x ^ 2 * deriv (deriv Φ) (m / ρ t x) / ρ t x) * deriv (ρ t) x +
        1 / ρ t x * (deriv (deriv (w t)) x * inducedViscosity m K (ρ t x) +
          deriv (w t) x * (m * (deriv (viscAuxPhi K) (m / ρ t x) *
            (-m * deriv (ρ t) x / ρ t x ^ 2))))
      = -deriv (deriv Φ) (m / ρ t x) * (m ^ 2 / ρ t x ^ 3) * deriv (ρ t) x -
          deriv (viscAuxPhi K) (m / ρ t x) * (m ^ 2 / ρ t x ^ 3) *
            deriv (w t) x * deriv (ρ t) x +
          ((1 / ρ t x) * inducedViscosity m K (ρ t x)) * deriv (deriv (w t)) x := by ring
    _ = _ := by rw [hθ_eq]

/-- Localization bound replacing the factor `1 / (ρ(t, x_{i+1}) * ρ(t, x_i)^2)` in `\eqref{A.19}`
and `\eqref{A.20}` by `1 / ρ(t, x_i)^3` with an explicit $O(n^{-1})$ error. -/
theorem interp_force_inv_cube_diff_bound {n : ℕ} {m L vMax t M_s M_inv M_r1 : ℝ}
    (hm : 0 < m) (hL : 0 ≤ L) (hMinv : 0 ≤ M_inv) (hMr1 : 0 ≤ M_r1)
    {x v_vec : ℝ → Fin n → ℝ} {ρ : ℝ → ℝ → ℝ} {U : Set ℝ}
    (hdom : (x t, v_vec t) ∈ lineDomain n L vMax)
    (i : Fin n) (hL_idx : 0 < i.val) (hR_idx : i.val + 1 < n)
    (hU : IsOpen U)
    (hsub : uIcc (x t i)
      (x t i - interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)) ⊆ U)
    (hρ_reg : ContDiffOn ℝ 2 (ρ t) U) (hρ_pos : ∀ r ∈ U, 0 < ρ t r)
    (hs_bd_next : (n : ℝ) * interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val) ≤ M_s)
    (hinv_bd : ∀ r ∈ U, 1 / ρ t r ≤ M_inv)
    (hr1_bd : ∀ r ∈ U, |deriv (ρ t) r| ≤ M_r1) :
    |m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2) - m ^ 2 / ρ t (x t i) ^ 3| ≤
      (m ^ 2 * M_inv ^ 4 * M_r1 * M_s) * (n : ℝ) ^ (-1 : ℝ) := by
  set s_next := interSpacing (x t) ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_trans hL_idx i.isLt)
  have hsnext_pos : 0 < s_next :=
    interSpacing_pos_of_mem_lineDomain hL hdom ⟨i.val + 1, hR_idx⟩ (Nat.zero_lt_succ i.val)
  have hx_next : x t ⟨i.val + 1, hR_idx⟩ = x t i - s_next := by simp [s_next]
  have hsub_seg : uIcc (x t ⟨i.val + 1, hR_idx⟩) (x t i) ⊆ U := by
    rw [hx_next, Set.uIcc_comm]; exact hsub
  have hle_x : x t ⟨i.val + 1, hR_idx⟩ ≤ x t i := by rw [hx_next]; linarith
  have hρ_cont : ContinuousOn (ρ t) (Icc (x t ⟨i.val + 1, hR_idx⟩) (x t i)) :=
    hρ_reg.continuousOn.mono (by rwa [← Set.uIcc_of_le hle_x])
  have hρ_hasDeriv : ∀ r ∈ Ioo (x t ⟨i.val + 1, hR_idx⟩) (x t i),
      HasDerivAt (ρ t) (deriv (ρ t) r) r := fun r hr ↦
    ((hρ_reg.contDiffAt (hU.mem_nhds (hsub_seg (by
      rw [Set.uIcc_of_le hle_x]; exact Ioo_subset_Icc_self hr)))).differentiableAt
      (by norm_num)).hasDerivAt
  have hmvt : |ρ t (x t i) - ρ t (x t ⟨i.val + 1, hR_idx⟩)| ≤ M_r1 * s_next := by
    have hlt : x t ⟨i.val + 1, hR_idx⟩ < x t i := by rw [hx_next]; linarith
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (ρ t) (deriv (ρ t)) hlt hρ_cont hρ_hasDeriv
    have hc_mem : c ∈ U := hsub_seg (by rw [Set.uIcc_of_le hle_x]; exact Ioo_subset_Icc_self hc)
    have hgap : x t i - x t ⟨i.val + 1, hR_idx⟩ = s_next := by rw [hx_next]; ring
    rw [hgap] at hc_eq
    have hc_mul : ρ t (x t i) - ρ t (x t ⟨i.val + 1, hR_idx⟩) = deriv (ρ t) c * s_next :=
      (div_eq_iff hsnext_pos.ne').mp hc_eq.symm
    rw [hc_mul, abs_mul, abs_of_pos hsnext_pos]
    exact mul_le_mul_of_nonneg_right (hr1_bd c hc_mem) hsnext_pos.le
  have hρi_pos : 0 < ρ t (x t i) := hρ_pos _ (hsub Set.left_mem_uIcc)
  have hρnext_pos : 0 < ρ t (x t ⟨i.val + 1, hR_idx⟩) :=
    hρ_pos _ (hsub (by rw [← hx_next]; exact Set.right_mem_uIcc))
  have hinv_i : 1 / ρ t (x t i) ≤ M_inv := hinv_bd _ (hsub Set.left_mem_uIcc)
  have hinv_next : 1 / ρ t (x t ⟨i.val + 1, hR_idx⟩) ≤ M_inv :=
    hinv_bd _ (hsub (by rw [← hx_next]; exact Set.right_mem_uIcc))
  have hdiff_id : m ^ 2 / (ρ t (x t ⟨i.val + 1, hR_idx⟩) * ρ t (x t i) ^ 2) -
      m ^ 2 / ρ t (x t i) ^ 3 =
      m ^ 2 * (1 / ρ t (x t ⟨i.val + 1, hR_idx⟩)) * (1 / ρ t (x t i)) ^ 3 *
        (ρ t (x t i) - ρ t (x t ⟨i.val + 1, hR_idx⟩)) := by
    field_simp [hρi_pos.ne', hρnext_pos.ne']
  have hsnext_le : s_next ≤ M_s * (n : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hn_pos]; linarith
  rw [hdiff_id, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg m),
    abs_of_pos (one_div_pos.mpr hρnext_pos), abs_pow, abs_of_pos (one_div_pos.mpr hρi_pos)]
  calc m ^ 2 * (1 / ρ t (x t ⟨i.val + 1, hR_idx⟩)) * (1 / ρ t (x t i)) ^ 3 *
        |ρ t (x t i) - ρ t (x t ⟨i.val + 1, hR_idx⟩)|
      ≤ m ^ 2 * M_inv * M_inv ^ 3 * (M_r1 * s_next) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hinv_next (sq_nonneg m))
          (pow_le_pow_left₀ (one_div_nonneg.mpr hρi_pos.le) hinv_i 3) (by positivity)
          (mul_nonneg (sq_nonneg m) hMinv)) hmvt (abs_nonneg _) (by positivity)
    _ ≤ m ^ 2 * M_inv * M_inv ^ 3 * (M_r1 * (M_s * (n : ℝ) ^ (-1 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsnext_le hMr1) (by positivity)
    _ = _ := by ring

end MacroscopicForceIdentification

end Papers.arxiv_2203_02788
