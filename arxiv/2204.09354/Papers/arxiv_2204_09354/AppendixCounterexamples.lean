module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09354.Appendix

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Appendix Counterexamples for Printed Formula Discrepancies

Formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) counterexample
theorems for the four localized compiled formula discrepancies in Sections `\ref{aff}` and
`\ref{puff}` (`konkusarchiv.tex`, ll. 1628, 1644, 1647–1648, 1654–1657) of Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354v1`:

1. `half_exaDet_erratum_ne` (`konkusarchiv.tex:1628`): refutes the `+` sign in the second term of
   `\frac{1}{2}\Delta` for any non-conservative parameter tuple (`0 < c ∨ 0 < d`,
   `¬(p = 1 ∧ q = 1)`).
2. `half_exaCoefA21_add_exaCoefA22_erratum_ne` (`konkusarchiv.tex:1644`): refutes the printed
   formula `(2\lambda + d)\cosh(\sqrt{2\lambda}r) + 2\sqrt{2\lambda}(1 - q)\sinh(\sqrt{2\lambda}r)`
   for `\frac{1}{2}(a_{2,1} + a_{2,2})` for all `q ∈ [0, 1)`.
3. `aff_4_erratum_ne` (`konkusarchiv.tex:1647–1648`, `\eqref{aff:4}`): refutes both the literal
   `(\lambda, q) \mapsto (\varepsilon\lambda, \varepsilon q)` scaling limit and the unhalved
   denominator `\varepsilon` limit against the stated RHS `2\lambda q + d + 2\lambda(1 - q)r`.
4. `puff_erratum_ne` (`konkusarchiv.tex:1655, 1657`, `\ref{puff}`): refutes the printed RHS
   `\frac{4 d \lambda \beta \sqrt{2\lambda}}{m_\lambda (a_{2,1} - a_{2,2})}` omitting `\alpha_j`
   under all standing star-graph hypotheses (`\beta ∈ (0, 1)`, `0 \le \alpha_k`,
   `\sum_k \alpha_k = 1 - \beta`, `0 < d`).
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09354

/-- **Formula refutation for `\frac{1}{2}\Delta` (`konkusarchiv.tex:1628`, Section `\ref{aff}`)**:
for any `r > 0`, `p, q ∈ [0, 1]` with `¬(p = 1 ∧ q = 1)`, `0 ≤ c`, `0 ≤ d` with `0 < c ∨ 0 < d`,
and `0 < lam`, `1 / 2 * exaDet p c q d r lam` differs from the printed expression with `+` in the
second term. -/
theorem half_exaDet_erratum_ne {p c q d r lam : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hpq : ¬(p = 1 ∧ q = 1)) (hc : 0 ≤ c) (hd : 0 ≤ d) (hcd : 0 < c ∨ 0 < d)
    (_hr : 0 < r) (hlam : 0 < lam) :
    1 / 2 * exaDet p c q d r lam ≠
      -((2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q)) *
          Real.sinh (√(2 * lam) * r) +
        √(2 * lam) * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c)) *
          Real.cosh (√(2 * lam) * r) := by
  rw [half_exaDet_eq hlam.le]
  intro heq
  have hzero : √(2 * lam) * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c)) *
      Real.cosh (√(2 * lam) * r) = 0 := by linarith
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hcosh : 0 < Real.cosh (√(2 * lam) * r) := Real.cosh_pos _
  have hmid : (1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right hcosh.ne')).resolve_left hs.ne'
  have hpos : 0 < (1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c) := by
    rcases hp.2.eq_or_lt with rfl | hp1 <;> rcases hq.2.eq_or_lt with rfl | hq1
    · exact absurd ⟨rfl, rfl⟩ hpq
    · have h1 : 0 < (1 - q) * (2 * lam * 1 + c) :=
        mul_pos (sub_pos.mpr hq1) (by linarith)
      linarith
    · have h1 : 0 < (1 - p) * (2 * lam * 1 + d) :=
        mul_pos (sub_pos.mpr hp1) (by linarith)
      linarith
    · have ht1 : 0 ≤ (1 - p) * (2 * lam * q + d) :=
        mul_nonneg (sub_nonneg.mpr hp1.le) (by nlinarith [hq.1])
      have ht2 : 0 ≤ (1 - q) * (2 * lam * p + c) :=
        mul_nonneg (sub_nonneg.mpr hq1.le) (by nlinarith [hp.1])
      rcases hcd with hc0 | hd0
      · have : 0 < (1 - q) * (2 * lam * p + c) :=
          mul_pos (sub_pos.mpr hq1) (by nlinarith [hp.1])
        linarith
      · have : 0 < (1 - p) * (2 * lam * q + d) :=
          mul_pos (sub_pos.mpr hp1) (by nlinarith [hq.1])
        linarith
  exact hpos.ne' hmid

/-- **Formula refutation for `\frac{1}{2}(a_{2,1} + a_{2,2})` (`konkusarchiv.tex:1644`, Section
`\ref{aff}`)**: for any `r > 0`, `q ∈ [0, 1)`, `0 ≤ d`, and `0 < lam`,
`1 / 2 * (exaCoefA21 q d r lam + exaCoefA22 q d r lam)` differs from the printed expression
`(2 * lam + d) * cosh(√(2 * lam) * r) + 2 * √(2 * lam) * (1 - q) * sinh(√(2 * lam) * r)`. -/
theorem half_exaCoefA21_add_exaCoefA22_erratum_ne {q d r lam : ℝ} (hq : q ∈ Ico 0 1)
    (_hd : 0 ≤ d) (hr : 0 < r) (hlam : 0 < lam) :
    1 / 2 * (exaCoefA21 q d r lam + exaCoefA22 q d r lam) ≠
      (2 * lam + d) * Real.cosh (√(2 * lam) * r) +
        2 * √(2 * lam) * (1 - q) * Real.sinh (√(2 * lam) * r) := by
  rw [half_exaCoefA21_add_exaCoefA22_eq]
  intro heq
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hs : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hcosh : 0 < Real.cosh (√(2 * lam) * r) := Real.cosh_pos _
  have hsinh : 0 < Real.sinh (√(2 * lam) * r) := Real.sinh_pos_iff.mpr (mul_pos hs hr)
  have hdiff : (1 - q) * (2 * lam * Real.cosh (√(2 * lam) * r) +
      √(2 * lam) * Real.sinh (√(2 * lam) * r)) = 0 := by
    linear_combination -heq
  have hpos : 0 < (1 - q) * (2 * lam * Real.cosh (√(2 * lam) * r) +
      √(2 * lam) * Real.sinh (√(2 * lam) * r)) :=
    mul_pos h1q (add_pos (mul_pos (by positivity) hcosh) (mul_pos hs hsinh))
  exact hpos.ne' hdiff

private lemma tendsto_atTop_literal_aff4 {q d r lam : ℝ} (hq : q ∈ Icc 0 1) (hd : 0 < d)
    (hr : 0 < r) (hlam : 0 < lam) :
    Tendsto (fun ε : ℝ ↦
        (exaCoefA21 (ε * q) d r (ε * lam) + exaCoefA22 (ε * q) d r (ε * lam)) / ε)
      (𝓝[>] 0) atTop := by
  have h2d : Tendsto (fun ε : ℝ ↦ 2 * d * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h2d
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  rw [show exaCoefA21 (ε * q) d r (ε * lam) + exaCoefA22 (ε * q) d r (ε * lam) =
      2 * (1 / 2 * (exaCoefA21 (ε * q) d r (ε * lam) +
        exaCoefA22 (ε * q) d r (ε * lam))) by ring,
    half_exaCoefA21_add_exaCoefA22_eq, div_eq_mul_inv]
  have h1 : d ≤ (2 * (ε * lam) * (ε * q) + d) * Real.cosh (√(2 * (ε * lam)) * r) := by
    have hq_nn : 0 ≤ 2 * (ε * lam) * (ε * q) := by positivity [hq.1]
    calc d ≤ 2 * (ε * lam) * (ε * q) + d := le_add_of_nonneg_left hq_nn
      _ = (2 * (ε * lam) * (ε * q) + d) * 1 := (mul_one _).symm
      _ ≤ (2 * (ε * lam) * (ε * q) + d) * Real.cosh (√(2 * (ε * lam)) * r) :=
          mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (by linarith)
  have h2 : 0 ≤ √(2 * (ε * lam)) * (1 - ε * q) * Real.sinh (√(2 * (ε * lam)) * r) := by
    have h1eq : 0 ≤ 1 - ε * q := by nlinarith [hq.2]
    have hsh : 0 ≤ Real.sinh (√(2 * (ε * lam)) * r) :=
      Real.sinh_nonneg_iff.mpr (by positivity)
    positivity
  nlinarith [inv_pos.mpr hε0]

/-- **Formula refutation for `\eqref{aff:4}` (`konkusarchiv.tex:1647–1648`, Section `\ref{aff}`)**:
for any `q ∈ [0, 1]`, `0 ≤ d`, `0 < r`, and `0 < lam`:
1. Under the literal text scaling `(q, lam) ↦ (ε q, ε lam)` with unscaled `d` and denominator
   `ε`: if `0 < d`, the quotient diverges to `+∞` as `ε → 0⁺` (hence has no finite limit), and
   if `d = 0` and `r = 1`, it converges to `4 * lam ≠ 2 * lam * q + 0 + 2 * lam * (1 - q) * 1`.
2. Even under the intended scaling `(d, lam) ↦ (ε d, ε lam)` with unhalved denominator `ε`, the
   limit as `ε → 0⁺` is `2 * (2 * lam * q + d + 2 * lam * (1 - q) * r)`, which differs from
   `2 * lam * q + d + 2 * lam * (1 - q) * r` for all `q ∈ [0, 1]`, `0 ≤ d`, `0 < r`, `0 < lam`. -/
theorem aff_4_erratum_ne {q d r lam : ℝ} (hq : q ∈ Icc 0 1) (hd : 0 ≤ d) (hr : 0 < r)
    (hlam : 0 < lam) :
    ((0 < d ∨ r = 1) → ¬ Tendsto (fun ε : ℝ ↦
        (exaCoefA21 (ε * q) d r (ε * lam) + exaCoefA22 (ε * q) d r (ε * lam)) / ε)
        (𝓝[>] 0) (𝓝 (2 * lam * q + d + 2 * lam * (1 - q) * r))) ∧
      ¬ Tendsto (fun ε : ℝ ↦
          (exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam)) / ε)
          (𝓝[>] 0) (𝓝 (2 * lam * q + d + 2 * lam * (1 - q) * r)) := by
  have htarget_pos : 0 < 2 * lam * q + d + 2 * lam * (1 - q) * r := by
    have h1q_nn : 0 ≤ 2 * lam * (1 - q) * r :=
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq.2)) hr.le
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · nlinarith
    · have hq_pos : 0 < 2 * lam * q := by positivity
      linarith
  refine ⟨fun hdr ht ↦ ?_, fun ht ↦ ?_⟩
  · rcases hdr with hd_pos | rfl
    · exact not_tendsto_atTop_of_tendsto_nhds ht (tendsto_atTop_literal_aff4 hq hd_pos hr hlam)
    · rcases eq_or_lt_of_le hd with rfl | hd_pos
      · have hslope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
          simpa [slope_def_field, div_eq_inv_mul] using (Real.hasDerivAt_sinh 0).tendsto_slope_zero
        have harg : Tendsto (fun ε : ℝ ↦ √(2 * (ε * lam)) * 1) (𝓝[>] 0) (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            have hc : Continuous (fun ε : ℝ ↦ √(2 * (ε * lam)) * 1) := by fun_prop
            simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦
              mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' one_ne_zero⟩
        have hsinh_div : Tendsto (fun ε : ℝ ↦ Real.sinh (√(2 * (ε * lam)) * 1) / √ε)
            (𝓝[>] 0) (𝓝 √(2 * lam)) := by
          have hcomp := (hslope.comp harg).const_mul √(2 * lam)
          rw [mul_one] at hcomp
          refine hcomp.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hsqrt : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
            rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
          dsimp only [Function.comp_apply]; rw [hsqrt]
          field_simp [(Real.sqrt_pos.mpr hε).ne',
            (Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']
        have hcosh : Tendsto (fun ε : ℝ ↦ Real.cosh (√(2 * (ε * lam)) * 1)) (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun ε : ℝ ↦ Real.cosh (√(2 * (ε * lam)) * 1)) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hpoly1 : Tendsto (fun ε : ℝ ↦ 4 * ε * lam * q) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun ε : ℝ ↦ 4 * ε * lam * q) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hpoly2 : Tendsto (fun ε : ℝ ↦ 2 * √(2 * lam) * (1 - ε * q))
            (𝓝[>] 0) (𝓝 (2 * √(2 * lam))) := by
          have hc : Continuous (fun ε : ℝ ↦ 2 * √(2 * lam) * (1 - ε * q)) := by fun_prop
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        have hcomb := (hpoly1.mul hcosh).add (hpoly2.mul hsinh_div)
        have hlim_eq : 0 * 1 + 2 * √(2 * lam) * √(2 * lam) = 4 * lam := by
          have hsq : √(2 * lam) * √(2 * lam) = 2 * lam := Real.mul_self_sqrt (by positivity)
          linarith
        rw [hlim_eq] at hcomb
        have ht_true : Tendsto (fun ε : ℝ ↦
            (exaCoefA21 (ε * q) 0 1 (ε * lam) + exaCoefA22 (ε * q) 0 1 (ε * lam)) / ε)
            (𝓝[>] 0) (𝓝 (4 * lam)) := by
          refine hcomb.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          have hsqrt : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
            rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
          rw [show exaCoefA21 (ε * q) 0 1 (ε * lam) + exaCoefA22 (ε * q) 0 1 (ε * lam) =
              2 * (1 / 2 * (exaCoefA21 (ε * q) 0 1 (ε * lam) +
                exaCoefA22 (ε * q) 0 1 (ε * lam))) by ring,
            half_exaCoefA21_add_exaCoefA22_eq, hsqrt]
          field_simp [hε.ne', (Real.sqrt_pos.mpr hε).ne']
          have hsq : √ε ^ 2 = ε := Real.sq_sqrt hε.le
          ring_nf; rw [hsq]; ring
        have heq_lim := tendsto_nhds_unique ht_true ht
        linarith
      · exact not_tendsto_atTop_of_tendsto_nhds ht
          (tendsto_atTop_literal_aff4 hq hd_pos one_pos hlam)
  · have ht2 := (tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul q d r hlam.le).const_mul 2
    have ht_true : Tendsto (fun ε : ℝ ↦
        (exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam)) / ε)
        (𝓝[>] 0) (𝓝 (2 * (2 * lam * q + d + 2 * lam * (1 - q) * r))) := by
      refine ht2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      field_simp [hε.ne']
    have heq_lim := tendsto_nhds_unique ht_true ht
    linarith

/-- **Formula refutation for `\ref{puff}` (`konkusarchiv.tex:1655, 1657`)**: under all standing
star-graph hypotheses (`0 < κ`, `j : Fin κ`, `β ∈ (0, 1)`, `0 ≤ α_k`, `∑_k α_k = 1 - β`,
`q ∈ [0, 1]`, `0 < d`, `0 < r`, `0 < lam`), the center transmission value `β * (2 * lam * u₀)`
differs from the printed right-hand side omitting the factor `α j`. -/
theorem puff_erratum_ne {κ : ℕ} (j : Fin κ) {β q d r lam : ℝ} (α : Fin κ → ℝ)
    (hβ : β ∈ Ioo 0 1) (hα_nn : ∀ k : Fin κ, 0 ≤ α k) (hsum : ∑ k : Fin κ, α k = 1 - β)
    (hq : q ∈ Icc 0 1) (hd : 0 < d) (hr : 0 < r) (hlam : 0 < lam) :
    let a₂₁ := exaCoefA21 q d r lam
    let a₂₂ := exaCoefA22 q d r lam
    let m := exaMLam β q d r lam
    let u₀ := 2 * d * √(2 * lam) * α j / (m * (a₂₁ - a₂₂))
    β * (2 * lam * u₀) ≠ 4 * d * lam * β * √(2 * lam) / (m * (a₂₁ - a₂₂)) := by
  intro a₂₁ a₂₂ m u₀ heq
  have hβ_ico : β ∈ Ico 0 1 := ⟨hβ.1.le, hβ.2⟩
  have hm_pos : 0 < m := exaMLam_pos hβ_ico hq hd.le hr hlam
  have hdiff_pos : 0 < a₂₁ - a₂₂ := exaCoefA21_sub_exaCoefA22_pos hq hd.le hr hlam
  have hs_pos : 0 < √(2 * lam) := Real.sqrt_pos.mpr (by positivity)
  have hden_ne : m * (a₂₁ - a₂₂) ≠ 0 := (mul_pos hm_pos hdiff_pos).ne'
  have hnum_pos : 0 < 4 * d * lam * β * √(2 * lam) := by
    have hβ1 := hβ.1
    positivity
  have hαj_eq : α j = 1 := by
    have hmul : (4 * d * lam * β * √(2 * lam)) * α j =
        (4 * d * lam * β * √(2 * lam)) * 1 := by
      have h1 : β * (2 * lam * u₀) * (m * (a₂₁ - a₂₂)) =
          (4 * d * lam * β * √(2 * lam)) * α j := by
        dsimp only [u₀]; field_simp [hden_ne]; ring
      have h2 : (4 * d * lam * β * √(2 * lam) / (m * (a₂₁ - a₂₂))) * (m * (a₂₁ - a₂₂)) =
          (4 * d * lam * β * √(2 * lam)) * 1 := by
        field_simp [hden_ne]
      rw [← h1, ← h2, heq]
    exact mul_left_cancel₀ hnum_pos.ne' hmul
  have hαj_le : α j ≤ ∑ k : Fin κ, α k :=
    Finset.single_le_sum (fun k _ ↦ hα_nn k) (Finset.mem_univ j)
  linarith [hβ.1]

end Papers.arxiv_2204_09354

end
