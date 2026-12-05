module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v2), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.Inequalities

/-!
# Section 6 Boundary Parameter-Regime $L^2(\mathbb{R})$ Characterizations & Divergences

Formalizes the exact `iff` characterizations of $L^2(\mathbb{R})$ integrability and the untruncated
`eRealFourierBoundInf = ⊤` boundary divergences across all six hyperbolic multiplier kernels in
Section 6 of `arXiv:2205.03523v2` (Theorems 3–6 and Corollaries 4–5).

## Main declarations

* `memLp_thm3_heinz_kernel_iff`, `erratum_thm3_boundary_kernel_diverges`: for $m \ge 1$ and
  $0 \le \omega \le m$, `thm3_heinz_kernel m ω ∈ L^2(ℝ) ↔ 0 < ω ∧ ω < m`, with
  `eRealFourierBoundInf = ⊤` at $\omega \in \{0, m\}$.
* `memLp_cor4_heinz_sum_kernel_iff`: for all $m \in \mathbb{N}$ and $0 \le \omega \le m$,
  `cor4_heinz_sum_kernel m ω ∈ L^2(ℝ) ↔ 0 < ω ∧ ω < m`, with $g \equiv 1$ and
  `eRealFourierBoundInf = ⊤` at $\omega \in \{0, m\}$.
* `memLp_thm4_commutator_kernel_iff`, `erratum_thm4_boundary_kernel_diverges`: on $0 \le \nu \le 1$,
  $r_0, r_1 \ge 0$, $r_0 + r_1 = 1$, `thm4_commutator_kernel ν r₀ r₁ ∈ L^2(ℝ)` iff
  $(0 < \nu < 1 \land 0 < r_0 \land 0 < r_1) \lor \nu = 1$, with explicit divergences at $\nu = 0$
  and $(\nu, r_0, r_1) = (1/2, 0, 1)$.
* `memLp_thm5_bks_kernel_iff`: on $0 \le \omega \le 1$, `thm5_bks_kernel ω ∈ L^2(ℝ) ↔ ω < 1`, with
  `eRealFourierBoundInf (thm5_bks_kernel 1) = ⊤` and `thm5_bks_kernel 0 = 0`.
* `memLp_thm6_general_diff_kernel_iff`, `memLp_cor5_general_sum_kernel_iff`: on
  $0 \le \alpha, \beta \le 1$, both `thm6_general_diff_kernel α β` and
  `cor5_general_sum_kernel α β` lie in $L^2(\mathbb{R})$ iff $\alpha < 1 \land \beta < 1$, with
  `eRealFourierBoundInf = ⊤` whenever $\alpha = 1 \lor \beta = 1$.

## Source correspondence

* Section 6 (`\label{thm:11lma}`, line 1063): `memLp_thm3_heinz_kernel_iff`,
  `erratum_thm3_boundary_kernel_diverges`.
* Section 6 (`\label{cor:11lma}`, line 1124): `memLp_cor4_heinz_sum_kernel_iff`.
* Section 6 (`\label{thm:15lma}`, line 1156): `memLp_thm4_commutator_kernel_iff`,
  `erratum_thm4_boundary_kernel_diverges`.
* Section 6 (`\label{thm:16thm}`, line 1215): `memLp_thm5_bks_kernel_iff`.
* Section 6 (`\label{thm:17lma}`, line 1309): `memLp_thm6_general_diff_kernel_iff`.
* Section 6 (`\label{cor:17lma}`, line 1367): `memLp_cor5_general_sum_kernel_iff`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Papers.arxiv_2205_03523

section BoundaryRegimeCounterexamples

private lemma not_memLp_of_eventually_ge_Ici {f : ℝ → ℝ} {c₀ δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ t : ℝ, c₀ ≤ t → δ ≤ |f t|) :
    ¬ MemLp (fun t ↦ (f t : ℂ)) 2 volume := by
  intro hmem
  have hsq := hmem.integrable_norm_pow two_ne_zero
  have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ δ ^ 2) (Set.Ici c₀) volume := by
    intro hint
    rcases (integrableOn_const_iff (C := δ ^ 2)).mp hint with h0 | hlt
    · exact (pow_pos hδ 2).ne' (eNorm_eq_zero.mp h0)
    · simp at hlt
  refine hnot (hsq.integrableOn.mono' aestronglyMeasurable_const ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg δ), Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ hδ.le (hge t ht) 2

private lemma not_memLp_of_eventually_ge_Iic {f : ℝ → ℝ} {c₀ δ : ℝ} (hδ : 0 < δ)
    (hge : ∀ t : ℝ, t ≤ c₀ → δ ≤ |f t|) :
    ¬ MemLp (fun t ↦ (f t : ℂ)) 2 volume := by
  intro hmem
  have hsq := hmem.integrable_norm_pow two_ne_zero
  have hnot : ¬ IntegrableOn (fun _ : ℝ ↦ δ ^ 2) (Set.Iic c₀) volume := by
    intro hint
    rcases (integrableOn_const_iff (C := δ ^ 2)).mp hint with h0 | hlt
    · exact (pow_pos hδ 2).ne' (eNorm_eq_zero.mp h0)
    · simp at hlt
  refine hnot (hsq.integrableOn.mono' aestronglyMeasurable_const ?_)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg δ), Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ hδ.le (hge t ht) 2

private lemma memLp_rawExpDiffRatio_of_lt {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) :
    MemLp (fun t ↦ (rawExpDiffRatio u v c t : ℂ)) 2 volume :=
  (memLp_smoothExpDiffRatio hc hu hv).ae_eq
    ((rawExpDiffRatio_ae_eq_smoothExpDiffRatio u v c).symm.mono fun _ h ↦ congrArg Complex.ofReal h)

/-- Exact $L^2(\mathbb{R})$ characterization for Theorem 3's kernel (`\label{thm:11lma}`, line 1063
of `paraDTI_v2.tex`): for $m \ge 1$ and $0 \le \omega \le m$, `thm3_heinz_kernel m ω` lies in
$L^2(\mathbb{R})$ if and only if $0 < \omega < m$. -/
theorem memLp_thm3_heinz_kernel_iff {m : ℕ} (hm : 1 ≤ m) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hωm : ω ≤ (m : ℝ)) :
    MemLp (fun t ↦ (thm3_heinz_kernel m ω t : ℂ)) 2 volume ↔ 0 < ω ∧ ω < (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  constructor
  · intro hmem
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hω0 with rfl | hpos
      · exfalso
        refine not_memLp_of_eventually_ge_Ici zero_lt_one (c₀ := 1) (fun t ht ↦ ?_) hmem
        rw [thm3_heinz_kernel_def, rawExpDiffRatio_def]
        have hden : Real.exp ((m : ℝ) / 2 * t) - Real.exp (-((m : ℝ) / 2) * t) ≠ 0 := by
          intro h0
          have := Real.exp_injective (sub_eq_zero.mp h0)
          nlinarith
        have hnum : Real.exp (((m : ℝ) - 2 * 0) / 2 * t) -
            Real.exp ((2 * 0 - (m : ℝ)) / 2 * t) =
            Real.exp ((m : ℝ) / 2 * t) - Real.exp (-((m : ℝ) / 2) * t) := by
          congr 1 <;> congr 1 <;> ring
        rw [hnum, div_self hden, abs_one]
      · exact hpos
    · rcases eq_or_lt_of_le hωm with rfl | hlt
      · exfalso
        refine not_memLp_of_eventually_ge_Ici zero_lt_one (c₀ := 1) (fun t ht ↦ ?_) hmem
        rw [thm3_heinz_kernel_def, rawExpDiffRatio_def]
        have hden : Real.exp ((m : ℝ) / 2 * t) - Real.exp (-((m : ℝ) / 2) * t) ≠ 0 := by
          intro h0
          have := Real.exp_injective (sub_eq_zero.mp h0)
          nlinarith
        have hnum : Real.exp (((m : ℝ) - 2 * (m : ℝ)) / 2 * t) -
            Real.exp ((2 * (m : ℝ) - (m : ℝ)) / 2 * t) =
            -(Real.exp ((m : ℝ) / 2 * t) - Real.exp (-((m : ℝ) / 2) * t)) := by
          rw [neg_sub]
          congr 1 <;> congr 1 <;> ring
        rw [hnum, neg_div, div_self hden, abs_neg, abs_one]
      · exact hlt
  · rintro ⟨hpos, hlt⟩
    have hc : 0 < (m : ℝ) / 2 := by linarith
    have hu : |((m : ℝ) - 2 * ω) / 2| < (m : ℝ) / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two
    have hv : |(2 * ω - (m : ℝ)) / 2| < (m : ℝ) / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two
    simp_rw [thm3_heinz_kernel_def]
    exact memLp_rawExpDiffRatio_of_lt hc hu hv

/-- Boundary divergence of Theorem 3's kernel (`\label{thm:11lma}`, line 1063): at $\omega = 0$ and
$\omega = m$ for $m \ge 1$, `thm3_heinz_kernel m ω` fails to lie in $L^2(\mathbb{R})$ and its
untruncated $H^1(\mathbb{R})$ bound `eRealFourierBoundInf` equals `⊤` (while at $m = 0$ the
denominator $\exp(0) - \exp(0)$ vanishes identically). -/
theorem erratum_thm3_boundary_kernel_diverges {m : ℕ} (hm : 1 ≤ m) :
    (¬ MemLp (fun t ↦ (thm3_heinz_kernel m 0 t : ℂ)) 2 volume ∧
      eRealFourierBoundInf (thm3_heinz_kernel m 0) = ⊤) ∧
    (¬ MemLp (fun t ↦ (thm3_heinz_kernel m (m : ℝ) t : ℂ)) 2 volume ∧
      eRealFourierBoundInf (thm3_heinz_kernel m (m : ℝ)) = ⊤) ∧
    (∀ t : ℝ, Real.exp (((0 : ℕ) : ℝ) / 2 * t) - Real.exp (-(((0 : ℕ) : ℝ) / 2) * t) = 0) := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h0 : ¬ MemLp (fun t ↦ (thm3_heinz_kernel m 0 t : ℂ)) 2 volume := by
    rw [memLp_thm3_heinz_kernel_iff hm le_rfl hm_nn]
    simp
  have hm' : ¬ MemLp (fun t ↦ (thm3_heinz_kernel m (m : ℝ) t : ℂ)) 2 volume := by
    rw [memLp_thm3_heinz_kernel_iff hm hm_nn le_rfl]
    simp
  exact ⟨⟨h0, eRealFourierBoundInf_eq_top_of_not_memLp h0⟩,
    ⟨hm', eRealFourierBoundInf_eq_top_of_not_memLp hm'⟩,
    fun t ↦ by simp⟩

/-- Exact $L^2(\mathbb{R})$ characterization and boundary divergence for Corollary 4's kernel
(`\label{cor:11lma}`, line 1124 of `paraDTI_v2.tex`): for all $m \in \mathbb{N}$ and
$0 \le \omega \le m$, `cor4_heinz_sum_kernel m ω` lies in $L^2(\mathbb{R})$ if and only if
$0 < \omega < m$; at $\omega = 0$ or $\omega = m$ (including $m = 0$), `cor4_heinz_sum_kernel m ω`
equals $1$ identically and `eRealFourierBoundInf` equals `⊤`. -/
theorem memLp_cor4_heinz_sum_kernel_iff (m : ℕ) {ω : ℝ}
    (hω0 : 0 ≤ ω) (hωm : ω ≤ (m : ℝ)) :
    (MemLp (fun t ↦ (cor4_heinz_sum_kernel m ω t : ℂ)) 2 volume ↔ 0 < ω ∧ ω < (m : ℝ)) ∧
      ((ω = 0 ∨ ω = (m : ℝ)) →
        (∀ t : ℝ, cor4_heinz_sum_kernel m ω t = 1) ∧
          eRealFourierBoundInf (cor4_heinz_sum_kernel m ω) = ⊤) := by
  have hconst_one : (ω = 0 ∨ ω = (m : ℝ)) → ∀ t : ℝ, cor4_heinz_sum_kernel m ω t = 1 := by
    rintro (rfl | rfl) t
    · rw [cor4_heinz_sum_kernel_def, expSumRatio_def]
      have hden : Real.exp ((m : ℝ) / 2 * t) + Real.exp (-((m : ℝ) / 2) * t) ≠ 0 :=
        (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      have hnum : Real.exp (((m : ℝ) - 2 * 0) / 2 * t) +
          Real.exp ((2 * 0 - (m : ℝ)) / 2 * t) =
          Real.exp ((m : ℝ) / 2 * t) + Real.exp (-((m : ℝ) / 2) * t) := by
        congr 1 <;> congr 1 <;> ring
      rw [hnum, div_self hden]
    · rw [cor4_heinz_sum_kernel_def, expSumRatio_def]
      have hden : Real.exp ((m : ℝ) / 2 * t) + Real.exp (-((m : ℝ) / 2) * t) ≠ 0 :=
        (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
      have hnum : Real.exp (((m : ℝ) - 2 * (m : ℝ)) / 2 * t) +
          Real.exp ((2 * (m : ℝ) - (m : ℝ)) / 2 * t) =
          Real.exp ((m : ℝ) / 2 * t) + Real.exp (-((m : ℝ) / 2) * t) := by
        rw [add_comm]
        congr 1 <;> congr 1 <;> ring
      rw [hnum, div_self hden]
  have hnot_of_bdry : (ω = 0 ∨ ω = (m : ℝ)) →
      ¬ MemLp (fun t ↦ (cor4_heinz_sum_kernel m ω t : ℂ)) 2 volume := fun hbdry ↦
    not_memLp_of_eventually_ge_Ici zero_lt_one (c₀ := 0) fun t _ ↦ by
      rw [hconst_one hbdry t, abs_one]
  refine ⟨⟨fun hmem ↦ ?_, fun ⟨hpos, hlt⟩ ↦ ?_⟩, fun hbdry ↦
    ⟨hconst_one hbdry, eRealFourierBoundInf_eq_top_of_not_memLp (hnot_of_bdry hbdry)⟩⟩
  · refine ⟨?_, ?_⟩
    · exact lt_of_le_of_ne hω0 fun h0 ↦ hnot_of_bdry (Or.inl h0.symm) hmem
    · exact lt_of_le_of_ne hωm fun hm' ↦ hnot_of_bdry (Or.inr hm') hmem
  · have hu : |((m : ℝ) - 2 * ω) / 2| < (m : ℝ) / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two
    have hv : |(2 * ω - (m : ℝ)) / 2| < (m : ℝ) / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
      exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two
    simp_rw [cor4_heinz_sum_kernel_def]
    exact memLp_expSumRatio hu hv

/-- Exact $L^2(\mathbb{R})$ characterization for Theorem 4's kernel (`\label{thm:15lma}`, line 1156
of `paraDTI_v2.tex`): on the closed domain $0 \le \nu \le 1$, $r_0, r_1 \ge 0$, $r_0 + r_1 = 1$,
`thm4_commutator_kernel ν r₀ r₁` lies in $L^2(\mathbb{R})$ if and only if either
$(0 < \nu < 1 \land 0 < r_0 \land 0 < r_1)$ or $\nu = 1$ (where $g \equiv 0$). -/
theorem memLp_thm4_commutator_kernel_iff {ν r₀ r₁ : ℝ}
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr : r₀ + r₁ = 1) :
    MemLp (fun t ↦ (thm4_commutator_kernel ν r₀ r₁ t : ℂ)) 2 volume ↔
      (0 < ν ∧ ν < 1 ∧ 0 < r₀ ∧ 0 < r₁) ∨ ν = 1 := by
  constructor
  · intro hmem
    rcases eq_or_lt_of_le hν1 with rfl | hν_lt
    · exact Or.inr rfl
    · left
      rcases eq_or_lt_of_le hν0 with rfl | hν_pos
      · exfalso
        refine not_memLp_of_eventually_ge_Ici zero_lt_one (c₀ := 1) (fun t ht ↦ ?_) hmem
        rw [thm4_commutator_kernel_def, rawExpDiffRatio_def]
        have hden : Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) ≠ 0 := fun h0 ↦ by
          have := Real.exp_injective (sub_eq_zero.mp h0); linarith
        have hnum : Real.exp ((1 - 2 * r₁ * 0) / 2 * t) -
            Real.exp ((2 * r₀ * 0 - 1) / 2 * t) =
            Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) := by
          congr 1 <;> congr 1 <;> ring
        rw [hnum, div_self hden, abs_one]
      · refine ⟨hν_pos, hν_lt, ?_, ?_⟩
        · rcases eq_or_lt_of_le hr₀ with rfl | hr₀_pos
          · exfalso
            have hr₁_eq : r₁ = 1 := by linarith
            subst hr₁_eq
            set c₀ : ℝ := max 1 (1 / (1 - ν))
            refine not_memLp_of_eventually_ge_Iic (by norm_num : (0 : ℝ) < 1 / 2)
              (c₀ := -c₀) (fun t ht ↦ ?_) hmem
            have hc₀_le : c₀ ≤ -t := le_neg.mp ht
            have hs_ge1 : 1 ≤ -t := (le_max_left 1 (1 / (1 - ν))).trans hc₀_le
            have hs_ge_inv : 1 / (1 - ν) ≤ -t :=
              (le_max_right 1 (1 / (1 - ν))).trans hc₀_le
            have hprod : 1 ≤ (1 - ν) * (-t) := by
              rwa [div_le_iff₀ (sub_pos.mpr hν_lt), mul_comm] at hs_ge_inv
            have hexp2 : (2 : ℝ) ≤ Real.exp ((1 - ν) * (-t)) := by
              linarith [Real.add_one_le_exp ((1 - ν) * (-t))]
            have hexp_half : Real.exp (-((1 - ν) * (-t))) ≤ 1 / 2 := by
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ zero_lt_two hexp2
            have hnum_eq : Real.exp ((1 - 2 * 1 * ν) / 2 * t) -
                Real.exp ((2 * 0 * ν - 1) / 2 * t) =
                -(Real.exp ((-t) / 2) * (1 - Real.exp (-((1 - ν) * (-t))))) := by
              have hmul : Real.exp ((-t) / 2) * Real.exp (-((1 - ν) * (-t))) =
                  Real.exp ((1 - 2 * 1 * ν) / 2 * t) := by
                rw [← Real.exp_add]; congr 1; ring
              have h2 : Real.exp ((2 * 0 * ν - 1) / 2 * t) = Real.exp ((-t) / 2) := by
                congr 1; ring
              rw [h2]; linear_combination -hmul
            have hden_eq : Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) =
                -(Real.exp ((-t) / 2) - Real.exp (t / 2)) := by
              rw [neg_sub]; congr 1 <;> congr 1 <;> ring
            have hden_pos : 0 < Real.exp ((-t) / 2) - Real.exp (t / 2) :=
              sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
            have hden_le : Real.exp ((-t) / 2) - Real.exp (t / 2) ≤ Real.exp ((-t) / 2) := by
              linarith [Real.exp_pos (t / 2)]
            have hnum_ge : (1 / 2) * Real.exp ((-t) / 2) ≤
                Real.exp ((-t) / 2) * (1 - Real.exp (-((1 - ν) * (-t)))) := by
              nlinarith [Real.exp_pos ((-t) / 2)]
            have hnum_nn : 0 ≤ Real.exp ((-t) / 2) * (1 - Real.exp (-((1 - ν) * (-t)))) := by
              linarith [Real.exp_pos ((-t) / 2)]
            rw [thm4_commutator_kernel_def, rawExpDiffRatio_def, hnum_eq, hden_eq, neg_div_neg_eq,
              abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
            calc (1 / 2 : ℝ) = ((1 / 2) * Real.exp ((-t) / 2)) / Real.exp ((-t) / 2) := by
                  field_simp [(Real.exp_pos ((-t) / 2)).ne']
              _ ≤ (Real.exp ((-t) / 2) * (1 - Real.exp (-((1 - ν) * (-t))))) /
                    (Real.exp ((-t) / 2) - Real.exp (t / 2)) := by gcongr
          · exact hr₀_pos
        · rcases eq_or_lt_of_le hr₁ with rfl | hr₁_pos
          · exfalso
            have hr₀_eq : r₀ = 1 := by linarith
            subst hr₀_eq
            set c₀ : ℝ := max 1 (1 / (1 - ν))
            refine not_memLp_of_eventually_ge_Ici (by norm_num : (0 : ℝ) < 1 / 2)
              (c₀ := c₀) (fun t ht ↦ ?_) hmem
            have ht_ge1 : 1 ≤ t := (le_max_left 1 (1 / (1 - ν))).trans ht
            have ht_ge_inv : 1 / (1 - ν) ≤ t := (le_max_right 1 (1 / (1 - ν))).trans ht
            have hprod : 1 ≤ (1 - ν) * t := by
              rwa [div_le_iff₀ (sub_pos.mpr hν_lt), mul_comm] at ht_ge_inv
            have hexp2 : (2 : ℝ) ≤ Real.exp ((1 - ν) * t) := by
              linarith [Real.add_one_le_exp ((1 - ν) * t)]
            have hexp_half : Real.exp (-((1 - ν) * t)) ≤ 1 / 2 := by
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ zero_lt_two hexp2
            have hnum_eq : Real.exp ((1 - 2 * 0 * ν) / 2 * t) -
                Real.exp ((2 * 1 * ν - 1) / 2 * t) =
                Real.exp (t / 2) * (1 - Real.exp (-((1 - ν) * t))) := by
              have hmul : Real.exp (t / 2) * Real.exp (-((1 - ν) * t)) =
                  Real.exp ((2 * 1 * ν - 1) / 2 * t) := by
                rw [← Real.exp_add]; congr 1; ring
              have h1 : Real.exp ((1 - 2 * 0 * ν) / 2 * t) = Real.exp (t / 2) := by
                congr 1; ring
              rw [h1]; linear_combination hmul
            have hden_pos : 0 < Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) :=
              sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
            have hden_le : Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) ≤ Real.exp (t / 2) := by
              rw [show (1 : ℝ) / 2 * t = t / 2 by ring]
              linarith [Real.exp_pos (-(1 / 2) * t)]
            have hnum_ge : (1 / 2) * Real.exp (t / 2) ≤
                Real.exp (t / 2) * (1 - Real.exp (-((1 - ν) * t))) := by
              nlinarith [Real.exp_pos (t / 2)]
            have hnum_nn : 0 ≤ Real.exp (t / 2) * (1 - Real.exp (-((1 - ν) * t))) := by
              linarith [Real.exp_pos (t / 2)]
            rw [thm4_commutator_kernel_def, rawExpDiffRatio_def, hnum_eq,
              abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
            calc (1 / 2 : ℝ) = ((1 / 2) * Real.exp (t / 2)) / Real.exp (t / 2) := by
                  field_simp [(Real.exp_pos (t / 2)).ne']
              _ ≤ (Real.exp (t / 2) * (1 - Real.exp (-((1 - ν) * t)))) /
                    (Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t)) := by gcongr
          · exact hr₁_pos
  · rintro (⟨hν_pos, hν_lt, hr₀_pos, hr₁_pos⟩ | rfl)
    · have hu : |(1 - 2 * r₁ * ν) / 2| < 1 / 2 := by
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩) zero_lt_two
      have hv : |(2 * r₀ * ν - 1) / 2| < 1 / 2 := by
        rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
        exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩) zero_lt_two
      simp_rw [thm4_commutator_kernel_def]
      exact memLp_rawExpDiffRatio_of_lt (by norm_num) hu hv
    · have hzero : (fun t : ℝ ↦ (thm4_commutator_kernel 1 r₀ r₁ t : ℂ)) = 0 := by
        ext t
        rw [Pi.zero_apply, Complex.ofReal_eq_zero, thm4_commutator_kernel_def, rawExpDiffRatio_def,
          show (2 * r₀ * 1 - 1) / 2 = (1 - 2 * r₁ * 1) / 2 by linear_combination hr,
          sub_self, zero_div]
      rw [hzero]
      exact MemLp.zero

/-- Explicit boundary divergences for Theorem 4 (`\label{thm:15lma}`, line 1156): at $\nu = 0$ and
at $\nu = 1/2, r_0 = 0, r_1 = 1$, `thm4_commutator_kernel` fails to lie in $L^2(\mathbb{R})$ and
its untruncated $H^1(\mathbb{R})$ bound `eRealFourierBoundInf` equals `⊤` (whereas at $\nu = 1$ with
$r_0 + r_1 = 1$, `thm4_commutator_kernel 1 r₀ r₁ = 0`). -/
theorem erratum_thm4_boundary_kernel_diverges :
    (¬ MemLp (fun t ↦ (thm4_commutator_kernel 0 (1 / 2) (1 / 2) t : ℂ)) 2 volume ∧
      eRealFourierBoundInf (thm4_commutator_kernel 0 (1 / 2) (1 / 2)) = ⊤) ∧
    (¬ MemLp (fun t ↦ (thm4_commutator_kernel (1 / 2) 0 1 t : ℂ)) 2 volume ∧
      eRealFourierBoundInf (thm4_commutator_kernel (1 / 2) 0 1) = ⊤) ∧
    (∀ r₀ r₁ : ℝ, r₀ + r₁ = 1 → thm4_commutator_kernel 1 r₀ r₁ = 0) := by
  have h0 : ¬ MemLp (fun t ↦ (thm4_commutator_kernel 0 (1 / 2) (1 / 2) t : ℂ)) 2 volume := by
    rw [memLp_thm4_commutator_kernel_iff le_rfl zero_le_one (by norm_num) (by norm_num)
      (by norm_num)]
    norm_num
  have hhalf : ¬ MemLp (fun t ↦ (thm4_commutator_kernel (1 / 2) 0 1 t : ℂ)) 2 volume := by
    rw [memLp_thm4_commutator_kernel_iff (by norm_num) (by norm_num) le_rfl zero_le_one
      (by norm_num)]
    norm_num
  refine ⟨⟨h0, eRealFourierBoundInf_eq_top_of_not_memLp h0⟩,
    ⟨hhalf, eRealFourierBoundInf_eq_top_of_not_memLp hhalf⟩, fun r₀ r₁ hr ↦ ?_⟩
  ext t
  rw [Pi.zero_apply, thm4_commutator_kernel_def, rawExpDiffRatio_def,
    show (2 * r₀ * 1 - 1) / 2 = (1 - 2 * r₁ * 1) / 2 by linear_combination hr,
    sub_self, zero_div]

/-- Exact $L^2(\mathbb{R})$ characterization and boundary behavior for Theorem 5's kernel
(`\label{thm:16thm}`, line 1215 of `paraDTI_v2.tex`): on $0 \le \omega \le 1$,
`thm5_bks_kernel ω` lies in $L^2(\mathbb{R})$ if and only if $\omega < 1$; at $\omega = 1$,
`eRealFourierBoundInf (thm5_bks_kernel 1) = ⊤`; and at $\omega = 0$, `thm5_bks_kernel 0 = 0` while
Eq. (84) divides by $\omega \theta = 0$. -/
theorem memLp_thm5_bks_kernel_iff {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    (MemLp (fun t ↦ (thm5_bks_kernel ω t : ℂ)) 2 volume ↔ ω < 1) ∧
      (eRealFourierBoundInf (thm5_bks_kernel 1) = ⊤) ∧
      (thm5_bks_kernel 0 = 0 ∧ realFourierBoundInf (thm5_bks_kernel 0) = 0) := by
  have hnot1 : ¬ MemLp (fun t ↦ (thm5_bks_kernel 1 t : ℂ)) 2 volume :=
    not_memLp_of_eventually_ge_Ici zero_lt_one (c₀ := 1) fun t ht ↦ by
      rw [thm5_bks_kernel_def, rawExpDiffRatio_def]
      have hden : Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) ≠ 0 := fun h0 ↦ by
        have := Real.exp_injective (sub_eq_zero.mp h0); linarith
      rw [show (-1 : ℝ) / 2 * t = -(1 / 2) * t by ring, div_self hden, abs_one]
  have h0_eq : thm5_bks_kernel 0 = 0 := by
    ext t; simp [thm5_bks_kernel_def]
  refine ⟨⟨fun hmem ↦ lt_of_le_of_ne hω1 fun h1 ↦ hnot1 (h1 ▸ hmem), fun hlt ↦ ?_⟩,
    eRealFourierBoundInf_eq_top_of_not_memLp hnot1,
    ⟨h0_eq, by rw [h0_eq, realFourierBoundInf_zero]⟩⟩
  have hu : |ω / 2| < 1 / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hω0]; linarith
  have hv : |-ω / 2| < 1 / 2 := by
    rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hω0]
    linarith
  simp_rw [thm5_bks_kernel_def]
  exact memLp_rawExpDiffRatio_of_lt (by norm_num) hu hv

/-- Exact $L^2(\mathbb{R})$ characterization and boundary divergence for Theorem 6's kernel
(`\label{thm:17lma}`, line 1309 of `paraDTI_v2.tex`): on $0 \le \alpha, \beta \le 1$,
`thm6_general_diff_kernel α β` lies in $L^2(\mathbb{R})$ iff $\alpha < 1 \land \beta < 1$, and
`eRealFourierBoundInf (thm6_general_diff_kernel α β) = ⊤` whenever $\alpha = 1 \lor \beta = 1$. -/
theorem memLp_thm6_general_diff_kernel_iff {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (MemLp (fun t ↦ (thm6_general_diff_kernel α β t : ℂ)) 2 volume ↔ α < 1 ∧ β < 1) ∧
      ((α = 1 ∨ β = 1) → eRealFourierBoundInf (thm6_general_diff_kernel α β) = ⊤) := by
  have hnot_α1 : α = 1 → ¬ MemLp (fun t ↦ (thm6_general_diff_kernel α β t : ℂ)) 2 volume := by
    rintro rfl
    refine not_memLp_of_eventually_ge_Ici (by norm_num : (0 : ℝ) < 1 / 2) (c₀ := 2) fun t ht ↦ ?_
    rw [thm6_general_diff_kernel_def, rawExpDiffRatio_def]
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (1 / 2 * t) := by
      linarith [Real.add_one_le_exp (1 / 2 * t)]
    have hexp_le1 : Real.exp (-β / 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hden_pos : 0 < Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hden_le : Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) ≤ Real.exp (1 / 2 * t) := by
      linarith [Real.exp_pos (-(1 / 2) * t)]
    have hnum_ge : (1 / 2) * Real.exp (1 / 2 * t) ≤
        Real.exp (1 / 2 * t) - Real.exp (-β / 2 * t) := by linarith
    have hnum_nn : 0 ≤ Real.exp (1 / 2 * t) - Real.exp (-β / 2 * t) := by
      linarith [Real.exp_pos (1 / 2 * t)]
    rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    calc (1 / 2 : ℝ) = ((1 / 2) * Real.exp (1 / 2 * t)) / Real.exp (1 / 2 * t) := by
          field_simp [(Real.exp_pos (1 / 2 * t)).ne']
      _ ≤ (Real.exp (1 / 2 * t) - Real.exp (-β / 2 * t)) /
            (Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t)) := by gcongr
  have hnot_β1 : β = 1 → ¬ MemLp (fun t ↦ (thm6_general_diff_kernel α β t : ℂ)) 2 volume := by
    rintro rfl
    refine not_memLp_of_eventually_ge_Iic (by norm_num : (0 : ℝ) < 1 / 2) (c₀ := -2) fun t ht ↦ ?_
    rw [thm6_general_diff_kernel_def, rawExpDiffRatio_def]
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp (-(1 / 2) * t) := by
      linarith [Real.add_one_le_exp (-(1 / 2) * t)]
    have hexp_le1 : Real.exp (α / 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hden_eq : Real.exp (1 / 2 * t) - Real.exp (-(1 / 2) * t) =
        -(Real.exp (-(1 / 2) * t) - Real.exp (1 / 2 * t)) := by ring
    have hden_pos : 0 < Real.exp (-(1 / 2) * t) - Real.exp (1 / 2 * t) :=
      sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
    have hden_le : Real.exp (-(1 / 2) * t) - Real.exp (1 / 2 * t) ≤ Real.exp (-(1 / 2) * t) := by
      linarith [Real.exp_pos (1 / 2 * t)]
    have hnum_ge : (1 / 2) * Real.exp (-(1 / 2) * t) ≤
        Real.exp (-(1 / 2) * t) - Real.exp (α / 2 * t) := by linarith
    have hnum_nn : 0 ≤ Real.exp (-(1 / 2) * t) - Real.exp (α / 2 * t) := by linarith
    rw [show (-1 : ℝ) / 2 * t = -(1 / 2) * t by ring,
      show Real.exp (α / 2 * t) - Real.exp (-(1 / 2) * t) =
        -(Real.exp (-(1 / 2) * t) - Real.exp (α / 2 * t)) by ring,
      hden_eq, neg_div_neg_eq, abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
    calc (1 / 2 : ℝ) = ((1 / 2) * Real.exp (-(1 / 2) * t)) / Real.exp (-(1 / 2) * t) := by
          field_simp [(Real.exp_pos (-(1 / 2) * t)).ne']
      _ ≤ (Real.exp (-(1 / 2) * t) - Real.exp (α / 2 * t)) /
            (Real.exp (-(1 / 2) * t) - Real.exp (1 / 2 * t)) := by gcongr
  refine ⟨⟨fun hmem ↦ ⟨lt_of_le_of_ne hα1 fun h ↦ hnot_α1 h hmem,
    lt_of_le_of_ne hβ1 fun h ↦ hnot_β1 h hmem⟩, fun ⟨hα_lt, hβ_lt⟩ ↦ ?_⟩, ?_⟩
  · have hu : |α / 2| < 1 / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hα0]; linarith
    have hv : |-β / 2| < 1 / 2 := by
      rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hβ0]
      linarith
    simp_rw [thm6_general_diff_kernel_def]
    exact memLp_rawExpDiffRatio_of_lt (by norm_num) hu hv
  · rintro (h | h)
    · exact eRealFourierBoundInf_eq_top_of_not_memLp (hnot_α1 h)
    · exact eRealFourierBoundInf_eq_top_of_not_memLp (hnot_β1 h)

/-- Exact $L^2(\mathbb{R})$ characterization and boundary divergence for Corollary 5's kernel
(`\label{cor:17lma}`, line 1367 of `paraDTI_v2.tex`): on $0 \le \alpha, \beta \le 1$,
`cor5_general_sum_kernel α β` lies in $L^2(\mathbb{R})$ iff $\alpha < 1 \land \beta < 1$, and
`eRealFourierBoundInf (cor5_general_sum_kernel α β) = ⊤` whenever $\alpha = 1 \lor \beta = 1$. -/
theorem memLp_cor5_general_sum_kernel_iff {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    (MemLp (fun t ↦ (cor5_general_sum_kernel α β t : ℂ)) 2 volume ↔ α < 1 ∧ β < 1) ∧
      ((α = 1 ∨ β = 1) → eRealFourierBoundInf (cor5_general_sum_kernel α β) = ⊤) := by
  have hnot_α1 : α = 1 → ¬ MemLp (fun t ↦ (cor5_general_sum_kernel α β t : ℂ)) 2 volume := by
    rintro rfl
    refine not_memLp_of_eventually_ge_Ici (by norm_num : (0 : ℝ) < 1 / 2) (c₀ := 0) fun t ht ↦ ?_
    rw [cor5_general_sum_kernel_def, expSumRatio_def,
      abs_of_pos (div_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
        (add_pos (Real.exp_pos _) (Real.exp_pos _)))]
    have hnum_ge : Real.exp (1 / 2 * t) ≤ Real.exp (1 / 2 * t) + Real.exp (-β / 2 * t) :=
      le_add_of_nonneg_right (Real.exp_pos _).le
    have hden_le : Real.exp (1 / 2 * t) + Real.exp (-(1 / 2) * t) ≤ 2 * Real.exp (1 / 2 * t) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -(1 / 2 : ℝ) * t ≤ 1 / 2 * t)]
    calc (1 / 2 : ℝ) = Real.exp (1 / 2 * t) / (2 * Real.exp (1 / 2 * t)) := by
          field_simp [(Real.exp_pos (1 / 2 * t)).ne']
      _ ≤ (Real.exp (1 / 2 * t) + Real.exp (-β / 2 * t)) /
            (Real.exp (1 / 2 * t) + Real.exp (-(1 / 2) * t)) := by gcongr
  have hnot_β1 : β = 1 → ¬ MemLp (fun t ↦ (cor5_general_sum_kernel α β t : ℂ)) 2 volume := by
    rintro rfl
    refine not_memLp_of_eventually_ge_Iic (by norm_num : (0 : ℝ) < 1 / 2) (c₀ := 0) fun t ht ↦ ?_
    rw [cor5_general_sum_kernel_def, expSumRatio_def,
      abs_of_pos (div_pos (add_pos (Real.exp_pos _) (Real.exp_pos _))
        (add_pos (Real.exp_pos _) (Real.exp_pos _)))]
    have hnum_ge : Real.exp (-(1 / 2) * t) ≤ Real.exp (α / 2 * t) + Real.exp (-1 / 2 * t) := by
      rw [show (-1 : ℝ) / 2 * t = -(1 / 2) * t by ring]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    have hden_le : Real.exp (1 / 2 * t) + Real.exp (-(1 / 2) * t) ≤
        2 * Real.exp (-(1 / 2) * t) := by
      linarith [Real.exp_le_exp.mpr (by linarith : (1 / 2 : ℝ) * t ≤ -(1 / 2) * t)]
    calc (1 / 2 : ℝ) = Real.exp (-(1 / 2) * t) / (2 * Real.exp (-(1 / 2) * t)) := by
          field_simp [(Real.exp_pos (-(1 / 2) * t)).ne']
      _ ≤ (Real.exp (α / 2 * t) + Real.exp (-1 / 2 * t)) /
            (Real.exp (1 / 2 * t) + Real.exp (-(1 / 2) * t)) := by gcongr
  refine ⟨⟨fun hmem ↦ ⟨lt_of_le_of_ne hα1 fun h ↦ hnot_α1 h hmem,
    lt_of_le_of_ne hβ1 fun h ↦ hnot_β1 h hmem⟩, fun ⟨hα_lt, hβ_lt⟩ ↦ ?_⟩, ?_⟩
  · have hu : |α / 2| < 1 / 2 := by
      rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hα0]; linarith
    have hv : |-β / 2| < 1 / 2 := by
      rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hβ0]
      linarith
    simp_rw [cor5_general_sum_kernel_def]
    exact memLp_expSumRatio hu hv
  · rintro (h | h)
    · exact eRealFourierBoundInf_eq_top_of_not_memLp (hnot_α1 h)
    · exact eRealFourierBoundInf_eq_top_of_not_memLp (hnot_β1 h)

end BoundaryRegimeCounterexamples

end Papers.arxiv_2205_03523
