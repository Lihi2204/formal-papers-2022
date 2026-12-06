module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Kapica, Radosław Zawiski,
   "Conditions for asymptotic stability of first order scalar differential-difference equation
   with complex coefficients", arXiv:2204.08729, https://arxiv.org/abs/2204.08729, DOI:
   https://doi.org/10.24425/acs.2023.146962. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08729.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Errata Counterexamples, Critical Boundary Analysis, and Repaired Witnesses

Formal verification of discrepancies in Kapica and Zawiski, *Conditions for asymptotic stability
of first order scalar differential-difference equation with complex coefficients*,
`arXiv:2204.08729` (2022-10-24), verified under standard Lean axioms.

## Main declarations

* Critical boundary at `a = 1 / τ, η = -(1 / τ)`:
  - `stabilityRegion_critical_eq_empty` and `closure_stabilityRegion_critical_eq_empty` show that
    `stabilityRegion τ (1 / τ)` and its closure are empty for `0 < τ`.
  - `critical_eq_has_no_pos_root` and `critical_eq_isCharRoot_zero` prove that all roots of
    `s - 1/τ + (1/τ) exp(-sτ) = 0` satisfy `s.re ≤ 0`, with `s = 0` on the imaginary axis.
  - `not_literal_thm1_at_critical` and `not_literal_thm1` refute the literal statement of
    Theorem 8 at `a = 1 / τ, η = -(1 / τ)`.
  - `repaired_critical_point_nonempty` and `critical_eq_witness_one` establish non-vacuity of the
    repaired critical boundary point.
* Proof-body claim for `a > 1 / τ, η = -a`:
  - `exists_pos_real_root_of_gt_inv_at_neg`, `exists_pos_root_of_gt_inv_at_neg`,
    `not_all_roots_compl_cPlus_of_gt_inv_at_neg`, and `exists_pos_root_witness_two` prove that
    for every `τ > 0` and `a > 1 / τ`, `s - a + a exp(-sτ) = 0` admits a positive real root.
* Auxiliary typo checks:
  - `sublevelSet_eq_empty_of_le_neg_pi_div_two` and `sublevelSet_pi_div_two_nonempty` verify the
    empty-sublevel-set threshold `β ≤ -π / 2` (versus `β ≤ π / 2` in the proof of
    Lemma 5).
  - `deltaGammaPosPos_eq_sub_arctan` verifies the algebraic equivalence of the `± arctan` forms
    used in the proof of Theorem 8.
-/

public section

open Set

namespace Papers.arxiv_2204_08729

/-! ### 1. Critical Boundary Counterexample at $a = 1/\tau$, $\eta = -1/\tau$ -/

section CriticalBoundary

private theorem arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  let g : ℝ → ℝ := fun t ↦ t - Real.arctan t
  have hg_mono : StrictMonoOn g (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub Real.continuous_arctan).continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt g (1 - 1 / (1 + t ^ 2)) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
    rw [hd.deriv, sub_pos, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (show 0 < t from ht)]
  have hg0 : g 0 = 0 := by simp [g]
  have hlt := hg_mono le_rfl hx.le hx
  dsimp [g] at hlt
  linarith

/-- For `0 < τ`, `1 / τ ≤ a`, and `0 < s`, the auxiliary phase function
$\tau s + \arctan(-s/a)$ is strictly positive, so the threshold equation in Eq. (11)
for $|\eta_\pi| > a$ admits no solution when $a \ge 1/\tau$. -/
theorem argFunNeg_pos_of_pos_of_le_inv {τ a s : ℝ} (hτ : 0 < τ) (hat : 1 / τ ≤ a)
    (hs : 0 < s) : 0 < argFunNeg τ a s := by
  have ha : 0 < a := (one_div_pos.mpr hτ).trans_le hat
  have hinv_le : 1 / a ≤ τ := (div_le_iff₀ hτ).mp hat |>.trans_eq (mul_comm a τ) |>
    fun h ↦ (div_le_iff₀ ha).mpr h
  have harg_pos : 0 < (1 / a) * s := mul_pos (one_div_pos.mpr ha) hs
  have harctan : Real.arctan ((1 / a) * s) < (1 / a) * s := arctan_lt_self_of_pos harg_pos
  have hmul_le : (1 / a) * s ≤ τ * s := mul_le_mul_of_nonneg_right hinv_le hs.le
  rw [argFunNeg_apply, neg_mul, Real.arctan_neg]
  linarith

/-- Even without the upper radius bound `‖η‖ < |η_π|`, the half-plane and phase conditions of
Eq. (11) are jointly unsatisfiable at the critical parameter `a = 1 / τ` (`0 < τ`). -/
theorem lambdaPos_unbounded_critical_eq_empty {τ : ℝ} (hτ : 0 < τ) (R : ℝ) :
    {η : ℂ | η.re + 1 / τ < 0 ∧ ‖η‖ < R ∧ deltaGammaPosPos τ (1 / τ) ‖η‖ < |η.arg|} = ∅ := by
  ext η
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro hre _
  have hinv_lt_norm : 1 / τ < ‖η‖ := by
    have h1 : 1 / τ < -η.re := by linarith
    have h2 : -η.re ≤ ‖η‖ := (neg_le_abs η.re).trans (Complex.abs_re_le_norm η)
    exact h1.trans_le h2
  have hsub_pos : 0 < ‖η‖ ^ 2 - (1 / τ) ^ 2 := by
    have hpos_inv : 0 ≤ 1 / τ := (one_div_pos.mpr hτ).le
    nlinarith
  have hs_pos : 0 < Real.sqrt (‖η‖ ^ 2 - (1 / τ) ^ 2) := Real.sqrt_pos.mpr hsub_pos
  have harg_pos : 0 < argFunNeg τ (1 / τ) (Real.sqrt (‖η‖ ^ 2 - (1 / τ) ^ 2)) :=
    argFunNeg_pos_of_pos_of_le_inv hτ le_rfl hs_pos
  rw [deltaGammaPosPos_apply]
  exact (Complex.abs_arg_le_pi η).trans (by linarith)

/-- Direct evaluation of `lambdaPos τ (1 / τ)` (without relying on the `else ∅` branch of
`stabilityRegion`) is empty for every `0 < τ`. -/
theorem lambdaPos_critical_eq_empty {τ : ℝ} (hτ : 0 < τ) :
    lambdaPos τ (1 / τ) = ∅ := by
  rw [lambdaPos_def]
  exact lambdaPos_unbounded_critical_eq_empty hτ (etaPiNormPos τ (1 / τ))

/-- At the critical parameter $a = 1/\tau$ ($\tau > 0$), the stability region
$\Lambda_{\tau, 1/\tau}$ is empty. -/
theorem stabilityRegion_critical_eq_empty {τ : ℝ} (hτ : 0 < τ) :
    stabilityRegion τ (1 / τ) = ∅ :=
  stabilityRegion_of_le hτ le_rfl

/-- At the critical parameter $a = 1/\tau$ ($\tau > 0$), the closure
$\overline{\Lambda_{\tau, 1/\tau}}$ is empty. -/
theorem closure_stabilityRegion_critical_eq_empty {τ : ℝ} (hτ : 0 < τ) :
    closure (stabilityRegion τ (1 / τ)) = ∅ := by
  rw [stabilityRegion_critical_eq_empty hτ, closure_empty]

/-- At the critical parameters $a = 1/\tau$ and $\eta = -1/\tau$ ($\tau > 0$), every root of
$s - \frac{1}{\tau} - \left(-\frac{1}{\tau}\right) e^{-s\tau} = 0$ lies in
$\mathbb{C} \setminus \mathbb{C}_+$ (`s.re ≤ 0`). -/
theorem critical_eq_has_no_pos_root {τ : ℝ} (hτ : 0 < τ) {s : ℂ}
    (hs : isCharRoot (1 / τ) (-(1 / τ : ℂ)) τ s) :
    s ∈ cPlusᶜ := by
  rw [mem_compl_cPlus_iff]
  by_contra! hre
  rw [isCharRoot_iff, charFun_apply, sub_eq_zero] at hs
  have hs' : s - ((1 / τ : ℝ) : ℂ) =
      ((-(1 / τ) : ℝ) : ℂ) * Complex.exp (-s * (τ : ℂ)) := by
    simpa [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg] using hs
  have hexp_re : (-s * (τ : ℂ)).re = -s.re * τ := by simp
  have hexp_im : (-s * (τ : ℂ)).im = -(s.im * τ) := by simp
  have hexp_neg : -s.re * τ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hre) hτ
  by_cases him : s.im = 0
  · have hre_eq := congrArg Complex.re hs'
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_re, hexp_re, hexp_im, him, neg_zero, Real.cos_zero,
      mul_one] at hre_eq
    have hmul : 1 - s.re * τ = Real.exp (-s.re * τ) := by
      have h1 : (s.re - 1 / τ) * τ = (-(1 / τ) * Real.exp (-s.re * τ)) * τ :=
        congrArg (· * τ) hre_eq
      have h2 : s.re * τ - 1 = -Real.exp (-s.re * τ) := by
        calc
          s.re * τ - 1 = (s.re - 1 / τ) * τ := by field_simp [hτ.ne']
          _ = (-(1 / τ) * Real.exp (-s.re * τ)) * τ := h1
          _ = -Real.exp (-s.re * τ) := by field_simp [hτ.ne']
      linarith
    have hlt := Real.add_one_lt_exp hexp_neg.ne
    linarith
  · have him_eq := congrArg Complex.im hs'
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im, Complex.ofReal_re,
      zero_mul, add_zero, Complex.exp_im, hexp_re, hexp_im, Real.sin_neg] at him_eq
    have hmul : s.im * τ = Real.exp (-s.re * τ) * Real.sin (s.im * τ) := by
      calc
        s.im * τ = (-(1 / τ) * (Real.exp (-s.re * τ) * -Real.sin (s.im * τ))) * τ := by
          rw [← him_eq]
        _ = Real.exp (-s.re * τ) * Real.sin (s.im * τ) := by field_simp [hτ.ne']
    have habs : |s.im * τ| = Real.exp (-s.re * τ) * |Real.sin (s.im * τ)| := by
      calc
        |s.im * τ| = |Real.exp (-s.re * τ) * Real.sin (s.im * τ)| := congrArg abs hmul
        _ = |Real.exp (-s.re * τ)| * |Real.sin (s.im * τ)| := abs_mul _ _
        _ = Real.exp (-s.re * τ) * |Real.sin (s.im * τ)| := by
          rw [abs_of_pos (Real.exp_pos _)]
    have hexp_lt : Real.exp (-s.re * τ) < 1 := Real.exp_lt_one_iff.mpr hexp_neg
    have hpos : 0 < |s.im * τ| := abs_pos.mpr (mul_ne_zero him hτ.ne')
    have hsin_le : |Real.sin (s.im * τ)| ≤ |s.im * τ| := Real.abs_sin_le_abs
    have hstrict :
        Real.exp (-s.re * τ) * |Real.sin (s.im * τ)| < |s.im * τ| := by
      calc
        Real.exp (-s.re * τ) * |Real.sin (s.im * τ)|
            ≤ Real.exp (-s.re * τ) * |s.im * τ| :=
              mul_le_mul_of_nonneg_left hsin_le (Real.exp_pos _).le
        _ < 1 * |s.im * τ| := mul_lt_mul_of_pos_right hexp_lt hpos
        _ = |s.im * τ| := one_mul _
    linarith

/-- At $a = 1/\tau$ and $\eta = -1/\tau$, $s = 0$ is a characteristic root on the imaginary
axis. -/
theorem critical_eq_isCharRoot_zero (τ : ℝ) :
    isCharRoot (1 / τ) (-(1 / τ : ℂ)) τ 0 := by
  rw [isCharRoot_iff, charFun_apply]
  simp

/-- Concrete witness at $\tau = 1, a = 1, \eta = -1$ illustrating the critical boundary case. -/
theorem critical_eq_witness_one :
    isCharRoot 1 (-1 : ℂ) 1 0 ∧
      (∀ s : ℂ, isCharRoot 1 (-1 : ℂ) 1 s → s ∈ cPlusᶜ) ∧
      closure (stabilityRegion 1 1) = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro s hs
    have hs' : isCharRoot (1 / (1 : ℝ)) (-(1 / (1 : ℝ) : ℂ)) 1 s := by simpa using hs
    exact critical_eq_has_no_pos_root one_pos hs'
  · rw [show stabilityRegion 1 1 = stabilityRegion 1 (1 / 1) by rw [one_div_one]]
    exact closure_stabilityRegion_critical_eq_empty one_pos

/-- Counterexample to the literal equivalence of Theorem 8
at the critical boundary point $a = 1/\tau$, $\eta = -1/\tau$. -/
theorem not_literal_thm1_at_critical {τ : ℝ} (hτ : 0 < τ) :
    ¬ ((∀ s : ℂ, isCharRoot (1 / τ) (-(1 / τ : ℂ)) τ s → s ∈ cPlusᶜ) ↔
        (1 / τ ≤ 1 / τ ∧ (-(1 / τ : ℂ)) ∈ closure (stabilityRegion τ (1 / τ)))) := by
  intro hiff
  have hmem : (-(1 / τ : ℂ)) ∈ closure (stabilityRegion τ (1 / τ)) :=
    (hiff.mp (fun _ hs ↦ critical_eq_has_no_pos_root hτ hs)).2
  rw [closure_stabilityRegion_critical_eq_empty hτ] at hmem
  exact hmem

/-- Same refutation as `not_literal_thm1_at_critical`, using `lambdaPos τ (1 / τ)` directly in
place of `stabilityRegion τ (1 / τ)`. -/
theorem not_literal_thm1_at_critical_lambdaPos {τ : ℝ} (hτ : 0 < τ) :
    ¬ ((∀ s : ℂ, isCharRoot (1 / τ) (-(1 / τ : ℂ)) τ s → s ∈ cPlusᶜ) ↔
        (1 / τ ≤ 1 / τ ∧ (-(1 / τ : ℂ)) ∈ closure (lambdaPos τ (1 / τ)))) := by
  intro hiff
  have hmem : (-(1 / τ : ℂ)) ∈ closure (lambdaPos τ (1 / τ)) :=
    (hiff.mp (fun _ hs ↦ critical_eq_has_no_pos_root hτ hs)).2
  rw [lambdaPos_critical_eq_empty hτ, closure_empty] at hmem
  exact hmem

/-- Refutation of the literal universal statement of Theorem 8
under all standing hypotheses (`τ > 0`, `a ∈ ℝ`, `η ∈ ℂ`). -/
theorem not_literal_thm1 :
    ¬ (∀ (τ : ℝ), 0 < τ → ∀ (a : ℝ) (η : ℂ),
        (∀ s : ℂ, isCharRoot a η τ s → s ∈ cPlusᶜ) ↔
          (a ≤ 1 / τ ∧ η ∈ closure (stabilityRegion τ a))) := by
  intro h
  exact not_literal_thm1_at_critical one_pos (by simpa using h 1 one_pos 1 (-1 : ℂ))

/-- Non-vacuity of the repaired critical boundary point: for every $\tau > 0$, $(a, \eta) =
(1/\tau, -1/\tau)$ satisfies the standing hypotheses, has $s = 0$ as a root, and has all
characteristic roots in $\mathbb{C} \setminus \mathbb{C}_+$. -/
theorem repaired_critical_point_nonempty {τ : ℝ} (hτ : 0 < τ) :
    ∃ (a : ℝ) (η : ℂ), a = 1 / τ ∧ η = -(1 / τ : ℂ) ∧
      isCharRoot a η τ 0 ∧ (∀ s : ℂ, isCharRoot a η τ s → s ∈ cPlusᶜ) := by
  refine ⟨1 / τ, -(1 / τ : ℂ), rfl, rfl, ?_, ?_⟩
  · simp
  · intro s hs
    have hs' : isCharRoot (1 / τ) (-(1 / τ : ℂ)) τ s := by
      simpa [Complex.ofReal_div, Complex.ofReal_one] using hs
    exact critical_eq_has_no_pos_root hτ hs'

end CriticalBoundary

/-! ### 2. Counterexample to the Proof-Body Claim at $a > 1/\tau$, $\eta = -a$ -/

section SupercriticalCounterexample

/-- For any $\tau > 0$ and $a > 1/\tau$, the characteristic equation
$s - a + a e^{-s\tau} = 0$ admits a positive real root $x \in (0, a)$, refuting the
proof-body claim that its roots lie in $\mathbb{C} \setminus \mathbb{C}_+$ when $\eta = -a$. -/
theorem exists_pos_real_root_of_gt_inv_at_neg {τ a : ℝ} (hτ : 0 < τ) (hat : 1 / τ < a) :
    ∃ x : ℝ, 0 < x ∧ isCharRoot a (-a : ℂ) τ (x : ℂ) := by
  have hinv_pos : 0 < 1 / τ := one_div_pos.mpr hτ
  have ha : 0 < a := hinv_pos.trans hat
  have haτ : 1 < a * τ := (div_lt_iff₀ hτ).mp hat
  let x₁ : ℝ := (a - 1 / τ) / 2
  have hx₁_pos : 0 < x₁ := by dsimp [x₁]; linarith
  have hx₁_lt_a : x₁ < a := by dsimp [x₁]; linarith
  let h : ℝ → ℝ := fun x ↦ x - a + a * Real.exp (-x * τ)
  have hx₁_τ : x₁ * τ = (a * τ - 1) / 2 := by
    dsimp [x₁]
    field_simp [hτ.ne']
  have hden_pos : 0 < 1 + x₁ * τ := by positivity
  have hexp_le : Real.exp (-x₁ * τ) ≤ 1 / (1 + x₁ * τ) := by
    have hexp_ge : 1 + x₁ * τ ≤ Real.exp (x₁ * τ) := by
      linarith [Real.add_one_le_exp (x₁ * τ)]
    rw [neg_mul, Real.exp_neg, one_div]
    exact inv_anti₀ hden_pos hexp_ge
  have hh_x₁_neg : h x₁ < 0 := by
    have h1 : h x₁ ≤ x₁ - a + a / (1 + x₁ * τ) := by
      dsimp [h]
      have hmul : a * Real.exp (-x₁ * τ) ≤ a * (1 / (1 + x₁ * τ)) :=
        mul_le_mul_of_nonneg_left hexp_le ha.le
      rw [mul_one_div] at hmul
      linarith
    have h2 : x₁ - a + a / (1 + x₁ * τ) = x₁ * (1 + x₁ * τ - a * τ) / (1 + x₁ * τ) := by
      field_simp [hden_pos.ne']
      ring
    have hnum_neg : x₁ * (1 + x₁ * τ - a * τ) < 0 := by
      have hmid : 1 + x₁ * τ - a * τ = (1 - a * τ) / 2 := by linarith
      rw [hmid]
      exact mul_neg_of_pos_of_neg hx₁_pos (by linarith)
    have hdiv_neg : x₁ * (1 + x₁ * τ - a * τ) / (1 + x₁ * τ) < 0 :=
      div_neg_of_neg_of_pos hnum_neg hden_pos
    linarith
  have hh_a_pos : 0 < h a := by
    dsimp [h]
    have hexp : 0 < Real.exp (-a * τ) := Real.exp_pos _
    linarith [mul_pos ha hexp]
  have hcont : Continuous h := by
    dsimp [h]
    fun_prop
  have hmem : (0 : ℝ) ∈ Icc (h x₁) (h a) := ⟨hh_x₁_neg.le, hh_a_pos.le⟩
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hx₁_lt_a.le hcont.continuousOn hmem
  refine ⟨x, hx₁_pos.trans_le hx_mem.1, ?_⟩
  rw [isCharRoot_iff, charFun_apply]
  have hcast :
      (x : ℂ) - (a : ℂ) - (-a : ℂ) * Complex.exp (-(x : ℂ) * (τ : ℂ)) = ((h x : ℝ) : ℂ) := by
    dsimp [h]
    simp [Complex.ofReal_exp]
  rw [hcast, hx_eq, Complex.ofReal_zero]

/-- Complex-plane form of `exists_pos_real_root_of_gt_inv_at_neg`: for any $\tau > 0$ and
$a > 1/\tau$, the characteristic equation at $\eta = -a$ has a root in $\mathbb{C}_+$. -/
theorem exists_pos_root_of_gt_inv_at_neg {τ a : ℝ} (hτ : 0 < τ) (hat : 1 / τ < a) :
    ∃ s ∈ cPlus, isCharRoot a (-a : ℂ) τ s := by
  obtain ⟨x, hx_pos, hx_root⟩ := exists_pos_real_root_of_gt_inv_at_neg hτ hat
  exact ⟨(x : ℂ), by simpa [mem_cPlus_iff] using hx_pos, hx_root⟩

/-- Negation of the proof-body assertion that all roots lie in
$\mathbb{C} \setminus \mathbb{C}_+$ when $a > 1/\tau$ and $\eta = -a$. -/
theorem not_all_roots_compl_cPlus_of_gt_inv_at_neg {τ a : ℝ} (hτ : 0 < τ) (hat : 1 / τ < a) :
    ¬ (∀ s : ℂ, isCharRoot a (-a : ℂ) τ s → s ∈ cPlusᶜ) := by
  intro hall
  obtain ⟨s, hs_pos, hs_root⟩ := exists_pos_root_of_gt_inv_at_neg hτ hat
  exact (hall s hs_root) hs_pos

/-- Concrete witness at $\tau = 1, a = 2, \eta = -2$ exhibiting a root in $\mathbb{C}_+$. -/
theorem exists_pos_root_witness_two :
    ∃ s ∈ cPlus, isCharRoot 2 (-2 : ℂ) 1 s := by
  have hat : (1 / (1 : ℝ)) < 2 := by norm_num
  simpa using exists_pos_root_of_gt_inv_at_neg one_pos hat

end SupercriticalCounterexample

/-! ### 3. Auxiliary Typo Verifications -/

section MinorTypoGuards

/-- For $\beta \le -\pi/2$, the sublevel set $A(\beta) = \{r \ge 0 \mid L(r) \le R(r)\}$ is
empty (correcting the sign typo $\beta \le \pi/2$ in Lemma 5). -/
theorem sublevelSet_eq_empty_of_le_neg_pi_div_two {β : ℝ} (hβ : β ≤ -(Real.pi / 2)) :
    sublevelSet β = ∅ := by
  ext r
  simp only [mem_sublevelSet_iff, lFun_apply, rFun_apply, mem_empty_iff_false, iff_false, not_and,
    not_le]
  intro hr
  have harctan : Real.arctan r < Real.pi / 2 := Real.arctan_lt_pi_div_two r
  have hl : 0 ≤ r / (r ^ 2 + 1) := div_nonneg hr (by positivity)
  linarith

/-- For every $\beta \ge 0$, $0 \in A(\beta)$; in particular $A(\pi/2) \ne \emptyset$. -/
theorem zero_mem_sublevelSet_of_nonneg {β : ℝ} (hβ : 0 ≤ β) : (0 : ℝ) ∈ sublevelSet β := by
  simp [hβ]

/-- Concrete witness showing $A(\pi/2)$ is nonempty. -/
theorem sublevelSet_pi_div_two_nonempty : (sublevelSet (Real.pi / 2)).Nonempty :=
  ⟨0, zero_mem_sublevelSet_of_nonneg (by positivity)⟩

/-- Algebraic equivalence between the `+\arctan(-s/a)` and `-\arctan(s/a)` expressions for
$\Delta\gamma_+(w)$ when $a > 0$. -/
theorem deltaGammaPosPos_eq_sub_arctan (τ a w : ℝ) :
    deltaGammaPosPos τ a w =
      τ * Real.sqrt (w ^ 2 - a ^ 2) - Real.arctan (1 / a * Real.sqrt (w ^ 2 - a ^ 2)) +
        Real.pi := by
  rw [deltaGammaPosPos_apply, argFunNeg_apply, neg_mul, Real.arctan_neg]
  ring

end MinorTypoGuards

end Papers.arxiv_2204_08729
