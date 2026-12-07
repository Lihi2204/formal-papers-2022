module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.MarkovSemigroups
public import Papers.arxiv_2207_14110.MonotoneIteration

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Well-Posedness, Differential Bridge, and Comparison Principles (Sections 1 and 3)

Main well-posedness and comparison theorems of Jorge González-Camus (`arXiv:2207.14110v2`), in
Lean with standard Lean axioms:

1. Mittag–Leffler $\ell^p(\mathbb{Z})$ ($1 \le p \le \infty$) norm estimates and Caputo/classical
   well-posedness for the linear semidiscrete Cauchy problem Eq. (1.2) (`main.tex`, lines 127–131)
   and the linear fractional transport equation (`main.tex`, line 138) via `linearMild` (`main.tex`,
   lines 154–156).
2. Theorem 3.3 (`main.tex`, lines 460–462): unconditional existence of lower and upper continuous
   $\mathcal{L}_\gamma$-valued mild solutions $v \le w$ (`mainTheorem_mild_existence`), and
   existence and uniqueness (`mainTheorem_mild`, `mainTheorem_mild_of_antitone`,
   `mainTheorem_mild_of_monotone`) of $u \in C([0, \infty), \mathcal{L}_\gamma)$ to the
   unshifted nonlinear Volterra equation Eq. (3.5), obtained by combining `lowerLimit` and
   `upperLimit` with `mildCoord_eq_shiftedMildCoord_iff_of_measurable`.
3. Forward and converse differential bridges between Eq. (3.5) and the nonlinear Caputo/classical
   semidiscrete Cauchy problem Eq. (1.1) on $[0, T]$.
4. Corollary 3.4 (`main.tex`, lines 574–576) and Corollary 3.5 (`main.tex`, lines 600–602):
   comparison principles for solutions ordered by initial values $\varphi \le \psi$ and for sub-
   and supersolutions of the $-\rho I$-shifted mild operator $\mathcal{K}_\beta$.

## Main declarations

* `linearMild_norm_le`, `wellPosed_linear_caputo`, `wellPosed_linear_classical`,
  `wellPosed_linear_transport_caputo`.
* `mainTheorem_mild_existence`, `mainTheorem_mild`, `mainTheorem_mild_of_antitone`,
  `mainTheorem_mild_of_monotone`.
* `eq_mildCoord_of_coord_caputo`, `eq_mildCoord_one_of_coord_hasDerivAt`,
  `caputoDeriv_mildCoord_of_contDiffOn`, `hasDerivAt_mildCoord_one`.
* `corollary_comparison_initial`, `corollary_comparison_sub_super`,
  `corollary_comparison_sub_super_same_initial`.

## Source correspondence

* Section 1 (`main.tex`, lines 115–156): Eq. (1.1), Eq. (1.2), linear fractional transport
  equation (line 138), and the linear Mittag–Leffler mild formula (lines 154–156).
* Section 3 (`main.tex`, lines 379–383, 460–630): Eq. (1.1), Theorem 3.3, Corollary 3.4,
  and Corollary 3.5 (lines 600–630).

## Formalization notes

* Consistent with `Papers.arxiv_2207_14110.MonotoneIteration`, existence in
  `mainTheorem_mild_existence` holds without any monotonicity or upper-bound assumption on
  $\partial_s f(\cdot, 0)$, while uniqueness in `mainTheorem_mild` uses a uniform upper bound
  `∃ L₀, ∀ x, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀` (implied when $\partial_s f(\cdot, 0)$ is
  antitone or monotone and bounded above via `mainTheorem_mild_of_antitone` and
  `mainTheorem_mild_of_monotone`), and Corollary 3.5 (`corollary_comparison_sub_super`) uses the
  $-\rho I$-shifted operator `shiftedMildCoord` with the respective initial data $v(0)$ and $w(0)$.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Linear Semidiscrete Problems (Section 1, Eq. (1.2), lines 127–156) -/

/-- Mittag–Leffler $\ell^p(\mathbb{Z})$ ($1 \le p \le \infty$) norm bound for the explicit linear
mild solution formula (`main.tex`, lines 154–156) on $[0, T]$. -/
theorem linearMild_norm_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (φ : lpSeq p) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ‖linearMild p b β φ g t‖ ≤
      Real.mittagLeffler β 1 (‖b‖ * t ^ β) * ‖φ‖ +
        ∫ s in (0 : ℝ)..t,
          (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖ := by
  rw [linearMild_def]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hker : ‖convOp p (resolventKernel b β t)‖ ≤ Real.mittagLeffler β 1 (‖b‖ * t ^ β) :=
      (norm_convOp_le p _).trans (norm_resolventKernel_le b hβ0 hβ1 ht.1)
    have hml0 : 0 ≤ Real.mittagLeffler β 1 (‖b‖ * t ^ β) :=
      (Real.mittagLeffler_pos hβ0 zero_lt_one
        (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg ht.1 β))).le
    exact ((convOp p _).le_opNorm φ).trans
      (mul_le_mul hker le_rfl (norm_nonneg φ) hml0)
  · rcases ht.1.eq_or_lt with rfl | hpos
    · simp
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
      let C : ℝ := Real.mittagLeffler β β (‖b‖ * t ^ β) * M
      have hdom_ii : IntervalIntegrable (fun s : ℝ ↦ C * (t - s) ^ (β - 1)) volume 0 t :=
        (TauCeti.intervalIntegrable_sub_rpow (r := β - 1) (by linarith) 0 t).const_mul C
      have hdom : IntegrableOn (fun s : ℝ ↦ C * (t - s) ^ (β - 1)) (Set.Ioo 0 t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le).mp hdom_ii
      have hcont_ker : ContinuousOn (fun s : ℝ ↦ integralResolventKernel b β (t - s))
          (Set.Ioo 0 t) :=
        (continuousOn_integralResolventKernel b hβ0 hβ1).comp
          (continuousOn_const.sub continuousOn_id) fun _ hs ↦ sub_pos.mpr hs.2
      have hmeas1 : AEStronglyMeasurable
          (fun s : ℝ ↦ convOp p (integralResolventKernel b β (t - s)) (g s))
          (volume.restrict (Set.Ioo 0 t)) :=
        (((continuous_convOp p).comp_continuousOn hcont_ker).clm_apply
          (hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)))).aestronglyMeasurable
          measurableSet_Ioo
      have hmeas2 : AEStronglyMeasurable
          (fun s : ℝ ↦
            (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖)
          (volume.restrict (Set.Ioo 0 t)) := by
        have hc_rpow : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (β - 1)) (Set.Ioo 0 t) :=
          ((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const fun _ hs ↦
            Or.inl (sub_pos.mpr hs.2).ne'
        have hc_ml : ContinuousOn
            (fun s : ℝ ↦ Real.mittagLeffler β β (‖b‖ * (t - s) ^ β)) (Set.Ioo 0 t) :=
          (Real.contDiff_mittagLeffler hβ0 β).continuous.comp_continuousOn
            (continuousOn_const.mul
              (((continuousOn_const (s := Set.Ioo 0 t)).sub continuousOn_id).rpow_const fun _ hs ↦
                Or.inl (sub_pos.mpr hs.2).ne'))
        have hc_g : ContinuousOn (fun s : ℝ ↦ ‖g s‖) (Set.Ioo 0 t) :=
          (hg.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).norm
        exact ((hc_rpow.mul hc_ml).mul hc_g).aestronglyMeasurable measurableSet_Ioo
      have hpt : ∀ s ∈ Set.Ioo 0 t,
          ‖convOp p (integralResolventKernel b β (t - s)) (g s)‖ ≤
            (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖ := by
        intro s hs
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
        have hker : ‖convOp p (integralResolventKernel b β (t - s))‖ ≤
            (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) :=
          (norm_convOp_le p _).trans (norm_integralResolventKernel_le b hβ0 hβ1 hts0)
        have hml0 : 0 ≤ (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) :=
          mul_nonneg (Real.rpow_nonneg hts0 _)
            (Real.mittagLeffler_pos hβ0 hβ0
              (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg hts0 β))).le
        exact ((convOp p _).le_opNorm (g s)).trans (mul_le_mul hker le_rfl (norm_nonneg _) hml0)
      have hint1 : IntegrableOn
          (fun s : ℝ ↦ convOp p (integralResolventKernel b β (t - s)) (g s)) (Set.Ioo 0 t) := by
        refine hdom.mono' hmeas1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        refine (hpt s hs).trans ?_
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
        have hts_le : t - s ≤ t := sub_le_self t hs.1.le
        have hml_le := mittagLeffler_rpow_le hβ0 hβ0 b hts0 hts_le
        have hml0 : 0 ≤ Real.mittagLeffler β β (‖b‖ * t ^ β) :=
          (Real.mittagLeffler_pos hβ0 hβ0
            (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg ht.1 β))).le
        calc (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖
            ≤ (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * t ^ β) * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left hml_le (Real.rpow_nonneg hts0 _))
                (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg _)
                (mul_nonneg (Real.rpow_nonneg hts0 _) hml0)
          _ = C * (t - s) ^ (β - 1) := by dsimp only [C]; ring
      have hint2 : IntegrableOn
          (fun s : ℝ ↦
            (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖)
          (Set.Ioo 0 t) := by
        refine hdom.mono' hmeas2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hts0 : 0 ≤ t - s := sub_nonneg.mpr hs.2.le
        have hml_nn : 0 ≤ (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖ :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hts0 _)
            (Real.mittagLeffler_pos hβ0 hβ0
              (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg hts0 β))).le) (norm_nonneg _)
        rw [Real.norm_of_nonneg hml_nn]
        have hml_le := mittagLeffler_rpow_le hβ0 hβ0 b hts0 (sub_le_self t hs.1.le)
        have hml0 : 0 ≤ Real.mittagLeffler β β (‖b‖ * t ^ β) :=
          (Real.mittagLeffler_pos hβ0 hβ0
            (mul_nonneg (norm_nonneg b) (Real.rpow_nonneg ht.1 β))).le
        calc (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * (t - s) ^ β) * ‖g s‖
            ≤ (t - s) ^ (β - 1) * Real.mittagLeffler β β (‖b‖ * t ^ β) * M :=
              mul_le_mul (mul_le_mul_of_nonneg_left hml_le (Real.rpow_nonneg hts0 _))
                (hM s ⟨hs.1.le, hs.2.le.trans ht.2⟩) (norm_nonneg _)
                (mul_nonneg (Real.rpow_nonneg hts0 _) hml0)
          _ = C * (t - s) ^ (β - 1) := by dsimp only [C]; ring
      simp only [intervalIntegral.integral_of_le hpos.le, integral_Ioc_eq_integral_Ioo]
      refine (norm_integral_le_integral_norm _).trans ?_
      exact setIntegral_mono_on hint1.norm hint2 measurableSet_Ioo hpt

/-- Well-posedness of the linear Caputo semidiscrete Cauchy problem Eq. (1.2) (`main.tex`,
lines 127–131) on $\ell^p(\mathbb{Z})$ ($1 \le p \le \infty$) for $0 < \beta < 1$:
`linearMild p b β φ g` satisfies the initial condition, solves the Caputo equation whenever it is
$C^1$ on $[0, T]$, and is the unique $C^1$ solution on $[0, T]$. -/
theorem wellPosed_linear_caputo (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {β T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) (φ : lpSeq p) {g : ℝ → lpSeq p}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    linearMild p b β φ g 0 = φ ∧
      ContinuousOn (linearMild p b β φ g) (Set.Icc 0 T) ∧
      (ContDiffOn ℝ 1 (linearMild p b β φ g) (Set.Icc 0 T) →
        ∀ t ∈ Set.Ioo 0 T,
          caputoDeriv β 0 (linearMild p b β φ g) t = convOp p b (linearMild p b β φ g t) + g t) ∧
      (∀ u : ℝ → lpSeq p, ContDiffOn ℝ 1 u (Set.Icc 0 T) → u 0 = φ →
        (∀ t ∈ Set.Ioo 0 T, caputoDeriv β 0 u t = convOp p b (u t) + g t) →
        ∀ t ∈ Set.Icc 0 T, u t = linearMild p b β φ g t) :=
  ⟨linearMild_zero p b hβ0 hβ1.le φ g,
    continuousOn_linearMild p b hβ0 hβ1.le φ hg,
    fun huC1 _ ht ↦ caputoDeriv_linearMild_of_contDiffOn p b hβ0 hβ1 φ hg huC1 ht,
    fun _ huC1 hu0 heq t ht ↦ eq_linearMild_of_caputoDeriv p b hβ0 hβ1 hT hg huC1 hu0 heq t ht⟩

/-- Well-posedness of the classical ($\beta = 1$) linear semidiscrete Cauchy problem on
$\ell^p(\mathbb{Z})$ ($1 \le p \le \infty$): `linearMild p b 1 φ g` is the unique continuous,
differentiable solution on $[0, T]$. -/
theorem wellPosed_linear_classical (p : ℝ≥0∞) [Fact (1 ≤ p)] (b : ConvL1) {T : ℝ}
    (hT : 0 ≤ T) (φ : lpSeq p) {g : ℝ → lpSeq p} (hg : ContinuousOn g (Set.Icc 0 T)) :
    linearMild p b 1 φ g 0 = φ ∧
      ContinuousOn (linearMild p b 1 φ g) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (linearMild p b 1 φ g) (convOp p b (linearMild p b 1 φ g t) + g t) t) ∧
      (∀ u : ℝ → lpSeq p, ContinuousOn u (Set.Icc 0 T) → u 0 = φ →
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt u (convOp p b (u t) + g t) t) →
        ∀ t ∈ Set.Icc 0 T, u t = linearMild p b 1 φ g t) :=
  ⟨linearMild_zero p b zero_lt_one le_rfl φ g,
    continuousOn_linearMild p b zero_lt_one le_rfl φ hg,
    fun _ ht ↦ hasDerivAt_linearMild_one p b φ hg ht,
    fun _ hu hu0 heq t ht ↦ eq_linearMild_one_of_hasDerivAt p b hT hg hu hu0 heq t ht⟩

/-- Linear fractional semidiscrete transport equation (`main.tex`, line 138): specialization of
`wellPosed_linear_caputo` to the fractional backward/forward Euler generators $-(-\nabla)^\alpha$
(`-fracBwdEulerKernel α`) and $-\Delta^\alpha$ (`-fracFwdEulerKernel α`). -/
theorem wellPosed_linear_transport_caputo (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β T : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) (φ : lpSeq p)
    {g : ℝ → lpSeq p} (hg : ContinuousOn g (Set.Icc 0 T)) :
    (∀ u : ℝ → lpSeq p, ContDiffOn ℝ 1 u (Set.Icc 0 T) → u 0 = φ →
      (∀ t ∈ Set.Ioo 0 T,
        caputoDeriv β 0 u t =
          convOp p (-fracBwdEulerKernel α hα0 hα1) (u t) + g t) →
      ∀ t ∈ Set.Icc 0 T, u t = linearMild p (-fracBwdEulerKernel α hα0 hα1) β φ g t) ∧
    (∀ u : ℝ → lpSeq p, ContDiffOn ℝ 1 u (Set.Icc 0 T) → u 0 = φ →
      (∀ t ∈ Set.Ioo 0 T,
        caputoDeriv β 0 u t =
          convOp p (-fracFwdEulerKernel α hα0 hα1) (u t) + g t) →
      ∀ t ∈ Set.Icc 0 T, u t = linearMild p (-fracFwdEulerKernel α hα0 hα1) β φ g t) :=
  ⟨fun _ huC1 hu0 heq t ht ↦
      eq_linearMild_of_caputoDeriv p (-fracBwdEulerKernel α hα0 hα1) hβ0 hβ1 hT hg huC1 hu0 heq
        t ht,
    fun _ huC1 hu0 heq t ht ↦
      eq_linearMild_of_caputoDeriv p (-fracFwdEulerKernel α hα0 hα1) hβ0 hβ1 hT hg huC1 hu0 heq
        t ht⟩

/-! ### 2. Theorem 3.3 (`main.tex`, lines 460–462): Mild Well-Posedness for Eq. (3.5) -/

private lemma abs_f_le_two_mul_of_hyp {γ ρ : ℝ} {f : ℝ → ℝ → ℝ} (hγ : 0 < γ) (hρ0 : 0 ≤ ρ)
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (x y : ℝ) (hy : y ∈ Set.Icc 0 γ) :
    |f x y| ≤ ρ * γ + ρ * γ := by
  have hF0 : 0 ≤ shiftedNonlin ρ f x y :=
    shiftedNonlin_nonneg hγ (hfC1 x) (hfConc x) (hfZero x) (hρ x) hy
  have hF_le : shiftedNonlin ρ f x y ≤ ρ * γ :=
    shiftedNonlin_le_const hγ (hfC1 x) (hfConc x) (hρ x) (hfγ x) hy
  have hpy : |ρ * y| ≤ ρ * γ := by
    rw [abs_of_nonneg (mul_nonneg hρ0 hy.1)]
    exact mul_le_mul_of_nonneg_left hy.2 hρ0
  calc |f x y| = |shiftedNonlin ρ f x y - ρ * y| := by rw [shiftedNonlin_def]; ring_nf
    _ ≤ |shiftedNonlin ρ f x y| + |ρ * y| := abs_sub _ _
    _ ≤ ρ * γ + ρ * γ := by rw [abs_of_nonneg hF0]; exact add_le_add hF_le hpy

/-- Unconditional existence of minimal and maximal continuous $\mathcal{L}_\gamma$-valued mild
solutions $v \le w$ (`lowerLimit` and `upperLimit`) to the unshifted nonlinear Volterra equation
Eq. (3.5) (`main.tex`, line 417) without any monotonicity or upper-bound hypothesis on
$\partial_s f(\cdot, 0)$. -/
theorem mainTheorem_mild_existence {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ v w : ℝ → lpSeq ∞,
      (∀ t ≥ 0, v t ∈ LSet γ ∧ w t ∈ LSet γ) ∧
      ContinuousOn v (Set.Ici 0) ∧
      ContinuousOn w (Set.Ici 0) ∧
      (∀ t ≥ 0, v t = mildCoord b β c f φ v t) ∧
      (∀ t ≥ 0, w t = mildCoord b β c f φ w t) ∧
      (∀ t ≥ 0, ∀ n : ℤ, v t n ≤ w t n) ∧
      (∀ t ≥ 0, v t = lowerLimit b ρ β c f φ t ∧ w t = upperLimit b ρ β c γ f φ t) := by
  let v := lowerLimit b ρ β c f φ
  let w := upperLimit b ρ β c γ f φ
  have hv_mem : ∀ t ≥ 0, v t ∈ LSet γ := fun _ hs ↦
    lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs
  have hw_mem : ∀ t ≥ 0, w t ∈ LSet γ := fun _ hs ↦
    upperLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs
  have hv_cont : ContinuousOn v (Set.Ici 0) :=
    continuousOn_lowerLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
  have hw_cont : ContinuousOn w (Set.Ici 0) :=
    continuousOn_upperLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
  have hf_bdd := abs_f_le_two_mul_of_hyp hγ hρ0.le hfC1 hfConc hfZero hρ hfγ
  have hv_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ v s j) (volume.restrict (Set.Ici 0)) :=
    fun j ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
      hv_cont).aestronglyMeasurable measurableSet_Ici
  have hw_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ w s j) (volume.restrict (Set.Ici 0)) :=
    fun j ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
      hw_cont).aestronglyMeasurable measurableSet_Ici
  have hv_mild : ∀ t ≥ 0, v t = mildCoord b β c f φ v t :=
    (mildCoord_eq_shiftedMildCoord_iff_of_measurable b ρ β c γ (ρ * γ + ρ * γ) f φ v hβ0 hβ1
      hv_mem hf_bdd hf_meas hv_meas).mpr fun _ hs ↦
      lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs
  have hw_mild : ∀ t ≥ 0, w t = mildCoord b β c f φ w t :=
    (mildCoord_eq_shiftedMildCoord_iff_of_measurable b ρ β c γ (ρ * γ + ρ * γ) f φ w hβ0 hβ1
      hw_mem hf_bdd hf_meas hw_meas).mpr fun _ hs ↦
      upperLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs
  exact ⟨v, w, fun t ht ↦ ⟨hv_mem t ht, hw_mem t ht⟩, hv_cont, hw_cont, hv_mild, hw_mild,
    fun _ ht n ↦ lowerLimit_le_upperLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
      hφ ht n,
    fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Theorem 3.3 (`main.tex`, lines 460–462): existence and uniqueness of a continuous
$\mathcal{L}_\gamma$-valued mild solution $u \in C([0, \infty), \mathcal{L}_\gamma)$ to the
unshifted nonlinear Volterra equation Eq. (3.5), together with equality of the lower and upper
monotone limits $v = u = w$. -/
theorem mainTheorem_mild {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet γ) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β c f φ u t) ∧
      (∀ t ≥ 0, u t = lowerLimit b ρ β c f φ t ∧ u t = upperLimit b ρ β c γ f φ t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet γ) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β c f φ u' t) →
        ∀ t ≥ 0, u' t = u t) := by
  obtain ⟨u, hu_mem, hu_cont, hu_shift, hu_uniq⟩ :=
    existsUnique_shiftedMildCoord_of_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
      hLip0 hφ
  have hf_bdd := abs_f_le_two_mul_of_hyp hγ hρ0.le hfC1 hfConc hfZero hρ hfγ
  have hu_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u s j) (volume.restrict (Set.Ici 0)) :=
    fun j ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
      hu_cont).aestronglyMeasurable measurableSet_Ici
  have hu_mild : ∀ t ≥ 0, u t = mildCoord b β c f φ u t :=
    (mildCoord_eq_shiftedMildCoord_iff_of_measurable b ρ β c γ (ρ * γ + ρ * γ) f φ u hβ0 hβ1
      hu_mem hf_bdd hf_meas hu_meas).mpr hu_shift
  have hu_eq_low : ∀ t ≥ 0, u t = lowerLimit b ρ β c f φ t := fun t ht ↦
    (hu_uniq (lowerLimit b ρ β c f φ)
      (fun _ hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
      (fun j ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        (continuousOn_lowerLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hφ)).aestronglyMeasurable measurableSet_Ici)
      (fun _ hs ↦
        lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hs)
      t ht).symm
  refine ⟨u, hu_mem, hu_cont, hu_mild, fun t ht ↦ ⟨hu_eq_low t ht, ?_⟩, ?_⟩
  · rw [hu_eq_low t ht]
    exact lowerLimit_eq_upperLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hLip0 hφ ht
  · intro u' hu'_mem hu'_meas hu'_mild t ht
    have hu'_shift : ∀ s ≥ 0, u' s = shiftedMildCoord b ρ β c f φ u' s :=
      (mildCoord_eq_shiftedMildCoord_iff_of_measurable b ρ β c γ (ρ * γ + ρ * γ) f φ u' hβ0 hβ1
        hu'_mem hf_bdd hf_meas hu'_meas).mp hu'_mild
    exact hu_uniq u' hu'_mem hu'_meas hu'_shift t ht

/-- Specialization of `mainTheorem_mild` when $\partial_s f(\cdot, 0)$ is antitone and bounded
above on $\mathbb{R}$. -/
theorem mainTheorem_mild_of_antitone {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hf_anti : Antitone (fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0))
    (hf_bdd0 : BddAbove (Set.range fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0))
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet γ) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β c f φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet γ) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β c f φ u' t) →
        ∀ t ≥ 0, u' t = u t) := by
  obtain ⟨u, h1, h2, h3, _, h5⟩ := mainTheorem_mild hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc
    hfZero hρ hfγ (exists_derivWithin_zero_le_of_antitone hf_anti
      (hf_bdd0.mono (Set.image_subset_range _ _))) hφ
  exact ⟨u, h1, h2, h3, h5⟩

/-- Specialization of `mainTheorem_mild` when $\partial_s f(\cdot, 0)$ is monotone and bounded
above on $\mathbb{R}$ (matching `main.tex`, line 558 and Section 4.2, Examples 2–3). -/
theorem mainTheorem_mild_of_monotone {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (_hf_mono : Monotone (fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0))
    (hf_bdd0 : BddAbove (Set.range fun x : ℝ ↦ derivWithin (f x) (Set.Icc 0 γ) 0))
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) :
    ∃ u : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u t ∈ LSet γ) ∧
      ContinuousOn u (Set.Ici 0) ∧
      (∀ t ≥ 0, u t = mildCoord b β c f φ u t) ∧
      (∀ u' : ℝ → lpSeq ∞,
        (∀ t ≥ 0, u' t ∈ LSet γ) →
        (∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u' s j) (volume.restrict (Set.Ici 0))) →
        (∀ t ≥ 0, u' t = mildCoord b β c f φ u' t) →
        ∀ t ≥ 0, u' t = u t) := by
  obtain ⟨L₀, hL₀⟩ := hf_bdd0
  obtain ⟨u, h1, h2, h3, _, h5⟩ := mainTheorem_mild hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc
    hfZero hρ hfγ ⟨L₀, fun x ↦ hL₀ ⟨x, rfl⟩⟩ hφ
  exact ⟨u, h1, h2, h3, h5⟩

/-! ### 3. Bridge Between Eq. (3.5) and the Nonlinear Cauchy Problem Eq. (1.1) -/

private lemma mildOp_eq_linearMild (b : ConvL1) (β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞)
    (u : ℝ → lpSeq ∞) (t : ℝ) :
    mildOp b β c f φ u t = linearMild ∞ b β φ (fun s ↦ nemytskii f c s (u s)) t := by
  rw [mildOp_def, linearMild_def]

/-- Forward differential bridge (`0 < \beta < 1`): any continuous trajectory $u$ on $[0, T]$ with
$u(0) = \varphi$, continuous Nemytskii forcing $s \mapsto N_c(f)(s, u(s))$ on $[0, T]$, and
coordinatewise Caputo derivative solving Eq. (1.1) on $(0, T)$ satisfies the
coordinatewise mild equation Eq. (3.5) on $[0, T]$. -/
theorem eq_mildCoord_of_coord_caputo (b : ConvL1) {β c γ M T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ} {φ : lpSeq ∞} {u : ℝ → lpSeq ∞}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : u 0 = φ)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u t ∈ LSet γ)
    (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (huC1 : ∀ n : ℤ, ContDiffOn ℝ 1 (fun t : ℝ ↦ u t n) (Set.Icc 0 T))
    (hN_cont : ContinuousOn (fun s : ℝ ↦ nemytskii f c s (u s)) (Set.Icc 0 T))
    (heq : ∀ t ∈ Set.Ioo 0 T, ∀ n : ℤ,
      caputoDeriv β 0 (fun s : ℝ ↦ u s n) t = (convOp ∞ b (u t)) n + f (n - c * t) (u t n)) :
    ∀ t ∈ Set.Icc 0 T, u t = mildCoord b β c f φ u t := by
  have hb_s : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 T, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M :=
    fun s hs j ↦ hf_bdd _ _ ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) j)
  have heq' : ∀ t ∈ Set.Ioo 0 T, ∀ n : ℤ,
      caputoDeriv β 0 (fun s : ℝ ↦ u s n) t =
        (convOp ∞ b (u t)) n + (nemytskii f c t (u t)) n := by
    intro t ht n
    rw [nemytskii_apply_of_le (hb_s t (Ioo_subset_Icc_self ht)) n]
    exact heq t ht n
  have hlin := eq_linearMild_infty_of_coord_caputo b hβ0 hβ1 hT hu hu0 huC1 hN_cont heq'
  intro t ht
  rw [hlin t ht, mildCoord_eq_mildOp b hβ0 hβ1.le c f φ u ht.1
    (fun s hs j ↦ hb_s s ⟨hs.1.le, hs.2.trans ht.2⟩ j)
    ((hN_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
      measurableSet_Ioc),
    mildOp_eq_linearMild]

/-- Classical ($\beta = 1$) forward differential bridge: any continuous trajectory $u$ on $[0, T]$
with $u(0) = \varphi$, continuous Nemytskii forcing on $[0, T]$, and coordinatewise time derivative
solving Eq. (1.1) on $(0, T)$ satisfies Eq. (3.5) on $[0, T]$. -/
theorem eq_mildCoord_one_of_coord_hasDerivAt (b : ConvL1) {c γ M T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ → ℝ} {φ : lpSeq ∞} {u : ℝ → lpSeq ∞}
    (hu : ContinuousOn u (Set.Icc 0 T)) (hu0 : u 0 = φ)
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u t ∈ LSet γ)
    (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hN_cont : ContinuousOn (fun s : ℝ ↦ nemytskii f c s (u s)) (Set.Icc 0 T))
    (heq : ∀ t ∈ Set.Ioo 0 T, ∀ n : ℤ,
      HasDerivAt (fun s : ℝ ↦ u s n) ((convOp ∞ b (u t)) n + f (n - c * t) (u t n)) t) :
    ∀ t ∈ Set.Icc 0 T, u t = mildCoord b 1 c f φ u t := by
  have hb_s : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 T, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M :=
    fun s hs j ↦ hf_bdd _ _ ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) j)
  have heq' : ∀ t ∈ Set.Ioo 0 T, ∀ n : ℤ,
      HasDerivAt (fun s : ℝ ↦ u s n) ((convOp ∞ b (u t)) n + (nemytskii f c t (u t)) n) t := by
    intro t ht n
    rw [nemytskii_apply_of_le (hb_s t (Ioo_subset_Icc_self ht)) n]
    exact heq t ht n
  have hlin := eq_linearMild_infty_one_of_coord_hasDerivAt b hT hu hu0 hN_cont heq'
  intro t ht
  rw [hlin t ht, mildCoord_eq_mildOp b zero_lt_one le_rfl c f φ u ht.1
    (fun s hs j ↦ hb_s s ⟨hs.1.le, hs.2.trans ht.2⟩ j)
    ((hN_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
      measurableSet_Ioc),
    mildOp_eq_linearMild]

/-- Converse differential bridge (`0 < \beta < 1`): if $u$ solves Eq. (3.5) on $[0, T]$,
remains in $\mathcal{L}_\gamma$, has continuous Nemytskii forcing on $[0, T]$, and is $C^1$ on
$[0, T]$, then $u(0) = \varphi$ and $u$ solves the nonlinear Caputo Cauchy problem Eq. (1.1) on
$(0, T)$. -/
theorem caputoDeriv_mildCoord_of_contDiffOn (b : ConvL1) {β c γ M T : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hT : 0 ≤ T) {f : ℝ → ℝ → ℝ} {φ : lpSeq ∞} {u : ℝ → lpSeq ∞}
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u t ∈ LSet γ)
    (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hN_cont : ContinuousOn (fun s : ℝ ↦ nemytskii f c s (u s)) (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc 0 T, u t = mildCoord b β c f φ u t)
    (huC1 : ContDiffOn ℝ 1 u (Set.Icc 0 T)) :
    u 0 = φ ∧
      ∀ t ∈ Set.Ioo 0 T, caputoDeriv β 0 u t = convOp ∞ b (u t) + nemytskii f c t (u t) := by
  have hb_s : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 T, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M :=
    fun s hs j ↦ hf_bdd _ _ ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) j)
  have hu_lin : EqOn u (linearMild ∞ b β φ (fun s ↦ nemytskii f c s (u s))) (Set.Icc 0 T) := by
    intro t ht
    rw [hu_eq t ht, mildCoord_eq_mildOp b hβ0 hβ1.le c f φ u ht.1
      (fun s hs j ↦ hb_s s ⟨hs.1.le, hs.2.trans ht.2⟩ j)
      ((hN_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
        measurableSet_Ioc),
      mildOp_eq_linearMild]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hu_lin ⟨le_rfl, hT⟩, linearMild_zero ∞ b hβ0 hβ1.le]
  · have huC1_lin : ContDiffOn ℝ 1 (linearMild ∞ b β φ (fun s ↦ nemytskii f c s (u s)))
        (Set.Icc 0 T) := huC1.congr hu_lin.symm
    have hcap_eq : caputoDeriv β 0 u t =
        caputoDeriv β 0 (linearMild ∞ b β φ (fun s ↦ nemytskii f c s (u s))) t := by
      rw [caputoDeriv_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
        riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun (E := lpSeq ∞) (measurableSet_Ioo (α := ℝ)) fun s hs ↦ ?_
      congr 1
      have hsub : s ∈ Set.Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have hev : u =ᶠ[𝓝 s] linearMild ∞ b β φ (fun r ↦ nemytskii f c r (u r)) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds hsub.1 hsub.2)
          fun r hr ↦ hu_lin ⟨hr.1.le, hr.2.le⟩
      rw [hev.deriv_eq]
    rw [hcap_eq, caputoDeriv_linearMild_of_contDiffOn ∞ b hβ0 hβ1 φ hN_cont huC1_lin ht,
      ← hu_lin (Ioo_subset_Icc_self ht)]

/-- Classical ($\beta = 1$) converse differential bridge: if $u$ solves Eq. (3.5) on $[0, T]$,
remains in $\mathcal{L}_\gamma$, and has continuous Nemytskii forcing on $[0, T]$, then
$u(0) = \varphi$ and $u$ solves Eq. (1.1) classically on $(0, T)$. -/
theorem hasDerivAt_mildCoord_one (b : ConvL1) {c γ M T : ℝ} (hT : 0 ≤ T)
    {f : ℝ → ℝ → ℝ} {φ : lpSeq ∞} {u : ℝ → lpSeq ∞}
    (hu_mem : ∀ t ∈ Set.Icc 0 T, u t ∈ LSet γ)
    (hf_bdd : ∀ x : ℝ, ∀ y ∈ Set.Icc 0 γ, |f x y| ≤ M)
    (hN_cont : ContinuousOn (fun s : ℝ ↦ nemytskii f c s (u s)) (Set.Icc 0 T))
    (hu_eq : ∀ t ∈ Set.Icc 0 T, u t = mildCoord b 1 c f φ u t) :
    u 0 = φ ∧
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt u (convOp ∞ b (u t) + nemytskii f c t (u t)) t := by
  have hb_s : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 T, ∀ j : ℤ, |f (j - c * s) (u s j)| ≤ M :=
    fun s hs j ↦ hf_bdd _ _ ((mem_LSet_iff γ (u s)).mp (hu_mem s hs) j)
  have hu_lin : EqOn u (linearMild ∞ b 1 φ (fun s ↦ nemytskii f c s (u s))) (Set.Icc 0 T) := by
    intro t ht
    rw [hu_eq t ht, mildCoord_eq_mildOp b zero_lt_one le_rfl c f φ u ht.1
      (fun s hs j ↦ hb_s s ⟨hs.1.le, hs.2.trans ht.2⟩ j)
      ((hN_cont.mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
        measurableSet_Ioc),
      mildOp_eq_linearMild]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hu_lin ⟨le_rfl, hT⟩, linearMild_zero ∞ b zero_lt_one le_rfl]
  · have hd := hasDerivAt_linearMild_one ∞ b φ hN_cont ht
    rw [← hu_lin (Ioo_subset_Icc_self ht)] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun r hr ↦ hu_lin ⟨hr.1.le, hr.2.le⟩)

/-! ### 4. Comparison Principles (Corollaries 3.4 and 3.5) -/

private lemma lowerIter_le_of_initial_le {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ ψ : lpSeq ∞} (hφ : φ ∈ LSet γ) (hψ : ψ ∈ LSet γ) (hφψ : ∀ n : ℤ, φ n ≤ ψ n) :
    ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      lowerIter b ρ β c f φ k t n ≤ lowerIter b ρ β c f ψ k t n := by
  intro k
  induction k with
  | zero => intro t _ n; simp
  | succ k ih =>
    intro t ht n
    rw [lowerIter_succ, lowerIter_succ]
    have hk1 : ∀ s ≥ 0, lowerIter b ρ β c f φ k s ∈ LSet γ := fun _ hs ↦
      lowerIter_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs
    have hk2 : ∀ s ≥ 0, lowerIter b ρ β c f ψ k s ∈ LSet γ := fun _ hs ↦
      lowerIter_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hψ k hs
    have hm1 : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ lowerIter b ρ β c f φ k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hφ k)).aestronglyMeasurable measurableSet_Ici
    have hm2 : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ lowerIter b ρ β c f ψ k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hψ k)).aestronglyMeasurable measurableSet_Ici
    have hstep := shiftedMildCoord_mono (c := c) hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ
      hfγ φ hk1 hk2 hm1 hm2 ih ht n
    refine hstep.trans ?_
    have hb_nn : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ,
        |shiftedNonlin ρ f (j - c * s) (lowerIter b ρ β c f ψ k s j)| ≤ ρ * γ := fun s hs j ↦ by
      rw [abs_of_nonneg (shiftedNonlin_nonneg hγ (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        ((mem_LSet_iff γ _).mp (hk2 s hs.1.le) j))]
      exact shiftedNonlin_le_const hγ (hfC1 _) (hfConc _) (hρ _) (hfγ _)
        ((mem_LSet_iff γ _).mp (hk2 s hs.1.le) j)
    rw [shiftedMildCoord_apply b ρ hβ0 hβ1 c f φ _ ht hb_nn n,
      shiftedMildCoord_apply b ρ hβ0 hβ1 c f ψ _ ht hb_nn n]
    have hsub_nonneg : ∀ m : ℤ, 0 ≤ (ψ - φ) m := fun m ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply]; exact sub_nonneg.mpr (hφψ m)
    have hconv := convOp_nonneg ∞
      (ofConv_resolventKernel_sub_nonneg (markovSemigroup_kernel_spec hb) ρ hβ0 hβ1 ht)
      hsub_nonneg n
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply] at hconv
    linarith

/-- Corollary 3.4 (`main.tex`, lines 574–576): comparison principle for solutions with ordered
initial data. If $\varphi, \psi \in \mathcal{L}_\gamma$ satisfy $\varphi(n) \le \psi(n)$ for all
$n \in \mathbb{Z}$, then the corresponding solutions $u_1, u_2 \in C([0, \infty),
\mathcal{L}_\gamma)$ of Eq. (3.5) satisfy $u_1(t, n) \le u_2(t, n)$ for all $t \ge 0$ and
$n \in \mathbb{Z}$. -/
theorem corollary_comparison_initial {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    {φ ψ : lpSeq ∞} (hφ : φ ∈ LSet γ) (hψ : ψ ∈ LSet γ) (hφψ : ∀ n : ℤ, φ n ≤ ψ n)
    {u₁ u₂ : ℝ → lpSeq ∞}
    (hu₁_mem : ∀ t ≥ 0, u₁ t ∈ LSet γ) (hu₂_mem : ∀ t ≥ 0, u₂ t ∈ LSet γ)
    (hu₁_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u₁ s j) (volume.restrict (Set.Ici 0)))
    (hu₂_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ u₂ s j) (volume.restrict (Set.Ici 0)))
    (hu₁_eq : ∀ t ≥ 0, u₁ t = mildCoord b β c f φ u₁ t)
    (hu₂_eq : ∀ t ≥ 0, u₂ t = mildCoord b β c f ψ u₂ t) :
    ∀ t ≥ 0, ∀ n : ℤ, u₁ t n ≤ u₂ t n := by
  obtain ⟨v₁, _, _, _, hv₁_lim, hv₁_uniq⟩ :=
    mainTheorem_mild (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hLip0 hφ
  obtain ⟨v₂, _, _, _, hv₂_lim, hv₂_uniq⟩ :=
    mainTheorem_mild (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hLip0 hψ
  intro t ht n
  have h1 : u₁ t = lowerLimit b ρ β c f φ t := by
    rw [hv₁_uniq u₁ hu₁_mem hu₁_meas hu₁_eq t ht, (hv₁_lim t ht).1]
  have h2 : u₂ t = lowerLimit b ρ β c f ψ t := by
    rw [hv₂_uniq u₂ hu₂_mem hu₂_meas hu₂_eq t ht, (hv₂_lim t ht).1]
  rw [h1, h2]
  exact le_of_tendsto_of_tendsto
    (tendsto_lowerIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n)
    (tendsto_lowerIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hψ ht n)
    (Eventually.of_forall fun k ↦
      lowerIter_le_of_initial_le hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ hψ hφψ
        k t ht n)

private def shiftOrbit (b : ConvL1) (ρ β c : ℝ) (f : ℝ → ℝ → ℝ) (φ : lpSeq ∞)
    (u : ℝ → lpSeq ∞) : ℕ → ℝ → lpSeq ∞
  | 0 => u
  | k + 1 => shiftedMildCoord b ρ β c f φ (shiftOrbit b ρ β c f φ u k)

private lemma shiftOrbit_mem_LSet {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {u : ℝ → lpSeq ∞}
    (hu_mem : ∀ t ≥ 0, u t ∈ LSet γ) (hu_cont : ContinuousOn u (Set.Ici 0)) :
    ∀ k : ℕ, (∀ t ≥ 0, shiftOrbit b ρ β c f φ u k t ∈ LSet γ) ∧
      ContinuousOn (shiftOrbit b ρ β c f φ u k) (Set.Ici 0) := by
  intro k
  induction k with
  | zero => exact ⟨hu_mem, hu_cont⟩
  | succ k ih =>
    have hm : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftOrbit b ρ β c f φ u k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn ih.2).aestronglyMeasurable
        measurableSet_Ici
    exact ⟨fun _ ht ↦ shiftedMildCoord_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1
        hfConc hfZero hρ hfγ hφ ih.1 hm ht,
      continuousOn_shiftedMildCoord_of_mem_LSet b ρ hβ0 hβ1 c f φ _ ih.1
        (abs_f_le_two_mul_of_hyp hγ hρ0.le hfC1 hfConc hfZero hρ hfγ) hm
        (aestronglyMeasurable_nemytskiiCoord hf_meas c hm)⟩

private lemma shiftOrbit_le_of_le_self {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {v : ℝ → lpSeq ∞}
    (hv_mem : ∀ t ≥ 0, v t ∈ LSet γ) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_sub : ∀ t ≥ 0, ∀ n : ℤ, v t n ≤ (shiftedMildCoord b ρ β c f φ v t) n) :
    ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      shiftOrbit b ρ β c f φ v k t n ≤ shiftOrbit b ρ β c f φ v (k + 1) t n := by
  intro k
  induction k with
  | zero => exact hv_sub
  | succ k ih =>
    intro t ht n
    have hk := shiftOrbit_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
      hfγ hφ hv_mem hv_cont k
    have hk1 := shiftOrbit_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
      hfγ hφ hv_mem hv_cont (k + 1)
    have hm : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftOrbit b ρ β c f φ v k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn hk.2).aestronglyMeasurable
        measurableSet_Ici
    have hm1 : ∀ j : ℤ, AEStronglyMeasurable
        (fun s : ℝ ↦ shiftOrbit b ρ β c f φ v (k + 1) s j) (volume.restrict (Set.Ici 0)) :=
      fun j ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        hk1.2).aestronglyMeasurable measurableSet_Ici
    exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ
      φ hk.1 hk1.1 hm hm1 ih ht n

private lemma shiftOrbit_ge_of_ge_self {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {w : ℝ → lpSeq ∞}
    (hw_mem : ∀ t ≥ 0, w t ∈ LSet γ) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hw_sup : ∀ t ≥ 0, ∀ n : ℤ, (shiftedMildCoord b ρ β c f φ w t) n ≤ w t n) :
    ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      shiftOrbit b ρ β c f φ w (k + 1) t n ≤ shiftOrbit b ρ β c f φ w k t n := by
  intro k
  induction k with
  | zero => exact hw_sup
  | succ k ih =>
    intro t ht n
    have hk := shiftOrbit_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
      hfγ hφ hw_mem hw_cont k
    have hk1 := shiftOrbit_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
      hfγ hφ hw_mem hw_cont (k + 1)
    have hm : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftOrbit b ρ β c f φ w k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn hk.2).aestronglyMeasurable
        measurableSet_Ici
    have hm1 : ∀ j : ℤ, AEStronglyMeasurable
        (fun s : ℝ ↦ shiftOrbit b ρ β c f φ w (k + 1) s j) (volume.restrict (Set.Ici 0)) :=
      fun j ↦ ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        hk1.2).aestronglyMeasurable measurableSet_Ici
    exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ
      φ hk1.1 hk.1 hm1 hm ih ht n

private lemma lowerIter_le_shiftOrbit {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {v : ℝ → lpSeq ∞}
    (hv_mem : ∀ t ≥ 0, v t ∈ LSet γ) (hv_cont : ContinuousOn v (Set.Ici 0)) :
    ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      lowerIter b ρ β c f φ k t n ≤ shiftOrbit b ρ β c f φ v k t n := by
  intro k
  induction k with
  | zero =>
    intro t ht n
    rw [lowerIter_zero]
    exact ((mem_LSet_iff γ (v t)).mp (hv_mem t ht) n).1
  | succ k ih =>
    intro t ht n
    rw [lowerIter_succ]
    have hk1 : ∀ s ≥ 0, lowerIter b ρ β c f φ k s ∈ LSet γ := fun _ hs ↦
      lowerIter_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs
    have hk2 := shiftOrbit_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
      hfγ hφ hv_mem hv_cont k
    have hm1 : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ lowerIter b ρ β c f φ k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        (lowerIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hφ k)).aestronglyMeasurable measurableSet_Ici
    have hm2 : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftOrbit b ρ β c f φ v k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn hk2.2).aestronglyMeasurable
        measurableSet_Ici
    exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ
      φ hk1 hk2.1 hm1 hm2 ih ht n

private lemma shiftOrbit_le_upperIter {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {w : ℝ → lpSeq ∞}
    (hw_mem : ∀ t ≥ 0, w t ∈ LSet γ) (hw_cont : ContinuousOn w (Set.Ici 0)) :
    ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      shiftOrbit b ρ β c f φ w k t n ≤ upperIter b ρ β c γ f φ k t n := by
  intro k
  induction k with
  | zero =>
    intro t ht n
    dsimp only [shiftOrbit]
    rw [upperIter_zero]
    have hw_le := ((mem_LSet_iff γ (w t)).mp (hw_mem t ht) n).2
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpConstOne_apply, mul_one] using hw_le
  | succ k ih =>
    intro t ht n
    rw [upperIter_succ]
    have hk1 := shiftOrbit_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
      hfγ hφ hw_mem hw_cont k
    have hk2 : ∀ s ≥ 0, upperIter b ρ β c γ f φ k s ∈ LSet γ := fun _ hs ↦
      upperIter_mem_LSet (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ k hs
    have hm1 : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ shiftOrbit b ρ β c f φ w k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn hk1.2).aestronglyMeasurable
        measurableSet_Ici
    have hm2 : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ upperIter b ρ β c γ f φ k s j)
        (volume.restrict (Set.Ici 0)) := fun j ↦
      ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
        (upperIter_continuousOn hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hφ k)).aestronglyMeasurable measurableSet_Ici
    exact shiftedMildCoord_mono hb hβ0 hβ1 hγ hρ0.le hf_meas hfC1 hfConc hfZero hρ hfγ
      φ hk1.1 hk2 hm1 hm2 ih ht n

/-- Single-initial-datum sub- and supersolution sandwich: if
$v, w \in C([0, \infty), \mathcal{L}_\gamma)$ satisfy $v \le \mathcal{K}_{\beta, \varphi} v$ and
$\mathcal{K}_{\beta, \varphi} w \le w$ on $[0, \infty)$ for $\varphi \in \mathcal{L}_\gamma$, then
$v(t, n) \le u(t, n) \le w(t, n)$ for the unique mild solution $u$ with initial datum $\varphi$. -/
theorem corollary_comparison_sub_super_same_initial {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    {φ : lpSeq ∞} (hφ : φ ∈ LSet γ) {v w : ℝ → lpSeq ∞}
    (hv_mem : ∀ t ≥ 0, v t ∈ LSet γ) (hw_mem : ∀ t ≥ 0, w t ∈ LSet γ)
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hv_sub : ∀ t ≥ 0, ∀ n : ℤ, v t n ≤ (shiftedMildCoord b ρ β c f φ v t) n)
    (hw_sup : ∀ t ≥ 0, ∀ n : ℤ, (shiftedMildCoord b ρ β c f φ w t) n ≤ w t n) :
    ∀ t ≥ 0, ∀ n : ℤ,
      v t n ≤ lowerLimit b ρ β c f φ t n ∧ upperLimit b ρ β c γ f φ t n ≤ w t n := by
  have hv_mono : ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      v t n ≤ shiftOrbit b ρ β c f φ v k t n := by
    intro k
    induction k with
    | zero => intro t _ n; exact le_rfl
    | succ k ih =>
      intro t ht n
      exact (ih t ht n).trans
        (shiftOrbit_le_of_le_self hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
          hv_mem hv_cont hv_sub k t ht n)
  have hw_anti : ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      shiftOrbit b ρ β c f φ w k t n ≤ w t n := by
    intro k
    induction k with
    | zero => intro t _ n; exact le_rfl
    | succ k ih =>
      intro t ht n
      exact (shiftOrbit_ge_of_ge_self hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
        hw_mem hw_cont hw_sup k t ht n).trans (ih t ht n)
  intro t ht n
  have hlim_eq := lowerLimit_eq_upperLimit (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ
    hfγ hLip0 hφ ht
  refine ⟨?_, ?_⟩
  · rw [hlim_eq]
    exact ge_of_tendsto'
      (tendsto_upperIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n)
      fun k ↦ (hv_mono k t ht n).trans
        (shiftOrbit_le_upperIter hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
          hv_mem hv_cont k t ht n)
  · rw [← hlim_eq]
    exact le_of_tendsto'
      (tendsto_lowerIter_apply hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ ht n)
      fun k ↦ (lowerIter_le_shiftOrbit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hφ
        hw_mem hw_cont k t ht n).trans (hw_anti k t ht n)

/-- Corollary 3.5 (`main.tex`, lines 600–630): comparison principle for sub- and supersolutions
with ordered initial values. If $v, w \in C([0, \infty), \mathcal{L}_\gamma)$ satisfy
$v \le \mathcal{K}_{\beta, v(0)} v$ and $\mathcal{K}_{\beta, w(0)} w \le w$ on $[0, \infty)$ with
$v(0, n) \le w(0, n)$ for all $n \in \mathbb{Z}$, then $v(t, n) \le w(t, n)$ for all $t \ge 0$
and $n \in \mathbb{Z}$. -/
theorem corollary_comparison_sub_super {b : ConvL1}
    (hb : IsMarkovSemigroup Measure.count (convLpOneSemigroup b)) {ρ β c γ : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) (hγ : 0 < γ) (hρ0 : 0 < ρ) {f : ℝ → ℝ → ℝ}
    (hf_meas : Measurable (Function.uncurry f))
    (hfC1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f x) (Set.Icc 0 γ))
    (hfConc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 γ) (f x)) (hfZero : ∀ x : ℝ, f x 0 = 0)
    (hρ : ∀ x : ℝ, 0 ≤ ρ + derivWithin (f x) (Set.Icc 0 γ) γ) (hfγ : ∀ x : ℝ, f x γ ≤ 0)
    (hLip0 : ∃ L₀ : ℝ, ∀ x : ℝ, derivWithin (f x) (Set.Icc 0 γ) 0 ≤ L₀)
    {v w : ℝ → lpSeq ∞}
    (hv_mem : ∀ t ≥ 0, v t ∈ LSet γ) (hw_mem : ∀ t ≥ 0, w t ∈ LSet γ)
    (hv_cont : ContinuousOn v (Set.Ici 0)) (hw_cont : ContinuousOn w (Set.Ici 0))
    (hv_sub : ∀ t ≥ 0, ∀ n : ℤ, v t n ≤ (shiftedMildCoord b ρ β c f (v 0) v t) n)
    (hw_sup : ∀ t ≥ 0, ∀ n : ℤ, (shiftedMildCoord b ρ β c f (w 0) w t) n ≤ w t n)
    (hvw0 : ∀ n : ℤ, v 0 n ≤ w 0 n) :
    ∀ t ≥ 0, ∀ n : ℤ, v t n ≤ w t n := by
  have hv0_mem : v 0 ∈ LSet γ := hv_mem 0 le_rfl
  have hw0_mem : w 0 ∈ LSet γ := hw_mem 0 le_rfl
  obtain ⟨vstar, hvstar_mem, hvstar_cont, hvstar_mild, hvstar_lim, _⟩ :=
    mainTheorem_mild (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hLip0 hv0_mem
  obtain ⟨wstar, hwstar_mem, hwstar_cont, hwstar_mild, hwstar_lim, _⟩ :=
    mainTheorem_mild (c := c) hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hLip0 hw0_mem
  have hvstar_meas : ∀ j : ℤ,
      AEStronglyMeasurable (fun s : ℝ ↦ vstar s j) (volume.restrict (Set.Ici 0)) := fun j ↦
    ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
      hvstar_cont).aestronglyMeasurable measurableSet_Ici
  have hwstar_meas : ∀ j : ℤ,
      AEStronglyMeasurable (fun s : ℝ ↦ wstar s j) (volume.restrict (Set.Ici 0)) := fun j ↦
    ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
      hwstar_cont).aestronglyMeasurable measurableSet_Ici
  have hcomp := corollary_comparison_initial hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
    hLip0 hv0_mem hw0_mem hvw0 hvstar_mem hwstar_mem hvstar_meas hwstar_meas hvstar_mild hwstar_mild
  have hv_le := corollary_comparison_sub_super_same_initial hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc
    hfZero hρ hfγ hLip0 hv0_mem hv_mem
    (fun s hs ↦ upperLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hv0_mem hs)
    hv_cont
    (continuousOn_upperLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hv0_mem)
    hv_sub
    (fun s hs m ↦
      (congrArg (fun x : lpSeq ∞ ↦ x m)
        (upperLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hv0_mem hs)).ge)
  have hw_le := corollary_comparison_sub_super_same_initial hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc
    hfZero hρ hfγ hLip0 hw0_mem
    (fun s hs ↦ lowerLimit_mem_LSet hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hw0_mem hs)
    hw_mem
    (continuousOn_lowerLimit hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ hw0_mem)
    hw_cont
    (fun s hs m ↦
      (congrArg (fun x : lpSeq ∞ ↦ x m)
        (lowerLimit_eq_shiftedMildCoord hb hβ0 hβ1 hγ hρ0 hf_meas hfC1 hfConc hfZero hρ hfγ
          hw0_mem hs)).le)
    hw_sup
  intro t ht n
  have h1 : v t n ≤ vstar t n := by
    rw [(hvstar_lim t ht).1]
    exact (hv_le t ht n).1
  have h3 : wstar t n ≤ w t n := by
    rw [(hwstar_lim t ht).2]
    exact (hw_le t ht n).2
  exact (h1.trans (hcomp t ht n)).trans h3

end Papers.arxiv_2207_14110
