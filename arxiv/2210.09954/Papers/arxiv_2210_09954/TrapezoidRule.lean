module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Mitchell, Abbie Natkin, Paige
   Robertson, Marika Sullivan, Xuechen Yu, Chenxin Zhu, "Decomposition and conformal mapping
   techniques for the quadrature of nearly singular integrals", arXiv:2210.09954,
   https://arxiv.org/abs/2210.09954, DOI: https://doi.org/10.1007/s10543-023-00984-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.TrapezoidalQuadrature
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Geometric Convergence of the Periodic Trapezoidal Rule

Formalization in Lean with standard Lean axioms of Theorem 1 in Section 2 and the centered
periodic trapezoidal rule in Section 3.2 of William
Mitchell, Abbie Natkin, Paige Robertson, Marika Sullivan, Xuechen Yu, and Chenxin Zhu,
*Decomposition and conformal mapping techniques for the quadrature of nearly singular integrals*
(`arXiv:2210.09954`).

## Main declarations

* `Papers.arxiv_2210_09954.openHorizontalStrip`: open horizontal strip
  $\{z : |\mathrm{Im}\,z| < \lambda\}$.
* `Papers.arxiv_2210_09954.periodicTrapezoidNode`, `Papers.arxiv_2210_09954.periodicTrapezoid`,
  `Papers.arxiv_2210_09954.periodicTrapezoid_eq_sum_Icc`: $n$-point periodic trapezoidal rule on
  $[0, 2\pi]$.
* `Papers.arxiv_2210_09954.periodicTrapezoidCenteredNode`,
  `Papers.arxiv_2210_09954.periodicTrapezoidCentered`: $n$-point periodic trapezoidal rule on
  $[-\pi, \pi]$.
* `Papers.arxiv_2210_09954.norm_integral_sub_periodicTrapezoid_le_of_le`,
  `Papers.arxiv_2210_09954.norm_integral_sub_periodicTrapezoid_le`,
  `Papers.arxiv_2210_09954.norm_integral_neg_pi_pi_sub_periodicTrapezoidCentered_le`:
  geometric convergence bound $4\pi M / (e^{\lambda n} - 1)$ on open horizontal strips.
* `Papers.arxiv_2210_09954.norm_integral_sub_periodicTrapezoid_inv_three_sub_cos_le`:
  concrete analytic benchmark on $(3 - \cos z)^{-1}$.

## Source correspondence

`template.tex`:
* Section 2 (`\label{sec:thms}`, Theorem 1 `\label{thm:trap}`, lines 75–90) & Section 3.2
  (lines 164–166): `openHorizontalStrip`, `periodicTrapezoidNode`, `periodicTrapezoid`,
  `periodicTrapezoid_eq_sum_Icc`, `periodicTrapezoidCenteredNode`, `periodicTrapezoidCentered`,
  `norm_integral_sub_periodicTrapezoid_le_of_le`, `norm_integral_sub_periodicTrapezoid_le`,
  `norm_integral_neg_pi_pi_sub_periodicTrapezoidCentered_le`.

## Formalization Notes

None in Theorem 1.
-/

public section

open scoped Topology

namespace Papers.arxiv_2210_09954

/-- The open horizontal strip $\{z \in \mathbb{C} : |\mathrm{Im}\,z| < \lambda\}$ of half-width
`lam` around the real axis in the complex plane. -/
def openHorizontalStrip (lam : ℝ) : Set ℂ :=
  {z : ℂ | |z.im| < lam}

/-- Explicit set-builder formula for `openHorizontalStrip`. -/
theorem openHorizontalStrip_def (lam : ℝ) :
    openHorizontalStrip lam = {z : ℂ | |z.im| < lam} := by rfl

@[simp, grind =]
theorem mem_openHorizontalStrip_iff {lam : ℝ} {z : ℂ} :
    z ∈ openHorizontalStrip lam ↔ |z.im| < lam := by rfl

/-- For every `lam : ℝ`, `openHorizontalStrip lam` is an open subset of `ℂ`. -/
theorem isOpen_openHorizontalStrip (lam : ℝ) : IsOpen (openHorizontalStrip lam) :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

/-- For `0 < lam`, every real point `(x : ℂ)` lies in `openHorizontalStrip lam`. -/
theorem ofReal_mem_openHorizontalStrip {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (x : ℂ) ∈ openHorizontalStrip lam := by
  simpa using hlam

/-- The `j`-th equispaced periodic trapezoidal quadrature node $2\pi (j + 1) / n \in (0, 2\pi]$. -/
noncomputable def periodicTrapezoidNode (n : ℕ) (j : Fin n) : ℝ :=
  2 * Real.pi * ((j : ℝ) + 1) / (n : ℝ)

/-- Explicit formula for `periodicTrapezoidNode`. -/
theorem periodicTrapezoidNode_def (n : ℕ) (j : Fin n) :
    periodicTrapezoidNode n j = 2 * Real.pi * ((j : ℝ) + 1) / (n : ℝ) := by rfl

/-- The $n$-point periodic trapezoidal quadrature approximation
$(2\pi / n) \sum_{j=0}^{n-1} f(2\pi (j + 1) / n)$ to $\int_0^{2\pi} f(x)\,dx$. -/
noncomputable def periodicTrapezoid (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((2 * Real.pi : ℂ) / (n : ℂ)) * ∑ j : Fin n, f (periodicTrapezoidNode n j : ℂ)

/-- Explicit finite-sum formula for `periodicTrapezoid`. -/
theorem periodicTrapezoid_def (f : ℂ → ℂ) (n : ℕ) :
    periodicTrapezoid f n =
      ((2 * Real.pi : ℂ) / (n : ℂ)) * ∑ j : Fin n, f (periodicTrapezoidNode n j : ℂ) := by rfl

@[simp, grind =]
theorem periodicTrapezoid_zero_right (f : ℂ → ℂ) : periodicTrapezoid f 0 = 0 := by
  simp [periodicTrapezoid_def]

/-- Identification of `periodicTrapezoid` with the `1`-indexed sum
$(2\pi / n) \sum_{j=1}^n f(2\pi j / n)$ over `Finset.Icc 1 n`. -/
theorem periodicTrapezoid_eq_sum_Icc (f : ℂ → ℂ) (n : ℕ) :
    periodicTrapezoid f n =
      ((2 * Real.pi : ℂ) / (n : ℂ)) *
        ∑ j ∈ Finset.Icc 1 n, f ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
  rw [periodicTrapezoid_def]
  congr 1
  refine Finset.sum_bij (fun (j : Fin n) _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_Icc] at hk
    refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    simp only
    omega
  · intro j _
    rw [periodicTrapezoidNode_def, Nat.cast_add, Nat.cast_one]

/-- The `j`-th centered periodic trapezoidal quadrature node
$-\pi + 2\pi (j + 1) / n \in (-\pi, \pi]$. -/
noncomputable def periodicTrapezoidCenteredNode (n : ℕ) (j : Fin n) : ℝ :=
  -Real.pi + 2 * Real.pi * ((j : ℝ) + 1) / (n : ℝ)

/-- Explicit formula for `periodicTrapezoidCenteredNode`. -/
theorem periodicTrapezoidCenteredNode_def (n : ℕ) (j : Fin n) :
    periodicTrapezoidCenteredNode n j =
      -Real.pi + 2 * Real.pi * ((j : ℝ) + 1) / (n : ℝ) := by rfl

@[simp, grind =]
theorem periodicTrapezoidCenteredNode_eq_sub_pi (n : ℕ) (j : Fin n) :
    periodicTrapezoidCenteredNode n j = periodicTrapezoidNode n j - Real.pi := by
  rw [periodicTrapezoidCenteredNode_def, periodicTrapezoidNode_def]; ring

/-- The $n$-point centered periodic trapezoidal quadrature approximation
$(2\pi / n) \sum_{j=0}^{n-1} f(-\pi + 2\pi (j + 1) / n)$ to $\int_{-\pi}^\pi f(x)\,dx$. -/
noncomputable def periodicTrapezoidCentered (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ((2 * Real.pi : ℂ) / (n : ℂ)) * ∑ j : Fin n, f (periodicTrapezoidCenteredNode n j : ℂ)

/-- Explicit finite-sum formula for `periodicTrapezoidCentered`. -/
theorem periodicTrapezoidCentered_def (f : ℂ → ℂ) (n : ℕ) :
    periodicTrapezoidCentered f n =
      ((2 * Real.pi : ℂ) / (n : ℂ)) * ∑ j : Fin n, f (periodicTrapezoidCenteredNode n j : ℂ) := by
  rfl

@[simp, grind =]
theorem periodicTrapezoidCentered_zero_right (f : ℂ → ℂ) :
    periodicTrapezoidCentered f 0 = 0 := by
  simp [periodicTrapezoidCentered_def]

/-- Shifting by $-\pi$ identifies `periodicTrapezoidCentered f n` with
`periodicTrapezoid (fun z ↦ f (z - Real.pi)) n`. -/
theorem periodicTrapezoidCentered_eq_periodicTrapezoid (f : ℂ → ℂ) (n : ℕ) :
    periodicTrapezoidCentered f n = periodicTrapezoid (fun z ↦ f (z - Real.pi)) n := by
  rw [periodicTrapezoidCentered_def, periodicTrapezoid_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [periodicTrapezoidCenteredNode_eq_sub_pi, Complex.ofReal_sub]

/-- Change of variables $x \mapsto x - \pi$ identifying $\int_{-\pi}^\pi f(x)\,dx$ with
$\int_0^{2\pi} f(x - \pi)\,dx$. -/
theorem integral_neg_pi_pi_eq_integral_zero_two_pi_sub (f : ℂ → ℂ) :
    (∫ x in (-Real.pi)..Real.pi, f x) = ∫ x in (0 : ℝ)..(2 * Real.pi), f (x - Real.pi) := by
  have hsub := intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ f (t : ℂ)) Real.pi
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have h1 : (0 : ℝ) - Real.pi = -Real.pi := by ring
  have h2 : 2 * Real.pi - Real.pi = Real.pi := by ring
  rw [h1, h2] at hsub
  simpa [Complex.ofReal_sub] using hsub.symm

/-- Periodicity invariance $\int_{-\pi}^\pi f(x)\,dx = \int_0^{2\pi} f(x)\,dx$ for any
$2\pi$-periodic function $f : \mathbb{C} \to \mathbb{C}$. -/
theorem integral_neg_pi_pi_eq_integral_zero_two_pi {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z) :
    (∫ x in (-Real.pi)..Real.pi, f x) = ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
  have hperR : Function.Periodic (fun x : ℝ ↦ f (x : ℂ)) (2 * Real.pi) := fun x ↦ by
    simpa [Complex.ofReal_add] using hper (x : ℂ)
  have h := hperR.intervalIntegral_add_eq (-Real.pi) 0
  have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [h1, zero_add] at h
  exact h

private lemma periodic_two_pi_int_mul {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z) (z : ℂ) (k : ℤ) :
    f (z + (k : ℂ) * (2 * Real.pi)) = f z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hstep : z + (((m : ℤ) + 1 : ℤ) : ℂ) * (2 * Real.pi) =
        (z + ((m : ℤ) : ℂ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
    rw [hstep, hper, ih]
  | pred m ih =>
    rw [← ih, ← hper (z + (((-(m : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi)))]
    congr 1; push_cast; ring

private lemma apply_eq_of_exp_I_mul_eq {f : ℂ → ℂ}
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z) {z₁ z₂ : ℂ}
    (hexp : Complex.exp (Complex.I * z₁) = Complex.exp (Complex.I * z₂)) :
    f z₁ = f z₂ := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hz : z₁ = z₂ + (k : ℂ) * (2 * Real.pi) := mul_left_cancel₀ Complex.I_ne_zero <| by
    rw [hk]; ring
  rw [hz, periodic_two_pi_int_mul hper]

private lemma neg_I_mul_log_im (w : ℂ) :
    (-Complex.I * Complex.log w).im = -Real.log ‖w‖ := by
  simp [Complex.mul_im, Complex.log_re]

private lemma neg_I_mul_log_mem_strip {lam : ℝ} {w : ℂ}
    (h₁ : Real.exp (-lam) < ‖w‖) (h₂ : ‖w‖ < Real.exp lam) :
    -Complex.I * Complex.log w ∈ openHorizontalStrip lam := by
  have hw_pos : 0 < ‖w‖ := (Real.exp_pos _).trans h₁
  rw [mem_openHorizontalStrip_iff, neg_I_mul_log_im, abs_neg, abs_lt]
  exact ⟨(Real.lt_log_iff_exp_lt hw_pos).mpr h₁, (Real.log_lt_iff_lt_exp hw_pos).mpr h₂⟩

private lemma differentiableOn_annulus_lift {f : ℂ → ℂ} {lam : ℝ}
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf : DifferentiableOn ℂ f (openHorizontalStrip lam)) :
    DifferentiableOn ℂ (fun w ↦ f (-Complex.I * Complex.log w))
      {w : ℂ | Real.exp (-lam) < ‖w‖ ∧ ‖w‖ < Real.exp lam} := by
  intro w ⟨hw₁, hw₂⟩
  have hw_pos : 0 < ‖w‖ := (Real.exp_pos _).trans hw₁
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  by_cases hw_slit : w ∈ Complex.slitPlane
  · have hmem : -Complex.I * Complex.log w ∈ openHorizontalStrip lam :=
      neg_I_mul_log_mem_strip hw₁ hw₂
    have hdf : DifferentiableAt ℂ f (-Complex.I * Complex.log w) :=
      (hf _ hmem).differentiableAt ((isOpen_openHorizontalStrip lam).mem_nhds hmem)
    exact (hdf.comp w
      ((Complex.differentiableAt_log hw_slit).const_mul (-Complex.I))).differentiableWithinAt
  · have hw_re_neg : w.re < 0 := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hw_slit
      rcases eq_or_lt_of_le hw_slit.1 with hre0 | hlt
      · exact absurd (Complex.ext hre0 hw_slit.2) hw_ne
      · exact hlt
    have hneg_slit : -w ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hw_re_neg]))
    have hmem_neg : -Complex.I * Complex.log (-w) + Real.pi ∈ openHorizontalStrip lam := by
      have hstrip := mem_openHorizontalStrip_iff.mp (neg_I_mul_log_mem_strip hw₁ hw₂)
      rw [neg_I_mul_log_im, abs_neg] at hstrip
      rw [mem_openHorizontalStrip_iff]
      have him : (-Complex.I * Complex.log (-w) + Real.pi).im = -Real.log ‖w‖ := by
        simp [Complex.add_im, Complex.mul_im, Complex.log_re]
      rwa [him, abs_neg]
    have hdf : DifferentiableAt ℂ f (-Complex.I * Complex.log (-w) + Real.pi) :=
      (hf _ hmem_neg).differentiableAt ((isOpen_openHorizontalStrip lam).mem_nhds hmem_neg)
    have hd_alt : DifferentiableAt ℂ (fun u ↦ f (-Complex.I * Complex.log (-u) + Real.pi)) w := by
      have hd_inner : DifferentiableAt ℂ (fun u ↦ -Complex.I * Complex.log (-u) + Real.pi) w :=
        (((Complex.differentiableAt_log hneg_slit).comp w differentiableAt_id.neg).const_mul
          (-Complex.I)).add_const (Real.pi : ℂ)
      exact hdf.comp w hd_inner
    have hev : (fun u ↦ f (-Complex.I * Complex.log u)) =ᶠ[𝓝 w]
        (fun u ↦ f (-Complex.I * Complex.log (-u) + Real.pi)) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hw_re_neg]
        with u hu_neg
      have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_neg
      refine apply_eq_of_exp_I_mul_eq hper ?_
      have h1 : Complex.I * (-Complex.I * Complex.log u) = Complex.log u := by
        rw [← mul_assoc]; simp
      have h2 : Complex.I * (-Complex.I * Complex.log (-u) + Real.pi) =
          Complex.log (-u) + Real.pi * Complex.I := by
        rw [mul_add, ← mul_assoc]; simp [mul_comm]
      rw [h1, h2, Complex.exp_log hu_ne, Complex.exp_add,
        Complex.exp_log (neg_ne_zero.mpr hu_ne), Complex.exp_pi_mul_I]
      ring
    exact (hd_alt.congr_of_eventuallyEq hev).differentiableWithinAt

private lemma norm_integral_sub_periodicTrapezoid_le_of_lt_strip
    {f : ℂ → ℂ} {lam b M : ℝ} (hb_pos : 0 < b) (hb_lam : b < lam)
    (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf : DifferentiableOn ℂ f (openHorizontalStrip lam))
    (hM : ∀ z ∈ openHorizontalStrip lam, ‖f z‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (0 : ℝ)..(2 * Real.pi), f x) - periodicTrapezoid f n‖ ≤
      4 * Real.pi * M / (Real.exp (b * (n : ℝ)) - 1) := by
  let g : ℂ → ℂ := fun w ↦ f (-Complex.I * Complex.log w)
  let h : ℂ → ℂ := fun w ↦ (w - 0) ^ (-1 : ℤ) • g w
  have hg_exp : ∀ z : ℂ, g (Complex.exp (Complex.I * z)) = f z := fun z ↦ by
    refine apply_eq_of_exp_I_mul_eq hper ?_
    have h1 : Complex.I * (-Complex.I * Complex.log (Complex.exp (Complex.I * z))) =
        Complex.log (Complex.exp (Complex.I * z)) := by rw [← mul_assoc]; simp
    rw [h1, Complex.exp_log (Complex.exp_ne_zero _)]
  let r₁ : ℝ := Real.exp (-b)
  let r₂ : ℝ := Real.exp b
  have hr₁ : 0 < r₁ := Real.exp_pos _
  have hr₁R : r₁ < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hRr₂ : 1 < r₂ := Real.one_lt_exp_iff.mpr hb_pos
  have hlam_pos : 0 < lam := hb_pos.trans hb_lam
  have hopen_ann : IsOpen {w : ℂ | Real.exp (-lam) < ‖w‖ ∧ ‖w‖ < Real.exp lam} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hg_diff_big : DifferentiableOn ℂ g {w : ℂ | Real.exp (-lam) < ‖w‖ ∧ ‖w‖ < Real.exp lam} :=
    differentiableOn_annulus_lift hper hf
  have hclosed_sub : Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁ ⊆
      {w : ℂ | Real.exp (-lam) < ‖w‖ ∧ ‖w‖ < Real.exp lam} := by
    intro w ⟨hw₂, hw₁⟩
    have hnorm₂ : ‖w‖ ≤ r₂ := by simpa [Metric.mem_closedBall] using hw₂
    have hnorm₁ : r₁ ≤ ‖w‖ := le_of_not_gt (by simpa [Metric.mem_ball] using hw₁)
    exact ⟨(Real.exp_lt_exp.mpr (by linarith)).trans_le hnorm₁,
      hnorm₂.trans_lt (Real.exp_lt_exp.mpr hb_lam)⟩
  have hg_at : ∀ w ∈ Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁,
      DifferentiableAt ℂ g w := fun w hw ↦
    (hg_diff_big w (hclosed_sub hw)).differentiableAt (hopen_ann.mem_nhds (hclosed_sub hw))
  have hh_at : ∀ w ∈ Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁,
      DifferentiableAt ℂ h w := fun w hw ↦ by
    have hw_ne : w - 0 ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      have := (hclosed_sub hw).1; simp [h0] at this; linarith [Real.exp_pos (-lam)]
    exact ((differentiableAt_id.sub_const (0 : ℂ)).zpow (Or.inl hw_ne)).smul (hg_at w hw)
  have hh_cont : ContinuousOn h (Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁) :=
    fun w hw ↦ (hh_at w hw).continuousAt.continuousWithinAt
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) r₂ \ Metric.closedBall (0 : ℂ) r₁) :=
    fun w hw ↦ (hh_at w ⟨Metric.ball_subset_closedBall hw.1,
      fun hmem ↦ hw.2 (Metric.ball_subset_closedBall hmem)⟩).differentiableWithinAt
  have halias := Complex.hasSum_circleTrapezoidalQuad_sub_integral hr₁ hr₁R hRr₂
    (Nat.succ_le_iff.mp hn) hh_cont hh_diff
  have hg_cont : ContinuousOn g (Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁) :=
    fun w hw ↦ (hg_at w hw).continuousAt.continuousWithinAt
  have hcoeff_r₂ : ∀ k : ℤ,
      TauCeti.circleLaurentCoeff g 0 1 k = TauCeti.circleLaurentCoeff g 0 r₂ k := fun k ↦
    (TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      zero_lt_one hRr₂.le Set.countable_empty
      (hg_cont.mono fun z hz ↦ ⟨hz.1, fun hmem ↦ hz.2 (Metric.ball_subset_ball hr₁R.le hmem)⟩)
      (fun z hz ↦ hg_at z ⟨Metric.ball_subset_closedBall hz.1.1,
        fun hmem ↦ hz.1.2 (Metric.ball_subset_closedBall (Metric.ball_subset_ball hr₁R.le hmem))⟩)
      k).symm
  have hcoeff_r₁ : ∀ k : ℤ,
      TauCeti.circleLaurentCoeff g 0 1 k = TauCeti.circleLaurentCoeff g 0 r₁ k := fun k ↦
    TauCeti.circleLaurentCoeff_eq_of_differentiable_on_annulus_off_countable
      hr₁ hr₁R.le Set.countable_empty
      (hg_cont.mono fun z hz ↦ ⟨Metric.closedBall_subset_closedBall hRr₂.le hz.1, hz.2⟩)
      (fun z hz ↦ hg_at z ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball hRr₂.le hz.1.1),
        fun hmem ↦ hz.1.2 (Metric.ball_subset_closedBall hmem)⟩) k
  have hg_bound : ∀ z ∈ Metric.closedBall (0 : ℂ) r₂ \ Metric.ball (0 : ℂ) r₁, ‖g z‖ ≤ M :=
    fun z hz ↦ hM _ (neg_I_mul_log_mem_strip (hclosed_sub hz).1 (hclosed_sub hz).2)
  let q : ℝ := Real.exp (-b * (n : ℝ))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt : q < 1 := Real.exp_lt_one_iff.mpr <| by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
    nlinarith
  have hterm_bound : ∀ p : ℕ,
      ‖(1 : ℂ) ^ ((p + 1) * n) •
          TauCeti.circleLaurentCoeff h 0 1 (((p + 1) * n : ℕ) - 1 : ℤ) +
        (1 : ℂ) ^ (-(((p + 1) * n : ℕ) : ℤ)) •
          TauCeti.circleLaurentCoeff h 0 1 (-(((p + 1) * n : ℕ) : ℤ) - 1)‖ ≤
        2 * M * q * q ^ p := by
    intro p
    simp only [one_pow, one_zpow, one_smul]
    have hshift₁ : TauCeti.circleLaurentCoeff h 0 1 (((p + 1) * n : ℕ) - 1 : ℤ) =
        TauCeti.circleLaurentCoeff g 0 1 (((p + 1) * n : ℕ) : ℤ) := by
      simpa [h] using TauCeti.circleLaurentCoeff_sub_zpow_smul_apply g 0 1 (-1)
        (((p + 1) * n : ℕ) - 1 : ℤ)
    have hshift₂ : TauCeti.circleLaurentCoeff h 0 1 (-(((p + 1) * n : ℕ) : ℤ) - 1) =
        TauCeti.circleLaurentCoeff g 0 1 (-(((p + 1) * n : ℕ) : ℤ)) := by
      simpa [h] using TauCeti.circleLaurentCoeff_sub_zpow_smul_apply g 0 1 (-1)
        (-(((p + 1) * n : ℕ) : ℤ) - 1)
    rw [hshift₁, hshift₂, hcoeff_r₂, hcoeff_r₁]
    have hb₂ : ‖TauCeti.circleLaurentCoeff g 0 r₂ (((p + 1) * n : ℕ) : ℤ)‖ ≤
        M * q * q ^ p := by
      refine (TauCeti.norm_circleLaurentCoeff_le (zero_lt_one.trans hRr₂).le (fun z hz ↦
        hg_bound z ⟨by simpa [Metric.mem_closedBall] using (Metric.mem_sphere.mp hz).le,
          by simpa [Metric.mem_ball, Metric.mem_sphere.mp hz] using
            (hr₁R.trans hRr₂).le⟩) _).trans_eq ?_
      have hexp_eq : r₂ ^ (-(((p + 1) * n : ℕ) : ℤ)) = q * q ^ p := by
        dsimp only [r₂, q]
        rw [zpow_neg, zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_nat_mul,
          ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hexp_eq]; ring
    have hb₁ : ‖TauCeti.circleLaurentCoeff g 0 r₁ (-(((p + 1) * n : ℕ) : ℤ))‖ ≤
        M * q * q ^ p := by
      refine (TauCeti.norm_circleLaurentCoeff_le hr₁.le (fun z hz ↦
        hg_bound z ⟨by simpa [Metric.mem_closedBall, Metric.mem_sphere.mp hz] using
          (hr₁R.trans hRr₂).le,
          by simp [Metric.mem_ball, Metric.mem_sphere.mp hz]⟩) _).trans_eq ?_
      have hexp_eq : r₁ ^ (((p + 1) * n : ℕ) : ℤ) = q * q ^ p := by
        dsimp only [r₁, q]
        rw [zpow_natCast, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [neg_neg, hexp_eq]; ring
    calc ‖TauCeti.circleLaurentCoeff g 0 r₂ (((p + 1) * n : ℕ) : ℤ) +
            TauCeti.circleLaurentCoeff g 0 r₁ (-(((p + 1) * n : ℕ) : ℤ))‖
        ≤ ‖TauCeti.circleLaurentCoeff g 0 r₂ (((p + 1) * n : ℕ) : ℤ)‖ +
            ‖TauCeti.circleLaurentCoeff g 0 r₁ (-(((p + 1) * n : ℕ) : ℤ))‖ := norm_add_le _ _
      _ ≤ M * q * q ^ p + M * q * q ^ p := add_le_add hb₂ hb₁
      _ = 2 * M * q * q ^ p := by ring
  have hmaj : HasSum (fun p : ℕ ↦ 2 * M * q * q ^ p)
      (2 * M / (Real.exp (b * (n : ℝ)) - 1)) := by
    have hsum := (hasSum_geometric_of_lt_one hq_pos.le hq_lt).mul_left (2 * M * q)
    have hrhs : 2 * M * q * (1 - q)⁻¹ = 2 * M / (Real.exp (b * (n : ℝ)) - 1) := by
      have hq_inv : q = (Real.exp (b * (n : ℝ)))⁻¹ := by
        dsimp only [q]; rw [← Real.exp_neg]; congr 1; ring
      have hexp_gt : 1 < Real.exp (b * (n : ℝ)) := Real.one_lt_exp_iff.mpr <|
        mul_pos hb_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn))
      have h1 : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt.ne'
      have h2 : Real.exp (b * (n : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
      have h3 : Real.exp (b * (n : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      rw [hq_inv]
      field_simp [h1, h2, h3]
    rwa [hrhs] at hsum
  have hcircle_bound :
      ‖Complex.circleTrapezoidalQuad h 0 1 n -
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), h z‖ ≤
        2 * M / (Real.exp (b * (n : ℝ)) - 1) :=
    halias.norm_le_of_bounded hmaj hterm_bound
  have hint_eq : (2 * Real.pi : ℂ) *
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), h z) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), f x := by
    rw [smul_eq_mul, ← mul_assoc,
      show (2 * Real.pi : ℂ) * (2 * Real.pi * Complex.I : ℂ)⁻¹ = Complex.I⁻¹ by
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
        field_simp [h2pi, Complex.I_ne_zero],
      circleIntegral]
    have hcongr : ∀ x : ℝ,
        deriv (circleMap 0 1) x • h (circleMap 0 1 x) = Complex.I * f x := fun x ↦ by
      have hc_ne : circleMap 0 1 x ≠ 0 := circleMap_ne_center one_ne_zero
      rw [deriv_circleMap, smul_eq_mul]
      dsimp only [h]
      rw [sub_zero, zpow_neg_one, smul_eq_mul]
      have hcm : g (circleMap 0 1 x) = f x := by
        have hmap : circleMap 0 1 x = Complex.exp (Complex.I * (x : ℂ)) := by
          simp [circleMap, mul_comm]
        rw [hmap, hg_exp]
      rw [hcm]
      field_simp [hc_ne]
    simp_rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc,
      inv_mul_cancel₀ Complex.I_ne_zero, one_mul]
  have hquad_eq : (2 * Real.pi : ℂ) * Complex.circleTrapezoidalQuad h 0 1 n =
      periodicTrapezoid f n := by
    rw [Complex.circleTrapezoidalQuad_def, Finset.mul_sum, periodicTrapezoid_def]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    have hnode : ∀ j : Fin n,
        Complex.circleTrapezoidalWeight 1 n j • h (Complex.circleTrapezoidalNode 0 1 n j) =
          (1 / (n : ℂ)) * f ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := fun j ↦ by
      rw [Complex.circleTrapezoidalWeight_def, Complex.circleTrapezoidalNode_def, zero_add]
      dsimp only [h]
      simp only [Complex.ofReal_one, one_mul, sub_zero, zpow_neg_one, smul_eq_mul]
      set e := Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ))
      have he_ne : e ≠ 0 := Complex.exp_ne_zero _
      have hge : g e = f ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
        have he_eq : e = Complex.exp (Complex.I * ((2 * Real.pi * (j : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
          dsimp only [e]; congr 1; push_cast; ring
        rw [he_eq, hg_exp]
      rw [hge]; field_simp [he_ne, hn_ne]
    simp_rw [hnode, ← Finset.mul_sum, ← mul_assoc, mul_one_div]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : f ((2 * Real.pi * ((0 : Fin (m + 1)) : ℝ) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        f (periodicTrapezoidNode (m + 1) (Fin.last m) : ℂ) := by
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [periodicTrapezoidNode_def]
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.ofReal_zero,
        Fin.val_last]
      have hlast : 2 * Real.pi * ((m : ℝ) + 1) / ((m + 1 : ℕ) : ℝ) = 2 * Real.pi := by
        push_cast; field_simp [hm_ne]
      rw [hlast, Complex.ofReal_mul, Complex.ofReal_ofNat, ← zero_add (2 * (Real.pi : ℂ)), hper 0]
    have hmid : ∑ i : Fin m,
        f ((2 * Real.pi * ((i.succ : Fin (m + 1)) : ℝ) / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
      ∑ i : Fin m, f (periodicTrapezoidNode (m + 1) i.castSucc : ℂ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [periodicTrapezoidNode_def, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    rw [h0, hmid, add_comm]
  have hdiff_eq : (∫ x in (0 : ℝ)..(2 * Real.pi), f x) - periodicTrapezoid f n =
      -(2 * Real.pi : ℂ) *
        (Complex.circleTrapezoidalQuad h 0 1 n -
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), h z) := by
    rw [← hint_eq, ← hquad_eq]; ring
  rw [hdiff_eq, norm_mul, norm_neg,
    show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le]]
  calc 2 * Real.pi *
        ‖Complex.circleTrapezoidalQuad h 0 1 n -
          (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, 1), h z‖
      ≤ 2 * Real.pi * (2 * M / (Real.exp (b * (n : ℝ)) - 1)) :=
        mul_le_mul_of_nonneg_left hcircle_bound Real.two_pi_pos.le
    _ = 4 * Real.pi * M / (Real.exp (b * (n : ℝ)) - 1) := by ring

/-- **Geometric convergence of the periodic trapezoidal rule** (non-strict bound form): if
$f : \mathbb{C} \to \mathbb{C}$ is $2\pi$-periodic, holomorphic on
`openHorizontalStrip lam` ($\lambda > 0$), and satisfies $\|f(z)\| \le M$ on that strip,
then for every $n \ge 1$,
$$\left\|\int_0^{2\pi} f(x)\,dx - I_n\right\| \le \frac{4\pi M}{e^{\lambda n} - 1}.$$ -/
theorem norm_integral_sub_periodicTrapezoid_le_of_le {f : ℂ → ℂ} {lam M : ℝ}
    (hlam : 0 < lam) (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf : DifferentiableOn ℂ f (openHorizontalStrip lam))
    (hM : ∀ z ∈ openHorizontalStrip lam, ‖f z‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (0 : ℝ)..(2 * Real.pi), f x) - periodicTrapezoid f n‖ ≤
      4 * Real.pi * M / (Real.exp (lam * n) - 1) := by
  have hexp_ne : Real.exp (lam * (n : ℝ)) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr
      (mul_pos hlam (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)))).ne'
  have hcont : ContinuousAt (fun b : ℝ ↦ 4 * Real.pi * M / (Real.exp (b * (n : ℝ)) - 1)) lam := by
    refine continuousAt_const.div ?_ hexp_ne
    exact ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub
      continuous_const).continuousAt
  have hlim : Filter.Tendsto (fun b : ℝ ↦ 4 * Real.pi * M / (Real.exp (b * (n : ℝ)) - 1))
      (𝓝[<] lam) (𝓝 (4 * Real.pi * M / (Real.exp (lam * (n : ℝ)) - 1))) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hlam] with b ⟨hb_pos, hb_lam⟩
  exact norm_integral_sub_periodicTrapezoid_le_of_lt_strip hb_pos hb_lam hper hf hM hn

/-- **Geometric convergence of the periodic trapezoidal rule**: if a $2\pi$-periodic function
$f : \mathbb{C} \to \mathbb{C}$ is complex-differentiable and satisfies $\|f(z)\| < M$ on
`openHorizontalStrip lam` ($\lambda > 0$), then for every $n \ge 1$,
$$\left\|\int_0^{2\pi} f(x)\,dx - I_n\right\| \le \frac{4\pi M}{e^{\lambda n} - 1}.$$ -/
theorem norm_integral_sub_periodicTrapezoid_le {f : ℂ → ℂ} {lam M : ℝ}
    (hlam : 0 < lam) (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf : DifferentiableOn ℂ f (openHorizontalStrip lam))
    (hM : ∀ z ∈ openHorizontalStrip lam, ‖f z‖ < M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (0 : ℝ)..(2 * Real.pi), f x) - periodicTrapezoid f n‖ ≤
      4 * Real.pi * M / (Real.exp (lam * n) - 1) :=
  norm_integral_sub_periodicTrapezoid_le_of_le hlam hper hf (fun z hz ↦ (hM z hz).le) hn

/-- Centered $[-\pi, \pi]$ periodic trapezoidal error bound under $\|f(z)\| \le M$ on
`openHorizontalStrip lam`. -/
theorem norm_integral_neg_pi_pi_sub_periodicTrapezoidCentered_le_of_le {f : ℂ → ℂ} {lam M : ℝ}
    (hlam : 0 < lam) (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf : DifferentiableOn ℂ f (openHorizontalStrip lam))
    (hM : ∀ z ∈ openHorizontalStrip lam, ‖f z‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (-Real.pi)..Real.pi, f x) - periodicTrapezoidCentered f n‖ ≤
      4 * Real.pi * M / (Real.exp (lam * n) - 1) := by
  rw [integral_neg_pi_pi_eq_integral_zero_two_pi_sub,
    periodicTrapezoidCentered_eq_periodicTrapezoid]
  have hmaps : Set.MapsTo (fun z : ℂ ↦ z - Real.pi)
      (openHorizontalStrip lam) (openHorizontalStrip lam) := fun z hz ↦ by
    simpa [mem_openHorizontalStrip_iff] using hz
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ f (z - Real.pi)) (openHorizontalStrip lam) :=
    hf.comp (differentiableOn_id.sub_const (Real.pi : ℂ)) hmaps
  refine norm_integral_sub_periodicTrapezoid_le_of_le (f := fun z ↦ f (z - Real.pi)) hlam
    (fun z ↦ by
      rw [show z + 2 * (Real.pi : ℂ) - Real.pi = (z - Real.pi) + 2 * Real.pi by ring, hper])
    hdiff (fun z hz ↦ hM _ (hmaps hz)) hn

/-- Centered $[-\pi, \pi]$ periodic trapezoidal error bound under $\|f(z)\| < M$ on
`openHorizontalStrip lam`. -/
theorem norm_integral_neg_pi_pi_sub_periodicTrapezoidCentered_le {f : ℂ → ℂ} {lam M : ℝ}
    (hlam : 0 < lam) (hper : ∀ z : ℂ, f (z + 2 * Real.pi) = f z)
    (hf : DifferentiableOn ℂ f (openHorizontalStrip lam))
    (hM : ∀ z ∈ openHorizontalStrip lam, ‖f z‖ < M) {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (-Real.pi)..Real.pi, f x) - periodicTrapezoidCentered f n‖ ≤
      4 * Real.pi * M / (Real.exp (lam * n) - 1) :=
  norm_integral_neg_pi_pi_sub_periodicTrapezoidCentered_le_of_le hlam hper hf
    (fun z hz ↦ (hM z hz).le) hn

/-- Concrete horizontal-strip benchmark instantiating `norm_integral_sub_periodicTrapezoid_le` on
the rational-trigonometric integrand $f(z) = (3 - \cos z)^{-1}$ over
`openHorizontalStrip (Real.log 2)`: for every $n \ge 1$, the $n$-point periodic trapezoidal error
is bounded by $4\pi / (2^n - 1)$. -/
theorem norm_integral_sub_periodicTrapezoid_inv_three_sub_cos_le {n : ℕ} (hn : 1 ≤ n) :
    ‖(∫ x in (0 : ℝ)..(2 * Real.pi), (3 - Complex.cos x)⁻¹) -
        periodicTrapezoid (fun z ↦ (3 - Complex.cos z)⁻¹) n‖ ≤
      4 * Real.pi / ((2 : ℝ) ^ n - 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcos_lt : ∀ z ∈ openHorizontalStrip (Real.log 2), ‖Complex.cos z‖ < 2 := by
    intro z hz
    rw [mem_openHorizontalStrip_iff] at hz
    have he₁ : ‖Complex.exp (z * Complex.I)‖ < 2 := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub]
      calc Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
        _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hz
        _ = 2 := Real.exp_log two_pos
    have he₂ : ‖Complex.exp (-z * Complex.I)‖ < 2 := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, mul_zero, mul_one, zero_sub, neg_neg]
      calc Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
        _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hz
        _ = 2 := Real.exp_log two_pos
    rw [Complex.cos, norm_div, Complex.norm_ofNat]
    linarith [norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))]
  have hsub_gt : ∀ z ∈ openHorizontalStrip (Real.log 2), 1 < ‖(3 : ℂ) - Complex.cos z‖ := by
    intro z hz
    have htri := norm_sub_norm_le (3 : ℂ) (Complex.cos z)
    rw [Complex.norm_ofNat] at htri
    linarith [hcos_lt z hz]
  have hbound : ∀ z ∈ openHorizontalStrip (Real.log 2), ‖((3 : ℂ) - Complex.cos z)⁻¹‖ < 1 := by
    intro z hz
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ (hsub_gt z hz)
  have hdiff : DifferentiableOn ℂ (fun z ↦ ((3 : ℂ) - Complex.cos z)⁻¹)
      (openHorizontalStrip (Real.log 2)) :=
    (differentiableOn_const (3 : ℂ) |>.sub Complex.differentiable_cos.differentiableOn).inv
      fun z hz ↦ norm_ne_zero_iff.mp (zero_lt_one.trans (hsub_gt z hz)).ne'
  have hper : ∀ z : ℂ, ((3 : ℂ) - Complex.cos (z + 2 * Real.pi))⁻¹ = ((3 : ℂ) - Complex.cos z)⁻¹ :=
    fun z ↦ by rw [Complex.cos_add_two_pi]
  have hmain := norm_integral_sub_periodicTrapezoid_le hlog2 hper hdiff hbound hn
  have hexp : Real.exp (Real.log 2 * (n : ℝ)) = (2 : ℝ) ^ n := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log two_pos]
  simpa [hexp] using hmain

end Papers.arxiv_2210_09954

end
