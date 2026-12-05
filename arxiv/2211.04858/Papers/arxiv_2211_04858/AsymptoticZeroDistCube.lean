module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Real.CardanoCubic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2211_04858.EmpiricalZeroMeasure
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ResolventTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_04858.TypeII
import Papers.arxiv_2211_04858.TypeIIRecurrence
import TauCeti.Basic.Complex.OfRealSub

/-!
# Cubic Stieltjes Equation and Cardano Density for Scaled Type II MOPs

This module formalizes the cubic Stieltjes equation and Cardano density algebra of Section 3.4.2
(*Asymptotic zero distribution and largest zero*, lines 680–735) of Van Assche and Wolfs,
*"Multiple orthogonal polynomials associated with the exponential integral"* (`arXiv:2211.04858`),
proved under standard Lean axioms:

1. **Cubic equation for limiting Stieltjes transforms (Lemma `II_alg_eq`, lines 680–700)**: shows
   that every weak limit `μ` of empirical zero measures is supported in `[0, 4]` and its Stieltjes
   transform `S z = -resolventTransform μ z` satisfies
   `z^2 S(z)^3 - z^2 S(z)^2 + q₁ z S(z) + q₂ = 0` on `ℂ \ [0, 4]` (and `z S(z)^2 - z S(z) + 1 = 0`
   when `(q₁, q₂) = (1, 0)`), via Weierstrass convergence of derivatives and analytic continuation.
2. **Cardano density and algebraic identities (lines 704–735)**: defines `azdUpperEndpoint`,
   `azdLowerRoot`, `azdQuad`, `azdRadicandPlus`, `azdRadicandMinus`, and `azdDensity` using
   `Real.signedCbrt`, proves `x_- ≤ 0 < c ≤ 4`, the quadratic factorization, the product identity
   `r_+ r_- = 4 x (x - 3 q₁)^3`, negativity of `r_-` on `(0, c)`, positivity on `(0, c)`, and the
   rationalized formula `azdDensity_eq_rationalized`.

## Main declarations

* `measure_compl_Icc_zero_four_eq_zero_of_tendsto`,
  `differentiableOn_resolventTransform_of_tendsto`, `resolventTransform_subseq_cubic_eq`,
  `resolventTransform_subseq_quadratic_eq_laguerre`.
* `azdUpperEndpoint`, `azdLowerRoot`, `azdQuad`, `azdRadicandPlus`, `azdRadicandMinus`,
  `azdDensity`.
* `azdQuad_eq_factor`, `azdLowerRoot_le_zero`, `azdUpperEndpoint_pos`, `azdUpperEndpoint_le_four`,
  `azdQuad_pos_of_mem_Ioo`, `azdRadicandPlus_mul_minus`, `azdRadicandMinus_neg_of_mem_Ioo`,
  `azdRadicandPlus_eq_zero_iff`, `azdDensity_eq_rationalized`, `azdDensity_pos`,
  `azdDensity_nonneg`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.2, Lemma `\label{II_alg_eq}` (lines 680–700):
    `resolventTransform_subseq_cubic_eq`, `resolventTransform_subseq_quadratic_eq_laguerre`.
  - Section 3.4.2, Theorem `\label{II_AZD}` & display (735): `azdUpperEndpoint`, `azdLowerRoot`,
    `azdQuad`, `azdRadicandPlus`, `azdRadicandMinus`, `azdDensity`, `azdQuad_eq_factor`,
    `azdRadicandPlus_mul_minus`, `azdDensity_eq_rationalized`, `azdDensity_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Complex Filter Finset MeasureTheory Polynomial Set
open scoped ENNReal Topology

/-! ### 1. Cubic Equation for Limiting Stieltjes Transforms (Lemma `II_alg_eq`, Lines 680–700) -/

section CubicEquation

private lemma isPreconnected_compl_ofReal_image {s : Set ℝ} {r : ℝ} (hr : r ∉ s) :
    IsPreconnected (((↑) : ℝ → ℂ) '' s)ᶜ := by
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let L : Set ℂ := {z : ℂ | z.im < 0}
  have hU_conv : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have hL_conv : Convex ℝ L := (convex_Iio (0 : ℝ)).linear_preimage Complex.imLm
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ by dsimp only [a]; positivity
  have ht_zero : Tendsto (fun n : ℕ ↦ (a n : ℂ) * I) atTop (𝓝 0) := by
    have ht : Tendsto a atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((continuous_ofReal.tendsto 0).comp ht).mul_const I
  have hmemU : ∀ t : ℝ, (t : ℂ) ∈ closure U := fun t ↦
    mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ (t : ℂ) + (a n : ℂ) * I,
      fun n ↦ by
        change 0 < ((t : ℂ) + (a n : ℂ) * I).im
        simpa [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re] using ha_pos n,
      by simpa using tendsto_const_nhds.add ht_zero⟩
  have hmemL : ∀ t : ℝ, (t : ℂ) ∈ closure L := fun t ↦
    mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦ (t : ℂ) - (a n : ℂ) * I,
      fun n ↦ by
        change ((t : ℂ) - (a n : ℂ) * I).im < 0
        simpa [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re] using ha_pos n,
      by simpa using tendsto_const_nhds.sub ht_zero⟩
  have h1 : IsPreconnected (insert (r : ℂ) U) :=
    hU_conv.isPreconnected.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset (hmemU r) subset_closure)
  have h2 : IsPreconnected (insert (r : ℂ) L) :=
    hL_conv.isPreconnected.subset_closure (Set.subset_insert _ _)
      (Set.insert_subset (hmemL r) subset_closure)
  have h12 : IsPreconnected (insert (r : ℂ) U ∪ insert (r : ℂ) L) :=
    h1.union' ⟨(r : ℂ), Set.mem_insert _ _, Set.mem_insert _ _⟩ h2
  refine h12.subset_closure ?_ ?_
  · rintro z (⟨rfl | hzU⟩ | ⟨rfl | hzL⟩)
    · rintro ⟨x, hx, hxr⟩; exact hr ((Complex.ofReal_inj.mp hxr) ▸ hx)
    · exact Complex.notMem_image_ofReal_of_im_ne_zero (ne_of_gt hzU)
    · rintro ⟨x, hx, hxr⟩; exact hr ((Complex.ofReal_inj.mp hxr) ▸ hx)
    · exact Complex.notMem_image_ofReal_of_im_ne_zero (ne_of_lt hzL)
  · intro z _
    rcases lt_trichotomy z.im 0 with him | him | him
    · exact subset_closure (Or.inr (Or.inr him))
    · have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hzre]
      exact (closure_mono (Set.subset_union_left.trans' (Set.subset_insert _ _))) (hmemU z.re)
    · exact subset_closure (Or.inl (Or.inr him))

/-- Under weak convergence `typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2 → μ`, the
limiting measure `μ` assigns zero mass to `(Icc 0 4)ᶜ`. -/
theorem measure_compl_Icc_zero_four_eq_zero_of_tendsto {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2) atTop (𝓝 μ)) :
    (μ : Measure ℝ) (Set.Icc (0 : ℝ) 4)ᶜ = 0 := by
  have hnull : ∀ m : ℕ, (μ : Measure ℝ) (Set.Icc (0 : ℝ) (4 + 1 / ((m : ℝ) + 1)))ᶜ = 0 := by
    intro m
    have hε : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hle := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
      (isClosed_Icc (a := (0 : ℝ)) (b := 4 + 1 / ((m : ℝ) + 1))).isOpen_compl
    have hev_eq : (fun k ↦ (typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2 : Measure ℝ)
        (Set.Icc (0 : ℝ) (4 + 1 / ((m : ℝ) + 1)))ᶜ) =ᶠ[atTop] fun _ ↦ (0 : ℝ≥0∞) := by
      simp only [coe_typeIIEmpiricalProbMeasure]
      exact eventually_typeIIEmpiricalMeasure_compl_Icc_eq_zero hα hαν nSeq hN hε
    rw [(tendsto_const_nhds.congr' hev_eq.symm).liminf_eq] at hle
    exact le_antisymm hle zero_le
  have hunion : (Set.Icc (0 : ℝ) 4)ᶜ =
      ⋃ m : ℕ, (Set.Icc (0 : ℝ) (4 + 1 / ((m : ℝ) + 1)))ᶜ := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le, Set.mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ hx0 ↦ ?_⟩
    · rcases lt_or_ge x 0 with hx0 | hx0
      · exact ⟨0, fun h ↦ absurd (hx0.trans_le h) (lt_irrefl x)⟩
      · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr (hx hx0))
        exact ⟨m, fun _ ↦ by linarith⟩
    · have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith [hm hx0]
  rw [hunion]
  exact measure_iUnion_null hnull

/-- If `μ` is a weak limit of `typeIIEmpiricalProbMeasure`, its resolvent transform is
complex-differentiable on `ℂ \ [0, 4]`. -/
theorem differentiableOn_resolventTransform_of_tendsto {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2) atTop (𝓝 μ)) :
    DifferentiableOn ℂ (resolventTransform (μ : Measure ℝ))
      {z : ℂ | z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4} := by
  have hsupp : (μ : Measure ℝ).support ⊆ Set.Icc (0 : ℝ) 4 :=
    Measure.support_subset_of_isClosed isClosed_Icc
      (measure_compl_Icc_zero_four_eq_zero_of_tendsto hα hαν nSeq hN hμ)
  refine MeasureTheory.analyticOn_resolventTransform.differentiableOn.mono fun z hz hmem ↦ ?_
  rw [Complex.coe_algebraMap] at hmem
  exact hz (Set.image_mono hsupp hmem)

private lemma tendstoLocallyUniformlyOn_resolventTransform_upper {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hμ : Tendsto μs atTop (𝓝 μ)) :
    TendstoLocallyUniformlyOn (fun k z ↦ resolventTransform (μs k : Measure ℝ) z)
      (resolventTransform (μ : Measure ℝ)) atTop {z : ℂ | 0 < z.im} := by
  have hUopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hKne Complex.continuous_im.continuousOn
  have hr : 0 < z₀.im := hKU hz₀K
  set L : ℝ := z₀.im⁻¹ ^ 2
  set δ : ℝ := ε / (3 * (L + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨t, hcov⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Metric.ball (x : ℂ) δ) (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩)
  have hLip : ∀ (ρ : ProbabilityMeasure ℝ) {u v : ℂ}, u ∈ K → v ∈ K →
      dist (resolventTransform (ρ : Measure ℝ) u)
        (resolventTransform (ρ : Measure ℝ) v) ≤ L * dist u v := by
    intro ρ u v hu hv
    have hum : z₀.im ≤ u.im := hz₀min hu
    have hvm : z₀.im ≤ v.im := hz₀min hv
    rw [dist_eq_norm, dist_eq_norm]
    have hupos : 0 < u.im := hr.trans_le hum
    have hvpos : 0 < v.im := hr.trans_le hvm
    have h1 := norm_resolventTransform_sub_le (μ := (ρ : Measure ℝ)) hupos.ne' hvpos.ne'
    rw [probReal_univ, mul_one] at h1
    have hden : z₀.im ^ 2 ≤ |u.im| * |v.im| := by
      rw [abs_of_pos hupos, abs_of_pos hvpos]; nlinarith
    refine h1.trans ?_
    rw [div_le_iff₀ (mul_pos (abs_pos.mpr hupos.ne') (abs_pos.mpr hvpos.ne'))]
    calc ‖u - v‖ = (z₀.im ^ 2 * z₀.im⁻¹ ^ 2) * ‖u - v‖ := by field_simp [hr.ne']
      _ = L * ‖u - v‖ * z₀.im ^ 2 := by dsimp only [L]; ring
      _ ≤ L * ‖u - v‖ * (|u.im| * |v.im|) := by gcongr
  have ht_ev : ∀ᶠ k in atTop, ∀ x ∈ t,
      dist (resolventTransform (μ : Measure ℝ) (x : ℂ))
        (resolventTransform (μs k : Measure ℝ) (x : ℂ)) < ε / 3 := by
    refine (Finset.eventually_all t).mpr fun x _ ↦ ?_
    have hlim : Tendsto (fun k ↦ dist (resolventTransform (μ : Measure ℝ) (x : ℂ))
        (resolventTransform (μs k : Measure ℝ) (x : ℂ))) atTop (𝓝 0) := by
      simpa only [dist_self] using
        (tendsto_const_nhds (x := resolventTransform (μ : Measure ℝ) (x : ℂ))).dist
          (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hμ
            (hr.trans_le (hz₀min x.2)).ne')
    exact hlim (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 3))
  filter_upwards [ht_ev] with k hk w hw
  obtain ⟨x, hxt, hwx⟩ := Set.mem_iUnion₂.mp (hcov hw)
  have hwx_lt : L * dist w (x : ℂ) < ε / 3 := by
    have hdist : dist w (x : ℂ) < δ := by simpa [Metric.mem_ball] using hwx
    have hL1 : (0 : ℝ) < L + 1 := by positivity
    calc L * dist w (x : ℂ) ≤ L * δ := mul_le_mul_of_nonneg_left hdist.le (sq_nonneg _)
      _ < (L + 1) * δ := by nlinarith
      _ = ε / 3 := by dsimp only [δ]; field_simp [hL1.ne']
  calc dist (resolventTransform (μ : Measure ℝ) w) (resolventTransform (μs k : Measure ℝ) w)
      ≤ dist (resolventTransform (μ : Measure ℝ) w)
            (resolventTransform (μ : Measure ℝ) (x : ℂ)) +
          dist (resolventTransform (μ : Measure ℝ) (x : ℂ))
            (resolventTransform (μs k : Measure ℝ) (x : ℂ)) +
          dist (resolventTransform (μs k : Measure ℝ) (x : ℂ))
            (resolventTransform (μs k : Measure ℝ) w) := dist_triangle4 _ _ _ _
    _ < L * dist w (x : ℂ) + ε / 3 + L * dist (x : ℂ) w := by
        linarith [hLip μ hw x.2, hk x hxt, hLip (μs k) x.2 hw]
    _ = 2 * (L * dist w (x : ℂ)) + ε / 3 := by rw [dist_comm (x : ℂ) w]; ring
    _ < ε := by linarith

private lemma hasDerivAt_poly_scale (Q : ℂ[X]) (N z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Q.eval (N * w)) (N * Q.derivative.eval (N * z)) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ N * w) N z := by
    simpa using (hasDerivAt_id z).const_mul N
  simpa [Function.comp_def, mul_comm] using (Q.hasDerivAt (N * z)).comp z h1

private lemma poly_scale_cubic_relation {P : ℝ[X]} {n₁ n₂ : ℕ} (hN : 1 ≤ n₁ + n₂) {z : ℂ}
    {S : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U) (hS : DifferentiableOn ℂ S U)
    (hlog : ∀ w ∈ U, deriv (fun u : ℂ ↦ (P.map Complex.ofRealHom).eval
        (((n₁ + n₂ : ℕ) : ℂ) * u)) w =
      ((n₁ + n₂ : ℕ) : ℂ) * (P.map Complex.ofRealHom).eval (((n₁ + n₂ : ℕ) : ℂ) * w) * S w) :
    let N : ℂ := ((n₁ + n₂ : ℕ) : ℂ)
    let g := fun w : ℂ ↦ (P.map Complex.ofRealHom).eval (N * w)
    (P.map Complex.ofRealHom).derivative.eval (N * z) = g z * S z ∧
      (P.map Complex.ofRealHom).derivative.derivative.eval (N * z) =
        g z * (S z ^ 2 + N⁻¹ * deriv S z) ∧
      (P.map Complex.ofRealHom).derivative.derivative.derivative.eval (N * z) =
        g z * (S z ^ 3 + 3 * N⁻¹ * S z * deriv S z + N⁻¹ ^ 2 * deriv (deriv S) z) := by
  set N : ℂ := ((n₁ + n₂ : ℕ) : ℂ)
  set Q : ℂ[X] := P.map Complex.ofRealHom
  set g : ℂ → ℂ := fun w ↦ Q.eval (N * w)
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS'_diff : DifferentiableOn ℂ (deriv S) U := (hS.analyticOnNhd hU).deriv.differentiableOn
  have hg_d : ∀ w, HasDerivAt g (N * Q.derivative.eval (N * w)) w := hasDerivAt_poly_scale Q N
  have hg'_d : ∀ w, HasDerivAt (fun u ↦ N * Q.derivative.eval (N * u))
      (N ^ 2 * Q.derivative.derivative.eval (N * w)) w := fun w ↦
    ((hasDerivAt_poly_scale Q.derivative N w).const_mul N).congr_deriv (by ring)
  have hg''_d : ∀ w, HasDerivAt (fun u ↦ N ^ 2 * Q.derivative.derivative.eval (N * u))
      (N ^ 3 * Q.derivative.derivative.derivative.eval (N * w)) w := fun w ↦
    ((hasDerivAt_poly_scale Q.derivative.derivative N w).const_mul (N ^ 2)).congr_deriv (by ring)
  have h2_eq : ∀ w ∈ U, Q.derivative.eval (N * w) = g w * S w := fun w hw ↦ by
    have h1 : deriv g w = N * (g w * S w) := by
      simpa [g, Q, N, mul_assoc] using hlog w hw
    exact mul_left_cancel₀ hN0 ((hg_d w).deriv.symm.trans h1)
  have hderiv_step : ∀ w ∈ U, HasDerivAt (fun u ↦ N * g u * S u)
      (N ^ 2 * g w * (S w ^ 2 + N⁻¹ * deriv S w)) w := fun w hw ↦ by
    have hSw : HasDerivAt S (deriv S w) w := (hS.differentiableAt (hU.mem_nhds hw)).hasDerivAt
    have hgw : HasDerivAt g (N * g w * S w) w := by rw [mul_assoc, ← h2_eq w hw]; exact hg_d w
    refine ((hgw.const_mul N).mul hSw).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    field_simp [hN0]
  have h2_eq_deriv : ∀ w ∈ U, N ^ 2 * Q.derivative.derivative.eval (N * w) =
      N ^ 2 * g w * (S w ^ 2 + N⁻¹ * deriv S w) := fun w hw ↦ by
    have hev : (fun u ↦ N * Q.derivative.eval (N * u)) =ᶠ[𝓝 w] (fun u ↦ N * g u * S u) := by
      filter_upwards [hU.mem_nhds hw] with u hu; rw [h2_eq u hu]; ring
    exact (hg'_d w).deriv.symm.trans ((hderiv_step w hw).congr_of_eventuallyEq hev).deriv
  have h2_val : Q.derivative.derivative.eval (N * z) = g z * (S z ^ 2 + N⁻¹ * deriv S z) :=
    mul_left_cancel₀ (pow_ne_zero 2 hN0) (by simpa [mul_assoc] using h2_eq_deriv z hz)
  have h3_ev : (fun w ↦ N ^ 2 * Q.derivative.derivative.eval (N * w)) =ᶠ[𝓝 z]
      (fun w ↦ N ^ 2 * g w * (S w ^ 2 + N⁻¹ * deriv S w)) := by
    filter_upwards [hU.mem_nhds hz] with w hw; exact h2_eq_deriv w hw
  have hS_at : HasDerivAt S (deriv S z) z := (hS.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hS'_at : HasDerivAt (deriv S) (deriv (deriv S) z) z :=
    (hS'_diff.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have hg_at : HasDerivAt g (N * g z * S z) z := by rw [mul_assoc, ← h2_eq z hz]; exact hg_d z
  have hprod3 : HasDerivAt (fun w ↦ N ^ 2 * g w * (S w ^ 2 + N⁻¹ * deriv S w))
      (N ^ 3 * (g z * (S z ^ 3 + 3 * N⁻¹ * S z * deriv S z +
        N⁻¹ ^ 2 * deriv (deriv S) z))) z := by
    have hbr : HasDerivAt (fun w ↦ S w ^ 2 + N⁻¹ * deriv S w)
        (2 * S z * deriv S z + N⁻¹ * deriv (deriv S) z) z := by
      refine ((hS_at.pow 2).add (hS'_at.const_mul N⁻¹)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    refine ((hg_at.const_mul (N ^ 2)).mul hbr).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    field_simp [hN0]; ring
  have h3_val : Q.derivative.derivative.derivative.eval (N * z) =
      g z * (S z ^ 3 + 3 * N⁻¹ * S z * deriv S z + N⁻¹ ^ 2 * deriv (deriv S) z) :=
    mul_left_cancel₀ (pow_ne_zero 3 hN0)
      ((hg''_d z).deriv.symm.trans (hprod3.congr_of_eventuallyEq h3_ev).deriv)
  exact ⟨h2_eq z hz, h2_val, h3_val⟩

/-- **Lemma `II_alg_eq` (lines 680–696)**: if `(nSeq k)` satisfies `(nSeq k).1 + (nSeq k).2 → ∞`,
`(nSeq k).1 / N k → q₁`, `(nSeq k).2 / N k → q₂`, `(nSeq k).2 ≤ (nSeq k).1 + 1` eventually, and
`typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2 → μ` weakly, then
`S z = -resolventTransform μ z` satisfies `z^2 S(z)^3 - z^2 S(z)^2 + q₁ z S(z) + q₂ = 0` for all
`z ∉ [0, 4]`. -/
theorem resolventTransform_subseq_cubic_eq {α ν q₁ q₂ : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (nSeq : ℕ → ℕ × ℕ) (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₁ : Tendsto (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₁))
    (hq₂ : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 q₂))
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2) atTop (𝓝 μ))
    {z : ℂ} (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4) :
    let S := -resolventTransform (μ : Measure ℝ) z
    z ^ 2 * S ^ 3 - z ^ 2 * S ^ 2 + (q₁ : ℂ) * z * S + (q₂ : ℂ) = 0 := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  let Sk : ℕ → ℂ → ℂ := fun k w ↦
    -resolventTransform (typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2) w
  let S : ℂ → ℂ := fun w ↦ -resolventTransform (μ : Measure ℝ) w
  have hSk_diff : ∀ k : ℕ, DifferentiableOn ℂ (Sk k) U := fun k w (hw : 0 < w.im) ↦ by
    have hnot : w ∉ algebraMap ℝ ℂ ''
        (typeIIEmpiricalMeasure α ν (nSeq k).1 (nSeq k).2).support := by
      rw [Complex.coe_algebraMap]; exact Complex.notMem_image_ofReal_of_im_ne_zero hw.ne'
    exact (hasDerivAt_resolventTransform w hnot).neg.differentiableAt.differentiableWithinAt
  have hSk'_diff : ∀ k : ℕ, DifferentiableOn ℂ (deriv (Sk k)) U := fun k ↦
    ((hSk_diff k).analyticOnNhd hU).deriv.differentiableOn
  have htlu0 : TendstoLocallyUniformlyOn Sk S atTop U := by
    have h0 := (tendstoLocallyUniformlyOn_resolventTransform_upper hμ).neg
    have h1 : (-fun k z ↦ resolventTransform (typeIIEmpiricalProbMeasure α ν (nSeq k).1
        (nSeq k).2 : Measure ℝ) z) = Sk := by
      ext k w; simp [Sk]
    have h2 : (-resolventTransform (μ : Measure ℝ)) = S := rfl
    rwa [h1, h2] at h0
  have htlu1 : TendstoLocallyUniformlyOn (deriv ∘ Sk) (deriv S) atTop U :=
    htlu0.deriv (Eventually.of_forall hSk_diff) hU
  have htlu2 : TendstoLocallyUniformlyOn (deriv ∘ (deriv ∘ Sk)) (deriv (deriv S)) atTop U :=
    htlu1.deriv (Eventually.of_forall hSk'_diff) hU
  have hU_cubic : ∀ w ∈ U,
      w ^ 2 * S w ^ 3 - w ^ 2 * S w ^ 2 + (q₁ : ℂ) * w * S w + (q₂ : ℂ) = 0 := by
    intro w (hw : 0 < w.im)
    let Fk : ℕ → ℂ := fun k ↦
      let n₁ := (nSeq k).1; let n₂ := (nSeq k).2; let N : ℂ := ((n₁ + n₂ : ℕ) : ℂ)
      w ^ 2 * (Sk k w ^ 3 + 3 * N⁻¹ * Sk k w * deriv (Sk k) w +
          N⁻¹ ^ 2 * deriv (deriv (Sk k)) w) +
        w * (-w + ((2 * α + ν + 3 : ℝ) : ℂ) * N⁻¹) * (Sk k w ^ 2 + N⁻¹ * deriv (Sk k) w) +
        (w * (((n₁ : ℂ) * N⁻¹) - ((α + ν + 2 : ℝ) : ℂ) * N⁻¹) +
          (((α + 1) * (α + ν + 1) : ℝ) : ℂ) * N⁻¹ ^ 2) * Sk k w +
        (((n₂ : ℂ) * N⁻¹) + ((α + ν + 1 : ℝ) : ℂ) * N⁻¹)
    have hzero_ev : Fk =ᶠ[atTop] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hN (eventually_ge_atTop 1), hmn] with k hNk _
      set n₁ := (nSeq k).1; set n₂ := (nSeq k).2; set N : ℂ := ((n₁ + n₂ : ℕ) : ℂ)
      have hNk' : 1 ≤ n₁ + n₂ := hNk
      have hN0 : N ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hgz_all : ∀ u ∈ U,
          ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (N * u) ≠ 0 := by
        intro u (hu : 0 < u.im)
        rw [typeIIPoly_map_eval_eq_prod hα hαν hNk' u]
        refine mul_ne_zero (mul_ne_zero (inv_ne_zero ?_) (pow_ne_zero _ hN0))
          (Finset.prod_ne_zero_iff.mpr fun j _ hsub ↦ ?_)
        · exact_mod_cast typeIINormConst_ne_zero hαν n₁ n₂
        · have him : u.im = 0 := by simpa using congrArg Complex.im (sub_eq_zero.mp hsub)
          exact hu.ne' him
      have hlog : ∀ u ∈ U, deriv (fun v : ℂ ↦ ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval
          (N * v)) u = N * ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (N * u) *
            Sk k u := by
        intro u (hu : 0 < u.im)
        have hnot : u ∉ Finset.image (fun j : Fin (n₁ + n₂) ↦
            (scaledTypeIIZero α ν n₁ n₂ j : ℂ)) Finset.univ := by
          intro hmem
          obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
          exact hu.ne' (by rw [← hj]; simp)
        have hSk_eq : Sk k u = N⁻¹ *
            deriv (fun v : ℂ ↦ ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (N * v)) u /
            ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (N * u) := by
          dsimp only [Sk, N]
          rw [resolventTransform_typeIIEmpiricalMeasure hα hαν hNk' hnot, neg_neg]
        have hgz := hgz_all u hu
        field_simp [hN0, hgz] at hSk_eq ⊢; linear_combination -hSk_eq
      obtain ⟨hd1, hd2, hd3⟩ := poly_scale_cubic_relation hNk' hU hw (hSk_diff k) hlog
      have hode := congrArg (Polynomial.eval (N * w) ∘ Polynomial.map Complex.ofRealHom)
        (typeIIPoly_poly_diff_eq (n := n₁) (m := n₂) hα hαν)
      simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_zero,
        Complex.ofRealHom_eq_coe, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at hode
      simp_rw [← Polynomial.derivative_map] at hode
      rw [hd1, hd2, hd3] at hode
      set G : ℂ := ((typeIIPoly α ν n₁ n₂).map Complex.ofRealHom).eval (N * w)
      simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_natCast] at hode
      change (N * w) ^ 2 * (G * (Sk k w ^ 3 + 3 * N⁻¹ * Sk k w * deriv (Sk k) w +
          N⁻¹ ^ 2 * deriv (deriv (Sk k)) w)) +
        N * w * (2 * (α : ℂ) + (ν : ℂ) + 3 - N * w) *
          (G * (Sk k w ^ 2 + N⁻¹ * deriv (Sk k) w)) +
        (((α : ℂ) + 1) * ((α : ℂ) + (ν : ℂ) + 1) +
          N * w * ((n₁ : ℂ) - (α : ℂ) - (ν : ℂ) - 2)) * (G * Sk k w) +
        N * ((n₂ : ℂ) + (α : ℂ) + (ν : ℂ) + 1) * G = 0 at hode
      have hdiv : G * N ^ 2 * Fk k = 0 := by
        have hFk_eq : Fk k =
            w ^ 2 * (Sk k w ^ 3 + 3 * N⁻¹ * Sk k w * deriv (Sk k) w +
              N⁻¹ ^ 2 * deriv (deriv (Sk k)) w) +
            w * (-w + (2 * (α : ℂ) + (ν : ℂ) + 3) * N⁻¹) *
              (Sk k w ^ 2 + N⁻¹ * deriv (Sk k) w) +
            (w * ((n₁ : ℂ) * N⁻¹ - ((α : ℂ) + (ν : ℂ) + 2) * N⁻¹) +
              ((α : ℂ) + 1) * ((α : ℂ) + (ν : ℂ) + 1) * N⁻¹ ^ 2) * Sk k w +
            ((n₂ : ℂ) * N⁻¹ + ((α : ℂ) + (ν : ℂ) + 1) * N⁻¹) := by
          dsimp only [Fk]
          simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
            Complex.ofReal_ofNat]
          rfl
        rw [hFk_eq]
        field_simp [hN0] at hode ⊢
        linear_combination hode
      exact (mul_eq_zero.mp hdiv).resolve_left (mul_ne_zero (hgz_all w hw) (pow_ne_zero 2 hN0))
    have hNinv : Tendsto (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have hr : Tendsto (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
        Complex.ofReal_zero] using (continuous_ofReal.tendsto 0).comp hr
    have hq₁c : Tendsto (fun k ↦ ((nSeq k).1 : ℂ) *
        (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹) atTop (𝓝 (q₁ : ℂ)) := by
      simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast] using (continuous_ofReal.tendsto q₁).comp hq₁
    have hq₂c : Tendsto (fun k ↦ ((nSeq k).2 : ℂ) *
        (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹) atTop (𝓝 (q₂ : ℂ)) := by
      simpa only [Function.comp_def, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_natCast] using (continuous_ofReal.tendsto q₂).comp hq₂
    have hS0 : Tendsto (fun k ↦ Sk k w) atTop (𝓝 (S w)) := htlu0.tendsto_at hw
    have hS1 : Tendsto (fun k ↦ deriv (Sk k) w) atTop (𝓝 (deriv S w)) := htlu1.tendsto_at hw
    have hS2 : Tendsto (fun k ↦ deriv (deriv (Sk k)) w) atTop (𝓝 (deriv (deriv S) w)) :=
      htlu2.tendsto_at hw
    have hT1 : Tendsto (fun k ↦ w ^ 2 * (Sk k w ^ 3 +
          3 * (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹ * Sk k w * deriv (Sk k) w +
          (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹ ^ 2 * deriv (deriv (Sk k)) w)) atTop
        (𝓝 (w ^ 2 * (S w ^ 3 + 3 * 0 * S w * deriv S w + 0 ^ 2 * deriv (deriv S) w))) :=
      tendsto_const_nhds.mul
        (((hS0.pow 3).add (((tendsto_const_nhds.mul hNinv).mul hS0).mul hS1)).add
          ((hNinv.pow 2).mul hS2))
    have hT2 : Tendsto (fun k ↦ w * (-w + ((2 * α + ν + 3 : ℝ) : ℂ) *
          (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹) *
          (Sk k w ^ 2 + (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹ * deriv (Sk k) w)) atTop
        (𝓝 (w * (-w + ((2 * α + ν + 3 : ℝ) : ℂ) * 0) * (S w ^ 2 + 0 * deriv S w))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hNinv))).mul
        ((hS0.pow 2).add (hNinv.mul hS1))
    have hT3 : Tendsto (fun k ↦ (w * (((nSeq k).1 : ℂ) * (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹ -
          ((α + ν + 2 : ℝ) : ℂ) * (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹) +
          (((α + 1) * (α + ν + 1) : ℝ) : ℂ) *
            (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹ ^ 2) * Sk k w) atTop
        (𝓝 ((w * ((q₁ : ℂ) - ((α + ν + 2 : ℝ) : ℂ) * 0) +
          (((α + 1) * (α + ν + 1) : ℝ) : ℂ) * 0 ^ 2) * S w)) :=
      ((tendsto_const_nhds.mul (hq₁c.sub (tendsto_const_nhds.mul hNinv))).add
        (tendsto_const_nhds.mul (hNinv.pow 2))).mul hS0
    have hT4 : Tendsto (fun k ↦ ((nSeq k).2 : ℂ) * (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹ +
          ((α + ν + 1 : ℝ) : ℂ) * (((nSeq k).1 + (nSeq k).2 : ℕ) : ℂ)⁻¹) atTop
        (𝓝 ((q₂ : ℂ) + ((α + ν + 1 : ℝ) : ℂ) * 0)) :=
      hq₂c.add (tendsto_const_nhds.mul hNinv)
    have hlim0 : Tendsto Fk atTop
        (𝓝 (w ^ 2 * (S w ^ 3 + 3 * 0 * S w * deriv S w + 0 ^ 2 * deriv (deriv S) w) +
          w * (-w + ((2 * α + ν + 3 : ℝ) : ℂ) * 0) * (S w ^ 2 + 0 * deriv S w) +
          (w * ((q₁ : ℂ) - ((α + ν + 2 : ℝ) : ℂ) * 0) +
            (((α + 1) * (α + ν + 1) : ℝ) : ℂ) * 0 ^ 2) * S w +
          ((q₂ : ℂ) + ((α + ν + 1 : ℝ) : ℂ) * 0))) :=
      ((hT1.add hT2).add hT3).add hT4
    have hlim_val : w ^ 2 * (S w ^ 3 + 3 * 0 * S w * deriv S w + 0 ^ 2 * deriv (deriv S) w) +
        w * (-w + ((2 * α + ν + 3 : ℝ) : ℂ) * 0) * (S w ^ 2 + 0 * deriv S w) +
        (w * ((q₁ : ℂ) - ((α + ν + 2 : ℝ) : ℂ) * 0) +
          (((α + 1) * (α + ν + 1) : ℝ) : ℂ) * 0 ^ 2) * S w +
        ((q₂ : ℂ) + ((α + ν + 1 : ℝ) : ℂ) * 0) =
        w ^ 2 * S w ^ 3 - w ^ 2 * S w ^ 2 + (q₁ : ℂ) * w * S w + (q₂ : ℂ) := by ring
    exact tendsto_nhds_unique ((hlim_val ▸ hlim0).congr' hzero_ev) tendsto_const_nhds
  let Ω : Set ℂ := (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4)ᶜ
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_compl_iff, ← Complex.coe_algebraMap]
    exact (Topology.IsClosedEmbedding.isClosed_iff_image_isClosed
      (algebraMap_isometry ℝ ℂ).isClosedEmbedding).mp isClosed_Icc
  have hΩ_pre : IsPreconnected Ω :=
    isPreconnected_compl_ofReal_image (r := (5 : ℝ)) (fun h ↦ by norm_num at h)
  have hS_an : AnalyticOnNhd ℂ S Ω :=
    (differentiableOn_resolventTransform_of_tendsto hα hαν nSeq hN hμ).neg.analyticOnNhd hΩ_open
  let F : ℂ → ℂ := fun w ↦ w ^ 2 * S w ^ 3 - w ^ 2 * S w ^ 2 + (q₁ : ℂ) * w * S w + (q₂ : ℂ)
  have hF_an : AnalyticOnNhd ℂ F Ω :=
    ((((analyticOnNhd_id.pow 2).mul (hS_an.pow 3)).sub
      ((analyticOnNhd_id.pow 2).mul (hS_an.pow 2))).add
      (((analyticOnNhd_const.mul analyticOnNhd_id).mul hS_an))).add analyticOnNhd_const
  have hF_ev : F =ᶠ[𝓝 I] 0 := by
    filter_upwards [hU.mem_nhds (by simp : (0 : ℝ) < (I : ℂ).im)] with w hw; exact hU_cubic w hw
  exact hF_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_pre
    (Complex.notMem_image_ofReal_of_im_ne_zero (by simp)) hF_ev hz

/-- **Laguerre specialization (`(q₁, q₂) = (1, 0)`, lines 698–700)**: for `z ∉ [0, 4]`,
`z * S(z)^2 - z * S(z) + 1 = 0`. -/
theorem resolventTransform_subseq_quadratic_eq_laguerre {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (nSeq : ℕ → ℕ × ℕ)
    (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop)
    (hq₁ : Tendsto (fun k ↦ ((nSeq k).1 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 1))
    (hq₂ : Tendsto (fun k ↦ ((nSeq k).2 : ℝ) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
      atTop (𝓝 0))
    (hmn : ∀ᶠ k in atTop, (nSeq k).2 ≤ (nSeq k).1 + 1)
    {μ : ProbabilityMeasure ℝ}
    (hμ : Tendsto (fun k ↦ typeIIEmpiricalProbMeasure α ν (nSeq k).1 (nSeq k).2) atTop (𝓝 μ))
    {z : ℂ} (hz : z ∉ ((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4) :
    let S := -resolventTransform (μ : Measure ℝ) z
    z * S ^ 2 - z * S + 1 = 0 := by
  let Ω : Set ℂ := (((↑) : ℝ → ℂ) '' Set.Icc (0 : ℝ) 4)ᶜ
  have hΩ_open : IsOpen Ω := by
    rw [isOpen_compl_iff, ← Complex.coe_algebraMap]
    exact (Topology.IsClosedEmbedding.isClosed_iff_image_isClosed
      (algebraMap_isometry ℝ ℂ).isClosedEmbedding).mp isClosed_Icc
  have hΩ_pre : IsPreconnected Ω :=
    isPreconnected_compl_ofReal_image (r := (5 : ℝ)) (fun h ↦ by norm_num at h)
  let S : ℂ → ℂ := fun w ↦ -resolventTransform (μ : Measure ℝ) w
  have hS_an : AnalyticOnNhd ℂ S Ω :=
    (differentiableOn_resolventTransform_of_tendsto hα hαν nSeq hN hμ).neg.analyticOnNhd hΩ_open
  let G : ℂ → ℂ := fun w ↦ w * S w ^ 2 - w * S w + 1
  have hG_an : AnalyticOnNhd ℂ G Ω :=
    ((analyticOnNhd_id.mul (hS_an.pow 2)).sub (analyticOnNhd_id.mul hS_an)).add
      analyticOnNhd_const
  have hU_zero : ∀ w : ℂ, 0 < w.im → G w = 0 := by
    intro w hw
    have hcub := resolventTransform_subseq_cubic_eq hα hαν nSeq hN hq₁ hq₂ hmn hμ
      (Complex.notMem_image_ofReal_of_im_ne_zero hw.ne')
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero] at hcub
    have hfac : w * S w * (w * S w ^ 2 - w * S w + 1) = 0 := by linear_combination hcub
    have hw0 : w ≠ 0 := fun h ↦ hw.ne' (by simp [h])
    have hSim : (S w).im < 0 := by
      have him := im_resolventTransform_pos (μ := (μ : Measure ℝ))
        (IsProbabilityMeasure.ne_zero _) hw
      dsimp only [S]; rw [Complex.neg_im]; linarith
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hw0 fun h ↦ hSim.ne (by simp [h]))
  have hG_ev : G =ᶠ[𝓝 I] 0 := by
    have hU : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    filter_upwards [hU.mem_nhds (by simp : (0 : ℝ) < (I : ℂ).im)] with w hw; exact hU_zero w hw
  exact hG_an.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hΩ_pre
    (Complex.notMem_image_ofReal_of_im_ne_zero (by simp)) hG_ev hz

end CubicEquation

/-! ### 2. Cardano Density Definitions and Algebraic Identities (Lines 704–735) -/

section CardanoDensity

/-- Upper support endpoint `c_{q₁, q₂}` of the asymptotic zero distribution (line 709). -/
def azdUpperEndpoint (q₁ q₂ : ℝ) : ℝ :=
  ((2 * q₁ ^ 3 + 9 * q₁ * q₂) + 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) / (1 + q₂) ^ 2

/-- Definitional expansion of `azdUpperEndpoint`. -/
theorem azdUpperEndpoint_def (q₁ q₂ : ℝ) :
    azdUpperEndpoint q₁ q₂ =
      ((2 * q₁ ^ 3 + 9 * q₁ * q₂) + 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) / (1 + q₂) ^ 2 := by
  rfl

/-- Lower root `x_-` of the quadratic discriminant under the square root (line 727). -/
def azdLowerRoot (q₁ q₂ : ℝ) : ℝ :=
  ((2 * q₁ ^ 3 + 9 * q₁ * q₂) - 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) / (1 + q₂) ^ 2

/-- Definitional expansion of `azdLowerRoot`. -/
theorem azdLowerRoot_def (q₁ q₂ : ℝ) :
    azdLowerRoot q₁ q₂ =
      ((2 * q₁ ^ 3 + 9 * q₁ * q₂) - 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) / (1 + q₂) ^ 2 := by
  rfl

/-- Discriminant quadratic `-(1 + q₂)^2 x^2 + (4 q₁^3 + 18 q₁ q₂) x + 27 q₂^2` (line 707). -/
def azdQuad (q₁ q₂ x : ℝ) : ℝ :=
  -(1 + q₂) ^ 2 * x ^ 2 + (4 * q₁ ^ 3 + 18 * q₁ * q₂) * x + 27 * q₂ ^ 2

/-- Definitional expansion of `azdQuad`. -/
theorem azdQuad_def (q₁ q₂ x : ℝ) :
    azdQuad q₁ q₂ x = -(1 + q₂) ^ 2 * x ^ 2 + (4 * q₁ ^ 3 + 18 * q₁ * q₂) * x + 27 * q₂ ^ 2 := by
  rfl

/-- Upper Cardano cubic radicand `r_+(x; q₁, q₂)` (line 707). -/
def azdRadicandPlus (q₁ q₂ x : ℝ) : ℝ :=
  2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ + 3 * √3 * √(azdQuad q₁ q₂ x)

/-- Definitional expansion of `azdRadicandPlus`. -/
theorem azdRadicandPlus_def (q₁ q₂ x : ℝ) :
    azdRadicandPlus q₁ q₂ x = 2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ + 3 * √3 * √(azdQuad q₁ q₂ x) := by
  rfl

/-- Lower Cardano cubic radicand `r_-(x; q₁, q₂)` (line 707). -/
def azdRadicandMinus (q₁ q₂ x : ℝ) : ℝ :=
  2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ - 3 * √3 * √(azdQuad q₁ q₂ x)

/-- Definitional expansion of `azdRadicandMinus`. -/
theorem azdRadicandMinus_def (q₁ q₂ x : ℝ) :
    azdRadicandMinus q₁ q₂ x = 2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ - 3 * √3 * √(azdQuad q₁ q₂ x) := by
  rfl

/-- Asymptotic zero density `u(x; q₁, q₂)` (line 705), extended by `0` outside `(0, c_{q₁, q₂})`. -/
def azdDensity (q₁ q₂ x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂) then
    (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) - Real.signedCbrt (azdRadicandMinus q₁ q₂ x)) /
      ((2 : ℝ) ^ ((4 : ℝ) / 3) * √3 * Real.pi * x ^ ((2 : ℝ) / 3))
  else 0

/-- Definitional expansion of `azdDensity`. -/
theorem azdDensity_def (q₁ q₂ x : ℝ) :
    azdDensity q₁ q₂ x =
      if x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂) then
        (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) - Real.signedCbrt (azdRadicandMinus q₁ q₂ x)) /
          ((2 : ℝ) ^ ((4 : ℝ) / 3) * √3 * Real.pi * x ^ ((2 : ℝ) / 3))
      else 0 := by
  rfl

private lemma poly_disc_pos (q₂ : ℝ) : 0 < q₂ ^ 2 + q₂ + 1 := by
  nlinarith [sq_nonneg (q₂ + 1 / 2)]

private lemma azd_rpow_three_halves_sq (q₂ : ℝ) :
    ((q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 = (q₂ ^ 2 + q₂ + 1) ^ 3 := by
  have hpos : 0 ≤ q₂ ^ 2 + q₂ + 1 := (poly_disc_pos q₂).le
  rw [← Real.rpow_natCast ((q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hpos]
  norm_num [Real.rpow_natCast]

private lemma azd_discriminant_id {q₁ q₂ : ℝ} (hq : q₁ + q₂ = 1) :
    (2 * q₁ ^ 3 + 9 * q₁ * q₂) ^ 2 + 27 * q₂ ^ 2 * (1 + q₂) ^ 2 = 4 * (q₂ ^ 2 + q₂ + 1) ^ 3 := by
  have hq₁ : q₁ = 1 - q₂ := by linarith
  rw [hq₁]; ring

/-- Factorization of `azdQuad` in terms of `azdLowerRoot` and `azdUpperEndpoint`. -/
theorem azdQuad_eq_factor {q₁ q₂ : ℝ} (hq : q₁ + q₂ = 1) (hq₂ : 1 + q₂ ≠ 0) (x : ℝ) :
    azdQuad q₁ q₂ x = (1 + q₂) ^ 2 * (x - azdLowerRoot q₁ q₂) * (azdUpperEndpoint q₁ q₂ - x) := by
  rw [azdQuad_def, azdLowerRoot_def, azdUpperEndpoint_def]
  have hrpow := azd_rpow_three_halves_sq q₂
  have hdisc := azd_discriminant_id hq
  set R : ℝ := (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)
  field_simp [hq₂]
  linear_combination hdisc - 4 * hrpow

/-- For `0 ≤ q₂` and `q₁ + q₂ = 1`, `azdLowerRoot q₁ q₂ ≤ 0`. -/
theorem azdLowerRoot_le_zero {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) :
    azdLowerRoot q₁ q₂ ≤ 0 := by
  rw [azdLowerRoot_def]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  have hrpow := azd_rpow_three_halves_sq q₂
  have hdisc := azd_discriminant_id hq
  have h27 : 0 ≤ 27 * q₂ ^ 2 * (1 + q₂) ^ 2 := by positivity
  have hnonneg : 0 ≤ 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (poly_disc_pos q₂).le _)
  nlinarith [show (2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 =
    4 * ((q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 by ring]

/-- When `0 < q₂` and `q₁ + q₂ = 1`, `azdLowerRoot q₁ q₂ < 0`. -/
theorem azdLowerRoot_lt_zero {q₁ q₂ : ℝ} (hq₂ : 0 < q₂) (hq : q₁ + q₂ = 1) :
    azdLowerRoot q₁ q₂ < 0 := by
  rw [azdLowerRoot_def]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hrpow := azd_rpow_three_halves_sq q₂
  have hdisc := azd_discriminant_id hq
  have h27 : 0 < 27 * q₂ ^ 2 * (1 + q₂) ^ 2 := by positivity
  have hnonneg : 0 ≤ 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (poly_disc_pos q₂).le _)
  nlinarith [show (2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 =
    4 * ((q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 by ring]

/-- At `(q₁, q₂) = (1, 0)`, `azdLowerRoot 1 0 = 0`. -/
theorem azdLowerRoot_eq_zero : azdLowerRoot 1 0 = 0 := by
  rw [azdLowerRoot_def]; norm_num

/-- For `0 ≤ q₂` and `q₁ + q₂ = 1`, `0 < azdUpperEndpoint q₁ q₂`. -/
theorem azdUpperEndpoint_pos {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) :
    0 < azdUpperEndpoint q₁ q₂ := by
  rw [azdUpperEndpoint_def]
  refine div_pos ?_ (by positivity)
  rcases eq_or_lt_of_le hq₂ with rfl | hq₂_pos
  · rw [show q₁ = 1 by linarith]; norm_num
  · have hrpow := azd_rpow_three_halves_sq q₂
    have hdisc := azd_discriminant_id hq
    have h27 : 0 < 27 * q₂ ^ 2 * (1 + q₂) ^ 2 := by positivity
    have hnonneg : 0 ≤ 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (poly_disc_pos q₂).le _)
    nlinarith [show (2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 =
      4 * ((q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 by ring]

/-- For `0 ≤ q₂` and `q₁ + q₂ = 1`, `azdUpperEndpoint q₁ q₂ ≤ 4`. -/
theorem azdUpperEndpoint_le_four {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) :
    azdUpperEndpoint q₁ q₂ ≤ 4 := by
  rw [azdUpperEndpoint_def, div_le_iff₀ (by positivity)]
  have hq₁ : q₁ = 1 - q₂ := by linarith
  have hrpow := azd_rpow_three_halves_sq q₂
  have hdiff_nonneg : 0 ≤ 4 * (1 + q₂) ^ 2 - (2 * q₁ ^ 3 + 9 * q₁ * q₂) := by
    rw [hq₁]; nlinarith [sq_nonneg q₂]
  have hsq_diff : (4 * (1 + q₂) ^ 2 - (2 * q₁ ^ 3 + 9 * q₁ * q₂)) ^ 2 -
      (2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 =
      16 * q₂ ^ 5 + 45 * q₂ ^ 4 + 50 * q₂ ^ 3 + 29 * q₂ ^ 2 + 8 * q₂ := by
    have h1 : (2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2)) ^ 2 = 4 * (q₂ ^ 2 + q₂ + 1) ^ 3 := by
      linear_combination 4 * hrpow
    rw [h1, hq₁]; ring
  have hnonneg2 : 0 ≤ 2 * (q₂ ^ 2 + q₂ + 1) ^ ((3 : ℝ) / 2) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg (poly_disc_pos q₂).le _)
  have hrhs : 0 ≤ 16 * q₂ ^ 5 + 45 * q₂ ^ 4 + 50 * q₂ ^ 3 + 29 * q₂ ^ 2 + 8 * q₂ := by positivity
  nlinarith

/-- At `(q₁, q₂) = (1, 0)`, `azdUpperEndpoint 1 0 = 4`. -/
theorem azdUpperEndpoint_eq_four : azdUpperEndpoint 1 0 = 4 := by
  rw [azdUpperEndpoint_def]; norm_num

/-- On `(0, c_{q₁, q₂})`, the discriminant quadratic `azdQuad q₁ q₂ x` is strictly positive. -/
theorem azdQuad_pos_of_mem_Ioo {q₁ q₂ x : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) : 0 < azdQuad q₁ q₂ x := by
  rw [azdQuad_eq_factor hq (by linarith) x]
  have hlow := azdLowerRoot_le_zero hq₂ hq
  have h1 : 0 < (1 + q₂) ^ 2 := by positivity
  have h2 : 0 < x - azdLowerRoot q₁ q₂ := by linarith [hx.1]
  have h3 : 0 < azdUpperEndpoint q₁ q₂ - x := by linarith [hx.2]
  positivity

/-- Product of Cardano radicands `r_+ * r_- = 4 x (x - 3 q₁)^3` whenever `q₁ + q₂ = 1` and
`0 ≤ azdQuad q₁ q₂ x`. -/
theorem azdRadicandPlus_mul_minus {q₁ q₂ x : ℝ} (hq : q₁ + q₂ = 1) (hQ : 0 ≤ azdQuad q₁ q₂ x) :
    azdRadicandPlus q₁ q₂ x * azdRadicandMinus q₁ q₂ x = 4 * x * (x - 3 * q₁) ^ 3 := by
  rw [azdRadicandPlus_def, azdRadicandMinus_def]
  have hsqQ : √(azdQuad q₁ q₂ x) ^ 2 = azdQuad q₁ q₂ x := Real.sq_sqrt hQ
  have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq₂ : q₂ = 1 - q₁ := by linarith
  calc (2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ + 3 * √3 * √(azdQuad q₁ q₂ x)) *
        (2 * x ^ 2 - 9 * q₁ * x - 27 * q₂ - 3 * √3 * √(azdQuad q₁ q₂ x))
      = (2 * x ^ 2 - 9 * q₁ * x - 27 * q₂) ^ 2 - 9 * √(3 : ℝ) ^ 2 * √(azdQuad q₁ q₂ x) ^ 2 := by
        ring
    _ = (2 * x ^ 2 - 9 * q₁ * x - 27 * q₂) ^ 2 - 27 * azdQuad q₁ q₂ x := by rw [hsqQ, hsq3]; ring
    _ = 4 * x * (x - 3 * q₁) ^ 3 := by rw [azdQuad_def, hq₂]; ring

/-- On `(0, c_{q₁, q₂})`, the lower Cardano radicand `r_-(x; q₁, q₂)` is strictly negative. -/
theorem azdRadicandMinus_neg_of_mem_Ioo {q₁ q₂ x : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) : azdRadicandMinus q₁ q₂ x < 0 := by
  have hne : ∀ y ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂), azdRadicandMinus q₁ q₂ y ≠ 0 := by
    intro y hy hzero
    have hmul := azdRadicandPlus_mul_minus hq (azdQuad_pos_of_mem_Ioo hq₂ hq hy).le
    rw [hzero, mul_zero] at hmul
    have hy3 : y = 3 * q₁ := sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul.symm).resolve_left (by linarith [hy.1])))
    have hneg_b : 2 * y ^ 2 - 9 * q₁ * y - 27 * q₂ < 0 := by
      rw [hy3]
      rcases eq_or_lt_of_le hq₂ with rfl | hq₂_pos
      · rw [show q₁ = 1 by linarith]; norm_num
      · nlinarith [sq_nonneg q₁]
    have hsqrt_nn : 0 ≤ 3 * √3 * √(azdQuad q₁ q₂ y) := by positivity
    rw [azdRadicandMinus_def] at hzero; linarith
  have hcont : Continuous (azdRadicandMinus q₁ q₂) := by
    have hfun : azdRadicandMinus q₁ q₂ = fun t : ℝ ↦
        2 * t ^ 2 - 9 * q₁ * t - 27 * q₂ - 3 * √3 * √(azdQuad q₁ q₂ t) :=
      funext (azdRadicandMinus_def q₁ q₂)
    have hQcont : Continuous (azdQuad q₁ q₂) := by
      have hf : azdQuad q₁ q₂ = fun t : ℝ ↦
          -(1 + q₂) ^ 2 * t ^ 2 + (4 * q₁ ^ 3 + 18 * q₁ * q₂) * t + 27 * q₂ ^ 2 :=
        funext (azdQuad_def q₁ q₂)
      rw [hf]; fun_prop
    rw [hfun]
    exact (by fun_prop : Continuous fun t : ℝ ↦ 2 * t ^ 2 - 9 * q₁ * t - 27 * q₂).sub
      (continuous_const.mul hQcont.sqrt)
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hq₂ with rfl | hq₂_pos
  · have hq1 : q₁ = 1 := by linarith
    have hc4 : azdUpperEndpoint q₁ 0 = 4 := by rw [hq1, azdUpperEndpoint_eq_four]
    have h1_neg : azdRadicandMinus q₁ 0 1 < 0 := by
      rw [azdRadicandMinus_def, azdQuad_def, hq1]
      have hsq3 : √(3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      rw [show -(1 + 0 : ℝ) ^ 2 * 1 ^ 2 + (4 * 1 ^ 3 + 18 * 1 * 0) * 1 + 27 * 0 ^ 2 = 3 by ring]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3), hsq3]
    rcases le_total x 1 with hx1 | hx1
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx1 hcont.continuousOn ⟨h1_neg.le, hge⟩
      exact hne y ⟨hx.1.trans_le hy.1, hy.2.trans_lt (by rw [hc4]; norm_num)⟩ hy0
    · obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx1 hcont.continuousOn ⟨h1_neg.le, hge⟩
      exact hne y ⟨lt_of_lt_of_le (by norm_num) hy.1, hy.2.trans_lt hx.2⟩ hy0
  · have h0_neg : azdRadicandMinus q₁ q₂ 0 < 0 := by
      rw [azdRadicandMinus_def, azdQuad_def]
      have hsqrt_nn : 0 ≤ 3 * √3 * √(-(1 + q₂) ^ 2 * 0 ^ 2 + (4 * q₁ ^ 3 + 18 * q₁ * q₂) * 0 +
          27 * q₂ ^ 2) := by positivity
      linarith
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc hx.1.le hcont.continuousOn ⟨h0_neg.le, hge⟩
    have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (fun h ↦ by rw [← h] at hy0; linarith)
    exact hne y ⟨hy_pos, hy.2.trans_lt hx.2⟩ hy0

/-- On `(0, c_{q₁, q₂})`, `azdRadicandPlus q₁ q₂ x = 0` if and only if `x = 3 * q₁`. -/
theorem azdRadicandPlus_eq_zero_iff {q₁ q₂ x : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) :
    azdRadicandPlus q₁ q₂ x = 0 ↔ x = 3 * q₁ := by
  have hQ : 0 ≤ azdQuad q₁ q₂ x := (azdQuad_pos_of_mem_Ioo hq₂ hq hx).le
  have hmul := azdRadicandPlus_mul_minus hq hQ
  have hminus := (azdRadicandMinus_neg_of_mem_Ioo hq₂ hq hx).ne
  constructor
  · intro hp
    rw [hp, zero_mul] at hmul
    exact sub_eq_zero.mp
      (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmul.symm).resolve_left (by linarith [hx.1])))
  · intro hx3
    rw [hx3, sub_self, show (0 : ℝ) ^ 3 = 0 by norm_num, mul_zero] at hmul
    rw [← hx3] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right hminus

/-- Rationalized form (display (735)) of `azdDensity q₁ q₂ x` for
`x ∈ Ioo 0 (azdUpperEndpoint q₁ q₂)`. -/
theorem azdDensity_eq_rationalized {q₁ q₂ x : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) :
    azdDensity q₁ q₂ x =
      3 / ((2 : ℝ) ^ ((1 : ℝ) / 3) * Real.pi) *
        (√(azdQuad q₁ q₂ x) /
          (x ^ ((2 : ℝ) / 3) *
            (Real.signedCbrt (azdRadicandPlus q₁ q₂ x) ^ 2 +
              Real.signedCbrt (azdRadicandMinus q₁ q₂ x) ^ 2 +
              Real.signedCbrt (4 * x) * (x - 3 * q₁)))) := by
  rw [azdDensity_def, ite_eq_left hx]
  set a := Real.signedCbrt (azdRadicandPlus q₁ q₂ x)
  set b := Real.signedCbrt (azdRadicandMinus q₁ q₂ x)
  have hb_neg : b < 0 := Real.signedCbrt_neg_iff.mpr (azdRadicandMinus_neg_of_mem_Ioo hq₂ hq hx)
  have hQ : 0 < azdQuad q₁ q₂ x := azdQuad_pos_of_mem_Ioo hq₂ hq hx
  have hdiff3 : a ^ 3 - b ^ 3 = 6 * √3 * √(azdQuad q₁ q₂ x) := by
    rw [show a ^ 3 = azdRadicandPlus q₁ q₂ x from Real.signedCbrt_pow_three _,
      show b ^ 3 = azdRadicandMinus q₁ q₂ x from Real.signedCbrt_pow_three _,
      azdRadicandPlus_def, azdRadicandMinus_def]
    ring
  have hprod_ab : a * b = Real.signedCbrt (4 * x) * (x - 3 * q₁) := by
    calc a * b = Real.signedCbrt (azdRadicandPlus q₁ q₂ x * azdRadicandMinus q₁ q₂ x) :=
          (Real.signedCbrt_mul _ _).symm
      _ = Real.signedCbrt (4 * x * (x - 3 * q₁) ^ 3) := by
          rw [azdRadicandPlus_mul_minus hq hQ.le]
      _ = Real.signedCbrt (4 * x) * Real.signedCbrt ((x - 3 * q₁) ^ 3) := Real.signedCbrt_mul _ _
      _ = Real.signedCbrt (4 * x) * (x - 3 * q₁) := by rw [Real.signedCbrt_cube]
  have hden_pos : 0 < a ^ 2 + b ^ 2 + Real.signedCbrt (4 * x) * (x - 3 * q₁) := by
    rw [← hprod_ab]; nlinarith [sq_nonneg (2 * a + b), sq_pos_of_neg hb_neg]
  have hx_pos : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx.1 _
  have h24_eq : (2 : ℝ) ^ ((4 : ℝ) / 3) = 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + (1 : ℝ) / 3 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  have h21_pos : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have h3_pos : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hcub : (a - b) * (a ^ 2 + b ^ 2 + Real.signedCbrt (4 * x) * (x - 3 * q₁)) =
      6 * √3 * √(azdQuad q₁ q₂ x) := by rw [← hprod_ab, ← hdiff3]; ring
  rw [h24_eq]
  field_simp [hx_pos.ne', h21_pos.ne', h3_pos.ne', hpi_pos.ne', hden_pos.ne']
  linear_combination hcub

/-- On `(0, c_{q₁, q₂})`, `azdDensity q₁ q₂ x` is strictly positive. -/
theorem azdDensity_pos {q₁ q₂ x : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1)
    (hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) : 0 < azdDensity q₁ q₂ x := by
  rw [azdDensity_def, ite_eq_left hx]
  refine div_pos ?_ (by
    have h1 : (0 : ℝ) < (2 : ℝ) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have h3 : 0 < Real.pi := Real.pi_pos
    have h4 : 0 < x ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hx.1 _
    positivity)
  refine sub_pos.mpr (Real.strictMono_signedCbrt ?_)
  rw [azdRadicandMinus_def, azdRadicandPlus_def]
  have hQ : 0 < √(azdQuad q₁ q₂ x) := Real.sqrt_pos.mpr (azdQuad_pos_of_mem_Ioo hq₂ hq hx)
  have h3 : 0 < √(3 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) h3) hQ]

/-- Outside `(0, c_{q₁, q₂})`, `azdDensity q₁ q₂ x = 0`. -/
@[simp]
theorem azdDensity_eq_zero_of_notMem {q₁ q₂ x : ℝ}
    (hx : x ∉ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)) : azdDensity q₁ q₂ x = 0 := by
  rw [azdDensity_def, ite_eq_right hx]

/-- `azdDensity q₁ q₂ x` is nonnegative for all `x : ℝ` when `0 ≤ q₂` and `q₁ + q₂ = 1`. -/
theorem azdDensity_nonneg {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq : q₁ + q₂ = 1) (x : ℝ) :
    0 ≤ azdDensity q₁ q₂ x := by
  by_cases hx : x ∈ Set.Ioo 0 (azdUpperEndpoint q₁ q₂)
  · exact (azdDensity_pos hq₂ hq hx).le
  · rw [azdDensity_eq_zero_of_notMem hx]

end CardanoDensity

end Papers.arxiv_2211_04858

end
