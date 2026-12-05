module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "A Newman type bound
   for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the
   unit circle", arXiv:2209.06689, https://arxiv.org/abs/2209.06689, DOI:
   https://doi.org/10.1007/s00365-023-09622-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Complex.Poisson

import PaperLib.Algebra.Polynomial.NodalDerivative
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Poisson.Basic

/-!
# Unit-Circle Logarithmic Derivatives, Poisson Kernel, and Core Paper Definitions

Foundational definitions and algebraic/analytic identities for unit-circle logarithmic derivatives,
the unit Poisson kernel, Komarov's Section 2 threshold function `T(h)`, and the main sets and
constants from Mikhail A. Komarov, *A Newman type bound for $L_p[-1,1]$-means of the logarithmic
derivative of polynomials having all zeros on the unit circle* (`arXiv:2209.06689`,
`main.tex`).

## Main declarations

* `unitCircleLogDeriv`, `unitCircleLogDeriv_def`, `unitCircleLogDeriv_apply`: logarithmic
  derivative sum `g_n(w) = ∑ k : Fin n, 1 / (w - z k)`.
* `unitCirclePoly`, `unitCirclePoly_ne_zero`, `natDegree_unitCirclePoly`, `eval_unitCirclePoly`,
  `unitCircleLogDeriv_eq_derivative_div`, `exists_unitCirclePoles_of_roots_on_sphere`: monic nodal
  polynomial and polynomial-to-tuple bridge for polynomials with roots on the unit circle.
* `continuousAt_unitCircleLogDeriv`, `continuousOn_unitCircleLogDeriv_ball`,
  `integrableOn_unitCircleLogDeriv_norm_lt_one`, `integrableOn_unitCircleLogDeriv_Icc_of_lt_one`:
  continuity away from poles and integrability on subdisks and subintervals of `(-1, 1)`.
* `unitPoissonKernel`, `unitPoissonKernel_eq_re_herglotz`, `unitPoissonKernel_eq_div`,
  `unitPoissonKernel_nonneg`: the unit Poisson kernel `P(v; x) = poissonKernel 0 (x : ℂ) v`.
* `re_mul_unitCircleLogDeriv_eq`, `abs_re_mul_unitCircleLogDeriv_eq`: identity `\label{sum P - n}`.
* `unitPoissonKernel_ge_iff_quad`, `unitPoissonKernel_ge_iff_sq_le`: quadratic and completed-square
  level-set characterizations `\label{(x-...)^2<}`.
* `komarovT`, `sq_komarovT_eq`, `komarovT_pos`, `strictMonoOn_komarovT`,
  `komarovT_le_sqrt_one_sub_three_sq`, `komarovT_lt_one`: threshold function `T(h)`.
* `weakZeroSet`, `komarovK`, `endpointZone`, `newmanConstant`, `extremalLogDeriv`,
  `supNormUnitInterval`, `polyWeakZeroSet`, `rootPosImCount`, `rootNegImCount`,
  `rootZeroImCount`: main sets, constants, extremal function, supremum norm, and root counts.

## Source correspondence

* `main.tex`, Section 1 (`lines 51–56`, `100–167`, `224–308`):
  - `\label{spf_N}`: `unitCircleLogDeriv`, `unitCirclePoly`,
    `exists_unitCirclePoles_of_roots_on_sphere`.
  - `\label{th1}`, `\label{th2}` definitions: `newmanConstant`, `weakZeroSet`, `komarovK`,
    `endpointZone`, `extremalLogDeriv`.
  - `\label{K-AnMath19}`, Remark 3, Corollaries 1–2 definitions: `supNormUnitInterval`,
    `polyWeakZeroSet`, `rootPosImCount`, `rootNegImCount`, `rootZeroImCount`.
* `main.tex`, Section 2 (`lines 329–393`):
  - `\label{sum P - n}`: `unitPoissonKernel`, `re_mul_unitCircleLogDeriv_eq`,
    `abs_re_mul_unitCircleLogDeriv_eq`.
  - Threshold `T(h)` (`lines 354–360`) and `\label{(x-...)^2<}` (`lines 380–386`): `komarovT`,
    `unitPoissonKernel_ge_iff_quad`, `unitPoissonKernel_ge_iff_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_06689

open scoped Polynomial Real

section UnitCircleLogDeriv

/-- The logarithmic derivative sum `∑ k : Fin n, 1 / (w - z k)` associated with a finite tuple
`z : Fin n → ℂ` of poles. -/
noncomputable def unitCircleLogDeriv {n : ℕ} (z : Fin n → ℂ) (w : ℂ) : ℂ :=
  ∑ k : Fin n, 1 / (w - z k)

/-- Definitional unfolding of `unitCircleLogDeriv`. -/
theorem unitCircleLogDeriv_def {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    unitCircleLogDeriv z w = ∑ k : Fin n, 1 / (w - z k) := by
  rw [unitCircleLogDeriv]

/-- Evaluation lemma for `unitCircleLogDeriv`. -/
@[simp, grind =]
theorem unitCircleLogDeriv_apply {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    unitCircleLogDeriv z w = ∑ k : Fin n, 1 / (w - z k) := by
  rw [unitCircleLogDeriv]

/-- The monic complex polynomial `∏ k : Fin n, (X - C (z k))` with root tuple `z : Fin n → ℂ`. -/
noncomputable def unitCirclePoly {n : ℕ} (z : Fin n → ℂ) : Polynomial ℂ :=
  ∏ k : Fin n, (Polynomial.X - Polynomial.C (z k))

/-- Definitional unfolding of `unitCirclePoly`. -/
theorem unitCirclePoly_def {n : ℕ} (z : Fin n → ℂ) :
    unitCirclePoly z = ∏ k : Fin n, (Polynomial.X - Polynomial.C (z k)) := by
  rw [unitCirclePoly]

/-- Simplification lemma for `unitCirclePoly`. -/
@[simp, grind =]
theorem unitCirclePoly_apply {n : ℕ} (z : Fin n → ℂ) :
    unitCirclePoly z = ∏ k : Fin n, (Polynomial.X - Polynomial.C (z k)) := by
  rw [unitCirclePoly]

private lemma unitCirclePoly_eq_nodal {n : ℕ} (z : Fin n → ℂ) :
    unitCirclePoly z = Lagrange.nodal Finset.univ z := by
  rw [unitCirclePoly]
  rfl

/-- `unitCirclePoly z` is always nonzero. -/
theorem unitCirclePoly_ne_zero {n : ℕ} (z : Fin n → ℂ) : unitCirclePoly z ≠ 0 := by
  rw [unitCirclePoly_eq_nodal]
  exact Lagrange.nodal_ne_zero

/-- `unitCirclePoly z` is monic. -/
theorem unitCirclePoly_monic {n : ℕ} (z : Fin n → ℂ) : (unitCirclePoly z).Monic := by
  rw [unitCirclePoly_eq_nodal]
  exact Lagrange.nodal_monic

/-- The degree (`natDegree`) of `unitCirclePoly z` equals `n`. -/
theorem natDegree_unitCirclePoly {n : ℕ} (z : Fin n → ℂ) : (unitCirclePoly z).natDegree = n := by
  rw [unitCirclePoly_eq_nodal, Lagrange.natDegree_nodal, Finset.card_fin]

/-- Pointwise evaluation of `unitCirclePoly z`. -/
theorem eval_unitCirclePoly {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    (unitCirclePoly z).eval w = ∏ k : Fin n, (w - z k) := by
  rw [unitCirclePoly_eq_nodal, Lagrange.eval_nodal]

/-- `unitCirclePoly z` is nonzero at every point `w` avoiding all poles `z k`. -/
theorem eval_unitCirclePoly_ne_zero {n : ℕ} {z : Fin n → ℂ} {w : ℂ} (hw : ∀ k, w ≠ z k) :
    (unitCirclePoly z).eval w ≠ 0 := by
  rw [unitCirclePoly_eq_nodal]
  exact Lagrange.eval_nodal_not_at_node fun k _ ↦ hw k

/-- Characterization of nonvanishing of `unitCirclePoly z` at `w`. -/
theorem eval_unitCirclePoly_ne_zero_iff {n : ℕ} (z : Fin n → ℂ) (w : ℂ) :
    (unitCirclePoly z).eval w ≠ 0 ↔ ∀ k, w ≠ z k := by
  rw [eval_unitCirclePoly, Finset.prod_ne_zero_iff]
  simp [sub_ne_zero]

/-- Membership in the multiset of roots of `unitCirclePoly z`. -/
theorem mem_roots_unitCirclePoly_iff {n : ℕ} (z : Fin n → ℂ) (ζ : ℂ) :
    ζ ∈ (unitCirclePoly z).roots ↔ ∃ k, ζ = z k := by
  rw [Polynomial.mem_roots (unitCirclePoly_ne_zero z), Polynomial.IsRoot.def,
    ← not_iff_not, not_exists]
  exact eval_unitCirclePoly_ne_zero_iff z ζ

/-- If every pole `z k` belongs to `S`, then every root of `unitCirclePoly z` belongs to `S`. -/
theorem roots_unitCirclePoly_mem {n : ℕ} {z : Fin n → ℂ} {S : Set ℂ} (hz : ∀ k, z k ∈ S)
    {ζ : ℂ} (hζ : ζ ∈ (unitCirclePoly z).roots) : ζ ∈ S := by
  obtain ⟨k, rfl⟩ := (mem_roots_unitCirclePoly_iff z ζ).mp hζ
  exact hz k

/-- Away from the poles `z k`, `unitCircleLogDeriv z w` equals the logarithmic derivative
`(unitCirclePoly z).derivative.eval w / (unitCirclePoly z).eval w`. -/
theorem unitCircleLogDeriv_eq_derivative_div {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hw : ∀ k, w ≠ z k) :
    unitCircleLogDeriv z w =
      (unitCirclePoly z).derivative.eval w / (unitCirclePoly z).eval w := by
  rw [unitCircleLogDeriv_def, unitCirclePoly_eq_nodal]
  exact (Polynomial.eval_derivative_nodal_div_eval Finset.univ z fun k _ ↦ hw k).symm

/-- Converse polynomial-to-tuple bridge: any nonzero complex polynomial `p` all of whose roots lie
on the unit circle determines a tuple `z : Fin p.natDegree → ℂ` on the unit circle whose
`unitCircleLogDeriv z` agrees with `p.derivative.eval / p.eval` off the zero set of `p`. -/
theorem exists_unitCirclePoles_of_roots_on_sphere {p : Polynomial ℂ} (hp : p ≠ 0)
    (hroots : ∀ ζ ∈ p.roots, ‖ζ‖ = 1) :
    ∃ z : Fin p.natDegree → ℂ,
      (∀ k, ‖z k‖ = 1) ∧
      (∀ w, p.eval w ≠ 0 → p.derivative.eval w / p.eval w = unitCircleLogDeriv z w) ∧
      (∀ w, (∀ k, w ≠ z k) ↔ p.eval w ≠ 0) := by
  have hsplit : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.toList.length = p.natDegree := by
    rw [Multiset.length_toList, hsplit.natDegree_eq_card_roots]
  let z : Fin p.natDegree → ℂ := fun k ↦ p.roots.toList[k.cast hcard.symm]
  have hlist : List.ofFn z = p.roots.toList := by
    refine List.ext_getElem (by simp [hcard]) fun i hi₁ hi₂ ↦ ?_
    simp [z]
  have hmultiset : Multiset.ofList (List.ofFn z) = p.roots := by
    rw [hlist, Multiset.coe_toList]
  refine ⟨z, ?_, ?_, ?_⟩
  · intro k
    have hk : z k ∈ p.roots := by
      rw [← Multiset.mem_toList]
      exact List.getElem_mem _
    exact hroots (z k) hk
  · intro w hw
    rw [hsplit.eval_derivative_div_eval_of_ne_zero hw, unitCircleLogDeriv_def,
      ← hmultiset, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, Fin.sum_ofFn]
    rfl
  · intro w
    have hmem : (∃ k, w = z k) ↔ w ∈ p.roots := by
      rw [← Multiset.mem_toList, ← hlist, List.mem_ofFn']
      simp [Set.mem_range, eq_comm]
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def] at hmem
    simpa [not_exists] using not_congr hmem

end UnitCircleLogDeriv

section ContinuityAndIntegrability

private lemma ne_of_norm_lt_one_of_norm_eq_one {w v : ℂ} (hw : ‖w‖ < 1) (hv : ‖v‖ = 1) :
    w ≠ v := by
  rintro rfl
  exact hw.ne hv

/-- `unitCircleLogDeriv z` is continuous at every point `w` avoiding the poles `z k`. -/
theorem continuousAt_unitCircleLogDeriv {n : ℕ} (z : Fin n → ℂ) {w : ℂ}
    (hw : ∀ k, w ≠ z k) : ContinuousAt (unitCircleLogDeriv z) w := by
  have heq : unitCircleLogDeriv z = fun u ↦ ∑ k : Fin n, 1 / (u - z k) := by
    ext u
    exact unitCircleLogDeriv_def z u
  rw [heq]
  have hsum : ∀ s : Finset (Fin n), ContinuousAt (fun u ↦ ∑ k ∈ s, 1 / (u - z k)) w := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert k s hks ih =>
      simp only [Finset.sum_insert hks]
      exact (ContinuousAt.div continuousAt_const (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.mpr (hw k))).fun_add ih
  exact hsum Finset.univ

/-- `unitCircleLogDeriv z` is continuous on any set `s ⊆ ℂ` disjoint from all poles `z k`. -/
theorem continuousOn_unitCircleLogDeriv_of_ne {n : ℕ} (z : Fin n → ℂ) {s : Set ℂ}
    (hs : ∀ w ∈ s, ∀ k, w ≠ z k) : ContinuousOn (unitCircleLogDeriv z) s :=
  fun w hw ↦ (continuousAt_unitCircleLogDeriv z (hs w hw)).continuousWithinAt

/-- When every pole `z k` lies on the unit circle, `unitCircleLogDeriv z` is continuous on
the open unit disk `Metric.ball 0 1`. -/
theorem continuousOn_unitCircleLogDeriv_ball {n : ℕ} {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1) :
    ContinuousOn (unitCircleLogDeriv z) (Metric.ball 0 1) :=
  continuousOn_unitCircleLogDeriv_of_ne z fun _ hw k ↦
    ne_of_norm_lt_one_of_norm_eq_one (mem_ball_zero_iff.mp hw) (hz k)

/-- When every pole `z k` lies on the unit circle and `r ∈ [0, 1)`,
`unitCircleLogDeriv z` is integrable on the closed disk `Metric.closedBall 0 r`. -/
theorem integrableOn_unitCircleLogDeriv_norm_lt_one {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (unitCircleLogDeriv z) (Metric.closedBall 0 r) := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball hr.2
  exact ((continuousOn_unitCircleLogDeriv_ball hz).mono hsub).integrableOn_compact
    (isCompact_closedBall 0 r)

/-- When every pole `z k` lies on the unit circle and `r ∈ [0, 1)`,
`unitCircleLogDeriv z` is integrable on the open disk `Metric.ball 0 r`. -/
theorem integrableOn_unitCircleLogDeriv_ball_of_lt_one {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (unitCircleLogDeriv z) (Metric.ball 0 r) :=
  (integrableOn_unitCircleLogDeriv_norm_lt_one hz hr).mono_set Metric.ball_subset_closedBall

/-- When every pole `z k` lies on the unit circle, `x ↦ unitCircleLogDeriv z (x : ℂ)` is
continuous on the open unit interval `(-1, 1)`. -/
theorem continuousOn_unitCircleLogDeriv_ofReal_Ioo {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) :
    ContinuousOn (fun x : ℝ ↦ unitCircleLogDeriv z (x : ℂ)) (Set.Ioo (-1 : ℝ) 1) := by
  refine (continuousOn_unitCircleLogDeriv_ball hz).comp Complex.continuous_ofReal.continuousOn
    fun x hx ↦ ?_
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr hx

/-- When every pole `z k` lies on the unit circle and `r ∈ [0, 1)`,
`x ↦ unitCircleLogDeriv z (x : ℂ)` is integrable on `[-r, r]`. -/
theorem integrableOn_unitCircleLogDeriv_Icc_of_lt_one {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ unitCircleLogDeriv z (x : ℂ)) (Set.Icc (-r) r) := by
  have hsub : Set.Icc (-r) r ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.Icc_subset_Ioo (neg_lt_neg hr.2) hr.2
  exact ((continuousOn_unitCircleLogDeriv_ofReal_Ioo hz).mono hsub).integrableOn_Icc

/-- When every pole `z k` lies on the unit circle and `r ∈ [0, 1)`,
`x ↦ unitCircleLogDeriv z (x : ℂ)` is interval integrable on `[-r, r]`. -/
theorem intervalIntegrable_unitCircleLogDeriv_of_lt_one {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) :
    IntervalIntegrable (fun x : ℝ ↦ unitCircleLogDeriv z (x : ℂ)) MeasureTheory.volume (-r) r := by
  have hsub : Set.Icc (-r) r ⊆ Set.Ioo (-1 : ℝ) 1 :=
    Set.Icc_subset_Ioo (neg_lt_neg hr.2) hr.2
  exact ((continuousOn_unitCircleLogDeriv_ofReal_Ioo hz).mono hsub).intervalIntegrable_of_Icc
    (neg_le_self hr.1)

end ContinuityAndIntegrability

section UnitPoissonKernel

/-- The unit Poisson kernel `P(v; x) = poissonKernel 0 (x : ℂ) v` for a boundary point
`v : ℂ` and real evaluation point `x : ℝ`. -/
noncomputable def unitPoissonKernel (v : ℂ) (x : ℝ) : ℝ :=
  _root_.poissonKernel 0 (x : ℂ) v

/-- Definitional unfolding of `unitPoissonKernel`. -/
theorem unitPoissonKernel_def (v : ℂ) (x : ℝ) :
    unitPoissonKernel v x = _root_.poissonKernel 0 (x : ℂ) v := by
  rw [unitPoissonKernel]

/-- Evaluation lemma for `unitPoissonKernel`. -/
@[simp, grind =]
theorem unitPoissonKernel_apply (v : ℂ) (x : ℝ) :
    unitPoissonKernel v x = _root_.poissonKernel 0 (x : ℂ) v := by
  rw [unitPoissonKernel]

/-- Herglotz–Riesz real-part expression `((v + (x : ℂ)) / (v - (x : ℂ))).re` for
`unitPoissonKernel v x`. -/
theorem unitPoissonKernel_eq_re_herglotz (v : ℂ) (x : ℝ) :
    unitPoissonKernel v x = ((v + (x : ℂ)) / (v - (x : ℂ))).re := by
  rw [unitPoissonKernel_def, _root_.poissonKernel_eq_re_herglotzRieszKernel,
    Function.comp_apply, _root_.herglotzRieszKernel_def]
  simp only [sub_zero]

private lemma norm_sub_ofReal_sq_eq_of_norm_eq_one {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    ‖v - (x : ℂ)‖ ^ 2 = 1 - 2 * x * v.re + x ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hnorm : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
  nlinarith [hnorm]

/-- Rational formula `(1 - x ^ 2) / (1 - 2 * x * v.re + x ^ 2)` for `unitPoissonKernel v x`
when `‖v‖ = 1`. -/
theorem unitPoissonKernel_eq_div {v : ℂ} (hv : ‖v‖ = 1) (x : ℝ) :
    unitPoissonKernel v x = (1 - x ^ 2) / (1 - 2 * x * v.re + x ^ 2) := by
  rw [unitPoissonKernel_def, _root_.poissonKernel_def]
  simp only [sub_zero, hv, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    norm_sub_ofReal_sq_eq_of_norm_eq_one hv x]

/-- Nonnegativity of `unitPoissonKernel v x` when `‖v‖ = 1` and `x ∈ [-1, 1]`. -/
theorem unitPoissonKernel_nonneg {v : ℂ} (hv : ‖v‖ = 1) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ unitPoissonKernel v x := by
  rw [unitPoissonKernel_def]
  refine TauCeti.poissonKernel_nonneg ?_
  rw [sub_zero, sub_zero, hv, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr hx

/-- Reflection invariance `unitPoissonKernel (-v) (-x) = unitPoissonKernel v x`. -/
theorem unitPoissonKernel_neg_left (v : ℂ) (x : ℝ) :
    unitPoissonKernel (-v) (-x) = unitPoissonKernel v x := by
  rw [unitPoissonKernel_def, unitPoissonKernel_def, _root_.poissonKernel_def,
    _root_.poissonKernel_def]
  simp only [sub_zero, Complex.ofReal_neg, norm_neg, neg_sub_neg, norm_sub_rev]

/-- Complex-conjugation invariance `unitPoissonKernel (star v) x = unitPoissonKernel v x`. -/
theorem unitPoissonKernel_conj (v : ℂ) (x : ℝ) :
    unitPoissonKernel (star v) x = unitPoissonKernel v x := by
  rw [unitPoissonKernel_def, unitPoissonKernel_def, _root_.poissonKernel_def,
    _root_.poissonKernel_def]
  have hnorm : ‖star v - (x : ℂ)‖ = ‖v - (x : ℂ)‖ := by
    conv_lhs => rw [Complex.star_def, ← Complex.conj_ofReal x, ← map_sub]
    exact Complex.norm_conj _
  simp only [sub_zero, norm_star]
  rw [hnorm]

/-- When `‖v‖ = 1`, `unitPoissonKernel v x` vanishes wherever `|x| = 1`. -/
theorem unitPoissonKernel_eq_zero_of_abs_eq_one {v : ℂ} (hv : ‖v‖ = 1) {x : ℝ} (hx : |x| = 1) :
    unitPoissonKernel v x = 0 := by
  rw [unitPoissonKernel_eq_div hv, ← sq_abs x, hx, one_pow, sub_self, zero_div]

/-- When `‖v‖ = 1`, `unitPoissonKernel v 1 = 0`. -/
theorem unitPoissonKernel_one {v : ℂ} (hv : ‖v‖ = 1) : unitPoissonKernel v 1 = 0 :=
  unitPoissonKernel_eq_zero_of_abs_eq_one hv abs_one

/-- When `‖v‖ = 1`, `unitPoissonKernel v (-1) = 0`. -/
theorem unitPoissonKernel_neg_one {v : ℂ} (hv : ‖v‖ = 1) : unitPoissonKernel v (-1) = 0 :=
  unitPoissonKernel_eq_zero_of_abs_eq_one hv (by simp)

end UnitPoissonKernel

section LogDerivPoissonIdentity

private lemma ofReal_ne_of_mem_Ioo_of_norm_eq_one {v : ℂ} (hv : ‖v‖ = 1) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : (x : ℂ) ≠ v := by
  intro h
  have hnorm : ‖(x : ℂ)‖ = 1 := h ▸ hv
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  exact (abs_lt.mpr hx).ne hnorm

private lemma re_ofReal_div_sub_eq_unitPoissonKernel {v : ℂ} (hv : ‖v‖ = 1) {x : ℝ}
    (hx : (x : ℂ) ≠ v) :
    ((x : ℂ) * (1 / ((x : ℂ) - v))).re = -(1 / 2 : ℝ) * (unitPoissonKernel v x - 1) := by
  have hden_ne : 1 - 2 * x * v.re + x ^ 2 ≠ 0 := by
    rw [← norm_sub_ofReal_sq_eq_of_norm_eq_one hv x, norm_sub_rev]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have hnorm_sub : ‖(x : ℂ) - v‖ ^ 2 = 1 - 2 * x * v.re + x ^ 2 := by
    rw [norm_sub_rev, norm_sub_ofReal_sq_eq_of_norm_eq_one hv x]
  rw [unitPoissonKernel_eq_div hv, mul_one_div, Complex.div_re, Complex.normSq_eq_norm_sq,
    hnorm_sub, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.ofReal_re,
    zero_mul, zero_div, add_zero]
  have hden' : 1 - x * v.re * 2 + x ^ 2 ≠ 0 := fun h ↦ hden_ne (by linarith)
  rw [← sub_eq_zero]
  field_simp [hden_ne, hden']
  ring

/-- Expression for `((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re` in terms of the unit
Poisson kernel sum, valid away from the poles `z k`. -/
theorem re_mul_unitCircleLogDeriv_eq {n : ℕ} {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1) {x : ℝ}
    (hx : ∀ k, (x : ℂ) ≠ z k) :
    ((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re =
      -(1 / 2 : ℝ) * (∑ k : Fin n, unitPoissonKernel (z k) x - (n : ℝ)) := by
  rw [unitCircleLogDeriv_def, Finset.mul_sum, Complex.re_sum]
  have hsum :
      ∑ k : Fin n, ((x : ℂ) * (1 / ((x : ℂ) - z k))).re =
        ∑ k : Fin n, -(1 / 2 : ℝ) * (unitPoissonKernel (z k) x - 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact re_ofReal_div_sub_eq_unitPoissonKernel (hz k) (hx k)
  rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_one]

/-- Identity `\label{sum P - n}` for `|((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re|` away
from the poles `z k`. -/
theorem abs_re_mul_unitCircleLogDeriv_eq {n : ℕ} {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1) {x : ℝ}
    (hx : ∀ k, (x : ℂ) ≠ z k) :
    |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re| =
      (1 / 2 : ℝ) * |∑ k : Fin n, unitPoissonKernel (z k) x - (n : ℝ)| := by
  rw [re_mul_unitCircleLogDeriv_eq hz hx, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- Interior unit-interval form of `re_mul_unitCircleLogDeriv_eq` on `(-1, 1)`. -/
theorem re_mul_unitCircleLogDeriv_eq_of_mem_Ioo {n : ℕ} {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re =
      -(1 / 2 : ℝ) * (∑ k : Fin n, unitPoissonKernel (z k) x - (n : ℝ)) :=
  re_mul_unitCircleLogDeriv_eq hz fun k ↦ ofReal_ne_of_mem_Ioo_of_norm_eq_one (hz k) hx

/-- Interior unit-interval form of `abs_re_mul_unitCircleLogDeriv_eq` on `(-1, 1)`. -/
theorem abs_re_mul_unitCircleLogDeriv_eq_of_mem_Ioo {n : ℕ} {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re| =
      (1 / 2 : ℝ) * |∑ k : Fin n, unitPoissonKernel (z k) x - (n : ℝ)| :=
  abs_re_mul_unitCircleLogDeriv_eq hz fun k ↦ ofReal_ne_of_mem_Ioo_of_norm_eq_one (hz k) hx

end LogDerivPoissonIdentity

section PoissonLevelSet

/-- Quadratic polynomial characterization of `h ≤ unitPoissonKernel v x` away from `v` when
`‖v‖ = 1`. -/
theorem unitPoissonKernel_ge_iff_quad {v : ℂ} (hv : ‖v‖ = 1) {h x : ℝ} (hxv : (x : ℂ) ≠ v) :
    h ≤ unitPoissonKernel v x ↔ (h + 1) * x ^ 2 - 2 * h * x * v.re + h - 1 ≤ 0 := by
  have hden_pos : 0 < 1 - 2 * x * v.re + x ^ 2 := by
    rw [← norm_sub_ofReal_sq_eq_of_norm_eq_one hv x, norm_sub_rev]
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxv)) 2
  rw [unitPoissonKernel_eq_div hv, le_div_iff₀ hden_pos]
  constructor <;> intro H <;> linarith

/-- Completed-square characterization of `h ≤ unitPoissonKernel v x` for `0 < h` and
`(x : ℂ) ≠ v` when `‖v‖ = 1`. -/
theorem unitPoissonKernel_ge_iff_sq_le {v : ℂ} (hv : ‖v‖ = 1) {h x : ℝ} (hh : 0 < h)
    (hxv : (x : ℂ) ≠ v) :
    h ≤ unitPoissonKernel v x ↔
      (x - h * v.re / (h + 1)) ^ 2 ≤ (h ^ 2 * (v.re ^ 2 - 1) + 1) / (h + 1) ^ 2 := by
  rw [unitPoissonKernel_ge_iff_quad hv hxv]
  have hh1 : 0 < h + 1 := by linarith
  have hsq :
      (x - h * v.re / (h + 1)) ^ 2 - (h ^ 2 * (v.re ^ 2 - 1) + 1) / (h + 1) ^ 2 =
        ((h + 1) * x ^ 2 - 2 * h * x * v.re + h - 1) / (h + 1) := by
    field_simp [hh1.ne']
    ring
  rw [← sub_nonpos (a := (x - h * v.re / (h + 1)) ^ 2), hsq, div_le_iff₀ hh1, zero_mul]

end PoissonLevelSet

section KomarovThreshold

/-- Komarov's Section 2 threshold function `T(h) = Real.sqrt (1 + ρ ^ 2 - 2 * ρ / h)`. -/
noncomputable def komarovT (ρ h : ℝ) : ℝ :=
  Real.sqrt (1 + ρ ^ 2 - 2 * ρ / h)

/-- Definitional unfolding of `komarovT`. -/
theorem komarovT_def (ρ h : ℝ) : komarovT ρ h = Real.sqrt (1 + ρ ^ 2 - 2 * ρ / h) := by
  rw [komarovT]

/-- Evaluation lemma for `komarovT`. -/
@[simp, grind =]
theorem komarovT_apply (ρ h : ℝ) : komarovT ρ h = Real.sqrt (1 + ρ ^ 2 - 2 * ρ / h) := by
  rw [komarovT]

/-- Radicand lower bound `(1 - ρ) ^ 2 ≤ 1 + ρ ^ 2 - 2 * ρ / h` for `0 ≤ ρ` and `1 ≤ h`. -/
theorem one_sub_sq_le_one_add_sq_sub_div {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 1 ≤ h) :
    (1 - ρ) ^ 2 ≤ 1 + ρ ^ 2 - 2 * ρ / h := by
  have hdiv : 2 * ρ / h ≤ 2 * ρ := div_le_self (by positivity) hh
  nlinarith

/-- Squared identity `komarovT ρ h ^ 2 = 1 + ρ ^ 2 - 2 * ρ / h` for `0 ≤ ρ` and `1 ≤ h`. -/
theorem sq_komarovT_eq {ρ h : ℝ} (hρ : 0 ≤ ρ) (hh : 1 ≤ h) :
    komarovT ρ h ^ 2 = 1 + ρ ^ 2 - 2 * ρ / h := by
  rw [komarovT_def]
  exact Real.sq_sqrt ((sq_nonneg (1 - ρ)).trans (one_sub_sq_le_one_add_sq_sub_div hρ hh))

/-- Positivity of `komarovT ρ h` for `0 ≤ ρ < 1` and `1 ≤ h`. -/
theorem komarovT_pos {ρ h : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hh : 1 ≤ h) :
    0 < komarovT ρ h := by
  rw [komarovT_def, Real.sqrt_pos]
  have hpos : 0 < (1 - ρ) ^ 2 := sq_pos_of_pos (sub_pos.mpr hρ₁)
  exact hpos.trans_le (one_sub_sq_le_one_add_sq_sub_div hρ₀ hh)

/-- Strict monotonicity of `komarovT ρ` on `[1, ∞)` when `0 < ρ`. -/
theorem strictMonoOn_komarovT_Ici {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (komarovT ρ) (Set.Ici (1 : ℝ)) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hh₁_pos : 0 < h₁ := lt_of_lt_of_le zero_lt_one hh₁
  have hnonneg : 0 ≤ 1 + ρ ^ 2 - 2 * ρ / h₁ :=
    (sq_nonneg (1 - ρ)).trans (one_sub_sq_le_one_add_sq_sub_div hρ.le hh₁)
  have hdiv : 2 * ρ / h₂ < 2 * ρ / h₁ :=
    div_lt_div_of_pos_left (by positivity) hh₁_pos hlt
  rw [komarovT_def, komarovT_def]
  exact Real.sqrt_lt_sqrt hnonneg (by linarith)

/-- Strict monotonicity of `komarovT ρ` on `[1, (2 * ρ)⁻¹]` when `0 < ρ`. -/
theorem strictMonoOn_komarovT {ρ : ℝ} (hρ : 0 < ρ) :
    StrictMonoOn (komarovT ρ) (Set.Icc 1 (2 * ρ)⁻¹) :=
  (strictMonoOn_komarovT_Ici hρ).mono Set.Icc_subset_Ici_self

/-- Value of `komarovT ρ` at the right endpoint `(2 * ρ)⁻¹`. -/
theorem komarovT_apply_inv_two_mul (ρ : ℝ) :
    komarovT ρ (2 * ρ)⁻¹ = Real.sqrt (1 - 3 * ρ ^ 2) := by
  rw [komarovT_def]
  congr 1
  simp only [div_inv_eq_mul]
  ring

private lemma pos_of_mem_Icc_inv_two_mul {ρ h : ℝ} (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) :
    0 < ρ := by
  have hinv : 0 < (2 * ρ)⁻¹ := lt_of_lt_of_le zero_lt_one (hh.1.trans hh.2)
  linarith [inv_pos.mp hinv]

/-- Upper bound `komarovT ρ h ≤ Real.sqrt (1 - 3 * ρ ^ 2)` on `[1, (2 * ρ)⁻¹]`. -/
theorem komarovT_le_sqrt_one_sub_three_sq {ρ h : ℝ} (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) :
    komarovT ρ h ≤ Real.sqrt (1 - 3 * ρ ^ 2) := by
  have hρ : 0 < ρ := pos_of_mem_Icc_inv_two_mul hh
  have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh.1
  have hmul : 2 * ρ * h ≤ 1 := by
    have h2 : h ≤ 1 / (2 * ρ) := by simpa only [one_div] using hh.2
    have hmul' := (le_div_iff₀ (by positivity : 0 < 2 * ρ)).mp h2
    linarith
  have hdiv : 4 * ρ ^ 2 ≤ 2 * ρ / h := by
    rw [le_div_iff₀ hh_pos]
    nlinarith [hmul, hρ]
  rw [komarovT_def]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Strict upper bound `komarovT ρ h < 1` on `[1, (2 * ρ)⁻¹]`. -/
theorem komarovT_lt_one {ρ h : ℝ} (hh : h ∈ Set.Icc 1 (2 * ρ)⁻¹) : komarovT ρ h < 1 := by
  have hρ : 0 < ρ := pos_of_mem_Icc_inv_two_mul hh
  have hlt : 1 - 3 * ρ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hρ]
  calc
    komarovT ρ h ≤ Real.sqrt (1 - 3 * ρ ^ 2) := komarovT_le_sqrt_one_sub_three_sq hh
    _ < 1 := by rwa [Real.sqrt_lt' zero_lt_one, one_pow]

end KomarovThreshold

section PaperDefinitions

/-- The superlevel set `E_δ(g_n) = {x ∈ [-1, 1] : δ * n ≤ |Re(x * g_n(x))|}` from Theorem 2. -/
noncomputable def weakZeroSet {n : ℕ} (z : Fin n → ℂ) (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 | δ * (n : ℝ) ≤ |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re|}

/-- Definitional unfolding of `weakZeroSet`. -/
theorem weakZeroSet_def {n : ℕ} (z : Fin n → ℂ) (δ : ℝ) :
    weakZeroSet z δ =
      {x ∈ Set.Icc (-1 : ℝ) 1 | δ * (n : ℝ) ≤ |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re|} := by
  rw [weakZeroSet]

/-- Membership characterization for `weakZeroSet`. -/
@[simp, grind =]
theorem mem_weakZeroSet_iff {n : ℕ} (z : Fin n → ℂ) (δ x : ℝ) :
    x ∈ weakZeroSet z δ ↔
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ δ * (n : ℝ) ≤ |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re| := by
  rw [weakZeroSet]
  exact Iff.rfl

/-- Komarov's constant `K(δ) = (3 / 32) * (1 - 2 * δ) / (1 + 2 * δ) ^ 2` from Theorem 2. -/
noncomputable def komarovK (δ : ℝ) : ℝ :=
  (3 / 32 : ℝ) * (1 - 2 * δ) / (1 + 2 * δ) ^ 2

/-- Definitional unfolding of `komarovK`. -/
theorem komarovK_def (δ : ℝ) : komarovK δ = (3 / 32 : ℝ) * (1 - 2 * δ) / (1 + 2 * δ) ^ 2 := by
  rw [komarovK]

/-- Evaluation lemma for `komarovK`. -/
@[simp, grind =]
theorem komarovK_apply (δ : ℝ) : komarovK δ = (3 / 32 : ℝ) * (1 - 2 * δ) / (1 + 2 * δ) ^ 2 := by
  rw [komarovK]

/-- Positivity of `komarovK δ` for `0 ≤ δ < 1 / 2`. -/
theorem komarovK_pos {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1 / 2) : 0 < komarovK δ := by
  rw [komarovK_def]
  have hnum : 0 < (3 / 32 : ℝ) * (1 - 2 * δ) := by linarith
  have hden : 0 < (1 + 2 * δ) ^ 2 := by positivity
  exact div_pos hnum hden

/-- The endpoint concentration zone `Δ_{n,δ} = {x ∈ [-1, 1] : 1 - 3 / ((2 + 4 * δ) * n) < |x|}`
from Theorem 2. -/
noncomputable def endpointZone (n : ℕ) (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 | 1 - 3 / ((2 + 4 * δ) * (n : ℝ)) < |x|}

/-- Definitional unfolding of `endpointZone`. -/
theorem endpointZone_def (n : ℕ) (δ : ℝ) :
    endpointZone n δ = {x ∈ Set.Icc (-1 : ℝ) 1 | 1 - 3 / ((2 + 4 * δ) * (n : ℝ)) < |x|} := by
  rw [endpointZone]

/-- Membership characterization for `endpointZone`. -/
@[simp, grind =]
theorem mem_endpointZone_iff (n : ℕ) (δ x : ℝ) :
    x ∈ endpointZone n δ ↔
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ 1 - 3 / ((2 + 4 * δ) * (n : ℝ)) < |x| := by
  rw [endpointZone]
  exact Iff.rfl

/-- Komarov's `L_p[-1,1]` constant `C_p` from Theorem 1. -/
noncomputable def newmanConstant (p : ℝ) : ℝ :=
  3 * p ^ p * (p + 1) ^ (1 - p) / (2 ^ (p + 5) * (1 + 2 * p) ^ 2)

/-- Definitional unfolding of `newmanConstant`. -/
theorem newmanConstant_def (p : ℝ) :
    newmanConstant p = 3 * p ^ p * (p + 1) ^ (1 - p) / (2 ^ (p + 5) * (1 + 2 * p) ^ 2) := by
  rw [newmanConstant]

/-- Evaluation lemma for `newmanConstant`. -/
@[simp, grind =]
theorem newmanConstant_apply (p : ℝ) :
    newmanConstant p = 3 * p ^ p * (p + 1) ^ (1 - p) / (2 ^ (p + 5) * (1 + 2 * p) ^ 2) := by
  rw [newmanConstant]

/-- Positivity of `newmanConstant p` for `0 < p`. -/
theorem newmanConstant_pos {p : ℝ} (hp : 0 < p) : 0 < newmanConstant p := by
  rw [newmanConstant_def]
  have hp1 : 0 < p + 1 := by linarith
  have hnum : 0 < 3 * p ^ p * (p + 1) ^ (1 - p) := by
    refine mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hp p)) ?_
    exact Real.rpow_pos_of_pos hp1 (1 - p)
  have hden : 0 < (2 : ℝ) ^ (p + 5) * (1 + 2 * p) ^ 2 := by
    exact mul_pos (Real.rpow_pos_of_pos two_pos (p + 5)) (by positivity)
  exact div_pos hnum hden

/-- Value of `newmanConstant 1`: `C_1 = 1 / 192`. -/
theorem newmanConstant_one : newmanConstant 1 = 1 / 192 := by
  rw [newmanConstant_def]
  norm_num

/-- Sharpness extremal rational function `g̃_n(w) = n * w ^ (n - 1) / (w ^ n + Complex.I)`
(logarithmic derivative of `w ^ n + i`). -/
noncomputable def extremalLogDeriv (n : ℕ) (w : ℂ) : ℂ :=
  (n : ℂ) * w ^ (n - 1) / (w ^ n + Complex.I)

/-- Definitional unfolding of `extremalLogDeriv`. -/
theorem extremalLogDeriv_def (n : ℕ) (w : ℂ) :
    extremalLogDeriv n w = (n : ℂ) * w ^ (n - 1) / (w ^ n + Complex.I) := by
  rw [extremalLogDeriv]

/-- Evaluation lemma for `extremalLogDeriv`. -/
@[simp, grind =]
theorem extremalLogDeriv_apply (n : ℕ) (w : ℂ) :
    extremalLogDeriv n w = (n : ℂ) * w ^ (n - 1) / (w ^ n + Complex.I) := by
  rw [extremalLogDeriv]

/-- Uniform norm `‖p‖_{C[-1,1]} = sup_{x ∈ [-1, 1]} ‖p.eval x‖` on `[-1, 1]`. -/
noncomputable def supNormUnitInterval (p : Polynomial ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖p.eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `supNormUnitInterval`. -/
theorem supNormUnitInterval_def (p : Polynomial ℂ) :
    supNormUnitInterval p = sSup ((fun x : ℝ ↦ ‖p.eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) := by
  rw [supNormUnitInterval]

/-- Sublevel set `G_δ(p) = {x ∈ [-1, 1] : δ * p.natDegree * ‖p.eval x‖ ≤ ‖p.derivative.eval x‖}`
from Remark 3. -/
noncomputable def polyWeakZeroSet (p : Polynomial ℂ) (δ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc (-1 : ℝ) 1 |
    δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖ ≤ ‖p.derivative.eval (x : ℂ)‖}

/-- Definitional unfolding of `polyWeakZeroSet`. -/
theorem polyWeakZeroSet_def (p : Polynomial ℂ) (δ : ℝ) :
    polyWeakZeroSet p δ =
      {x ∈ Set.Icc (-1 : ℝ) 1 |
        δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖ ≤ ‖p.derivative.eval (x : ℂ)‖} := by
  rw [polyWeakZeroSet]

/-- Membership characterization for `polyWeakZeroSet`. -/
@[simp, grind =]
theorem mem_polyWeakZeroSet_iff (p : Polynomial ℂ) (δ x : ℝ) :
    x ∈ polyWeakZeroSet p δ ↔
      x ∈ Set.Icc (-1 : ℝ) 1 ∧
        δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖ ≤ ‖p.derivative.eval (x : ℂ)‖ := by
  rw [polyWeakZeroSet]
  exact Iff.rfl

/-- Number `n^+` of roots of `p` (counted with multiplicity) with strictly positive imaginary
part. -/
noncomputable def rootPosImCount (p : Polynomial ℂ) : ℕ :=
  (p.roots.filter fun z : ℂ ↦ 0 < z.im).card

/-- Definitional unfolding of `rootPosImCount`. -/
theorem rootPosImCount_def (p : Polynomial ℂ) :
    rootPosImCount p = (p.roots.filter fun z : ℂ ↦ 0 < z.im).card := by
  rw [rootPosImCount]

/-- Number `n^-` of roots of `p` (counted with multiplicity) with strictly negative imaginary
part. -/
noncomputable def rootNegImCount (p : Polynomial ℂ) : ℕ :=
  (p.roots.filter fun z : ℂ ↦ z.im < 0).card

/-- Definitional unfolding of `rootNegImCount`. -/
theorem rootNegImCount_def (p : Polynomial ℂ) :
    rootNegImCount p = (p.roots.filter fun z : ℂ ↦ z.im < 0).card := by
  rw [rootNegImCount]

/-- Number `n_0` of real roots of `p` (counted with multiplicity), i.e., roots with `z.im = 0`. -/
noncomputable def rootZeroImCount (p : Polynomial ℂ) : ℕ :=
  (p.roots.filter fun z : ℂ ↦ z.im = 0).card

/-- Definitional unfolding of `rootZeroImCount`. -/
theorem rootZeroImCount_def (p : Polynomial ℂ) :
    rootZeroImCount p = (p.roots.filter fun z : ℂ ↦ z.im = 0).card := by
  rw [rootZeroImCount]

end PaperDefinitions

end Papers.arxiv_2209_06689
