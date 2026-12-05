module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommarivaa, Marco Vianello, "InRS:
   implementing the indicator function of NURBS-shaped planar domains", arXiv:2201.02393,
   https://arxiv.org/abs/2201.02393. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.KnotVector
public import Papers.arxiv_2201_02393.Defs

import PaperLib.Geometry.PlanarCurve.RayCrossing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# NURBS Span Representation and Concrete Benchmark Jordan Domains

This module formalizes the degree-`p` NURBS rational-spline bridge (Equation (4)) and concrete
non-degenerate rational NURBS and polynomial spline Jordan domains from Section 2 of Alvise
Sommariva and Marco Vianello, *"inRS: implementing the indicator function of NURBS-shaped planar
domains"*, `arXiv:2201.02393v1` (`inrs0.tex`, lines 248–270), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02393.NurbsSpan`, `Papers.arxiv_2201_02393.nurbsRationalSplineSpan`,
  `Papers.arxiv_2201_02393.nurbsPoint_eq_rationalSplineSpan`: degree-`(p, p)` rational-spline
  realization of `NURBS.point` on knot-free intervals using `BSpline.basisPoly`.
* `Papers.arxiv_2201_02393.unitCircleNurbsCurve`,
  `Papers.arxiv_2201_02393.circleNurbsArc1`,
  `Papers.arxiv_2201_02393.unitCircleNurbsClockwise`: counterclockwise and clockwise four-arc
  degree-2 NURBS parametrizations of the unit circle enclosing `Metric.ball 0 1`.
* `Papers.arxiv_2201_02393.unitDiamondCurve`,
  `Papers.arxiv_2201_02393.zero_mem_unitDiamondCurve_domain`: four-side piecewise-linear spline
  Jordan curve with `x`- and `y`-turning vertices enclosing `0`.

## Source correspondence

* Equation (4) (, `inrs0.tex:248-270`): `NurbsSpan`, `nurbsRationalSplineSpan`,
  `nurbsPoint_eq_rationalSplineSpan`, `NurbsSpan.eval_eq_nurbsPoint`, `linearSpan`,
  `unitCircleNurbsCurve`, `circleNurbsArc1`, `unitCircleNurbsClockwise`, `unitDiamondCurve`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_02393

/-! ### 1. NURBS and Linear Spline Span Bridges -/

/-- A degree-`p` NURBS span on `[t0, t1]` with positive weights and partition of unity. -/
structure NurbsSpan where
  /-- Left endpoint. -/ t0 : ℝ
  /-- Right endpoint. -/ t1 : ℝ
  /-- Nondegeneracy `t0 < t1`. -/ ht : t0 < t1
  /-- Degree `p`. -/ degree : ℕ
  /-- Control point count. -/ numCtrl : ℕ
  /-- Knot sequence. -/ knots : ℕ → ℝ
  /-- Monotonicity of `knots`. -/ knots_mono : Monotone knots
  /-- Knot-freeness of `(t0, t1)`. -/ knots_free : ∀ j, knots j ≤ t0 ∨ t1 ≤ knots j
  /-- Control points. -/ ctrl : Fin numCtrl → ℂ
  /-- NURBS weights. -/ weight : Fin numCtrl → ℝ
  /-- Positivity of weights. -/ weight_pos : ∀ i, 0 < weight i
  /-- Partition of unity on `(t0, t1)`. -/
  partition : ∀ t ∈ Set.Ioo t0 t1, ∑ i : Fin numCtrl, BSpline.basis knots degree i.val t = 1

private lemma basisPoly_nonneg_and_sum_one {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ}
    (hab : a < b) (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) (p m : ℕ)
    (hsum : ∀ t ∈ Set.Ioo a b, ∑ i ∈ Finset.range m, BSpline.basis τ p i t = 1) :
    (∀ i, ∀ t ∈ Set.Icc a b, 0 ≤ (BSpline.basisPoly τ a b p i).eval t) ∧
      (∑ i ∈ Finset.range m, BSpline.basisPoly τ a b p i = 1) := by
  refine ⟨fun i t ht ↦ ?_, ?_⟩
  · have hsub : Set.Ioo a b ⊆ {x : ℝ | 0 ≤ (BSpline.basisPoly τ a b p i).eval x} := fun x hx ↦ by
      rw [Set.mem_ofPred_eq, ← BSpline.basis_eq_eval_basisPoly hfree p i hx]
      exact BSpline.basis_nonneg hτ p i x
    have hcont : Continuous (fun x : ℝ ↦ (BSpline.basisPoly τ a b p i).eval x) := by
      simpa using ((BSpline.basisPoly τ a b p i).contDiff_aeval (𝕜 := ℝ) 0).continuous
    rw [← closure_Ioo hab.ne] at ht; exact closure_minimal hsub (isClosed_Ici.preimage hcont) ht
  · set S := ∑ i ∈ Finset.range m, BSpline.basisPoly τ a b p i; by_contra hne
    refine (Set.Ioo_infinite hab) ((S - 1).roots.toFinset.finite_toSet.subset fun t ht ↦ ?_)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one, sub_eq_zero]
    simp only [S, Polynomial.eval_finsetSum]; rw [← hsum t ht]
    exact Finset.sum_congr rfl fun i _ ↦ (BSpline.basis_eq_eval_basisPoly hfree p i ht).symm

private lemma natDegree_sum_C_mul_basisPoly_le (τ : ℕ → ℝ) (a b : ℝ) (p m : ℕ) (c : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, Polynomial.C (c i) * BSpline.basisPoly τ a b p i).natDegree ≤ p :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (Polynomial.natDegree_C_mul_le _ _).trans (BSpline.natDegree_basisPoly_le τ a b p i)

private lemma nurbsDenom_ne_zero {τ : ℕ → ℝ} (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) (p m : ℕ) (weight : ℕ → ℝ) (hw : ∀ i < m, 0 < weight i)
    (hsum : ∀ t ∈ Set.Ioo a b, ∑ i ∈ Finset.range m, BSpline.basis τ p i t = 1)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    (∑ i ∈ Finset.range m, Polynomial.C (weight i) * BSpline.basisPoly τ a b p i).eval t ≠ 0 := by
  obtain ⟨hnonneg, hpoly1⟩ := basisPoly_nonneg_and_sum_one hτ hab hfree p m hsum
  have hsum1 : ∑ i ∈ Finset.range m, (BSpline.basisPoly τ a b p i).eval t = 1 := by
    simpa [Polynomial.eval_finsetSum] using congrArg (Polynomial.eval t) hpoly1
  obtain ⟨i₀, hi₀, hbi₀⟩ : ∃ i ∈ Finset.range m, 0 < (BSpline.basisPoly τ a b p i).eval t := by
    by_contra hnot; push Not at hnot
    linarith [Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnot i hi) (hnonneg i t ht)]
  have hpos : 0 < ∑ i ∈ Finset.range m, weight i * (BSpline.basisPoly τ a b p i).eval t :=
    Finset.sum_pos' (fun i hi ↦ mul_nonneg (hw i (Finset.mem_range.mp hi)).le (hnonneg i t ht))
      ⟨i₀, hi₀, mul_pos (hw i₀ (Finset.mem_range.mp hi₀)) hbi₀⟩
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] using hpos.ne'

/-- Construct a `RationalSplineSpan` of degree `(p, p)` on `[a, b]` representing `NURBS.point`. -/
def nurbsRationalSplineSpan (τ : ℕ → ℝ) (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) (p m : ℕ) (ctrl : ℕ → ℂ) (weight : ℕ → ℝ)
    (hw : ∀ i < m, 0 < weight i)
    (hsum : ∀ t ∈ Set.Ioo a b, ∑ i ∈ Finset.range m, BSpline.basis τ p i t = 1) :
    RationalSplineSpan where
  t0 := a; t1 := b; ht := hab; pDeg := p; qDeg := p
  u := ∑ i ∈ Finset.range m, Polynomial.C (weight i * (ctrl i).re) * BSpline.basisPoly τ a b p i
  v := ∑ i ∈ Finset.range m, Polynomial.C (weight i) * BSpline.basisPoly τ a b p i
  w := ∑ i ∈ Finset.range m, Polynomial.C (weight i * (ctrl i).im) * BSpline.basisPoly τ a b p i
  z := ∑ i ∈ Finset.range m, Polynomial.C (weight i) * BSpline.basisPoly τ a b p i
  hu_deg := by exact natDegree_sum_C_mul_basisPoly_le τ a b p m _
  hw_deg := by exact natDegree_sum_C_mul_basisPoly_le τ a b p m _
  hv_deg := by exact natDegree_sum_C_mul_basisPoly_le τ a b p m _
  hz_deg := by exact natDegree_sum_C_mul_basisPoly_le τ a b p m _
  hv_ne := by exact fun _ ht ↦ nurbsDenom_ne_zero hτ hab hfree p m weight hw hsum ht
  hz_ne := by exact fun _ ht ↦ nurbsDenom_ne_zero hτ hab hfree p m weight hw hsum ht

/-- Endpoint and degree projections of `nurbsRationalSplineSpan`. -/
theorem nurbsRationalSplineSpan_def (τ : ℕ → ℝ) (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) (p m : ℕ) (ctrl : ℕ → ℂ) (weight : ℕ → ℝ)
    (hw : ∀ i < m, 0 < weight i)
    (hsum : ∀ t ∈ Set.Ioo a b, ∑ i ∈ Finset.range m, BSpline.basis τ p i t = 1) :
    let s := nurbsRationalSplineSpan τ hτ hab hfree p m ctrl weight hw hsum
    s.t0 = a ∧ s.t1 = b ∧ s.pDeg = p ∧ s.qDeg = p := ⟨rfl, rfl, rfl, rfl⟩

/-- On `(a, b)`, `NURBS.point` agrees with `(nurbsRationalSplineSpan ...).eval`. -/
theorem nurbsPoint_eq_rationalSplineSpan (τ : ℕ → ℝ) (hτ : Monotone τ) {a b : ℝ} (hab : a < b)
    (hfree : ∀ j, τ j ≤ a ∨ b ≤ τ j) (p m : ℕ) (ctrl : ℕ → ℂ) (weight : ℕ → ℝ)
    (hw : ∀ i < m, 0 < weight i)
    (hsum : ∀ t ∈ Set.Ioo a b, ∑ i ∈ Finset.range m, BSpline.basis τ p i t = 1)
    {t : ℝ} (ht : t ∈ Set.Ioo a b) :
    NURBS.point (fun i : Fin m ↦ weight i) (fun i : Fin m ↦ BSpline.basis τ p i t)
        (fun i : Fin m ↦ ctrl i) =
      (nurbsRationalSplineSpan τ hτ hab hfree p m ctrl weight hw hsum).eval t := by
  let s := nurbsRationalSplineSpan τ hτ hab hfree p m ctrl weight hw hsum
  have hsum_poly : ∀ f : ℕ → ℝ, ∑ i : Fin m, weight i * BSpline.basis τ p i t * f i =
      (∑ i ∈ Finset.range m, Polynomial.C (weight i * f i) *
        BSpline.basisPoly τ a b p i).eval t := fun f ↦ by
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ weight i * BSpline.basis τ p i t * f i)]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    exact Finset.sum_congr rfl fun i _ ↦
      by rw [BSpline.basis_eq_eval_basisPoly hfree p i ht]; ring
  have hden : s.v.eval t =
      NURBS.weightSum (fun i : Fin m ↦ weight i) (fun i : Fin m ↦ BSpline.basis τ p i t) := by
    rw [NURBS.weightSum_def]; simpa [s, nurbsRationalSplineSpan] using (hsum_poly (fun _ ↦ 1)).symm
  apply Complex.ext
  · rw [RationalSplineSpan.eval_re, NURBS.point_def, Complex.re_sum, RationalSplineSpan.alpha_def,
      hden]; simp_rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, NURBS.basis_apply, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1; exact hsum_poly (fun i ↦ (ctrl i).re)
  · rw [RationalSplineSpan.eval_im, NURBS.point_def, Complex.im_sum, RationalSplineSpan.beta_def,
      show s.z.eval t = s.v.eval t from rfl, hden]; simp_rw [Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, NURBS.basis_apply,
      div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1; exact hsum_poly (fun i ↦ (ctrl i).im)

/-- Convert a `NurbsSpan` into its corresponding `RationalSplineSpan`. -/
def NurbsSpan.toRationalSplineSpan (n : NurbsSpan) : RationalSplineSpan :=
  nurbsRationalSplineSpan n.knots n.knots_mono n.ht n.knots_free n.degree n.numCtrl
    (fun i ↦ if h : i < n.numCtrl then n.ctrl ⟨i, h⟩ else 0)
    (fun i ↦ if h : i < n.numCtrl then n.weight ⟨i, h⟩ else 1)
    (fun i hi ↦ by simp [hi, n.weight_pos]) (fun t ht ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.basis n.knots n.degree i t) n.numCtrl]
      exact n.partition t ht)

/-- Definitional formula for `NurbsSpan.toRationalSplineSpan`. -/
theorem NurbsSpan.toRationalSplineSpan_def (n : NurbsSpan) : n.toRationalSplineSpan =
    nurbsRationalSplineSpan n.knots n.knots_mono n.ht n.knots_free n.degree n.numCtrl
      (fun i ↦ if h : i < n.numCtrl then n.ctrl ⟨i, h⟩ else 0)
      (fun i ↦ if h : i < n.numCtrl then n.weight ⟨i, h⟩ else 1)
      (fun i hi ↦ by simp [hi, n.weight_pos]) (fun t ht ↦ by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.basis n.knots n.degree i t) n.numCtrl]
        exact n.partition t ht) := by rfl

/-- Evaluation of `NurbsSpan.toRationalSplineSpan` agrees with `NURBS.point` on `(n.t0, n.t1)`. -/
theorem NurbsSpan.eval_eq_nurbsPoint (n : NurbsSpan) {t : ℝ} (ht : t ∈ Set.Ioo n.t0 n.t1) :
    NURBS.point n.weight (fun i ↦ BSpline.basis n.knots n.degree i.val t) n.ctrl =
      n.toRationalSplineSpan.eval t := by
  have heq := nurbsPoint_eq_rationalSplineSpan n.knots n.knots_mono n.ht n.knots_free n.degree
    n.numCtrl (fun i ↦ if h : i < n.numCtrl then n.ctrl ⟨i, h⟩ else 0)
    (fun i ↦ if h : i < n.numCtrl then n.weight ⟨i, h⟩ else 1)
    (fun i hi ↦ by simp [hi, n.weight_pos]) (fun s hs ↦ by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ BSpline.basis n.knots n.degree i s) n.numCtrl]
      exact n.partition s hs) ht
  rw [NurbsSpan.toRationalSplineSpan_def, ← heq]; congr 1 <;> ext i <;> simp [i.isLt]

/-- Constructor for a degree-`(1, 0)` linear polynomial rational spline span on `[t0, t1]`. -/
def linearSpan (t0 t1 : ℝ) (ht : t0 < t1) (u w : Polynomial ℝ)
    (hu : u.natDegree ≤ 1) (hw : w.natDegree ≤ 1) : RationalSplineSpan where
  t0 := t0; t1 := t1; ht := ht; pDeg := 1; qDeg := 0
  u := u; v := 1; w := w; z := 1; hu_deg := hu; hw_deg := hw
  hv_deg := (by simp); hz_deg := (by simp)
  hv_ne := fun _ _ ↦ (by simp); hz_ne := fun _ _ ↦ (by simp)

/-- Endpoint and polynomial projections of `linearSpan`. -/
theorem linearSpan_def (t0 t1 : ℝ) (ht : t0 < t1) (u w : Polynomial ℝ)
    (hu : u.natDegree ≤ 1) (hw : w.natDegree ≤ 1) :
    let s := linearSpan t0 t1 ht u w hu hw
    s.t0 = t0 ∧ s.t1 = t1 ∧ s.pDeg = 1 ∧ s.qDeg = 0 ∧
      s.u = u ∧ s.v = 1 ∧ s.w = w ∧ s.z = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Concrete Non-Degenerate NURBS and Spline Jordan Curves -/

private lemma natDegree_shift_lin_le (k : ℕ) :
    (Polynomial.X - Polynomial.C (k : ℝ)).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))

private lemma natDegree_quarter_num_le (k : ℕ) (a b : ℝ) :
    (Polynomial.C a * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
      Polynomial.C b * (2 * (Polynomial.X - Polynomial.C (k : ℝ)))).natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le
      (by simp) (Polynomial.natDegree_pow_le.trans (by have := natDegree_shift_lin_le k; omega)))))
    ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le.trans (by
      simpa only [Polynomial.natDegree_ofNat, zero_add] using natDegree_shift_lin_le k)).trans
      (by decide))))

private lemma natDegree_quarter_den_le (k : ℕ) :
    (1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2).natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    (Polynomial.natDegree_pow_le.trans (by have := natDegree_shift_lin_le k; omega)))

private lemma quarter_den_ne (k : ℕ) (t : ℝ) :
    (1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2).eval t ≠ 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]; positivity

/-- Degree-2 rational quarter-circle span on `[k, k + 1]` rotated by `rot` with sign `dir`. -/
def quarterArcSpan (k : ℕ) (rot : ℂ) (dir : ℝ) : RationalSplineSpan where
  t0 := (k : ℝ); t1 := (k + 1 : ℝ); ht := by norm_num
  pDeg := 2; qDeg := 2
  u := Polynomial.C rot.re * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
    Polynomial.C (-(rot.im * dir)) * (2 * (Polynomial.X - Polynomial.C (k : ℝ)))
  v := 1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2
  w := Polynomial.C rot.im * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
    Polynomial.C (rot.re * dir) * (2 * (Polynomial.X - Polynomial.C (k : ℝ)))
  z := 1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2
  hu_deg := by exact natDegree_quarter_num_le k rot.re (-(rot.im * dir))
  hw_deg := by exact natDegree_quarter_num_le k rot.im (rot.re * dir)
  hv_deg := (by exact natDegree_quarter_den_le k); hz_deg := (by exact natDegree_quarter_den_le k)
  hv_ne := fun t _ ↦ (by exact quarter_den_ne k t)
  hz_ne := fun t _ ↦ (by exact quarter_den_ne k t)

/-- Endpoint and polynomial projections of `quarterArcSpan`. -/
theorem quarterArcSpan_def (k : ℕ) (rot : ℂ) (dir : ℝ) :
    let s := quarterArcSpan k rot dir
    s.t0 = (k : ℝ) ∧ s.t1 = (k + 1 : ℝ) ∧ s.pDeg = 2 ∧ s.qDeg = 2 ∧
      s.u = Polynomial.C rot.re * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
        Polynomial.C (-(rot.im * dir)) * (2 * (Polynomial.X - Polynomial.C (k : ℝ))) ∧
      s.v = 1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2 ∧
      s.w = Polynomial.C rot.im * (1 - (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2) +
        Polynomial.C (rot.re * dir) * (2 * (Polynomial.X - Polynomial.C (k : ℝ))) ∧
      s.z = 1 + (Polynomial.X - Polynomial.C (k : ℝ)) ^ 2 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def baseCircleArc (s : ℝ) : ℂ :=
  (((1 - s ^ 2) / (1 + s ^ 2) : ℝ) : ℂ) + (((2 * s) / (1 + s ^ 2) : ℝ) : ℂ) * Complex.I
private lemma baseCircleArc_re (s : ℝ) : (baseCircleArc s).re = (1 - s ^ 2) / (1 + s ^ 2) := by
  simp only [baseCircleArc, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
private lemma baseCircleArc_im (s : ℝ) : (baseCircleArc s).im = (2 * s) / (1 + s ^ 2) := by
  simp only [baseCircleArc, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
private lemma quarterArcSpan_eval_ccw (k : ℕ) (rot : ℂ) (t : ℝ) :
    (quarterArcSpan k rot 1).eval t = rot * baseCircleArc (t - k) :=
  Complex.ext
    (by rw [RationalSplineSpan.eval_re, RationalSplineSpan.alpha_def, Complex.mul_re,
      baseCircleArc_re, baseCircleArc_im]; simp [quarterArcSpan]; ring)
    (by rw [RationalSplineSpan.eval_im, RationalSplineSpan.beta_def, Complex.mul_im,
      baseCircleArc_re, baseCircleArc_im]; simp [quarterArcSpan]; ring)
private lemma quarterArcSpan_eval_cw (k : ℕ) (rot : ℂ) (t : ℝ) :
    (quarterArcSpan k rot (-1)).eval t = rot * star (baseCircleArc (t - k)) :=
  Complex.ext
    (by rw [RationalSplineSpan.eval_re, RationalSplineSpan.alpha_def, Complex.mul_re,
      Complex.star_def, Complex.conj_re, Complex.conj_im, baseCircleArc_re, baseCircleArc_im]
        simp [quarterArcSpan]; ring)
    (by rw [RationalSplineSpan.eval_im, RationalSplineSpan.beta_def, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, baseCircleArc_re, baseCircleArc_im]
        simp [quarterArcSpan]; ring)
private lemma baseCircleArc_zero : baseCircleArc 0 = 1 :=
  Complex.ext (by simp [baseCircleArc_re]) (by simp [baseCircleArc_im])
private lemma baseCircleArc_one : baseCircleArc 1 = Complex.I :=
  Complex.ext (by simp [baseCircleArc_re]) (by simp [baseCircleArc_im]; norm_num)
private lemma baseCircleArc_norm (s : ℝ) : ‖baseCircleArc s‖ = 1 := by
  have hden : 1 + s ^ 2 ≠ 0 := by positivity
  have hsq : ‖baseCircleArc s‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, baseCircleArc_re, baseCircleArc_im]; field_simp; ring
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (baseCircleArc s)])
private lemma baseCircleArc_quadrant {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < (baseCircleArc s).re ∧ 0 ≤ (baseCircleArc s).im := by
  have hden : 0 < 1 + s ^ 2 := by positivity
  rw [baseCircleArc_re, baseCircleArc_im]
  exact ⟨div_pos (sub_pos.mpr (by nlinarith)) hden, div_nonneg (by positivity) hden.le⟩
private lemma baseCircleArc_inj {s₁ s₂ : ℝ} (h : baseCircleArc s₁ = baseCircleArc s₂) :
    s₁ = s₂ := by
  have hre := congrArg Complex.re h; have him := congrArg Complex.im h
  rw [baseCircleArc_re, baseCircleArc_re] at hre; rw [baseCircleArc_im, baseCircleArc_im] at him
  have hd1 : 1 + s₁ ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + s₂ ^ 2 ≠ 0 := by positivity
  have h1 : 1 + (1 - s₁ ^ 2) / (1 + s₁ ^ 2) = 2 / (1 + s₁ ^ 2) := by field_simp; ring
  have h2 : 1 + (1 - s₂ ^ 2) / (1 + s₂ ^ 2) = 2 / (1 + s₂ ^ 2) := by field_simp; ring
  have hdiv := congrArg₂ (· / ·) him (congrArg (1 + ·) hre)
  rw [h1, h2] at hdiv; field_simp at hdiv; linarith
private lemma baseCircleArc_surj {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) 1)
    (hre : 0 < z.re) (him : 0 ≤ z.im) : ∃ s ∈ Set.Ico (0 : ℝ) 1, baseCircleArc s = z := by
  have hnorm1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq; simpa [sq] using hsq
  have h1re : 0 < 1 + z.re := by linarith
  have him_le : z.im ≤ 1 := by nlinarith
  exact ⟨z.im / (1 + z.re), ⟨div_nonneg him h1re.le, (div_lt_one h1re).mpr (by linarith)⟩,
    Complex.ext (by rw [baseCircleArc_re]; field_simp; nlinarith)
      (by rw [baseCircleArc_im]; field_simp; nlinarith)⟩

/-- Four degree-2 rational spans tracing the unit circle on `[0, 4]` with orientation `dir`. -/
def circleSpans (dir : ℝ) : List RationalSplineSpan :=
  [quarterArcSpan 0 1 dir, quarterArcSpan 1 (dir • Complex.I) dir,
    quarterArcSpan 2 (-1) dir, quarterArcSpan 3 ((-dir) • Complex.I) dir]

/-- Definitional formula for `circleSpans`. -/
theorem circleSpans_def (dir : ℝ) : circleSpans dir =
    [quarterArcSpan 0 1 dir, quarterArcSpan 1 (dir • Complex.I) dir,
      quarterArcSpan 2 (-1) dir, quarterArcSpan 3 ((-dir) • Complex.I) dir] := by rfl

private lemma quarter_seam (k : ℕ) (r1 r2 : ℂ) (d : ℝ) (hd : d = 1 ∨ d = -1)
    (hccw : d = 1 → r1 * Complex.I = r2) (hcw : d = -1 → r1 * (-Complex.I) = r2) :
    (quarterArcSpan k r1 d).eval (quarterArcSpan k r1 d).t1 =
      (quarterArcSpan (k + 1) r2 d).eval (quarterArcSpan (k + 1) r2 d).t0 := by
  rcases hd with rfl | rfl
  · rw [quarterArcSpan_eval_ccw, quarterArcSpan_eval_ccw]
    simp only [quarterArcSpan, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self,
      baseCircleArc_zero, baseCircleArc_one, mul_one]; exact hccw rfl
  · rw [quarterArcSpan_eval_cw, quarterArcSpan_eval_cw]
    simp only [quarterArcSpan, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, sub_self,
      baseCircleArc_zero, baseCircleArc_one, star_one, mul_one, Complex.star_def, Complex.conj_I]
    exact hcw rfl

/-- Single-piece rational NURBS unit circle on `[0, 4]` with orientation `dir ∈ {1, -1}`. -/
def circlePiece (dir : ℝ) (hdir : dir = 1 ∨ dir = -1) : RationalSplinePiece where
  spans := circleSpans dir; nonempty := by simp [circleSpans]
  contiguous := fun j hj ↦ by
    rcases j with _ | _ | _ | j
    · simp [circleSpans, quarterArcSpan]
    · simp [circleSpans, quarterArcSpan]; norm_num
    · simp [circleSpans, quarterArcSpan]; norm_num
    · simp [circleSpans] at hj; omega
  continuous_seams := fun j hj ↦ by
    rcases j with _ | _ | _ | j
    on_goal 4 => simp [circleSpans] at hj; omega
    all_goals exact quarter_seam _ _ _ dir hdir (fun h ↦ by simp [h]) (fun h ↦ by simp [h])

private lemma circlePiece_tMin (d : ℝ) (hd : d = 1 ∨ d = -1) : (circlePiece d hd).tMin = 0 := by
  simp [RationalSplinePiece.tMin_def, circlePiece, circleSpans, quarterArcSpan]
private lemma circlePiece_tMax (d : ℝ) (hd : d = 1 ∨ d = -1) : (circlePiece d hd).tMax = 4 := by
  simp [RationalSplinePiece.tMax_def, circlePiece, circleSpans, quarterArcSpan]; norm_num
private lemma circlePiece_eval_span (d : ℝ) (hd : d = 1 ∨ d = -1) (t : ℝ) (j : ℕ) (hj : j < 4)
    (h0 : (j : ℝ) ≤ t) (h1 : t ≤ (j : ℝ) + 1) : (circlePiece d hd).eval t =
      ((circlePiece d hd).spans[j]'(by simpa [circlePiece, circleSpans] using hj)).eval t := by
  refine (circlePiece d hd).eval_eq_of_mem_Icc (by simpa [circlePiece, circleSpans] using hj) ?_
  rcases j with _ | _ | _ | _ | j
  on_goal 5 => omega
  all_goals exact ⟨by simp only [circlePiece, circleSpans, List.getElem_cons_zero,
      List.getElem_cons_succ, quarterArcSpan]; norm_num at *; linarith,
    by simp only [circlePiece, circleSpans, List.getElem_cons_zero, List.getElem_cons_succ,
      quarterArcSpan]; norm_num at *; linarith⟩
private lemma circlePieceCCW_eval_add (k : ℕ) (hk : k < 4) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (circlePiece 1 (Or.inl rfl)).eval (s + k) = Complex.I ^ k * baseCircleArc s := by
  rw [circlePiece_eval_span 1 _ (s + k) k hk (by linarith) (by linarith)]
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  rcases k with _ | _ | _ | _ | k
  on_goal 5 => omega
  all_goals simp [circlePiece, circleSpans, quarterArcSpan_eval_ccw, Complex.I_sq, hI3]
private lemma circlePieceCCW_eval_halfOpen {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 4) :
    let p := circlePiece 1 (Or.inl rfl)
    (t < 1 ∧ 0 < (p.eval t).re ∧ 0 ≤ (p.eval t).im ∧ p.eval t = baseCircleArc t) ∨
    (1 ≤ t ∧ t < 2 ∧ (p.eval t).re ≤ 0 ∧ 0 < (p.eval t).im ∧
      p.eval t = Complex.I * baseCircleArc (t - 1)) ∨
    (2 ≤ t ∧ t < 3 ∧ (p.eval t).re < 0 ∧ (p.eval t).im ≤ 0 ∧ p.eval t = -baseCircleArc (t - 2)) ∨
    (3 ≤ t ∧ t < 4 ∧ 0 ≤ (p.eval t).re ∧ (p.eval t).im < 0 ∧
      p.eval t = -Complex.I * baseCircleArc (t - 3)) := by
  intro p; rcases lt_or_ge t 1 with h01 | h1
  · have hq := baseCircleArc_quadrant ht.1 h01
    have hz : p.eval t = baseCircleArc t := by
      simpa using circlePieceCCW_eval_add 0 (by decide) ht.1 h01.le
    exact Or.inl ⟨h01, hz ▸ hq.1, hz ▸ hq.2, hz⟩
  · rcases lt_or_ge t 2 with h12 | h2
    · have hq := baseCircleArc_quadrant (s := t - 1) (by linarith) (by linarith)
      have hz : p.eval t = Complex.I * baseCircleArc (t - 1) := by
        simpa [sub_add_cancel] using
          circlePieceCCW_eval_add 1 (by decide) (s := t - 1) (by linarith) (by linarith)
      exact Or.inr (Or.inl ⟨h1, h12, by rw [hz]; simp [hq.2], by rw [hz]; simp [hq.1], hz⟩)
    · rcases lt_or_ge t 3 with h23 | h3
      · have hq := baseCircleArc_quadrant (s := t - 2) (by linarith) (by linarith)
        have hz : p.eval t = -baseCircleArc (t - 2) := by
          simpa [sub_add_cancel, Complex.I_sq] using
            circlePieceCCW_eval_add 2 (by decide) (s := t - 2) (by linarith) (by linarith)
        exact Or.inr (Or.inr (Or.inl ⟨h2, h23, by rw [hz]; simp; linarith [hq.1],
          by rw [hz]; simp; linarith [hq.2], hz⟩))
      · have hq := baseCircleArc_quadrant (s := t - 3) (by linarith) (by linarith [ht.2])
        have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
          rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
        have hz : p.eval t = -Complex.I * baseCircleArc (t - 3) := by
          simpa [sub_add_cancel, hI3] using
            circlePieceCCW_eval_add 3 (by decide) (s := t - 3) (by linarith) (by linarith [ht.2])
        exact Or.inr (Or.inr (Or.inr ⟨h3, ht.2, by rw [hz]; simp [hq.2],
          by rw [hz]; simp; linarith [hq.1], hz⟩))

/-- Four-arc degree-2 rational NURBS parametrization of the counterclockwise unit circle on
`[0, 4]`. -/
def unitCircleNurbsCurve : RationalSplineCurve where
  pieces := [circlePiece 1 (Or.inl rfl)]; nonempty := by simp
  contiguous := fun _ hk ↦ by simp at hk
  continuous_seams := fun _ hk ↦ by simp at hk
  closed := by
    simp only [List.head_cons, List.getLast_singleton, circlePiece_tMin, circlePiece_tMax,
      RationalSplinePiece.evalList_singleton]
    have h0 := circlePieceCCW_eval_add 0 (by decide) (s := 0) le_rfl zero_le_one
    have h4 := circlePieceCCW_eval_add 3 (by decide) (s := 1) zero_le_one le_rfl
    norm_num at h0 h4; rw [h0, h4, baseCircleArc_zero, baseCircleArc_one, Complex.I_mul_I]; ring
  injOn := by
    simp only [List.head_cons, List.getLast_singleton, circlePiece_tMin, circlePiece_tMax]
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [RationalSplinePiece.evalList_singleton] at heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rcases circlePieceCCW_eval_halfOpen ht₁ with ⟨_, hr1, hi1, he1⟩ | ⟨_, _, hr1, hi1, he1⟩ |
        ⟨_, _, hr1, hi1, he1⟩ | ⟨_, _, hr1, hi1, he1⟩ <;>
      rcases circlePieceCCW_eval_halfOpen ht₂ with ⟨_, hr2, hi2, he2⟩ | ⟨_, _, hr2, hi2, he2⟩ |
          ⟨_, _, hr2, hi2, he2⟩ | ⟨_, _, hr2, hi2, he2⟩
    · exact baseCircleArc_inj (he1.symm.trans (heq.trans he2))
    all_goals try (exfalso; linarith)
    · have := baseCircleArc_inj (mul_left_cancel₀ Complex.I_ne_zero
        (he1.symm.trans (heq.trans he2))); linarith
    · have := baseCircleArc_inj (neg_inj.mp (he1.symm.trans (heq.trans he2))); linarith
    · have := baseCircleArc_inj (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
        (he1.symm.trans (heq.trans he2))); linarith

/-- Left parameter endpoint `0` of `unitCircleNurbsCurve`. -/
@[simp] theorem unitCircleNurbsCurve_tMin : unitCircleNurbsCurve.tMin = 0 := by
  rw [RationalSplineCurve.tMin_def]; exact circlePiece_tMin 1 (Or.inl rfl)

/-- Right parameter endpoint `4` of `unitCircleNurbsCurve`. -/
@[simp] theorem unitCircleNurbsCurve_tMax : unitCircleNurbsCurve.tMax = 4 := by
  rw [RationalSplineCurve.tMax_def]; exact circlePiece_tMax 1 (Or.inl rfl)

/-- Flattened spans of `unitCircleNurbsCurve`. -/
theorem unitCircleNurbsCurve_allSpans : unitCircleNurbsCurve.allSpans = circleSpans 1 := by
  simp [RationalSplineCurve.allSpans_def, unitCircleNurbsCurve, circlePiece]

private lemma unitCircleNurbsCurve_eval (t : ℝ) :
    unitCircleNurbsCurve.eval t = (circlePiece 1 (Or.inl rfl)).eval t := by
  simp [RationalSplineCurve.eval_def, unitCircleNurbsCurve]

/-- The trace of `unitCircleNurbsCurve` is the unit circle `Metric.sphere 0 1`. -/
theorem unitCircleNurbsCurve_trace : unitCircleNurbsCurve.trace = Metric.sphere (0 : ℂ) 1 := by
  ext z; rw [RationalSplineCurve.trace_def, unitCircleNurbsCurve_tMin, unitCircleNurbsCurve_tMax]
  simp only [Set.mem_image, Set.mem_Icc, unitCircleNurbsCurve_eval]; constructor
  · rintro ⟨t, ht, rfl⟩; rw [Metric.mem_sphere, dist_zero_right]
    rcases eq_or_lt_of_le ht.2 with rfl | ht4
    · rw [← unitCircleNurbsCurve_eval 4, ← unitCircleNurbsCurve_tMax,
        ← unitCircleNurbsCurve.eval_closed, unitCircleNurbsCurve_tMin, unitCircleNurbsCurve_eval]
      have h0 : (circlePiece 1 (Or.inl rfl)).eval 0 = 1 := by
        simpa [baseCircleArc_zero] using circlePieceCCW_eval_add 0 (by decide) le_rfl zero_le_one
      simp [h0]
    · rcases circlePieceCCW_eval_halfOpen ⟨ht.1, ht4⟩ with
        ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;>
        simp [h, baseCircleArc_norm]
  · intro hz; have hnorm1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := by rw [hnorm1, one_pow]
      rw [Complex.sq_norm, Complex.normSq_apply] at hsq; simpa [sq] using hsq
    have rot_branch : ∀ k < 4, ∀ w : ℂ, ‖w‖ = 1 → 0 < w.re → 0 ≤ w.im → Complex.I ^ k * w = z →
        ∃ t ∈ Set.Icc (0 : ℝ) 4, (circlePiece 1 (Or.inl rfl)).eval t = z :=
      fun k hk w hw hrw hiw hmul ↦ by
        obtain ⟨s, hs, hse⟩ := baseCircleArc_surj
          (by simpa [Metric.mem_sphere, dist_zero_right] using hw) hrw hiw
        refine ⟨s + k, ⟨by linarith [hs.1], by
          linarith [hs.2, show (k : ℝ) ≤ 3 from by exact_mod_cast (by omega : k ≤ 3)]⟩, ?_⟩
        rw [circlePieceCCW_eval_add k hk hs.1 hs.2.le, hse, hmul]
    have hq4 : z.re ≥ 0 → z.im < 0 → ∃ t ∈ Set.Icc (0 : ℝ) 4,
        (circlePiece 1 (Or.inl rfl)).eval t = z := fun hr hi ↦
      rot_branch 3 (by decide) (Complex.I * z) (by simp [hnorm1]) (by simpa using hi)
        (by simpa using hr) (by rw [show (Complex.I : ℂ) ^ 3 * (Complex.I * z) =
          (Complex.I ^ 2) ^ 2 * z by ring, Complex.I_sq]; norm_num)
    rcases lt_or_ge 0 z.re with hr | hr <;> rcases lt_or_ge 0 z.im with hi | hi
    · exact rot_branch 0 (by decide) z hnorm1 hr hi.le (by simp)
    · rcases eq_or_lt_of_le hi with hi0 | hlt
      exacts [rot_branch 0 (by decide) z hnorm1 hr hi0.symm.le (by simp), hq4 hr.le hlt]
    · exact rot_branch 1 (by decide) (-Complex.I * z) (by simp [hnorm1]) (by simpa using hi)
        (by simpa using hr) (by rw [pow_one, ← mul_assoc, mul_neg, Complex.I_mul_I]; ring)
    · rcases eq_or_lt_of_le hr with hr0 | hlt
      · rcases eq_or_lt_of_le hi with hi0 | hilt
        · rw [hr0, hi0] at hnorm; norm_num at hnorm
        · exact hq4 hr0.symm.le hilt
      · exact rot_branch 2 (by decide) (-z) (by simp [hnorm1])
          (by simpa using hlt) (by simpa using hi) (by rw [Complex.I_sq]; ring)

/-- The interior domain enclosed by `unitCircleNurbsCurve` is `Metric.ball 0 1`. -/
theorem unitCircleNurbsCurve_domain : unitCircleNurbsCurve.domain = Metric.ball (0 : ℂ) 1 := by
  rw [RationalSplineCurve.domain_def, unitCircleNurbsCurve_trace,
    TauCeti.filledHull_sphere 0 zero_le_one, Metric.closedBall_sdiff_sphere]

/-- Degree-2 NURBS span on `[0, 1]` with clamped uniform knots `(0, 0, 0, 1, 1, 1)`, weights
`(1, 1, 2)`, and control points `(1, 1 + I, I)`. -/
def circleNurbsArc1 : NurbsSpan where
  t0 := 0; t1 := 1; ht := zero_lt_one; degree := 2; numCtrl := 3
  knots := BSpline.clampedUniformKnot 2 2 0 1
  knots_mono := BSpline.monotone_clampedUniformKnot 2 2 zero_le_one
  knots_free := fun j ↦ by
    by_cases hj : j ≤ 2
    exacts [Or.inl (BSpline.clampedUniformKnot_of_le 2 2 0 1 hj).le,
      Or.inr (BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by omega)).ge]
  ctrl := ![1, 1 + Complex.I, Complex.I]; weight := ![1, 1, 2]
  weight_pos := fun i ↦ by fin_cases i <;> norm_num
  partition := fun t ht ↦ by
    have hk2 : BSpline.clampedUniformKnot 2 2 0 1 2 = 0 :=
      BSpline.clampedUniformKnot_of_le 2 2 0 1 le_rfl
    have hk3 : BSpline.clampedUniformKnot 2 2 0 1 3 = 1 :=
      BSpline.clampedUniformKnot_of_ge (by decide) 0 1 le_rfl
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ BSpline.basis (BSpline.clampedUniformKnot 2 2 0 1) 2 i t) 3]
    exact BSpline.sum_basis_eq_one (BSpline.monotone_clampedUniformKnot 2 2 zero_le_one) le_rfl
      ⟨hk2 ▸ ht.1.le, hk3 ▸ ht.2⟩

/-- The degree-2 NURBS span `circleNurbsArc1` agrees with `unitCircleNurbsCurve.eval` on `[0, 1]`
and with `NURBS.point` on `(0, 1)`. -/
theorem circleNurbsArc1_eq_unitCircleNurbsCurve : (∀ t ∈ Set.Icc (0 : ℝ) 1,
      circleNurbsArc1.toRationalSplineSpan.eval t = unitCircleNurbsCurve.eval t) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, NURBS.point circleNurbsArc1.weight
        (fun i ↦ BSpline.basis circleNurbsArc1.knots circleNurbsArc1.degree i.val t)
        circleNurbsArc1.ctrl = unitCircleNurbsCurve.eval t) := by
  have heval : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      circleNurbsArc1.toRationalSplineSpan.eval t = unitCircleNurbsCurve.eval t := by
    intro t ht
    have hk : ∀ j, BSpline.clampedUniformKnot 2 2 0 1 j = if j ≤ 2 then 0 else 1 := fun j ↦ by
      by_cases hj : j ≤ 2
      · rw [ite_eq_left hj, BSpline.clampedUniformKnot_of_le 2 2 0 1 hj]
      · rw [ite_eq_right hj, BSpline.clampedUniformKnot_of_ge (by decide) 0 1 (by omega)]
    have hpoly : ∀ f : ℕ → ℝ, (∑ i ∈ Finset.range 3, Polynomial.C (f i) *
        BSpline.basisPoly (BSpline.clampedUniformKnot 2 2 0 1) 0 1 2 i) =
        Polynomial.C (f 0) * (1 - Polynomial.X) ^ 2 + Polynomial.C (f 1) * (2 * Polynomial.X *
          (1 - Polynomial.X)) + Polynomial.C (f 2) * Polynomial.X ^ 2 := fun f ↦ by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, BSpline.basisPoly_succ,
        BSpline.basisPoly_zero, hk]; norm_num; ring
    have hspan : circleNurbsArc1.toRationalSplineSpan.u = 1 - Polynomial.X ^ 2 ∧
        circleNurbsArc1.toRationalSplineSpan.w = 2 * Polynomial.X ∧
        circleNurbsArc1.toRationalSplineSpan.v = 1 + Polynomial.X ^ 2 ∧
        circleNurbsArc1.toRationalSplineSpan.z = 1 + Polynomial.X ^ 2 := by
      dsimp [NurbsSpan.toRationalSplineSpan, nurbsRationalSplineSpan, circleNurbsArc1]
      rw [hpoly, hpoly, hpoly]; refine ⟨by norm_num; ring, by norm_num [Polynomial.C_ofNat]; ring,
        by norm_num [Polynomial.C_ofNat]; ring, by norm_num [Polynomial.C_ofNat]; ring⟩
    rw [show unitCircleNurbsCurve.eval t = baseCircleArc t from by
      rw [unitCircleNurbsCurve_eval]; simpa using circlePieceCCW_eval_add 0 (by decide) ht.1 ht.2]
    exact Complex.ext (by simp [RationalSplineSpan.eval_re, RationalSplineSpan.alpha_def, hspan.1,
      hspan.2.2.1, baseCircleArc_re]) (by simp [RationalSplineSpan.eval_im,
      RationalSplineSpan.beta_def, hspan.2.1, hspan.2.2.2, baseCircleArc_im])
  refine ⟨heval, fun t ht ↦ ?_⟩
  rw [circleNurbsArc1.eval_eq_nurbsPoint ht, heval t (Set.Ioo_subset_Icc_self ht)]

private lemma circlePieceCW_eval_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    (circlePiece (-1) (Or.inr rfl)).eval t = star ((circlePiece 1 (Or.inl rfl)).eval t) := by
  have step : ∀ j : ℕ, j < 4 → (j : ℝ) ≤ t → t ≤ (j : ℝ) + 1 →
      (circlePiece (-1) (Or.inr rfl)).eval t = star ((circlePiece 1 (Or.inl rfl)).eval t) := by
    intro j hj h0 h1
    rw [circlePiece_eval_span (-1) _ t j hj h0 h1, circlePiece_eval_span 1 _ t j hj h0 h1]
    rcases j with _ | _ | _ | _ | j
    on_goal 5 => omega
    all_goals simp [circlePiece, circleSpans, quarterArcSpan_eval_cw, quarterArcSpan_eval_ccw]
  rcases le_or_gt t 1 with h1 | h1
  · exact step 0 (by decide) (by norm_num; linarith [ht.1]) (by norm_num; linarith)
  · rcases le_or_gt t 2 with h2 | h2
    · exact step 1 (by decide) (by norm_num; linarith) (by norm_num; linarith)
    · rcases le_or_gt t 3 with h3 | h3
      · exact step 2 (by decide) (by norm_num; linarith) (by norm_num; linarith)
      · exact step 3 (by decide) (by norm_num; linarith) (by norm_num; linarith [ht.2])

/-- Clockwise degree-2 rational NURBS parametrization of the unit circle on `[0, 4]`. -/
def unitCircleNurbsClockwise : RationalSplineCurve where
  pieces := [circlePiece (-1) (Or.inr rfl)]; nonempty := by simp
  contiguous := fun _ hk ↦ by simp at hk
  continuous_seams := fun _ hk ↦ by simp at hk
  closed := by
    simp only [List.head_cons, List.getLast_singleton, circlePiece_tMin, circlePiece_tMax,
      RationalSplinePiece.evalList_singleton]
    rw [circlePieceCW_eval_eq ⟨le_rfl, by norm_num⟩, circlePieceCW_eval_eq ⟨by norm_num, le_rfl⟩]
    exact congrArg star (by simpa [unitCircleNurbsCurve, circlePiece_tMin, circlePiece_tMax] using
      unitCircleNurbsCurve.closed)
  injOn := by
    simp only [List.head_cons, List.getLast_singleton, circlePiece_tMin, circlePiece_tMax]
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [RationalSplinePiece.evalList_singleton] at heq
    rw [circlePieceCW_eval_eq ⟨ht₁.1, ht₁.2.le⟩, circlePieceCW_eval_eq ⟨ht₂.1, ht₂.2.le⟩] at heq
    have hinj := unitCircleNurbsCurve.injOn
      (by simpa [unitCircleNurbsCurve, circlePiece_tMin, circlePiece_tMax] using ht₁)
      (by simpa [unitCircleNurbsCurve, circlePiece_tMin, circlePiece_tMax] using ht₂)
    apply hinj
    simpa [unitCircleNurbsCurve] using star_injective heq

/-- Left parameter endpoint `0` of `unitCircleNurbsClockwise`. -/
@[simp] theorem unitCircleNurbsClockwise_tMin : unitCircleNurbsClockwise.tMin = 0 := by
  rw [RationalSplineCurve.tMin_def]; exact circlePiece_tMin (-1) (Or.inr rfl)

/-- Right parameter endpoint `4` of `unitCircleNurbsClockwise`. -/
@[simp] theorem unitCircleNurbsClockwise_tMax : unitCircleNurbsClockwise.tMax = 4 := by
  rw [RationalSplineCurve.tMax_def]; exact circlePiece_tMax (-1) (Or.inr rfl)

/-- On `[0, 4]`, `unitCircleNurbsClockwise.eval` is the complex conjugate of
`unitCircleNurbsCurve.eval`. -/
theorem unitCircleNurbsClockwise_eval_eq_star {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    unitCircleNurbsClockwise.eval t = star (unitCircleNurbsCurve.eval t) := by
  simpa [RationalSplineCurve.eval_def, unitCircleNurbsClockwise, unitCircleNurbsCurve] using
    circlePieceCW_eval_eq ht

/-- The trace of `unitCircleNurbsClockwise` is the unit circle `Metric.sphere 0 1`. -/
theorem unitCircleNurbsClockwise_trace :
    unitCircleNurbsClockwise.trace = Metric.sphere (0 : ℂ) 1 := by
  have himg : unitCircleNurbsClockwise.trace = star '' unitCircleNurbsCurve.trace := by
    ext z; simp only [RationalSplineCurve.trace_def, Set.mem_image, unitCircleNurbsClockwise_tMin,
      unitCircleNurbsClockwise_tMax, unitCircleNurbsCurve_tMin, unitCircleNurbsCurve_tMax,
      Set.mem_Icc]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨unitCircleNurbsCurve.eval t, ⟨t, ht, rfl⟩,
      h ▸ (unitCircleNurbsClockwise_eval_eq_star ht).symm⟩,
      fun ⟨w, ⟨t, ht, hw⟩, h⟩ ↦ ⟨t, ht, by
        rw [← h, ← hw]; exact unitCircleNurbsClockwise_eval_eq_star ht⟩⟩
  rw [himg, unitCircleNurbsCurve_trace]; ext z
  simp only [Set.mem_image, Metric.mem_sphere, dist_zero_right]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ by rw [← heq, norm_star, hw],
    fun hz ↦ ⟨star z, by simpa using hz, star_star z⟩⟩

/-- The interior domain enclosed by `unitCircleNurbsClockwise` is `Metric.ball 0 1`. -/
theorem unitCircleNurbsClockwise_domain :
    unitCircleNurbsClockwise.domain = Metric.ball (0 : ℂ) 1 := by
  rw [RationalSplineCurve.domain_def, unitCircleNurbsClockwise_trace,
    TauCeti.filledHull_sphere 0 zero_le_one, Metric.closedBall_sdiff_sphere]

/-- Flattened spans of `unitCircleNurbsClockwise`. -/
theorem unitCircleNurbsClockwise_allSpans :
    unitCircleNurbsClockwise.allSpans = circleSpans (-1) := by
  simp [RationalSplineCurve.allSpans_def, unitCircleNurbsClockwise, circlePiece]

private lemma natDegree_lin_sub {p q : Polynomial ℝ} (hp : p.natDegree ≤ 1) (hq : q.natDegree ≤ 1) :
    (p - q).natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans (max_le hp hq)

/-- List of four linear rational spans tracing the unit diamond on `[0, 4]`. -/
def diamondSpans : List RationalSplineSpan :=
  [ linearSpan 0 1 zero_lt_one (1 - Polynomial.X) Polynomial.X
      (by exact natDegree_lin_sub (by simp) Polynomial.natDegree_X_le) (by simp),
    linearSpan 1 2 one_lt_two (1 - Polynomial.X) (2 - Polynomial.X)
      (by exact natDegree_lin_sub (by simp) Polynomial.natDegree_X_le)
      (by exact natDegree_lin_sub (by simp) Polynomial.natDegree_X_le),
    linearSpan 2 3 (by norm_num) (Polynomial.X - 3) (2 - Polynomial.X)
      (by exact natDegree_lin_sub Polynomial.natDegree_X_le (by simp))
      (by exact natDegree_lin_sub (by simp) Polynomial.natDegree_X_le),
    linearSpan 3 4 (by norm_num) (Polynomial.X - 3) (Polynomial.X - 4)
      (by exact natDegree_lin_sub Polynomial.natDegree_X_le (by simp))
      (by exact natDegree_lin_sub Polynomial.natDegree_X_le (by simp)) ]

/-- Explicit length and polynomial components of the four spans in `diamondSpans`. -/
theorem diamondSpans_components :
    ∃ hlen : diamondSpans.length = 4,
      ((diamondSpans[0]'(by omega)).t0 = 0 ∧ (diamondSpans[0]'(by omega)).t1 = 1 ∧
        (diamondSpans[0]'(by omega)).u = 1 - Polynomial.X ∧ (diamondSpans[0]'(by omega)).v = 1 ∧
        (diamondSpans[0]'(by omega)).w = Polynomial.X ∧ (diamondSpans[0]'(by omega)).z = 1) ∧
      ((diamondSpans[1]'(by omega)).t0 = 1 ∧ (diamondSpans[1]'(by omega)).t1 = 2 ∧
        (diamondSpans[1]'(by omega)).u = 1 - Polynomial.X ∧ (diamondSpans[1]'(by omega)).v = 1 ∧
        (diamondSpans[1]'(by omega)).w = 2 - Polynomial.X ∧ (diamondSpans[1]'(by omega)).z = 1) ∧
      ((diamondSpans[2]'(by omega)).t0 = 2 ∧ (diamondSpans[2]'(by omega)).t1 = 3 ∧
        (diamondSpans[2]'(by omega)).u = Polynomial.X - 3 ∧ (diamondSpans[2]'(by omega)).v = 1 ∧
        (diamondSpans[2]'(by omega)).w = 2 - Polynomial.X ∧ (diamondSpans[2]'(by omega)).z = 1) ∧
      ((diamondSpans[3]'(by omega)).t0 = 3 ∧ (diamondSpans[3]'(by omega)).t1 = 4 ∧
        (diamondSpans[3]'(by omega)).u = Polynomial.X - 3 ∧ (diamondSpans[3]'(by omega)).v = 1 ∧
        (diamondSpans[3]'(by omega)).w = Polynomial.X - 4 ∧
          (diamondSpans[3]'(by omega)).z = 1) := by
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- Single-piece representation of the unit diamond on `[0, 4]`. -/
def diamondPiece : RationalSplinePiece where
  spans := diamondSpans; nonempty := by simp [diamondSpans]
  contiguous := fun j hj ↦ by
    rcases j with _ | _ | _ | j
    on_goal 4 => simp [diamondSpans] at hj; omega
    all_goals simp [diamondSpans, linearSpan]
  continuous_seams := fun j hj ↦ by
    rcases j with _ | _ | _ | j
    on_goal 4 => simp [diamondSpans] at hj; omega
    all_goals (simp [diamondSpans, linearSpan, RationalSplineSpan.eval_def,
      RationalSplineSpan.alpha_def, RationalSplineSpan.beta_def]; norm_num)

private lemma diamondPiece_eval_cases {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 4) :
    (t ≤ 1 → diamondPiece.eval t = ((1 - t : ℝ) : ℂ) + (t : ℂ) * Complex.I) ∧
    (1 ≤ t → t ≤ 2 → diamondPiece.eval t = ((1 - t : ℝ) : ℂ) + ((2 - t : ℝ) : ℂ) * Complex.I) ∧
    (2 ≤ t → t ≤ 3 → diamondPiece.eval t = ((t - 3 : ℝ) : ℂ) + ((2 - t : ℝ) : ℂ) * Complex.I) ∧
    (3 ≤ t → diamondPiece.eval t = ((t - 3 : ℝ) : ℂ) + ((t - 4 : ℝ) : ℂ) * Complex.I) := by
  have mk : ∀ j (hj : j < 4), t ∈ Set.Icc diamondSpans[j].t0 diamondSpans[j].t1 →
      diamondPiece.eval t = diamondSpans[j].eval t := fun j hj h ↦
    diamondPiece.eval_eq_of_mem_Icc (j := j) (by simpa [diamondPiece, diamondSpans] using hj) h
  refine ⟨fun h1 ↦ ?_, fun h1 h2 ↦ ?_, fun h2 h3 ↦ ?_, fun h3 ↦ ?_⟩ <;>
    [rw [mk 0 (by decide) (by simpa [diamondSpans, linearSpan] using ⟨ht.1, h1⟩)];
     rw [mk 1 (by decide) (by simpa [diamondSpans, linearSpan] using ⟨h1, h2⟩)];
     rw [mk 2 (by decide) (by simpa [diamondSpans, linearSpan] using ⟨h2, h3⟩)];
     rw [mk 3 (by decide) (by simpa [diamondSpans, linearSpan] using ⟨h3, ht.2⟩)]] <;>
    simp [diamondSpans, linearSpan, RationalSplineSpan.eval_def,
      RationalSplineSpan.alpha_def, RationalSplineSpan.beta_def]

private lemma diamondPiece_tMin : diamondPiece.tMin = 0 := by
  simp [RationalSplinePiece.tMin_def, diamondPiece, diamondSpans, linearSpan]
private lemma diamondPiece_tMax : diamondPiece.tMax = 4 := by
  simp [RationalSplinePiece.tMax_def, diamondPiece, diamondSpans, linearSpan]

/-- Piecewise-linear rational spline curve tracing the unit diamond on `[0, 4]`. -/
def unitDiamondCurve : RationalSplineCurve where
  pieces := [diamondPiece]; nonempty := by simp
  contiguous := fun _ hk ↦ by simp at hk
  continuous_seams := fun _ hk ↦ by simp at hk
  closed := by
    simp only [List.head_cons, List.getLast_singleton, diamondPiece_tMin, diamondPiece_tMax,
      RationalSplinePiece.evalList_singleton]
    rw [(diamondPiece_eval_cases ⟨le_rfl, by norm_num⟩).1 (by norm_num),
      (diamondPiece_eval_cases ⟨by norm_num, le_rfl⟩).2.2.2 (by norm_num)]; norm_num
  injOn := by
    simp only [List.head_cons, List.getLast_singleton, diamondPiece_tMin, diamondPiece_tMax]
    have hq : ∀ t ∈ Set.Ico (0 : ℝ) 4,
        (0 < (diamondPiece.eval t).re ∧ 0 ≤ (diamondPiece.eval t).im ∧
          (diamondPiece.eval t).im = t) ∨
        ((diamondPiece.eval t).re ≤ 0 ∧ 0 < (diamondPiece.eval t).im ∧
          (diamondPiece.eval t).re = 1 - t) ∨
        ((diamondPiece.eval t).re < 0 ∧ (diamondPiece.eval t).im ≤ 0 ∧
          (diamondPiece.eval t).re = t - 3) ∨
        (0 ≤ (diamondPiece.eval t).re ∧ (diamondPiece.eval t).im < 0 ∧
          (diamondPiece.eval t).re = t - 3) := by
      intro t ht; have hc := diamondPiece_eval_cases ⟨ht.1, ht.2.le⟩
      rcases lt_or_ge t 1 with h1 | h1
      · have h := hc.1 h1.le; exact Or.inl ⟨by simp [h]; linarith, by simp [h, ht.1], by simp [h]⟩
      · rcases lt_or_ge t 2 with h2 | h2
        · have h := hc.2.1 h1 h2.le
          exact Or.inr (Or.inl ⟨by simp [h]; linarith, by simp [h]; linarith, by simp [h]⟩)
        · rcases lt_or_ge t 3 with h3 | h3
          · have h := hc.2.2.1 h2 h3.le
            exact Or.inr (Or.inr (Or.inl
              ⟨by simp [h]; linarith, by simp [h]; linarith, by simp [h]⟩))
          · have h := hc.2.2.2 h3
            exact Or.inr (Or.inr (Or.inr
              ⟨by simp [h]; linarith, by simp [h]; linarith [ht.2], by simp [h]⟩))
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [RationalSplinePiece.evalList_singleton] at heq
    have hre := congrArg Complex.re heq; have him := congrArg Complex.im heq
    rcases hq t₁ ht₁ with ⟨hr1, hi1, he1⟩ | ⟨hr1, hi1, he1⟩ | ⟨hr1, hi1, he1⟩ | ⟨hr1, hi1, he1⟩ <;>
      rcases hq t₂ ht₂ with ⟨hr2, hi2, he2⟩ | ⟨hr2, hi2, he2⟩ |
          ⟨hr2, hi2, he2⟩ | ⟨hr2, hi2, he2⟩ <;> linarith

/-- Left parameter endpoint `0` of `unitDiamondCurve`. -/
@[simp] theorem unitDiamondCurve_tMin : unitDiamondCurve.tMin = 0 := by
  rw [RationalSplineCurve.tMin_def]; exact diamondPiece_tMin

/-- Right parameter endpoint `4` of `unitDiamondCurve`. -/
@[simp] theorem unitDiamondCurve_tMax : unitDiamondCurve.tMax = 4 := by
  rw [RationalSplineCurve.tMax_def]; exact diamondPiece_tMax

/-- Flattened spans of `unitDiamondCurve`. -/
theorem unitDiamondCurve_allSpans : unitDiamondCurve.allSpans = diamondSpans := by
  simp [RationalSplineCurve.allSpans_def, unitDiamondCurve, diamondPiece]

private lemma unitDiamondCurve_eval (t : ℝ) : unitDiamondCurve.eval t = diamondPiece.eval t := by
  simp [RationalSplineCurve.eval_def, unitDiamondCurve]

/-- Characterization of `unitDiamondCurve.trace` as `{z : ℂ | |z.re| + |z.im| = 1}`. -/
theorem mem_unitDiamondCurve_trace_iff (z : ℂ) :
    z ∈ unitDiamondCurve.trace ↔ |z.re| + |z.im| = 1 := by
  rw [RationalSplineCurve.trace_def, unitDiamondCurve_tMin, unitDiamondCurve_tMax]
  simp only [Set.mem_image, Set.mem_Icc, unitDiamondCurve_eval]; constructor
  · rintro ⟨t, ht, rfl⟩; have hc := diamondPiece_eval_cases ht
    rcases le_or_gt t 1 with h1 | h1
    · rw [hc.1 h1]; simp [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg ht.1]
    · rcases le_or_gt t 2 with h2 | h2
      · rw [hc.2.1 h1.le h2]
        simp [abs_of_nonpos (sub_nonpos.mpr h1.le), abs_of_nonneg (sub_nonneg.mpr h2)]; ring
      · rcases le_or_gt t 3 with h3 | h3
        · rw [hc.2.2.1 h2.le h3]
          simp [abs_of_nonpos (sub_nonpos.mpr h3), abs_of_nonpos (sub_nonpos.mpr h2.le)]; ring
        · rw [hc.2.2.2 h3.le]
          simp [abs_of_nonneg (sub_nonneg.mpr h3.le), abs_of_nonpos (sub_nonpos.mpr ht.2)]; ring
  · intro h1; by_cases hre : 0 ≤ z.re <;> by_cases him : 0 ≤ z.im
    · rw [abs_of_nonneg hre, abs_of_nonneg him] at h1; refine ⟨z.im, ⟨him, by linarith⟩, by
        rw [(diamondPiece_eval_cases ⟨him, by linarith⟩).1 (by linarith)]
        exact Complex.ext (by simp; linarith) (by simp)⟩
    · rw [abs_of_nonneg hre, abs_of_neg (not_le.mp him)] at h1
      refine ⟨4 + z.im, ⟨by linarith, by linarith⟩, by
        rw [(diamondPiece_eval_cases ⟨by linarith, by linarith⟩).2.2.2 (by linarith)]
        exact Complex.ext (by simp; linarith) (by simp)⟩
    · rw [abs_of_neg (not_le.mp hre), abs_of_nonneg him] at h1
      refine ⟨1 - z.re, ⟨by linarith, by linarith⟩, by
        rw [(diamondPiece_eval_cases ⟨by linarith, by linarith⟩).2.1 (by linarith) (by linarith)]
        exact Complex.ext (by simp) (by simp; linarith)⟩
    · rw [abs_of_neg (not_le.mp hre), abs_of_neg (not_le.mp him)] at h1
      refine ⟨2 - z.im, ⟨by linarith, by linarith⟩, by
        rw [(diamondPiece_eval_cases ⟨by linarith, by linarith⟩).2.2.1 (by linarith) (by linarith)]
        exact Complex.ext (by simp; linarith) (by simp)⟩

private lemma diamond_near_bottom {ε : ℝ} (hε : 0 < ε) (s : ℝ) (hs : s = -1 ∨ s = 1) :
    ∃ q ∈ unitDiamondCurve.trace, (s < 0 → q.re < 0) ∧ (0 < s → 0 < q.re) ∧
      dist (((0 : ℂ).re : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I) q < ε := by
  set δ := min (ε / 4) (1 / 2); have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have ht_mem : 3 + s * δ ∈ Set.Icc (0 : ℝ) 4 := by
    rcases hs with rfl | rfl <;> constructor <;> linarith [min_le_right (ε / 4) (1 / 2)]
  let q : ℂ := unitDiamondCurve.eval (3 + s * δ)
  have hq : q = ((s * δ : ℝ) : ℂ) + ((δ - 1 : ℝ) : ℂ) * Complex.I := by
    dsimp [q]; rw [unitDiamondCurve_eval]; rcases hs with rfl | rfl
    · rw [(diamondPiece_eval_cases ht_mem).2.2.1 (by linarith [min_le_right (ε / 4) (1 / 2)])
        (by linarith)]; exact Complex.ext (by simp) (by simp; ring)
    · rw [(diamondPiece_eval_cases ht_mem).2.2.2 (by linarith)]
      exact Complex.ext (by simp) (by simp; ring)
  refine ⟨q, by rw [RationalSplineCurve.trace_def]; exact ⟨3 + s * δ,
      by simpa [unitDiamondCurve_tMin, unitDiamondCurve_tMax] using ht_mem, rfl⟩,
    fun _ ↦ by rw [hq]; simp; nlinarith, fun _ ↦ by rw [hq]; simp; nlinarith, ?_⟩
  rw [dist_eq_norm, show ((0 : ℂ).re : ℂ) + ((-1 : ℝ) : ℂ) * Complex.I - q =
      ((-s * δ : ℝ) : ℂ) - (δ : ℂ) * Complex.I by
    rw [hq]; exact Complex.ext (by simp) (by simp; ring)]
  calc ‖((-s * δ : ℝ) : ℂ) - (δ : ℂ) * Complex.I‖
      ≤ ‖((-s * δ : ℝ) : ℂ)‖ + ‖(δ : ℂ) * Complex.I‖ := norm_sub_le _ _
    _ = δ + δ := by rcases hs with rfl | rfl <;> simp [abs_of_pos hδ_pos]
    _ < ε := by linarith [min_le_left (ε / 4) (1 / 2)]

/-- The origin `0` belongs to `unitDiamondCurve.domain`, via downward vertical ray-crossing. -/
theorem zero_mem_unitDiamondCurve_domain : (0 : ℂ) ∈ unitDiamondCurve.domain := by
  rw [RationalSplineCurve.domain_def]
  refine (Geometry.mem_filledHull_sdiff_iff_odd_of_downwardSegment
    unitDiamondCurve.isJordanCurve_trace (z := 0) (y_bot := -2) (by norm_num) ?_ ?_
    {-1} ?_ ?_ ?_ ?_).mpr (by simp)
  · refine Geometry.notMem_filledHull_of_notMem_reProdIm
      unitDiamondCurve.isJordanCurve_trace.nonempty (x₀ := -1) (x₁ := 1) (y₀ := -1) (y₁ := 1) ?_ ?_
    · intro w hw; rw [mem_unitDiamondCurve_trace_iff] at hw
      exact ⟨abs_le.mp (by linarith [abs_nonneg w.im]), abs_le.mp (by linarith [abs_nonneg w.re])⟩
    · simp [Complex.mem_reProdIm]
  · rw [mem_unitDiamondCurve_trace_iff]; norm_num
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy; norm_num
  · intro y hy hyC; rw [mem_unitDiamondCurve_trace_iff] at hyC
    have hre : (((0 : ℂ).re : ℂ) + (y : ℂ) * Complex.I).re = 0 := by simp
    have him : (((0 : ℂ).re : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [hre, him, _root_.abs_zero, zero_add] at hyC
    rcases abs_eq zero_le_one |>.mp hyC with rfl | rfl
    exacts [False.elim (by norm_num at hy), by simp]
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy
    refine Metric.mem_closure_iff.mpr fun ε hε ↦
      let ⟨q, hqC, hql, _, hd⟩ := diamond_near_bottom hε (-1) (Or.inl rfl)
      ⟨q, ⟨hqC, hql (by norm_num)⟩, hd⟩
  · intro y hy; rw [Finset.mem_singleton] at hy; subst hy
    refine Metric.mem_closure_iff.mpr fun ε hε ↦
      let ⟨q, hqC, _, hqr, hd⟩ := diamond_near_bottom hε 1 (Or.inr rfl)
      ⟨q, ⟨hqC, hqr (by norm_num)⟩, hd⟩

end Papers.arxiv_2201_02393

end
