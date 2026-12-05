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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Wronskian
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Topology.JordanCurve.Interval

/-!
# Rational Spline Curves and Planar Jordan Domains

This module formalizes the parametric rational-spline boundary carriers and foundational
regularity, monotonicity, partition, and one-sided derivative properties from Section 2 of
Alvise Sommariva and Marco Vianello, *"inRS: implementing the indicator function of NURBS-shaped
planar domains"*, `arXiv:2201.02393v1` (`inrs0.tex`, lines 205–338,
Equations (1)–(3) and (5)), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02393.RationalSplineSpan`: local rational spline span
  `(u(t)/v(t), w(t)/z(t))` on `[t0, t1]` (`t0 < t1`) with polynomial degree bounds `(pDeg, qDeg)`
  and nonvanishing denominators, Wronskian numerators `wronskianX`, `wronskianY` of degree at most
  `pDeg + qDeg - 1`, quotient-rule derivatives, smoothness, root finiteness, and constancy/strict
  monotonicity dichotomies on open-root-free subintervals.
* `Papers.arxiv_2201_02393.RationalSplinePiece`: curvilinear boundary side assembled from
  contiguous, seam-continuous `RationalSplineSpan`s.
* `Papers.arxiv_2201_02393.RationalSplineCurve`: closed injective piecewise rational spline curve
  parametrizing a planar Jordan boundary `trace` enclosing the open Jordan domain
  `domain = TauCeti.filledHull trace \ trace`, with vertex indexing, flattened span partitions,
  and one-sided coordinate derivative transfer lemmas.

## Source correspondence

* Equation (1) (, `inrs0.tex:210-214`): `RationalSplineCurve`, `trace`, `domain`,
  `isJordanCurve_trace`.
* Equation (2) (, `inrs0.tex:224-238`): `RationalSplinePiece`,
  `RationalSplineCurve.vertex`, `RationalSplineCurve.vertex_last_eq_zero`,
  `RationalSplineCurve.iUnion_pieces_trace`.
* Equation (3) (, `inrs0.tex:240-245`): `RationalSplineSpan`.
* Equation (5) (, `inrs0.tex:324-338`): `wronskianX`, `wronskianY`,
  `natDegree_wronskianX_le`, `natDegree_wronskianY_le`, `hasDerivAt_alpha`, `hasDerivAt_beta`,
  `strictMonoOn_or_strictAntiOn_alpha_of_no_roots`,
  `strictMonoOn_or_strictAntiOn_beta_of_no_roots`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_02393

/-! ### 0. Generic Contiguous Chain Helpers -/

/-- Evaluate a nonempty chain on the first element whose right endpoint is `≥ t`. -/
def chainEval {α : Type*} (t1 : α → ℝ) (ev : α → ℝ → ℂ) : (xs : List α) → xs ≠ [] → ℝ → ℂ
  | [], h, _ => absurd rfl h
  | [x], _, t => ev x t
  | x :: y :: rest, _, t =>
    if t ≤ t1 x then ev x t else chainEval t1 ev (y :: rest) (List.cons_ne_nil y rest) t

private lemma chain_t0_le {α : Type*} {t0 t1 : α → ℝ} (ht : ∀ a, t0 a < t1 a) {xs : List α}
    (hc : ∀ j (hj : j + 1 < xs.length), t1 xs[j] = t0 xs[j + 1]) {i j : ℕ} (hij : i ≤ j)
    (hj : j < xs.length) : t0 xs[i] ≤ t0 xs[j] := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero hij]
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (Nat.lt_of_succ_lt hj)).trans
        ((ht xs[j]).le.trans (hc j hj).le)

private lemma chain_t0_lt {α : Type*} {t0 t1 : α → ℝ} (ht : ∀ a, t0 a < t1 a) {xs : List α}
    (hc : ∀ j (hj : j + 1 < xs.length), t1 xs[j] = t0 xs[j + 1]) {i j : ℕ} (hij : i < j)
    (hj : j < xs.length) : t0 xs[i] < t0 xs[j] := by
  have hj1 : j - 1 + 1 < xs.length := by omega
  have h1 := chain_t0_le ht hc (Nat.le_sub_one_of_lt hij) (Nat.lt_of_succ_lt hj1)
  have h2 : t0 xs[j - 1] < t0 xs[j - 1 + 1] := by rw [← hc (j - 1) hj1]; exact ht xs[j - 1]
  exact lt_of_le_of_lt h1 (by simpa [show xs[j - 1 + 1] = xs[j] by congr 1; omega] using h2)

private lemma chain_t1_le {α : Type*} {t0 t1 : α → ℝ} (ht : ∀ a, t0 a < t1 a) {xs : List α}
    (hc : ∀ j (hj : j + 1 < xs.length), t1 xs[j] = t0 xs[j + 1]) {i j : ℕ} (hij : i ≤ j)
    (hj : j < xs.length) : t1 xs[i] ≤ t1 xs[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  exacts [le_rfl, (hc i (by omega)) ▸ (chain_t0_le ht hc hlt hj).trans (ht xs[j]).le]

private lemma chainEval_eq_of_mem_Icc {α : Type*} (t0 t1 : α → ℝ) (ht : ∀ a, t0 a < t1 a)
    (ev : α → ℝ → ℂ) : ∀ (xs : List α) (hxs : xs ≠ []),
      (∀ j (hj : j + 1 < xs.length), t1 xs[j] = t0 xs[j + 1]) →
      (∀ j (hj : j + 1 < xs.length), ev xs[j] (t1 xs[j]) = ev xs[j + 1] (t0 xs[j + 1])) →
      ∀ j (hj : j < xs.length) {t : ℝ}, t ∈ Set.Icc (t0 xs[j]) (t1 xs[j]) →
        chainEval t1 ev xs hxs t = ev xs[j] t
  | [], h, _, _, _, _, _, _ => absurd rfl h
  | [_], _, _, _, j, hj, _, _ => by have h0 := Nat.lt_one_iff.mp hj; subst h0; rfl
  | x :: y :: rest, _, hc, hs, j, hj, t, hmem => by
    cases j with
    | zero => exact ite_eq_left hmem.2
    | succ j' =>
      have hj' := Nat.lt_of_succ_lt_succ hj
      have hc' : ∀ k (hk : k + 1 < (y :: rest).length), t1 (y :: rest)[k] =
          t0 (y :: rest)[k + 1] := fun k hk ↦ hc (k + 1) (Nat.succ_lt_succ hk)
      have hs' : ∀ k (hk : k + 1 < (y :: rest).length), ev (y :: rest)[k] (t1 (y :: rest)[k]) =
          ev (y :: rest)[k + 1] (t0 (y :: rest)[k + 1]) :=
        fun k hk ↦ hs (k + 1) (Nat.succ_lt_succ hk)
      have hmem' : t ∈ Set.Icc (t0 (y :: rest)[j']) (t1 (y :: rest)[j']) := by simpa using hmem
      have hxy : t1 x = t0 y := hc 0 (by simp)
      have hxt : t1 x ≤ t := hxy.symm ▸ (chain_t0_le ht hc' (Nat.zero_le j') hj').trans hmem'.1
      change (if t ≤ t1 x then ev x t else chainEval t1 ev (y :: rest) _ t) = ev (y :: rest)[j'] t
      rcases eq_or_lt_of_le hxt with htx | hlt
      · have hj0 : j' = 0 := by
          by_contra hne; have hlt0 := chain_t0_lt ht hc' (Nat.pos_of_ne_zero hne) hj'
          change t0 y < t0 (y :: rest)[j'] at hlt0; linarith [hmem'.1, hxy, htx]
        subst hj0; have hseam0 : ev x (t1 x) = ev y (t0 y) := hs 0 (by simp)
        rw [ite_eq_left htx.symm.le]; change ev x t = ev y t; rw [← htx, hseam0, hxy]
      · rw [ite_eq_right (not_le.mpr hlt)]
        exact chainEval_eq_of_mem_Icc t0 t1 ht ev (y :: rest) (List.cons_ne_nil y rest)
          hc' hs' j' hj' hmem'

private lemma chain_isPiecewiseC1On {α : Type*} (t0 t1 : α → ℝ) (ht : ∀ a, t0 a < t1 a)
    (ev : α → ℝ → ℂ) (hpw : ∀ a, TauCeti.IsPiecewiseC1On (ev a) (t0 a) (t1 a)) :
    ∀ (xs : List α) (hxs : xs ≠ []),
      (∀ j (hj : j + 1 < xs.length), t1 xs[j] = t0 xs[j + 1]) →
      (∀ j (hj : j + 1 < xs.length), ev xs[j] (t1 xs[j]) = ev xs[j + 1] (t0 xs[j + 1])) →
      TauCeti.IsPiecewiseC1On (chainEval t1 ev xs hxs) (t0 (xs.head hxs)) (t1 (xs.getLast hxs))
  | [], h, _, _ => absurd rfl h
  | [x], _, _, _ => by simpa [chainEval, List.head_cons, List.getLast_singleton] using hpw x
  | x :: y :: rest, _, hc, hs => by
    have hc' : ∀ k (hk : k + 1 < (y :: rest).length), t1 (y :: rest)[k] =
        t0 (y :: rest)[k + 1] := fun k hk ↦ hc (k + 1) (Nat.succ_lt_succ hk)
    have hs' : ∀ k (hk : k + 1 < (y :: rest).length), ev (y :: rest)[k] (t1 (y :: rest)[k]) =
        ev (y :: rest)[k + 1] (t0 (y :: rest)[k + 1]) :=
      fun k hk ↦ hs (k + 1) (Nat.succ_lt_succ hk)
    have hright :=
      chain_isPiecewiseC1On t0 t1 ht ev hpw (y :: rest) (List.cons_ne_nil y rest) hc' hs'
    have hxy : t1 x = t0 y := hc 0 (by simp)
    have hbc : t1 x ≤ t1 ((y :: rest).getLast (List.cons_ne_nil y rest)) := by
      rw [List.getLast_eq_getElem]
      exact hxy ▸ (chain_t0_le ht hc' (Nat.zero_le _) (Nat.sub_lt (by simp) Nat.one_pos)).trans
        (ht _).le
    have hjoin : ev x (t1 x) = chainEval t1 ev (y :: rest) (List.cons_ne_nil y rest) (t1 x) := by
      have hev := chainEval_eq_of_mem_Icc t0 t1 ht ev (y :: rest) (List.cons_ne_nil y rest)
        hc' hs' 0 (by simp) (t := t0 y) ⟨le_rfl, (ht y).le⟩
      have hseam0 : ev x (t1 x) = ev y (t0 y) := hs 0 (by simp)
      change ev x (t1 x) = _; rw [hseam0, hxy]; exact hev.symm
    change TauCeti.IsPiecewiseC1On (chainEval t1 ev (y :: rest) _) (t0 y) _ at hright
    rw [← hxy] at hright; simpa [chainEval, List.head_cons, List.getLast_cons] using
      (hpw x).if_le hright (ht x).le hbc hjoin

private lemma chainEval_append_eq {α : Type*} (t0 t1 : α → ℝ) (ht : ∀ a, t0 a < t1 a)
    (ev : α → ℝ → ℂ) : ∀ (xs1 : List α) (h1 : xs1 ≠ []),
      (∀ j (hj : j + 1 < xs1.length), t1 xs1[j] = t0 xs1[j + 1]) →
      ∀ (xs2 : List α) (h2 : xs2 ≠ []) (t : ℝ),
        chainEval t1 ev (xs1 ++ xs2) (List.append_ne_nil_of_left_ne_nil h1 xs2) t =
          if t ≤ t1 (xs1.getLast h1) then chainEval t1 ev xs1 h1 t else chainEval t1 ev xs2 h2 t
  | [], h1, _, _, _, _ => absurd rfl h1
  | [_], _, _, [], h2, _ => absurd rfl h2
  | [_], _, _, _ :: _, _, _ => rfl
  | x :: y :: rest, _, c1, xs2, h2, t => by
    have c1' : ∀ j (hj : j + 1 < (y :: rest).length), t1 (y :: rest)[j] =
        t0 (y :: rest)[j + 1] := fun j hj ↦ c1 (j + 1) (Nat.succ_lt_succ hj)
    have ih := chainEval_append_eq t0 t1 ht ev (y :: rest) (List.cons_ne_nil y rest) c1' xs2 h2 t
    have hlast_le : t1 x ≤ t1 ((y :: rest).getLast (List.cons_ne_nil y rest)) := by
      rw [List.getLast_eq_getElem]; exact (c1 0 (by simp)) ▸
        (chain_t0_le ht c1' (Nat.zero_le _) (Nat.sub_lt (by simp) Nat.one_pos)).trans (ht _).le
    change (if t ≤ t1 x then ev x t else chainEval t1 ev ((y :: rest) ++ xs2) _ t) = _
    by_cases htx : t ≤ t1 x
    · rw [ite_eq_left htx, List.getLast_cons (List.cons_ne_nil y rest),
        ite_eq_left (htx.trans hlast_le)]; exact (ite_eq_left htx).symm
    · rw [ite_eq_right htx, ih, List.getLast_cons (List.cons_ne_nil y rest)]
      change _ = if t ≤ t1 ((y :: rest).getLast _) then (if t ≤ t1 x then ev x t else _) else _
      rw [ite_eq_right htx]

private lemma chain_append_rel {α : Type*} (R : α → α → Prop) {L1 L2 : List α}
    (h1 : L1 ≠ []) (h2 : L2 ≠ [])
    (c1 : ∀ j (hj : j + 1 < L1.length), R L1[j] L1[j + 1])
    (c2 : ∀ j (hj : j + 1 < L2.length), R L2[j] L2[j + 1])
    (hlink : R (L1.getLast h1) (L2.head h2)) :
    ∀ j (hj : j + 1 < (L1 ++ L2).length), R (L1 ++ L2)[j] (L1 ++ L2)[j + 1] := by
  intro j hj; rw [List.length_append] at hj
  by_cases hj1 : j + 1 < L1.length
  · rw [List.getElem_append_left (Nat.lt_of_succ_lt hj1), List.getElem_append_left hj1]
    exact c1 j hj1
  · by_cases hj_eq : j + 1 = L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
        show L1[j] = L1.getLast h1 by rw [List.getLast_eq_getElem]; congr 1; omega,
        show L2[j + 1 - L1.length] = L2.head h2 by rw [List.head_eq_getElem]; congr 1; omega]
      exact hlink
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hc := c2 (j - L1.length) (by omega)
      rwa [show L2[j - L1.length + 1] = L2[j + 1 - L1.length] by congr 1; omega] at hc

/-! ### 1. Local Rational Spline Spans -/

/-- Local rational spline span `(u(t)/v(t), w(t)/z(t))` on `[t0, t1]` (`t0 < t1`). -/
structure RationalSplineSpan where
  /-- Left endpoint. -/ t0 : ℝ
  /-- Right endpoint. -/ t1 : ℝ
  /-- Nondegeneracy `t0 < t1`. -/ ht : t0 < t1
  /-- Numerator degree bound. -/ pDeg : ℕ
  /-- Denominator degree bound. -/ qDeg : ℕ
  /-- Numerator for `α`. -/ u : Polynomial ℝ
  /-- Denominator for `α`. -/ v : Polynomial ℝ
  /-- Numerator for `β`. -/ w : Polynomial ℝ
  /-- Denominator for `β`. -/ z : Polynomial ℝ
  /-- `u.natDegree ≤ pDeg`. -/ hu_deg : u.natDegree ≤ pDeg
  /-- `w.natDegree ≤ pDeg`. -/ hw_deg : w.natDegree ≤ pDeg
  /-- `v.natDegree ≤ qDeg`. -/ hv_deg : v.natDegree ≤ qDeg
  /-- `z.natDegree ≤ qDeg`. -/ hz_deg : z.natDegree ≤ qDeg
  /-- Nonvanishing of `v` on `[t0, t1]`. -/ hv_ne : ∀ t ∈ Set.Icc t0 t1, v.eval t ≠ 0
  /-- Nonvanishing of `z` on `[t0, t1]`. -/ hz_ne : ∀ t ∈ Set.Icc t0 t1, z.eval t ≠ 0

namespace RationalSplineSpan

/-- Horizontal coordinate `α(t) = u(t) / v(t)`. -/
def alpha (s : RationalSplineSpan) (t : ℝ) : ℝ := s.u.eval t / s.v.eval t
/-- Definitional formula for `alpha`. -/
theorem alpha_def (s : RationalSplineSpan) (t : ℝ) : s.alpha t = s.u.eval t / s.v.eval t := by rfl

/-- Vertical coordinate `β(t) = w(t) / z(t)`. -/
def beta (s : RationalSplineSpan) (t : ℝ) : ℝ := s.w.eval t / s.z.eval t
/-- Definitional formula for `beta`. -/
theorem beta_def (s : RationalSplineSpan) (t : ℝ) : s.beta t = s.w.eval t / s.z.eval t := by rfl

/-- Planar evaluation `Γ(t) = α(t) + β(t) * I`. -/
def eval (s : RationalSplineSpan) (t : ℝ) : ℂ := (s.alpha t : ℂ) + (s.beta t : ℂ) * Complex.I
/-- Definitional formula for `eval`. -/
theorem eval_def (s : RationalSplineSpan) (t : ℝ) :
    s.eval t = (s.alpha t : ℂ) + (s.beta t : ℂ) * Complex.I := by rfl

/-- Boundary arc trace `s.eval '' [s.t0, s.t1]`. -/
def trace (s : RationalSplineSpan) : Set ℂ := s.eval '' Set.Icc s.t0 s.t1
/-- Definitional formula for `RationalSplineSpan.trace`. -/
theorem trace_def (s : RationalSplineSpan) : s.trace = s.eval '' Set.Icc s.t0 s.t1 := by rfl

/-- Real part of `eval`. -/
@[simp, grind =] theorem eval_re (s : RationalSplineSpan) (t : ℝ) :
    (s.eval t).re = s.alpha t := by simp [eval_def]
/-- Imaginary part of `eval`. -/
@[simp, grind =] theorem eval_im (s : RationalSplineSpan) (t : ℝ) :
    (s.eval t).im = s.beta t := by simp [eval_def]

/-- Wronskian numerator `u' * v - u * v'` of `α'(t)`. -/
def wronskianX (s : RationalSplineSpan) : Polynomial ℝ :=
  Polynomial.derivative s.u * s.v - s.u * Polynomial.derivative s.v
/-- Definitional formula for `wronskianX`. -/
theorem wronskianX_def (s : RationalSplineSpan) :
    s.wronskianX = Polynomial.derivative s.u * s.v - s.u * Polynomial.derivative s.v := by rfl

/-- Wronskian numerator `w' * z - w * z'` of `β'(t)`. -/
def wronskianY (s : RationalSplineSpan) : Polynomial ℝ :=
  Polynomial.derivative s.w * s.z - s.w * Polynomial.derivative s.z
/-- Definitional formula for `wronskianY`. -/
theorem wronskianY_def (s : RationalSplineSpan) :
    s.wronskianY = Polynomial.derivative s.w * s.z - s.w * Polynomial.derivative s.z := by rfl

/-- Relation between `wronskianX` and `Polynomial.wronskian`. -/
theorem wronskianX_eq_wronskian (s : RationalSplineSpan) :
    s.wronskianX = Polynomial.wronskian s.v s.u := by
  rw [wronskianX_def, Polynomial.wronskian]; ring

/-- Relation between `wronskianY` and `Polynomial.wronskian`. -/
theorem wronskianY_eq_wronskian (s : RationalSplineSpan) :
    s.wronskianY = Polynomial.wronskian s.z s.w := by
  rw [wronskianY_def, Polynomial.wronskian]; ring

private lemma natDegree_wronskian_le_aux {a b : Polynomial ℝ} {pa qb : ℕ}
    (ha : a.natDegree ≤ pa) (hb : b.natDegree ≤ qb) :
    (Polynomial.derivative a * b - a * Polynomial.derivative b).natDegree ≤ pa + qb - 1 := by
  have hmul : ∀ {x y : Polynomial ℝ} {px qy : ℕ}, x.natDegree ≤ px → y.natDegree ≤ qy →
      (Polynomial.derivative x * y).natDegree ≤ px + qy - 1 := fun {x y px qy} hx hy ↦ by
    rcases Nat.eq_zero_or_pos px with rfl | _
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hx), Polynomial.derivative_C,
        zero_mul, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · exact Polynomial.natDegree_mul_le.trans (by
        have := (Polynomial.natDegree_derivative_le x).trans (Nat.sub_le_sub_right hx 1); omega)
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le (hmul ha hb) ?_)
  rw [mul_comm]; simpa [Nat.add_comm] using hmul hb ha

/-- Degree bound `(s.wronskianX).natDegree ≤ s.pDeg + s.qDeg - 1`. -/
theorem natDegree_wronskianX_le (s : RationalSplineSpan) :
    s.wronskianX.natDegree ≤ s.pDeg + s.qDeg - 1 := natDegree_wronskian_le_aux s.hu_deg s.hv_deg

/-- Degree bound `(s.wronskianY).natDegree ≤ s.pDeg + s.qDeg - 1`. -/
theorem natDegree_wronskianY_le (s : RationalSplineSpan) :
    s.wronskianY.natDegree ≤ s.pDeg + s.qDeg - 1 := natDegree_wronskian_le_aux s.hw_deg s.hz_deg

/-- Quotient-rule derivative of `s.alpha` on `[s.t0, s.t1]`. -/
theorem hasDerivAt_alpha {s : RationalSplineSpan} {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    HasDerivAt s.alpha (s.wronskianX.eval t / s.v.eval t ^ 2) t := by
  have h := Polynomial.hasDerivAt_eval_div_eval (P := s.u) (Q := s.v) (s.hv_ne t ht)
  rwa [← wronskianX_eq_wronskian] at h

/-- Quotient-rule derivative of `s.beta` on `[s.t0, s.t1]`. -/
theorem hasDerivAt_beta {s : RationalSplineSpan} {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    HasDerivAt s.beta (s.wronskianY.eval t / s.z.eval t ^ 2) t := by
  have h := Polynomial.hasDerivAt_eval_div_eval (P := s.w) (Q := s.z) (s.hz_ne t ht)
  rwa [← wronskianY_eq_wronskian] at h

/-- Complex derivative of `s.eval` on `[s.t0, s.t1]`. -/
theorem hasDerivAt_eval {s : RationalSplineSpan} {t : ℝ} (ht : t ∈ Set.Icc s.t0 s.t1) :
    HasDerivAt s.eval (((s.wronskianX.eval t / s.v.eval t ^ 2 : ℝ) : ℂ) +
      ((s.wronskianY.eval t / s.z.eval t ^ 2 : ℝ) : ℂ) * Complex.I) t :=
  (s.hasDerivAt_alpha ht).ofReal_comp.add ((s.hasDerivAt_beta ht).ofReal_comp.mul_const Complex.I)

private lemma rat_contDiffOn {u v : Polynomial ℝ} {S : Set ℝ} (hv : ∀ t ∈ S, v.eval t ≠ 0) :
    ContDiffOn ℝ ⊤ (fun t ↦ u.eval t / v.eval t) S :=
  (by simpa using u.contDiff_aeval (𝕜 := ℝ) ⊤ : ContDiff ℝ ⊤ (fun x : ℝ ↦ u.eval x)).contDiffOn.div
    (by simpa using v.contDiff_aeval (𝕜 := ℝ) ⊤ : ContDiff ℝ ⊤ (fun x : ℝ ↦ v.eval x)).contDiffOn hv

/-- Smoothness of `s.alpha` of order `⊤` on `[s.t0, s.t1]`. -/
theorem contDiffOn_alpha_top (s : RationalSplineSpan) :
    ContDiffOn ℝ ⊤ s.alpha (Set.Icc s.t0 s.t1) := rat_contDiffOn s.hv_ne
/-- `C^2` regularity of `s.alpha` on `[s.t0, s.t1]`. -/
theorem contDiffOn_alpha (s : RationalSplineSpan) :
    ContDiffOn ℝ 2 s.alpha (Set.Icc s.t0 s.t1) := s.contDiffOn_alpha_top.of_le le_top
/-- Smoothness of `s.beta` of order `⊤` on `[s.t0, s.t1]`. -/
theorem contDiffOn_beta_top (s : RationalSplineSpan) :
    ContDiffOn ℝ ⊤ s.beta (Set.Icc s.t0 s.t1) := rat_contDiffOn s.hz_ne
/-- `C^2` regularity of `s.beta` on `[s.t0, s.t1]`. -/
theorem contDiffOn_beta (s : RationalSplineSpan) :
    ContDiffOn ℝ 2 s.beta (Set.Icc s.t0 s.t1) := s.contDiffOn_beta_top.of_le le_top
/-- Smoothness of `s.eval` of order `⊤` on `[s.t0, s.t1]`. -/
theorem contDiffOn_eval_top (s : RationalSplineSpan) : ContDiffOn ℝ ⊤ s.eval (Set.Icc s.t0 s.t1) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn s.contDiffOn_alpha_top).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn s.contDiffOn_beta_top).mul contDiffOn_const)
/-- `C^2` regularity of `s.eval` on `[s.t0, s.t1]`. -/
theorem contDiffOn_eval (s : RationalSplineSpan) :
    ContDiffOn ℝ 2 s.eval (Set.Icc s.t0 s.t1) := s.contDiffOn_eval_top.of_le le_top

/-- Finiteness of roots of `s.wronskianX` on `[s.t0, s.t1]` when `s.wronskianX ≠ 0`. -/
theorem finite_roots_wronskianX (s : RationalSplineSpan) (hne : s.wronskianX ≠ 0) :
    {t ∈ Set.Icc s.t0 s.t1 | s.wronskianX.eval t = 0}.Finite :=
  (s.wronskianX.roots.toFinset.finite_toSet).subset fun _ ht ↦ by
    simpa [Polynomial.mem_roots hne, Polynomial.IsRoot] using ht.2

/-- Finiteness of roots of `s.wronskianY` on `[s.t0, s.t1]` when `s.wronskianY ≠ 0`. -/
theorem finite_roots_wronskianY (s : RationalSplineSpan) (hne : s.wronskianY ≠ 0) :
    {t ∈ Set.Icc s.t0 s.t1 | s.wronskianY.eval t = 0}.Finite :=
  (s.wronskianY.roots.toFinset.finite_toSet).subset fun _ ht ↦ by
    simpa [Polynomial.mem_roots hne, Polynomial.IsRoot] using ht.2

private lemma const_of_deriv_eq_zero_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Set.Icc a b)) (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f 0 t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (ht₂ : t₂ ∈ Set.Icc a b) : f t₁ = f t₂ := by
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc a b)) := fun _ ht ↦
    (hd _ (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff fun _ ht ↦
    (hd _ (interior_subset ht)).deriv.ge
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff fun _ ht ↦
    (hd _ (interior_subset ht)).deriv.le
  rcases le_total t₁ t₂ with h | h
  exacts [le_antisymm (hm ht₁ ht₂ h) (ha ht₁ ht₂ h), le_antisymm (ha ht₂ ht₁ h) (hm ht₂ ht₁ h)]

/-- If `s.wronskianX = 0`, then `s.alpha` is constant on `[s.t0, s.t1]`. -/
theorem alpha_const_of_wronskianX_eq_zero (s : RationalSplineSpan) (h : s.wronskianX = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc s.t0 s.t1) (ht₂ : t₂ ∈ Set.Icc s.t0 s.t1) :
    s.alpha t₁ = s.alpha t₂ :=
  const_of_deriv_eq_zero_Icc s.contDiffOn_alpha.continuousOn
    (fun _ ht ↦ by simpa [h] using s.hasDerivAt_alpha ht) ht₁ ht₂

/-- If `s.wronskianY = 0`, then `s.beta` is constant on `[s.t0, s.t1]`. -/
theorem beta_const_of_wronskianY_eq_zero (s : RationalSplineSpan) (h : s.wronskianY = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc s.t0 s.t1) (ht₂ : t₂ ∈ Set.Icc s.t0 s.t1) :
    s.beta t₁ = s.beta t₂ :=
  const_of_deriv_eq_zero_Icc s.contDiffOn_beta.continuousOn
    (fun _ ht ↦ by simpa [h] using s.hasDerivAt_beta ht) ht₁ ht₂

/-- If `s.alpha` takes distinct values on `[s.t0, s.t1]`, then `s.wronskianX ≠ 0`. -/
theorem wronskianX_ne_zero_of_alpha_ne (s : RationalSplineSpan) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc s.t0 s.t1) (ht₂ : t₂ ∈ Set.Icc s.t0 s.t1) (hne : s.alpha t₁ ≠ s.alpha t₂) :
    s.wronskianX ≠ 0 :=
  fun h0 ↦ hne (s.alpha_const_of_wronskianX_eq_zero h0 ht₁ ht₂)

/-- If `s.beta` takes distinct values on `[s.t0, s.t1]`, then `s.wronskianY ≠ 0`. -/
theorem wronskianY_ne_zero_of_beta_ne (s : RationalSplineSpan) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc s.t0 s.t1) (ht₂ : t₂ ∈ Set.Icc s.t0 s.t1) (hne : s.beta t₁ ≠ s.beta t₂) :
    s.wronskianY ≠ 0 :=
  fun h0 ↦ hne (s.beta_const_of_wronskianY_eq_zero h0 ht₁ ht₂)

private lemma strictMono_or_strictAnti_of_rat_deriv {f : ℝ → ℝ} {W den : Polynomial ℝ}
    {a b : ℝ} (hab : a < b) (hcont : ContinuousOn f (Set.Icc a b))
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt f (W.eval t / den.eval t ^ 2) t)
    (hden : ∀ t ∈ Set.Ioo a b, den.eval t ≠ 0) (hno : ∀ t ∈ Set.Ioo a b, W.eval t ≠ 0) :
    StrictMonoOn f (Set.Icc a b) ∨ StrictAntiOn f (Set.Icc a b) := by
  let m := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hWc : Continuous (fun x : ℝ ↦ W.eval x) := by
    simpa using (W.contDiff_aeval (𝕜 := ℝ) 0).continuous
  have h1 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x ≤ y → W.eval x ≤ 0 → 0 ≤ W.eval y →
      False := fun x hx y hy hxy hpx hpy ↦ by
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc hxy hWc.continuousOn ⟨hpx, hpy⟩
    exact hno c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hy.2⟩ hcz
  have h2 : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x ≤ y → W.eval y ≤ 0 → 0 ≤ W.eval x →
      False := fun x hx y hy hxy hpy hpx ↦ by
    obtain ⟨c, hc, hcz⟩ := intermediate_value_Icc' hxy hWc.continuousOn ⟨hpy, hpx⟩
    exact hno c ⟨hx.1.trans_le hc.1, hc.2.trans_lt hy.2⟩ hcz
  rcases lt_or_gt_of_ne (hno m hm) with hm_neg | hm_pos
  · right; refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hd t ht).deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero (hden t ht))
    by_contra hle; rcases le_total t m with htm | hmt
    exacts [h2 t ht m hm htm hm_neg.le (not_lt.mp hle), h1 m hm t ht hmt hm_neg.le (not_lt.mp hle)]
  · left; refine strictMonoOn_of_deriv_pos (convex_Icc a b) hcont fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hd t ht).deriv]
    refine div_pos ?_ (sq_pos_of_ne_zero (hden t ht))
    by_contra hle; rcases le_total t m with htm | hmt
    exacts [h1 t ht m hm htm (not_lt.mp hle) hm_pos.le, h2 m hm t ht hmt (not_lt.mp hle) hm_pos.le]

/-- On `[a, b] ⊆ [s.t0, s.t1]` with no open-interior roots of `s.wronskianX`, `s.alpha` is
strictly monotone or strictly antitone on `[a, b]`. -/
theorem strictMonoOn_or_strictAntiOn_alpha_of_no_roots (s : RationalSplineSpan) {a b : ℝ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc s.t0 s.t1)
    (hno : ∀ t ∈ Set.Ioo a b, s.wronskianX.eval t ≠ 0) :
    StrictMonoOn s.alpha (Set.Icc a b) ∨ StrictAntiOn s.alpha (Set.Icc a b) :=
  strictMono_or_strictAnti_of_rat_deriv hab (s.contDiffOn_alpha.continuousOn.mono hsub)
    (fun _ ht ↦ s.hasDerivAt_alpha (hsub (Set.Ioo_subset_Icc_self ht)))
    (fun _ ht ↦ s.hv_ne _ (hsub (Set.Ioo_subset_Icc_self ht))) hno

/-- On `[a, b] ⊆ [s.t0, s.t1]` with no open-interior roots of `s.wronskianY`, `s.beta` is
strictly monotone or strictly antitone on `[a, b]`. -/
theorem strictMonoOn_or_strictAntiOn_beta_of_no_roots (s : RationalSplineSpan) {a b : ℝ}
    (hab : a < b) (hsub : Set.Icc a b ⊆ Set.Icc s.t0 s.t1)
    (hno : ∀ t ∈ Set.Ioo a b, s.wronskianY.eval t ≠ 0) :
    StrictMonoOn s.beta (Set.Icc a b) ∨ StrictAntiOn s.beta (Set.Icc a b) :=
  strictMono_or_strictAnti_of_rat_deriv hab (s.contDiffOn_beta.continuousOn.mono hsub)
    (fun _ ht ↦ s.hasDerivAt_beta (hsub (Set.Ioo_subset_Icc_self ht)))
    (fun _ ht ↦ s.hz_ne _ (hsub (Set.Ioo_subset_Icc_self ht))) hno

/-- Evaluate a nonempty list of contiguous rational spline spans. -/
def evalList (ss : List RationalSplineSpan) (hss : ss ≠ []) (t : ℝ) : ℂ :=
  chainEval RationalSplineSpan.t1 RationalSplineSpan.eval ss hss t

/-- `evalList` on a singleton list equals `s.eval`. -/
@[simp] theorem evalList_singleton (s : RationalSplineSpan) (t : ℝ) :
    evalList [s] (List.cons_ne_nil s []) t = s.eval t := by rfl

/-- `evalList` agrees with `ss[j].eval` on `[ss[j].t0, ss[j].t1]`. -/
theorem evalList_eq_of_mem_Icc (ss : List RationalSplineSpan) (hss : ss ≠ [])
    (hcontig : ∀ j (hj : j + 1 < ss.length), ss[j].t1 = ss[j + 1].t0)
    (hseams : ∀ j (hj : j + 1 < ss.length), ss[j].eval ss[j].t1 = ss[j + 1].eval ss[j + 1].t0)
    (j : ℕ) (hj : j < ss.length) {t : ℝ} (ht : t ∈ Set.Icc ss[j].t0 ss[j].t1) :
    evalList ss hss t = ss[j].eval t :=
  chainEval_eq_of_mem_Icc RationalSplineSpan.t0 RationalSplineSpan.t1 RationalSplineSpan.ht
    RationalSplineSpan.eval ss hss hcontig hseams j hj ht

/-- A contiguous, seam-continuous nonempty list of spans is piecewise `C¹`. -/
theorem isPiecewiseC1On_evalList (ss : List RationalSplineSpan) (hss : ss ≠ [])
    (hcontig : ∀ j (hj : j + 1 < ss.length), ss[j].t1 = ss[j + 1].t0)
    (hseams : ∀ j (hj : j + 1 < ss.length), ss[j].eval ss[j].t1 = ss[j + 1].eval ss[j + 1].t0) :
    TauCeti.IsPiecewiseC1On (evalList ss hss) (ss.head hss).t0 (ss.getLast hss).t1 :=
  chain_isPiecewiseC1On RationalSplineSpan.t0 RationalSplineSpan.t1 RationalSplineSpan.ht
    RationalSplineSpan.eval (fun s ↦ TauCeti.IsPiecewiseC1On.of_contDiffOn (by
      rw [Set.uIcc_of_le s.ht.le]
      exact s.contDiffOn_eval.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)))
    ss hss hcontig hseams

end RationalSplineSpan

/-! ### 2. Rational Spline Pieces and Closed Curves -/

/-- A piecewise rational spline segment built from contiguous `RationalSplineSpan`s. -/
structure RationalSplinePiece where
  /-- Nonempty sequence of spans. -/ spans : List RationalSplineSpan
  /-- Nonemptiness of `spans`. -/ nonempty : spans ≠ []
  /-- Contiguity of consecutive spans. -/
  contiguous : ∀ j (hj : j + 1 < spans.length), spans[j].t1 = spans[j + 1].t0
  /-- Continuity across span seams. -/
  continuous_seams : ∀ j (hj : j + 1 < spans.length),
    spans[j].eval spans[j].t1 = spans[j + 1].eval spans[j + 1].t0

namespace RationalSplinePiece

/-- Left endpoint of a piece. -/
def tMin (p : RationalSplinePiece) : ℝ := (p.spans.head p.nonempty).t0
/-- Definitional formula for `tMin`. -/
theorem tMin_def (p : RationalSplinePiece) : p.tMin = (p.spans.head p.nonempty).t0 := by rfl

/-- Right endpoint of a piece. -/
def tMax (p : RationalSplinePiece) : ℝ := (p.spans.getLast p.nonempty).t1
/-- Definitional formula for `tMax`. -/
theorem tMax_def (p : RationalSplinePiece) : p.tMax = (p.spans.getLast p.nonempty).t1 := by rfl

/-- Nondegeneracy `p.tMin < p.tMax`. -/
theorem tMin_lt_tMax (p : RationalSplinePiece) : p.tMin < p.tMax := by
  rw [tMin_def, tMax_def, List.head_eq_getElem, List.getLast_eq_getElem]
  exact lt_of_lt_of_le (p.spans[0]'(List.length_pos_of_ne_nil p.nonempty)).ht
    (chain_t1_le RationalSplineSpan.ht p.contiguous (Nat.zero_le _)
      (Nat.sub_lt (List.length_pos_of_ne_nil p.nonempty) Nat.one_pos))

/-- Weak endpoint ordering `p.tMin ≤ p.tMax`. -/
theorem tMin_le_tMax (p : RationalSplinePiece) : p.tMin ≤ p.tMax := p.tMin_lt_tMax.le

/-- Complex evaluation `Γ(t)` of a piece. -/
def eval (p : RationalSplinePiece) (t : ℝ) : ℂ := RationalSplineSpan.evalList p.spans p.nonempty t
/-- Definitional formula for `eval`. -/
theorem eval_def (p : RationalSplinePiece) (t : ℝ) :
    p.eval t = RationalSplineSpan.evalList p.spans p.nonempty t := by rfl

/-- Curvilinear side trace `p.eval '' [p.tMin, p.tMax]`. -/
def trace (p : RationalSplinePiece) : Set ℂ := p.eval '' Set.Icc p.tMin p.tMax
/-- Definitional formula for `RationalSplinePiece.trace`. -/
theorem trace_def (p : RationalSplinePiece) : p.trace = p.eval '' Set.Icc p.tMin p.tMax := by rfl

/-- On `[p.spans[j].t0, p.spans[j].t1]`, `p.eval` agrees with `p.spans[j].eval`. -/
theorem eval_eq_of_mem_Icc (p : RationalSplinePiece) {j : ℕ} (hj : j < p.spans.length) {t : ℝ}
    (ht : t ∈ Set.Icc p.spans[j].t0 p.spans[j].t1) : p.eval t = p.spans[j].eval t :=
  RationalSplineSpan.evalList_eq_of_mem_Icc
    p.spans p.nonempty p.contiguous p.continuous_seams j hj ht

/-- Piecewise-`C¹` regularity of `p.eval` on `[p.tMin, p.tMax]`. -/
theorem isPiecewiseC1On_eval (p : RationalSplinePiece) :
    TauCeti.IsPiecewiseC1On p.eval p.tMin p.tMax :=
  RationalSplineSpan.isPiecewiseC1On_evalList p.spans p.nonempty p.contiguous p.continuous_seams

/-- Continuity of `p.eval` on `[p.tMin, p.tMax]`. -/
theorem continuousOn_eval (p : RationalSplinePiece) : ContinuousOn p.eval (Set.Icc p.tMin p.tMax) :=
  (Set.uIcc_of_le p.tMin_le_tMax) ▸ p.isPiecewiseC1On_eval.continuousOn

/-- Evaluate a nonempty list of contiguous pieces. -/
def evalList (ps : List RationalSplinePiece) (hps : ps ≠ []) (t : ℝ) : ℂ :=
  chainEval RationalSplinePiece.tMax RationalSplinePiece.eval ps hps t

/-- `RationalSplinePiece.evalList` on a singleton list equals `p.eval`. -/
@[simp] theorem evalList_singleton (p : RationalSplinePiece) (t : ℝ) :
    evalList [p] (List.cons_ne_nil p []) t = p.eval t := by rfl

/-- `RationalSplinePiece.evalList` agrees with `ps[k].eval` on `[ps[k].tMin, ps[k].tMax]`. -/
theorem evalList_eq_of_mem_Icc (ps : List RationalSplinePiece) (hps : ps ≠ [])
    (hcontig : ∀ k (hk : k + 1 < ps.length), ps[k].tMax = ps[k + 1].tMin)
    (hseams : ∀ k (hk : k + 1 < ps.length), ps[k].eval ps[k].tMax = ps[k + 1].eval ps[k + 1].tMin)
    (k : ℕ) (hk : k < ps.length) {t : ℝ} (ht : t ∈ Set.Icc ps[k].tMin ps[k].tMax) :
    evalList ps hps t = ps[k].eval t :=
  chainEval_eq_of_mem_Icc RationalSplinePiece.tMin RationalSplinePiece.tMax
    RationalSplinePiece.tMin_lt_tMax RationalSplinePiece.eval ps hps hcontig hseams k hk ht

/-- A contiguous, seam-continuous nonempty list of pieces is piecewise `C¹`. -/
theorem isPiecewiseC1On_evalList (ps : List RationalSplinePiece) (hps : ps ≠ [])
    (hcontig : ∀ k (hk : k + 1 < ps.length), ps[k].tMax = ps[k + 1].tMin)
    (hseams : ∀ k (hk : k + 1 < ps.length), ps[k].eval ps[k].tMax = ps[k + 1].eval ps[k + 1].tMin) :
    TauCeti.IsPiecewiseC1On (evalList ps hps) (ps.head hps).tMin (ps.getLast hps).tMax :=
  chain_isPiecewiseC1On RationalSplinePiece.tMin RationalSplinePiece.tMax
    RationalSplinePiece.tMin_lt_tMax RationalSplinePiece.eval
    RationalSplinePiece.isPiecewiseC1On_eval ps hps hcontig hseams

end RationalSplinePiece

/-- A simple closed piecewise rational spline curve `Γ : [tMin, tMax] → ℂ`. -/
structure RationalSplineCurve where
  /-- Nonempty sequence of pieces. -/ pieces : List RationalSplinePiece
  /-- Nonemptiness of `pieces`. -/ nonempty : pieces ≠ []
  /-- Contiguity of consecutive pieces. -/
  contiguous : ∀ k (hk : k + 1 < pieces.length), pieces[k].tMax = pieces[k + 1].tMin
  /-- Continuity across piece seams. -/
  continuous_seams : ∀ k (hk : k + 1 < pieces.length),
    pieces[k].eval pieces[k].tMax = pieces[k + 1].eval pieces[k + 1].tMin
  /-- Closure `Γ(tMin) = Γ(tMax)`. -/
  closed : RationalSplinePiece.evalList pieces nonempty (pieces.head nonempty).tMin =
    RationalSplinePiece.evalList pieces nonempty (pieces.getLast nonempty).tMax
  /-- Injectivity on `[tMin, tMax)`. -/
  injOn : Set.InjOn (RationalSplinePiece.evalList pieces nonempty)
    (Set.Ico (pieces.head nonempty).tMin (pieces.getLast nonempty).tMax)

namespace RationalSplineCurve

/-- Left endpoint of the curve's parameter interval. -/
def tMin (c : RationalSplineCurve) : ℝ := (c.pieces.head c.nonempty).tMin
/-- Definitional formula for `tMin`. -/
theorem tMin_def (c : RationalSplineCurve) : c.tMin = (c.pieces.head c.nonempty).tMin := by rfl

/-- Right endpoint of the curve's parameter interval. -/
def tMax (c : RationalSplineCurve) : ℝ := (c.pieces.getLast c.nonempty).tMax
/-- Definitional formula for `tMax`. -/
theorem tMax_def (c : RationalSplineCurve) : c.tMax = (c.pieces.getLast c.nonempty).tMax := by rfl

/-- Nondegeneracy `c.tMin < c.tMax`. -/
theorem tMin_lt_tMax (c : RationalSplineCurve) : c.tMin < c.tMax := by
  rw [tMin_def, tMax_def, List.head_eq_getElem, List.getLast_eq_getElem]
  exact lt_of_lt_of_le (c.pieces[0]'(List.length_pos_of_ne_nil c.nonempty)).tMin_lt_tMax
    (chain_t1_le RationalSplinePiece.tMin_lt_tMax c.contiguous (Nat.zero_le _)
      (Nat.sub_lt (List.length_pos_of_ne_nil c.nonempty) Nat.one_pos))

/-- Weak endpoint ordering `c.tMin ≤ c.tMax`. -/
theorem tMin_le_tMax (c : RationalSplineCurve) : c.tMin ≤ c.tMax := c.tMin_lt_tMax.le

/-- Complex evaluation `Γ(t)` of a curve. -/
def eval (c : RationalSplineCurve) (t : ℝ) : ℂ := RationalSplinePiece.evalList c.pieces c.nonempty t
/-- Definitional formula for `eval`. -/
theorem eval_def (c : RationalSplineCurve) (t : ℝ) :
    c.eval t = RationalSplinePiece.evalList c.pieces c.nonempty t := by rfl

/-- Endpoint closure `c.eval c.tMin = c.eval c.tMax`. -/
theorem eval_closed (c : RationalSplineCurve) : c.eval c.tMin = c.eval c.tMax := c.closed
/-- Injectivity `Set.InjOn c.eval (Set.Ico c.tMin c.tMax)`. -/
theorem eval_injOn (c : RationalSplineCurve) : Set.InjOn c.eval (Set.Ico c.tMin c.tMax) := c.injOn

/-- On `[c.pieces[k].tMin, c.pieces[k].tMax]`, `c.eval` agrees with `c.pieces[k].eval`. -/
theorem eval_eq_of_mem_Icc (c : RationalSplineCurve) {k : ℕ} (hk : k < c.pieces.length) {t : ℝ}
    (ht : t ∈ Set.Icc c.pieces[k].tMin c.pieces[k].tMax) : c.eval t = c.pieces[k].eval t :=
  RationalSplinePiece.evalList_eq_of_mem_Icc
    c.pieces c.nonempty c.contiguous c.continuous_seams k hk ht

/-- Boundary vertex `V_k` (`k : Fin (c.pieces.length + 1)`), with cyclic closure `V_K = V_0`. -/
def vertex (c : RationalSplineCurve) (k : Fin (c.pieces.length + 1)) : ℂ :=
  if hk : k.val < c.pieces.length then c.eval c.pieces[k.val].tMin else c.eval c.tMax

/-- Definitional formula for `vertex`. -/
theorem vertex_def (c : RationalSplineCurve) (k : Fin (c.pieces.length + 1)) :
    c.vertex k = if hk : k.val < c.pieces.length then c.eval c.pieces[k.val].tMin
      else c.eval c.tMax := by rfl

/-- Cyclic vertex closure `V_K = V_0`. -/
theorem vertex_last_eq_zero (c : RationalSplineCurve) :
    c.vertex (Fin.last c.pieces.length) = c.vertex 0 := by
  have hpos := List.length_pos_of_ne_nil c.nonempty
  simp only [vertex_def, Fin.val_last, lt_irrefl, ↓reduceDIte, Fin.val_zero, hpos]
  rw [← c.eval_closed, tMin_def, List.head_eq_getElem]

/-- Boundary trace `∂Ω = Γ([tMin, tMax]) ⊆ ℂ`. -/
def trace (c : RationalSplineCurve) : Set ℂ := c.eval '' Set.Icc c.tMin c.tMax
/-- Definitional formula for `trace`. -/
theorem trace_def (c : RationalSplineCurve) : c.trace = c.eval '' Set.Icc c.tMin c.tMax := by rfl

/-- Bounded planar Jordan domain `Ω = filledHull (c.trace) \ c.trace`. -/
def domain (c : RationalSplineCurve) : Set ℂ := TauCeti.filledHull c.trace \ c.trace
/-- Definitional formula for `domain`. -/
theorem domain_def (c : RationalSplineCurve) :
    c.domain = TauCeti.filledHull c.trace \ c.trace := by rfl

/-- Piecewise-`C¹` regularity of `c.eval` on `[c.tMin, c.tMax]`. -/
theorem isPiecewiseC1On_eval (c : RationalSplineCurve) :
    TauCeti.IsPiecewiseC1On c.eval c.tMin c.tMax :=
  RationalSplinePiece.isPiecewiseC1On_evalList c.pieces c.nonempty c.contiguous c.continuous_seams

/-- Continuity of `c.eval` on `[c.tMin, c.tMax]`. -/
theorem continuousOn_eval (c : RationalSplineCurve) : ContinuousOn c.eval (Set.Icc c.tMin c.tMax) :=
  (Set.uIcc_of_le c.tMin_le_tMax) ▸ c.isPiecewiseC1On_eval.continuousOn

/-- The trace `c.trace` of any `RationalSplineCurve` is a planar Jordan curve. -/
theorem isJordanCurve_trace (c : RationalSplineCurve) : TauCeti.IsJordanCurve c.trace :=
  TauCeti.isJordanCurve_image_Icc c.tMin_lt_tMax c.continuousOn_eval c.eval_closed c.eval_injOn

/-- Flattened list of all rational spline spans across `c.pieces`. -/
def allSpans (c : RationalSplineCurve) : List RationalSplineSpan :=
  c.pieces.flatMap (fun p : RationalSplinePiece ↦ p.spans)
/-- Definitional formula for `allSpans`. -/
theorem allSpans_def (c : RationalSplineCurve) :
    c.allSpans = c.pieces.flatMap (fun p : RationalSplinePiece ↦ p.spans) := by rfl

private lemma flatMap_spans_props :
    ∀ (ps : List RationalSplinePiece) (hps : ps ≠ []),
      (∀ k (hk : k + 1 < ps.length), ps[k].tMax = ps[k + 1].tMin) →
      (∀ k (hk : k + 1 < ps.length), ps[k].eval ps[k].tMax = ps[k + 1].eval ps[k + 1].tMin) →
      let spans := ps.flatMap (fun p : RationalSplinePiece ↦ p.spans)
      ∃ hne : spans ≠ [],
        (∀ j (hj : j + 1 < spans.length), spans[j].t1 = spans[j + 1].t0) ∧
        (∀ j (hj : j + 1 < spans.length),
          spans[j].eval spans[j].t1 = spans[j + 1].eval spans[j + 1].t0) ∧
        (spans.head hne).t0 = (ps.head hps).tMin ∧
        (spans.getLast hne).t1 = (ps.getLast hps).tMax ∧
        (∀ t : ℝ, RationalSplinePiece.evalList ps hps t =
          RationalSplineSpan.evalList spans hne t)
  | [], h, _, _ => absurd rfl h
  | [p], _, _, _ => by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ⟨p.nonempty, p.contiguous, p.continuous_seams, rfl, rfl, fun _ ↦ rfl⟩
  | p :: q :: rest, _, hc, hs => by
    obtain ⟨hne2, hcon2, hseam2, hhead2, hlast2, hev2⟩ :=
      flatMap_spans_props (q :: rest) (List.cons_ne_nil q rest)
        (fun k hk ↦ hc (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk ↦ hs (k + 1) (Nat.succ_lt_succ hk))
    set L1 := p.spans; set L2 := (q :: rest).flatMap (fun p : RationalSplinePiece ↦ p.spans)
    have hspans_eq : (p :: q :: rest).flatMap (fun p : RationalSplinePiece ↦ p.spans) =
        L1 ++ L2 := rfl
    have hne : L1 ++ L2 ≠ [] := List.append_ne_nil_of_left_ne_nil p.nonempty L2
    have hlink_t : (L1.getLast p.nonempty).t1 = (L2.head hne2).t0 := by
      change p.tMax = _; rw [hhead2]; exact hc 0 (by simp)
    have hp_idx := Nat.sub_lt (List.length_pos_of_ne_nil p.nonempty) Nat.one_pos
    have hq_idx := List.length_pos_of_ne_nil q.nonempty
    have hp_last := p.eval_eq_of_mem_Icc hp_idx ⟨(p.spans[p.spans.length - 1]).ht.le, le_rfl⟩
    have hq_head := q.eval_eq_of_mem_Icc hq_idx ⟨le_rfl, (q.spans[0]).ht.le⟩
    have hp_t : p.spans[p.spans.length - 1].t1 = p.tMax :=
      (List.getLast_eq_getElem p.nonempty) ▸ rfl
    have hq_t : q.spans[0].t0 = q.tMin := (List.head_eq_getElem q.nonempty) ▸ rfl
    have hlink_eval : (L1.getLast p.nonempty).eval (L1.getLast p.nonempty).t1 =
        (L2.head hne2).eval (L2.head hne2).t0 := by
      rw [List.getLast_eq_getElem p.nonempty,
        show L2.head hne2 = q.spans[0]'hq_idx by
          rw [List.head_eq_getElem]; exact List.getElem_append_left hq_idx,
        ← hp_last, ← hq_head, hp_t, hq_t]; exact hs 0 (by simp)
    refine ⟨by rw [hspans_eq]; exact hne, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hspans_eq] using chain_append_rel
        (fun a b : RationalSplineSpan ↦ a.t1 = b.t0) p.nonempty hne2 p.contiguous hcon2 hlink_t
    · simpa only [hspans_eq] using chain_append_rel
        (fun a b : RationalSplineSpan ↦ a.eval a.t1 = b.eval b.t0) p.nonempty hne2
        p.continuous_seams hseam2 hlink_eval
    · simp only [hspans_eq]; rw [List.head_append_of_ne_nil p.nonempty]; rfl
    · simp only [hspans_eq]
      rw [List.getLast_append_of_ne_nil hne (h₂ := hne2), hlast2]; simp [List.getLast_cons]
    · intro t; change (if t ≤ p.tMax then p.eval t else
        RationalSplinePiece.evalList (q :: rest) (List.cons_ne_nil q rest) t) =
          RationalSplineSpan.evalList ((p :: q :: rest).flatMap _) _ t
      simp only [hspans_eq, RationalSplineSpan.evalList]
      rw [chainEval_append_eq RationalSplineSpan.t0 RationalSplineSpan.t1 RationalSplineSpan.ht
        RationalSplineSpan.eval L1 p.nonempty p.contiguous L2 hne2 t]
      change _ = if t ≤ p.tMax then p.eval t else
        chainEval RationalSplineSpan.t1 RationalSplineSpan.eval L2 hne2 t
      rw [show chainEval RationalSplineSpan.t1 RationalSplineSpan.eval L2 hne2 t =
        RationalSplinePiece.evalList (q :: rest) (List.cons_ne_nil q rest) t from (hev2 t).symm]

/-- Nonemptiness of `c.allSpans`. -/
theorem allSpans_nonempty (c : RationalSplineCurve) : c.allSpans ≠ [] :=
  (flatMap_spans_props c.pieces c.nonempty c.contiguous c.continuous_seams).1

/-- Positive length of `c.allSpans`. -/
theorem allSpans_length_pos (c : RationalSplineCurve) : 0 < c.allSpans.length :=
  List.length_pos_of_ne_nil c.allSpans_nonempty

/-- Contiguity of consecutive spans in `c.allSpans`. -/
theorem allSpans_contiguous (c : RationalSplineCurve) :
    ∀ j (hj : j + 1 < c.allSpans.length), c.allSpans[j].t1 = c.allSpans[j + 1].t0 :=
  (flatMap_spans_props c.pieces c.nonempty c.contiguous c.continuous_seams).2.1

/-- Seam continuity across consecutive spans in `c.allSpans`. -/
theorem allSpans_continuous_seams (c : RationalSplineCurve) : ∀ j (hj : j + 1 < c.allSpans.length),
    c.allSpans[j].eval c.allSpans[j].t1 = c.allSpans[j + 1].eval c.allSpans[j + 1].t0 :=
  (flatMap_spans_props c.pieces c.nonempty c.contiguous c.continuous_seams).2.2.1

/-- Left endpoint of `c.allSpans` equals `c.tMin`. -/
theorem allSpans_head_t0 (c : RationalSplineCurve) :
    (c.allSpans.head c.allSpans_nonempty).t0 = c.tMin :=
  (flatMap_spans_props c.pieces c.nonempty c.contiguous c.continuous_seams).2.2.2.1

/-- Right endpoint of `c.allSpans` equals `c.tMax`. -/
theorem allSpans_getLast_t1 (c : RationalSplineCurve) :
    (c.allSpans.getLast c.allSpans_nonempty).t1 = c.tMax :=
  (flatMap_spans_props c.pieces c.nonempty c.contiguous c.continuous_seams).2.2.2.2.1

/-- Agreement of `c.eval` with `RationalSplineSpan.evalList c.allSpans`. -/
theorem eval_eq_evalList_allSpans (c : RationalSplineCurve) (t : ℝ) :
    c.eval t = RationalSplineSpan.evalList c.allSpans c.allSpans_nonempty t :=
  (flatMap_spans_props c.pieces c.nonempty c.contiguous c.continuous_seams).2.2.2.2.2 t

/-- Agreement of `c.eval` with `c.allSpans[j].eval` on `[c.allSpans[j].t0, c.allSpans[j].t1]`. -/
theorem eval_eq_span_eval (c : RationalSplineCurve) {j : ℕ} (hj : j < c.allSpans.length) {t : ℝ}
    (ht : t ∈ Set.Icc c.allSpans[j].t0 c.allSpans[j].t1) : c.eval t = c.allSpans[j].eval t := by
  rw [c.eval_eq_evalList_allSpans]; exact RationalSplineSpan.evalList_eq_of_mem_Icc
    c.allSpans c.allSpans_nonempty c.allSpans_contiguous c.allSpans_continuous_seams j hj ht

/-- Endpoint ordering `c.allSpans[i].t1 ≤ c.allSpans[j].t0` whenever `i < j`. -/
theorem allSpans_t1_le_t0_of_lt (c : RationalSplineCurve) {i j : ℕ} (hij : i < j)
    (hj : j < c.allSpans.length) : c.allSpans[i].t1 ≤ c.allSpans[j].t0 := by
  rw [c.allSpans_contiguous i (by omega)]
  exact chain_t0_le RationalSplineSpan.ht c.allSpans_contiguous (by omega) hj

/-- Span interval inclusion `[c.allSpans[j].t0, c.allSpans[j].t1] ⊆ [c.tMin, c.tMax]`. -/
theorem allSpans_Icc_subset (c : RationalSplineCurve) {j : ℕ} (hj : j < c.allSpans.length) :
    Set.Icc c.allSpans[j].t0 c.allSpans[j].t1 ⊆ Set.Icc c.tMin c.tMax := fun _ ht ↦ by
  have hmin : c.tMin ≤ c.allSpans[j].t0 := by
    rw [← c.allSpans_head_t0, List.head_eq_getElem]
    exact chain_t0_le RationalSplineSpan.ht c.allSpans_contiguous (Nat.zero_le _) hj
  have hmax : c.allSpans[j].t1 ≤ c.tMax := by
    rw [← c.allSpans_getLast_t1, List.getLast_eq_getElem]
    exact chain_t1_le RationalSplineSpan.ht c.allSpans_contiguous (by omega)
      (Nat.sub_lt c.allSpans_length_pos Nat.one_pos)
  exact ⟨hmin.trans ht.1, ht.2.trans hmax⟩

/-- Full partition of `[c.tMin, c.tMax]` by the closed intervals of `c.allSpans`. -/
theorem iUnion_allSpans_Icc (c : RationalSplineCurve) :
    (⋃ j : Fin c.allSpans.length, Set.Icc c.allSpans[j].t0 c.allSpans[j].t1) =
      Set.Icc c.tMin c.tMax := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Icc]; constructor
  · rintro ⟨j, ht⟩; exact c.allSpans_Icc_subset j.isLt ht
  · rintro ⟨ht0, ht1⟩
    let S := Finset.univ.filter fun j : Fin c.allSpans.length ↦ t ≤ c.allSpans[j].t1
    have hne : S.Nonempty := ⟨⟨c.allSpans.length - 1,
      Nat.sub_lt c.allSpans_length_pos Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [← c.allSpans_getLast_t1, List.getLast_eq_getElem] using ht1⟩⟩
    let j := S.min' hne; refine ⟨j, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
    by_cases hj0 : j.val = 0
    · have hhead : c.allSpans[j] = c.allSpans.head c.allSpans_nonempty := by
        rw [List.head_eq_getElem]; simp only [Fin.getElem_fin, hj0]
      simpa [hhead, c.allSpans_head_t0] using ht0
    · let j' : Fin c.allSpans.length := ⟨j.val - 1, by omega⟩
      have hnot : ¬ t ≤ c.allSpans[j'].t1 := fun hle ↦
        not_le_of_gt (show j' < j from by change j.val - 1 < j.val; omega)
          (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
      have hc := c.allSpans_contiguous j'.val (by change j.val - 1 + 1 < _; omega)
      rw [show c.allSpans[j'.val + 1] = c.allSpans[j] by congr 1; simp [j']; omega] at hc
      rw [← hc]; exact (lt_of_not_ge hnot).le

/-- Disjoint half-open partition of `[c.tMin, c.tMax)` by `c.allSpans`. -/
theorem iUnion_allSpans_Ico (c : RationalSplineCurve) :
    (⋃ j : Fin c.allSpans.length, Set.Ico c.allSpans[j].t0 c.allSpans[j].t1) =
      Set.Ico c.tMin c.tMax := by
  ext t; simp only [Set.mem_iUnion, Set.mem_Ico]; constructor
  · rintro ⟨j, hj0, hj1⟩
    have h0 := (c.allSpans_Icc_subset j.isLt ⟨hj0, hj1.le⟩).1
    have h1 := (c.allSpans_Icc_subset j.isLt ⟨c.allSpans[j].ht.le, le_rfl⟩).2
    exact ⟨h0, lt_of_lt_of_le hj1 h1⟩
  · rintro ⟨ht0, ht1⟩
    let S := Finset.univ.filter fun j : Fin c.allSpans.length ↦ t < c.allSpans[j].t1
    have hne : S.Nonempty := ⟨⟨c.allSpans.length - 1,
      Nat.sub_lt c.allSpans_length_pos Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [← c.allSpans_getLast_t1, List.getLast_eq_getElem] using ht1⟩⟩
    let j := S.min' hne; refine ⟨j, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
    by_cases hj0 : j.val = 0
    · have hhead : c.allSpans[j] = c.allSpans.head c.allSpans_nonempty := by
        rw [List.head_eq_getElem]; simp only [Fin.getElem_fin, hj0]
      simpa [hhead, c.allSpans_head_t0] using ht0
    · let j' : Fin c.allSpans.length := ⟨j.val - 1, by omega⟩
      have hnot : ¬ t < c.allSpans[j'].t1 := fun hlt ↦
        not_le_of_gt (show j' < j from by change j.val - 1 < j.val; omega)
          (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))
      have hc := c.allSpans_contiguous j'.val (by change j.val - 1 + 1 < _; omega)
      rw [show c.allSpans[j'.val + 1] = c.allSpans[j] by congr 1; simp [j']; omega] at hc
      rw [← hc]; exact not_lt.mp hnot

/-- Decomposition of `c.trace` as the union of all span traces. -/
theorem iUnion_allSpans_trace (c : RationalSplineCurve) :
    (⋃ j : Fin c.allSpans.length, c.allSpans[j].trace) = c.trace := by
  rw [trace_def, ← c.iUnion_allSpans_Icc, Set.image_iUnion]
  refine Set.iUnion_congr fun j ↦ ?_
  rw [RationalSplineSpan.trace_def]
  exact Set.image_congr fun t ht ↦ (c.eval_eq_span_eval j.isLt ht).symm

/-- Decomposition of `c.trace` as the union of the curvilinear piece sides. -/
theorem iUnion_pieces_trace (c : RationalSplineCurve) :
    (⋃ k : Fin c.pieces.length, c.pieces[k].trace) = c.trace := by
  have hiU : (⋃ k : Fin c.pieces.length, Set.Icc c.pieces[k].tMin c.pieces[k].tMax) =
      Set.Icc c.tMin c.tMax := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Icc]; constructor
    · rintro ⟨k, hk0, hk1⟩
      have hmin : c.tMin ≤ c.pieces[k].tMin := by
        rw [tMin_def, List.head_eq_getElem]
        exact chain_t0_le RationalSplinePiece.tMin_lt_tMax c.contiguous (Nat.zero_le _) k.isLt
      have hmax : c.pieces[k].tMax ≤ c.tMax := by
        rw [tMax_def, List.getLast_eq_getElem]
        exact chain_t1_le RationalSplinePiece.tMin_lt_tMax c.contiguous (by omega)
          (Nat.sub_lt (List.length_pos_of_ne_nil c.nonempty) Nat.one_pos)
      exact ⟨hmin.trans hk0, hk1.trans hmax⟩
    · rintro ⟨ht0, ht1⟩
      let S := Finset.univ.filter fun k : Fin c.pieces.length ↦ t ≤ c.pieces[k].tMax
      have hne : S.Nonempty := ⟨⟨c.pieces.length - 1,
        Nat.sub_lt (List.length_pos_of_ne_nil c.nonempty) Nat.one_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simpa [tMax_def, List.getLast_eq_getElem] using ht1⟩⟩
      let k := S.min' hne; refine ⟨k, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2⟩
      by_cases hk0 : k.val = 0
      · have hhead : c.pieces[k] = c.pieces.head c.nonempty := by
          rw [List.head_eq_getElem]; simp only [Fin.getElem_fin, hk0]
        simpa [hhead, ← tMin_def] using ht0
      · let k' : Fin c.pieces.length := ⟨k.val - 1, by omega⟩
        have hnot : ¬ t ≤ c.pieces[k'].tMax := fun hle ↦
          not_le_of_gt (show k' < k from by change k.val - 1 < k.val; omega)
            (Finset.min'_le S k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
        have hc := c.contiguous k'.val (by change k.val - 1 + 1 < _; omega)
        rw [show c.pieces[k'.val + 1] = c.pieces[k] by congr 1; simp [k']; omega] at hc
        rw [← hc]; exact (lt_of_not_ge hnot).le
  rw [trace_def, ← hiU, Set.image_iUnion]
  refine Set.iUnion_congr fun k ↦ ?_
  rw [RationalSplinePiece.trace_def]
  exact Set.image_congr fun t ht ↦ (c.eval_eq_of_mem_Icc k.isLt ht).symm

/-- Interior complex derivative of `c.eval` on `(c.allSpans[j].t0, c.allSpans[j].t1)`. -/
theorem hasDerivAt_eval_of_mem_span_Ioo (c : RationalSplineCurve) {j : ℕ}
    (hj : j < c.allSpans.length) {t : ℝ} (ht : t ∈ Set.Ioo c.allSpans[j].t0 c.allSpans[j].t1) :
    HasDerivAt c.eval (((c.allSpans[j].wronskianX.eval t / c.allSpans[j].v.eval t ^ 2 : ℝ) : ℂ) +
      ((c.allSpans[j].wronskianY.eval t / c.allSpans[j].z.eval t ^ 2 : ℝ) : ℂ) * Complex.I) t :=
  (c.allSpans[j].hasDerivAt_eval (Set.Ioo_subset_Icc_self ht)).congr_of_eventuallyEq <|
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦
      c.eval_eq_span_eval hj (Set.Ioo_subset_Icc_self hs)

/-- Right-hand coordinate derivatives of `c.eval` on `[c.allSpans[j].t0, c.allSpans[j].t1)`. -/
theorem hasDerivWithinAt_re_im_Ioi_of_mem_span_Ico (c : RationalSplineCurve) {j : ℕ}
    (hj : j < c.allSpans.length) {t : ℝ} (ht : t ∈ Set.Ico c.allSpans[j].t0 c.allSpans[j].t1) :
    HasDerivWithinAt (fun s ↦ (c.eval s).re)
      (c.allSpans[j].wronskianX.eval t / c.allSpans[j].v.eval t ^ 2) (Set.Ioi t) t ∧
    HasDerivWithinAt (fun s ↦ (c.eval s).im)
      (c.allSpans[j].wronskianY.eval t / c.allSpans[j].z.eval t ^ 2) (Set.Ioi t) t := by
  have hev : ∀ᶠ s in nhdsWithin t (Set.Ioi t), c.eval s = c.allSpans[j].eval s :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT ht.2) fun s hs ↦
      c.eval_eq_span_eval hj ⟨ht.1.trans hs.1.le, hs.2.le⟩
  have hpt : c.eval t = c.allSpans[j].eval t := c.eval_eq_span_eval hj ⟨ht.1, ht.2.le⟩
  exact ⟨((c.allSpans[j].hasDerivAt_alpha ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
      (s := Set.Ioi t)).congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [hs]) (by simp [hpt]),
    ((c.allSpans[j].hasDerivAt_beta ⟨ht.1, ht.2.le⟩).hasDerivWithinAt
      (s := Set.Ioi t)).congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [hs]) (by simp [hpt])⟩

/-- Left-hand coordinate derivatives of `c.eval` on `(c.allSpans[j].t0, c.allSpans[j].t1]`. -/
theorem hasDerivWithinAt_re_im_Iio_of_mem_span_Ioc (c : RationalSplineCurve) {j : ℕ}
    (hj : j < c.allSpans.length) {t : ℝ} (ht : t ∈ Set.Ioc c.allSpans[j].t0 c.allSpans[j].t1) :
    HasDerivWithinAt (fun s ↦ (c.eval s).re)
      (c.allSpans[j].wronskianX.eval t / c.allSpans[j].v.eval t ^ 2) (Set.Iio t) t ∧
    HasDerivWithinAt (fun s ↦ (c.eval s).im)
      (c.allSpans[j].wronskianY.eval t / c.allSpans[j].z.eval t ^ 2) (Set.Iio t) t := by
  have hev : ∀ᶠ s in nhdsWithin t (Set.Iio t), c.eval s = c.allSpans[j].eval s :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT ht.1) fun s hs ↦
      c.eval_eq_span_eval hj ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hpt : c.eval t = c.allSpans[j].eval t := c.eval_eq_span_eval hj ⟨ht.1.le, ht.2⟩
  exact ⟨((c.allSpans[j].hasDerivAt_alpha ⟨ht.1.le, ht.2⟩).hasDerivWithinAt
      (s := Set.Iio t)).congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [hs]) (by simp [hpt]),
    ((c.allSpans[j].hasDerivAt_beta ⟨ht.1.le, ht.2⟩).hasDerivWithinAt
      (s := Set.Iio t)).congr_of_eventuallyEq (hev.mono fun s hs ↦ by simp [hs]) (by simp [hpt])⟩

end RationalSplineCurve

end Papers.arxiv_2201_02393

end
