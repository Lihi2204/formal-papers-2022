module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tipaluck Krityakierne, Thotsaporn Aek
   Thanatipanonda, "Ansatz in a Nutshell: A comprehensive step-by-step guide to polynomial,
   $C$-finite, holonomic, and $C^2$-finite sequences", arXiv:2201.08035 (v2),
   https://arxiv.org/abs/2201.08035. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_08035.C2FiniteGenFunc
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.RingTheory.Polynomial.Pochhammer

import PaperLib.Algebra.LinearRecurrence.SkolemMahlerLech

/-!
# Converse Correspondence from Homogeneous $DC$-Finite Equations to $C^2$-Finite Sequences

This module formalizes coefficient extraction from homogeneous $DC$-finite differential-dilation
equations to linear recurrences with $C$-finite coefficients, sharp repaired converse theorems,
non-vacuity benchmarks, and the $f(X) = X^2$ order-bound counterexample in Lean with standard
axioms.

Given a formal power series $f(X) = \sum_{n \ge 0} a_n X^n \in K\llbracket X\rrbracket$ over a
characteristic-zero field $K$ satisfying a homogeneous $DC$-finite differential-dilation equation
$\sum_{\alpha \in S} \sum_{t=0}^r q_{\alpha,t}(X) f^{(t)}(\alpha X) = 0$ of differential order $r$
and polynomial degree bound $k$ over nonzero dilations $S$, extracting the coefficient of $X^{n+k}$
produces explicit exponential-polynomial recurrence coefficients `dcExtractedCoeff S q m` of degree
at most $r$ for $0 \le m \le r + k$, yielding a nontrivial weak $C^2$-finite recurrence of order
$r' \le r + k$ (`exists_isWeakC2Recurrence_of_isDCFiniteHomogEq`). In general:
1. Under the explicit ordinary-point condition
   $\sum_{\alpha \in S} [X^0] q_{\alpha,r}(X) \cdot \alpha^{n+r+k} \ne 0$ for all $n \ge 0$ (which
   depends only on $q$ and $S$), the top extracted coefficient `dcExtractedCoeff S q (Fin.last _)`
   vanishes nowhere on $\mathbb{N}$ and $(a_n)$ satisfies `IsC2FiniteOfOrderDeg (r + k) r S a`
   (`isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq`). More generally, if the extracted coefficients
   above $r' \le r + k$ vanish identically and `dcExtractedCoeff S q r'` vanishes nowhere on
   $\mathbb{N}$, then `IsC2FiniteOfOrderDeg r' r S a` holds
   (`isC2FiniteOfOrderDeg_of_dcExtractedCoeff_ne_zero`).
2. Whenever distinct dilations in $S$ have no nontrivial common positive power
   ($\alpha^m = \beta^m \implies \alpha = \beta$ for all $m > 0$), the Skolem–Mahler–Lech
   common-modulus dichotomy implies that every nonzero exponential polynomial over $S$ has only
   finitely many natural zeros, so $(a_n)$ is genuinely $C^2$-finite over any characteristic-zero
   field (`isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj`), specializing immediately to positive
   real dilations in $\mathbb{R}$ and $\mathbb{C}$ (`isC2FiniteSeq_of_isDCFiniteHomogEq_real_pos`,
   `isC2FiniteSeq_of_isDCFiniteHomogEq_complex_pos`).
3. Both hypotheses are jointly verified on the Fibonomial product sequence `fibonomialProdSeq ℝ`
   over $S = \{1, \frac{1+\sqrt{5}}{2}, \frac{1-\sqrt{5}}{2}\}$ (`binet_homog_converse_nonvacuous`),
   where $\frac{1-\sqrt{5}}{2} < 0$.

## Main declarations

* `Papers.arxiv_2201_08035.dcRecShift`, `Papers.arxiv_2201_08035.dcRecPoly`,
  `Papers.arxiv_2201_08035.dcExtractedCoeff`, `Papers.arxiv_2201_08035.dcExtractedCoeff_last`.
* `Papers.arxiv_2201_08035.exists_isWeakC2Recurrence_of_isDCFiniteHomogEq`,
  `Papers.arxiv_2201_08035.isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq`,
  `Papers.arxiv_2201_08035.isC2FiniteOfOrderDeg_of_dcExtractedCoeff_ne_zero`.
* `Papers.arxiv_2201_08035.finite_zeros_of_isExpPolyOfDeg_of_pow_inj`,
  `Papers.arxiv_2201_08035.isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj`,
  `Papers.arxiv_2201_08035.finite_zeros_real_expPoly_pos`,
  `Papers.arxiv_2201_08035.isC2FiniteSeq_of_isDCFiniteHomogEq_real_pos`,
  `Papers.arxiv_2201_08035.isC2FiniteSeq_of_isDCFiniteHomogEq_complex_pos`.
* `Papers.arxiv_2201_08035.binetDilationSet`,
  `Papers.arxiv_2201_08035.binet_homog_converse_nonvacuous`,
  `Papers.arxiv_2201_08035.c2SqMonomialSeq`,
  `Papers.arxiv_2201_08035.counterexample_conv_c2finite_order_bound`.

## Source correspondence

* Section `\label{sec:C2}`, Item 4, Theorem `\label{thm:conv_c2finite}` & Equation `\label{diffc2}`
  (lines 1919–1953): `dcExtractedCoeff`, `dcExtractedCoeff_last`,
  `exists_isWeakC2Recurrence_of_isDCFiniteHomogEq`,
  `isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq`,
  `isC2FiniteOfOrderDeg_of_dcExtractedCoeff_ne_zero`,
  `isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj`,
  `isC2FiniteSeq_of_isDCFiniteHomogEq_real_pos`,
  `isC2FiniteSeq_of_isDCFiniteHomogEq_complex_pos`,
  `binet_homog_converse_nonvacuous`,
  `counterexample_conv_c2finite_order_bound`.
-/

public section

open Polynomial
open scoped BigOperators PowerSeries

namespace Papers.arxiv_2201_08035

/-! ### Part 1: Explicit extracted recurrence coefficients from homogeneous $DC$-finite equations -/

section ExtractedCoeffs

/-- Index shift `k - s + t ∈ {0, …, r + k}` associated to a derivative order `t : Fin (r + 1)` and
monomial degree `s : Fin (k + 1)` when extracting coefficients of `X ^ (n + k)` from a homogeneous
$DC$-finite differential-dilation equation of order `r` and polynomial degree bound `k`. -/
def dcRecShift (r k : ℕ) (x : Fin (r + 1) × Fin (k + 1)) : Fin (r + k + 1) :=
  ⟨k - x.2 + x.1, by omega⟩

/-- Definitional unfolding of `dcRecShift`. -/
theorem dcRecShift_def (r k : ℕ) (x : Fin (r + 1) × Fin (k + 1)) :
    dcRecShift r k x = ⟨k - x.2 + x.1, by omega⟩ := by rfl

/-- Underlying natural-number value of `dcRecShift`. -/
@[simp, grind =]
theorem val_dcRecShift (r k : ℕ) (x : Fin (r + 1) × Fin (k + 1)) :
    (dcRecShift r k x : ℕ) = k - x.2 + x.1 := by rfl

/-- Polynomial factor `P_{α, m}(X) : K[X]` of degree at most `r` in the extracted recurrence
coefficient `dcExtractedCoeff S q m n = ∑ α ∈ S, P_{α, m}(n) * α ^ n` of a homogeneous $DC$-finite
differential-dilation equation of order `r` and polynomial degree bound `k`. -/
noncomputable def dcRecPoly {K : Type*} [CommRing K] {r k : ℕ}
    (q : K → Fin (r + 1) → K[X]) (α : K) (m : Fin (r + k + 1)) : K[X] :=
  ∑ x : Fin (r + 1) × Fin (k + 1) with dcRecShift r k x = m,
    C (((q α x.1).coeff x.2) * α ^ (m : ℕ)) * taylor (m : K) (descPochhammer K x.1)

/-- Definitional unfolding of `dcRecPoly`. -/
theorem dcRecPoly_def {K : Type*} [CommRing K] {r k : ℕ}
    (q : K → Fin (r + 1) → K[X]) (α : K) (m : Fin (r + k + 1)) :
    dcRecPoly q α m =
      ∑ x : Fin (r + 1) × Fin (k + 1) with dcRecShift r k x = m,
        C (((q α x.1).coeff x.2) * α ^ (m : ℕ)) * taylor (m : K) (descPochhammer K x.1) := by rfl

/-- Explicit $m$-th recurrence coefficient sequence extracted from the `[X ^ (n + k)]` coefficient
of a homogeneous $DC$-finite differential-dilation operator of order `r` and polynomial degree bound
`k` over dilation set `S`. -/
noncomputable def dcExtractedCoeff {K : Type*} [CommRing K] {r k : ℕ} (S : Finset K)
    (q : K → Fin (r + 1) → K[X]) (m : Fin (r + k + 1)) (n : ℕ) : K :=
  ∑ α ∈ S, (dcRecPoly q α m).eval (n : K) * α ^ n

/-- Definitional unfolding of `dcExtractedCoeff`. -/
theorem dcExtractedCoeff_def {K : Type*} [CommRing K] {r k : ℕ} (S : Finset K)
    (q : K → Fin (r + 1) → K[X]) (m : Fin (r + k + 1)) (n : ℕ) :
    dcExtractedCoeff S q m n = ∑ α ∈ S, (dcRecPoly q α m).eval (n : K) * α ^ n := by rfl

/-- At the top shift `m = Fin.last (r + k)`, `dcExtractedCoeff` factors as the falling factorial
`(n + r + k)_r` times the ordinary-point exponential sum
`∑ α ∈ S, (q α (Fin.last r)).coeff 0 * α ^ (n + (r + k))`, because `(Fin.last r, 0)` is the unique
pair `(t, s) : Fin (r + 1) × Fin (k + 1)` satisfying `k - s + t = r + k`. -/
@[simp, grind =]
theorem dcExtractedCoeff_last {K : Type*} [CommRing K] {r k : ℕ} (S : Finset K)
    (q : K → Fin (r + 1) → K[X]) (n : ℕ) :
    dcExtractedCoeff S q (Fin.last (r + k)) n =
      ((n + (r + k)).descFactorial r : K) *
        ∑ α ∈ S, (q α (Fin.last r)).coeff 0 * α ^ (n + (r + k)) := by
  rw [dcExtractedCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hpoly : dcRecPoly q α (Fin.last (r + k)) =
      C ((q α (Fin.last r)).coeff 0 * α ^ (r + k)) *
        taylor ((r + k : ℕ) : K) (descPochhammer K r) := by
    rw [dcRecPoly_def, Finset.sum_eq_single (Fin.last r, (0 : Fin (k + 1)))]
    · simp
    · intro x hx hne
      exfalso
      have hval := congrArg Fin.val (Finset.mem_filter.mp hx).2
      simp only [val_dcRecShift, Fin.val_last] at hval
      have hx1 := x.1.isLt
      have hx2 := x.2.isLt
      exact hne (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))
    · intro hnot
      exfalso
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [add_comm])⟩)
  rw [hpoly, eval_mul, eval_C, taylor_eval,
    show (n : K) + ((r + k : ℕ) : K) = ((n + (r + k) : ℕ) : K) by push_cast; ring,
    descPochhammer_eval_eq_descFactorial, pow_add]
  ring

private theorem coeff_add_smul_dilatedDeriv {K : Type*} [CommRing K] (f : K⟦X⟧) {p : K[X]} {k : ℕ}
    (hp : p.natDegree ≤ k) (α : K) (j N : ℕ) :
    PowerSeries.coeff (N + k) (p • dilatedDeriv α j f) = ∑ i : Fin (k + 1),
      p.coeff i * ((N + (k - i + j)).descFactorial j : K) * α ^ (N + (k - i + j)) *
        PowerSeries.coeff (N + (k - i + j)) f := by
  conv_lhs => rw [as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_smul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := i.isLt
  rw [mul_smul (C _), PowerSeries.polynomial_C_smul, PowerSeries.polynomial_X_pow_smul,
    PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul']
  simp only [show (i : ℕ) ≤ N + k by omega, ↓reduceIte, coeff_dilatedDeriv,
    show N + k - (i : ℕ) + j = N + (k - (i : ℕ) + j) by omega]; ring

private theorem sum_eval_dcRecPoly {K : Type*} [CommRing K] {r k : ℕ}
    {q : K → Fin (r + 1) → K[X]} (f : K⟦X⟧) (α : K)
    (hq : ∀ j, (q α j).natDegree ≤ k) (N : ℕ) :
    ∑ m : Fin (r + k + 1), (dcRecPoly q α m).eval (N : K) * α ^ N * PowerSeries.coeff (N + m) f =
      PowerSeries.coeff (N + k) (∑ j : Fin (r + 1), q α j • dilatedDeriv α j f) := by
  classical
  rw [map_sum]
  calc ∑ m : Fin (r + k + 1), (dcRecPoly q α m).eval (N : K) * α ^ N * PowerSeries.coeff (N + m) f
      = ∑ m : Fin (r + k + 1), ∑ x : Fin (r + 1) × Fin (k + 1) with dcRecShift r k x = m,
          (q α x.1).coeff x.2 * ((N + dcRecShift r k x : ℕ).descFactorial x.1 : K) *
            α ^ (N + (dcRecShift r k x : ℕ)) * PowerSeries.coeff (N + dcRecShift r k x) f := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [dcRecPoly, eval_finsetSum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [(Finset.mem_filter.mp hx).2, eval_mul, eval_C, taylor_eval,
          ← descPochhammer_eval_eq_descFactorial, Nat.cast_add, pow_add]; ring
    _ = ∑ x : Fin (r + 1) × Fin (k + 1),
          (q α x.1).coeff x.2 * ((N + dcRecShift r k x : ℕ).descFactorial x.1 : K) *
            α ^ (N + (dcRecShift r k x : ℕ)) * PowerSeries.coeff (N + dcRecShift r k x) f :=
        Finset.sum_fiberwise _ (dcRecShift r k) _
    _ = ∑ j : Fin (r + 1), PowerSeries.coeff (N + k) (q α j • dilatedDeriv α j f) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun j _ ↦ (coeff_add_smul_dilatedDeriv f (hq j) α j N).symm

/-- Every extracted recurrence coefficient `dcExtractedCoeff S q m` over a finite set `S` of nonzero
dilations is an exponential polynomial of degree at most `r` over `S`. -/
theorem isExpPolyOfDeg_dcExtractedCoeff {K : Type*} [CommRing K] {r k : ℕ} {S : Finset K}
    (hS0 : ∀ α ∈ S, α ≠ 0) (q : K → Fin (r + 1) → K[X]) (m : Fin (r + k + 1)) :
    IsExpPolyOfDeg r S (dcExtractedCoeff S q m) := by
  rw [isExpPolyOfDeg_iff]
  refine ⟨hS0, fun α ↦ dcRecPoly q α m, fun α _ ↦ ?_, fun _ ↦ rfl⟩
  rcases subsingleton_or_nontrivial K with _ | _
  · dsimp only; rw [Subsingleton.elim (dcRecPoly q α m) 0]; simp
  · refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun x _ ↦ ?_⟩
    have hx_le := Nat.lt_succ_iff.mp x.1.isLt
    exact (natDegree_C_mul_le _ _).trans ((natDegree_taylor _ _).trans_le
      (by rw [TauCeti.descPochhammer_natDegree]; exact hx_le))

/-- If `f = PowerSeries.mk a` satisfies `IsDCFiniteHomogEq r k S q f`, then `a` satisfies the
linear recurrence `∑ m : Fin (r + k + 1), dcExtractedCoeff S q m n * a (n + m) = 0` for all `n`. -/
theorem sum_dcExtractedCoeff_mul_eq_zero {K : Type*} [CommRing K] {r k : ℕ} {S : Finset K}
    {q : K → Fin (r + 1) → K[X]} {a : ℕ → K}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a)) (n : ℕ) :
    ∑ m : Fin (r + k + 1), dcExtractedCoeff S q m n * a (n + m) = 0 := by
  obtain ⟨_, _, hq_deg, heq⟩ := (isDCFiniteHomogEq_iff _ _ _ _ _).mp hDC
  have hcoeff := congrArg (PowerSeries.coeff (n + k)) heq
  rw [map_zero, map_sum] at hcoeff
  rw [← hcoeff]
  simp only [dcExtractedCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simpa only [PowerSeries.coeff_mk] using sum_eval_dcRecPoly (PowerSeries.mk a) α (hq_deg α hα) n

end ExtractedCoeffs

/-! ### Part 2: Weak recurrence extraction and concrete exact-order converse theorems -/

section ExactOrderConverse

private theorem exists_le_last_ne_zero_of_ne_zero {M : Type*} [Zero M]
    {P : ∀ N : ℕ, (Fin (N + 1) → M) → Prop}
    (hP : ∀ N c, c (Fin.last (N + 1)) = 0 → P (N + 1) c → P N fun i ↦ c i.castSucc)
    {N : ℕ} {c : Fin (N + 1) → M} (hc : c ≠ 0) (h : P N c) :
    ∃ r' ≤ N, ∃ c' : Fin (r' + 1) → M, c' (Fin.last r') ≠ 0 ∧ P r' c' := by
  induction N with
  | zero => exact ⟨0, le_rfl, c, fun h0 ↦ hc (funext fun i ↦ by rwa [Fin.fin_one_eq_zero i]), h⟩
  | succ N ih =>
    by_cases hlast : c (Fin.last (N + 1)) = 0
    · have hc' : (fun i : Fin (N + 1) ↦ c i.castSucc) ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by
        induction i using Fin.lastCases with | last => exact hlast | cast j => exact congrFun h0 j)
      obtain ⟨r', hr', c', hne, hP'⟩ := ih hc' (hP N c hlast h)
      exact ⟨r', hr'.trans (Nat.le_succ N), c', hne, hP'⟩
    · exact ⟨N + 1, le_rfl, c, hlast, h⟩

private theorem dcRecPoly_ne_zero {K : Type*} [Field K] {r k : ℕ}
    {q : K → Fin (r + 1) → K[X]} {α : K}
    (hα0 : α ≠ 0) (hq_ne : q α (Fin.last r) ≠ 0) (hq_deg : (q α (Fin.last r)).natDegree ≤ k) :
    ∃ m : Fin (r + k + 1), dcRecPoly q α m ≠ 0 := by
  classical
  let i₀ : Fin (k + 1) := ⟨(q α (Fin.last r)).natDegree, Nat.lt_succ_of_le hq_deg⟩
  let m₀ : Fin (r + k + 1) := dcRecShift r k (Fin.last r, i₀)
  refine ⟨m₀, fun hm0 ↦ ?_⟩
  have hcoeff := congrArg (fun P : K[X] ↦ P.coeff r) hm0
  simp only [dcRecPoly, finsetSum_coeff, coeff_C_mul, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single (Fin.last r, i₀)] at hcoeff
  · have h1 := coeff_taylor_natDegree (r := (m₀ : K)) (f := descPochhammer K r)
    rw [TauCeti.descPochhammer_natDegree, (TauCeti.monic_descPochhammer (R := K) r).leadingCoeff]
      at h1
    rw [Fin.val_last, h1, mul_one] at hcoeff
    have hi₀_val : (i₀ : ℕ) = (q α (Fin.last r)).natDegree := rfl
    rw [hi₀_val] at hcoeff
    exact pow_ne_zero (m₀ : ℕ) hα0
      ((mul_eq_zero.mp hcoeff).resolve_left (leadingCoeff_ne_zero.mpr hq_ne))
  · intro x hx hne
    rw [Finset.mem_filter] at hx
    by_cases hx1 : x.1 = Fin.last r
    · refine absurd (Prod.ext hx1 (Fin.ext ?_)) hne
      have h2 := congrArg Fin.val hx.2
      change k - (x.2 : ℕ) + (x.1 : ℕ) = k - (i₀ : ℕ) + (Fin.last r : ℕ) at h2
      rw [hx1, Fin.val_last] at h2
      have hle1 : (x.2 : ℕ) ≤ k := Nat.lt_succ_iff.mp x.2.isLt
      have hle2 : (i₀ : ℕ) ≤ k := Nat.lt_succ_iff.mp i₀.isLt
      change (x.2 : ℕ) = (i₀ : ℕ); omega
    · rw [coeff_eq_zero_of_natDegree_lt (p := taylor _ (descPochhammer K x.1)), mul_zero]
      rw [natDegree_taylor, TauCeti.descPochhammer_natDegree]
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp x.1.isLt) (fun h ↦ hx1 (Fin.ext h))
  · simp [m₀]

/-- **Exact-order `r' ≤ r + k` converse from nonvanishing of the top nonzero extracted
coefficient.** Over any commutative ring `K`, if `dcExtractedCoeff S q m = 0` for all `m > r'`
(`r' ≤ r + k`) and `dcExtractedCoeff S q r'` vanishes nowhere on `ℕ`, then
`IsC2FiniteOfOrderDeg r' r S a` (and hence `IsC2FiniteOfOrderDeg (r + k) r S a`) holds. -/
theorem isC2FiniteOfOrderDeg_of_dcExtractedCoeff_ne_zero {K : Type*} [CommRing K] {r k : ℕ}
    {S : Finset K} {q : K → Fin (r + 1) → K[X]} {a : ℕ → K}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a))
    {r' : ℕ} (hr' : r' ≤ r + k)
    (htop : ∀ m : Fin (r + k + 1), r' < (m : ℕ) → dcExtractedCoeff S q m = 0)
    (hlead : ∀ n : ℕ, dcExtractedCoeff S q ⟨r', Nat.lt_succ_of_le hr'⟩ n ≠ 0) :
    IsC2FiniteOfOrderDeg r' r S a := by
  have hS0 : ∀ α ∈ S, α ≠ 0 := ((isDCFiniteHomogEq_iff _ _ _ _ _).mp hDC).1
  let emb : Fin (r' + 1) → Fin (r + k + 1) := Fin.castLE (Nat.succ_le_succ hr')
  rw [isC2FiniteOfOrderDeg_iff]
  refine ⟨r', le_rfl, fun i ↦ dcExtractedCoeff S q (emb i),
    fun i ↦ isExpPolyOfDeg_dcExtractedCoeff hS0 q (emb i),
    fun n ↦ hlead n, fun n ↦ ?_⟩
  have hinj : ∀ i₁ ∈ (Finset.univ : Finset (Fin (r' + 1))),
      ∀ i₂ ∈ (Finset.univ : Finset (Fin (r' + 1))), emb i₁ = emb i₂ → i₁ = i₂ :=
    fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hsub : ∑ i : Fin (r' + 1), dcExtractedCoeff S q (emb i) n * a (n + i) =
      ∑ m : Fin (r + k + 1), dcExtractedCoeff S q m n * a (n + m) := by
    have himg : ∑ i : Fin (r' + 1), dcExtractedCoeff S q (emb i) n * a (n + (emb i : ℕ)) =
        ∑ m ∈ Finset.univ.image emb, dcExtractedCoeff S q m n * a (n + m) :=
      (Finset.sum_image
        (f := fun m : Fin (r + k + 1) ↦ dcExtractedCoeff S q m n * a (n + m)) hinj).symm
    change ∑ i : Fin (r' + 1), dcExtractedCoeff S q (emb i) n * a (n + (emb i : ℕ)) = _
    rw [himg]
    refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm_not ↦ ?_
    have hgt : r' < (m : ℕ) := by
      by_contra hle
      exact hm_not (Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [htop m hgt]
  exact hsub.trans (sum_dcExtractedCoeff_mul_eq_zero hDC n)

variable {K : Type*} [Field K] [CharZero K]

/-- **Converse recurrence extraction from a homogeneous $DC$-finite equation.** If
`f = PowerSeries.mk a` satisfies a homogeneous $DC$-finite equation of order `r` and polynomial
degree bound `k` over a finite set `S` of nonzero dilations, extracting coefficients of
`X ^ (n + k)` yields a nontrivial recurrence of order `r' ≤ r + k` whose coefficients satisfy
`IsExpPolyOfDeg r S (C m)` and `IsWeakC2Recurrence r' C a`. -/
theorem exists_isWeakC2Recurrence_of_isDCFiniteHomogEq {r k : ℕ} {S : Finset K}
    {q : K → Fin (r + 1) → K[X]} {a : ℕ → K}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a)) :
    ∃ r' ≤ r + k, ∃ C : Fin (r' + 1) → ℕ → K,
      (∀ m, IsExpPolyOfDeg r S (C m)) ∧ IsWeakC2Recurrence r' C a := by
  classical
  obtain ⟨hS0, ⟨α₁, hα₁S, hq₁_ne⟩, hq_deg, _⟩ := (isDCFiniteHomogEq_iff _ _ _ _ _).mp hDC
  let C₀ : Fin (r + k + 1) → ℕ → K := dcExtractedCoeff S q
  have hC₀_deg : ∀ m, IsExpPolyOfDeg r S (C₀ m) := isExpPolyOfDeg_dcExtractedCoeff hS0 q
  have hC₀_rec : ∀ n : ℕ, ∑ m : Fin (r + k + 1), C₀ m n * a (n + m) = 0 :=
    sum_dcExtractedCoeff_mul_eq_zero hDC
  have hC₀_ne : C₀ ≠ 0 := by
    obtain ⟨m₀, hm₀_ne⟩ := dcRecPoly_ne_zero (hS0 α₁ hα₁S) hq₁_ne (hq_deg α₁ hα₁S (Fin.last r))
    intro hzero
    have hm₀_fun : ∀ n : ℕ, ∑ α ∈ S, (dcRecPoly q α m₀).eval (n : K) * α ^ n = 0 :=
      fun n ↦ congrFun (congrFun hzero m₀) n
    exact hm₀_ne (TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hS0 hm₀_fun α₁ hα₁S)
  obtain ⟨r', hr', C, hC_last, hP_deg, hP_rec⟩ :=
    exists_le_last_ne_zero_of_ne_zero
      (P := fun N (c : Fin (N + 1) → ℕ → K) ↦
        (∀ m, IsExpPolyOfDeg r S (c m)) ∧ ∀ n : ℕ, ∑ m : Fin (N + 1), c m n * a (n + m) = 0)
      (fun N c hlast ⟨hd, hr⟩ ↦ ⟨fun i ↦ hd i.castSucc,
        fun n ↦ by simpa [Fin.sum_univ_castSucc, hlast] using hr n⟩)
      hC₀_ne ⟨hC₀_deg, hC₀_rec⟩
  exact ⟨r', hr', C, hP_deg,
    (isWeakC2Recurrence_iff _ _ _).mpr ⟨fun i ↦ (hP_deg i).isCFinite, hC_last, hP_rec⟩⟩

/-- **Sharp `r + k` converse under the ordinary-point condition.** Over a characteristic-zero field
`K`, if `f = PowerSeries.mk a` satisfies `IsDCFiniteHomogEq r k S q f` and the constant-term
leading sum `∑ α ∈ S, (q α (Fin.last r)).coeff 0 * α ^ (n + (r + k))` vanishes nowhere on `ℕ`, then
`a` is $C^2$-finite of order `r + k` and exponential-polynomial degree `r` over `S`. -/
theorem isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq {r k : ℕ} {S : Finset K}
    {q : K → Fin (r + 1) → K[X]} {a : ℕ → K}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a))
    (hord : ∀ n : ℕ, ∑ α ∈ S, (q α (Fin.last r)).coeff 0 * α ^ (n + (r + k)) ≠ 0) :
    IsC2FiniteOfOrderDeg (r + k) r S a := by
  have hS0 : ∀ α ∈ S, α ≠ 0 := ((isDCFiniteHomogEq_iff _ _ _ _ _).mp hDC).1
  rw [isC2FiniteOfOrderDeg_iff]
  refine ⟨r + k, le_rfl, dcExtractedCoeff S q, isExpPolyOfDeg_dcExtractedCoeff hS0 q,
    fun n ↦ ?_, sum_dcExtractedCoeff_mul_eq_zero hDC⟩
  rw [dcExtractedCoeff_last]
  have hdesc_pos : 0 < (n + (r + k)).descFactorial r := Nat.descFactorial_pos.mpr (by omega)
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hdesc_pos.ne') (hord n)

private theorem isC2FiniteSeq_of_isDCFiniteHomogEq_of_finite_zeros {r k : ℕ} {S : Finset K}
    {q : K → Fin (r + 1) → K[X]} {a : ℕ → K}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a))
    (hfin : ∀ c : ℕ → K, IsExpPolyOfDeg r S c → c ≠ 0 → {n : ℕ | c n = 0}.Finite) :
    IsC2FiniteSeq a := by
  obtain ⟨r', _, C, hdeg, hw⟩ := exists_isWeakC2Recurrence_of_isDCFiniteHomogEq hDC
  have hlast_ne : C (Fin.last r') ≠ 0 := ((isWeakC2Recurrence_iff _ _ _).mp hw).2.1
  obtain ⟨N₀, hord⟩ := hw.exists_isC2FiniteOfOrder_of_finite_zeros
    (hfin (C (Fin.last r')) (hdeg (Fin.last r')) hlast_ne)
  exact hord.isC2FiniteSeq

/-! ### Part 3: Torsion-free-dilation converse via Skolem–Mahler–Lech and positive dilations -/

/-- **Finiteness of natural zeros under power injectivity on the base set.** Over any
characteristic-zero field `K`, if `α ↦ α ^ m` is injective on `S` for every `m > 0`, then every
nonzero exponential polynomial `c` over `S` vanishes at only finitely many natural numbers. -/
theorem finite_zeros_of_isExpPolyOfDeg_of_pow_inj {r : ℕ} {S : Finset K}
    (hnd : ∀ α ∈ S, ∀ β ∈ S, ∀ m : ℕ, 0 < m → α ^ m = β ^ m → α = β)
    {c : ℕ → K} (hc : IsExpPolyOfDeg r S c) (hc_ne : c ≠ 0) :
    {n : ℕ | c n = 0}.Finite := by
  classical
  obtain ⟨hS0, p, _, hceq⟩ := (isExpPolyOfDeg_iff _ _ _).mp hc
  obtain ⟨M, N₀, hM_pos, hdich⟩ := hc.isCFinite.exists_common_modulus_dichotomy
  have hno_prog : ∀ rem < M, ¬ (∀ j : ℕ, N₀ ≤ rem + M * j → c (rem + M * j) = 0) := by
    intro rem _ hz
    let s₀ : ℕ := rem + M * N₀
    let L₁ : K[X] := C (s₀ : K) + C (M : K) * X
    let qPoly : K → K[X] := fun α ↦ (p α).comp L₁ * C (α ^ s₀)
    have hsub_zero : ∀ j : ℕ, ∑ α ∈ S, (qPoly α).eval (j : K) * (α ^ M) ^ j = 0 := by
      intro j
      have hge : N₀ ≤ rem + M * (N₀ + j) := by
        have : N₀ ≤ M * N₀ := Nat.le_mul_of_pos_left N₀ hM_pos
        rw [Nat.mul_add]; omega
      have hc0 : c (s₀ + M * j) = 0 := by
        simpa only [s₀, Nat.mul_add, add_assoc] using hz (N₀ + j) hge
      rw [hceq (s₀ + M * j)] at hc0
      refine (Finset.sum_congr rfl fun α _ ↦ ?_).trans hc0
      simp only [qPoly, L₁, eval_mul, eval_comp, eval_add, eval_C, eval_X, ← pow_mul]
      rw [mul_assoc, ← pow_add,
        show (s₀ : K) + (M : K) * (j : K) = ((s₀ + M * j : ℕ) : K) by push_cast; ring]
    let SM : Finset K := S.image (fun α ↦ α ^ M)
    have hSM0 : ∀ γ ∈ SM, γ ≠ 0 := by
      intro γ hγ
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hγ
      exact pow_ne_zero M (hS0 α hα)
    have hinj : ∀ α ∈ S, ∀ β ∈ S, α ^ M = β ^ M → α = β :=
      fun α hα β hβ h ↦ hnd α hα β hβ M hM_pos h
    let Q : K → K[X] := fun γ ↦ if h : ∃ α ∈ S, α ^ M = γ then qPoly h.choose else 0
    have hSM_sum : ∀ j : ℕ, ∑ γ ∈ SM, (Q γ).eval (j : K) * γ ^ j = 0 := by
      intro j
      rw [Finset.sum_image hinj]
      refine (Finset.sum_congr rfl fun α hα ↦ ?_).trans (hsub_zero j)
      have hex : ∃ β ∈ S, β ^ M = α ^ M := ⟨α, hα, rfl⟩
      have hch : hex.choose = α := hinj hex.choose hex.choose_spec.1 α hα hex.choose_spec.2
      dsimp only [Q]
      rw [dite_eq_left hex, hch]
    have hM_ne : (M : K) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    let L₂ : K[X] := C (M : K)⁻¹ * (X - C (s₀ : K))
    have hL₁₂ : L₁.comp L₂ = X := by
      simp only [L₁, L₂, add_comp, mul_comp, C_comp, X_comp]
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hM_ne, C_1, one_mul, add_sub_cancel]
    have hp_zero : ∀ α ∈ S, p α = 0 := by
      intro α hα
      have hQ0 := TauCeti.eq_zero_of_sum_eval_mul_pow_eq_zero hSM0 hSM_sum
        (α ^ M) (Finset.mem_image_of_mem _ hα)
      have hex : ∃ β ∈ S, β ^ M = α ^ M := ⟨α, hα, rfl⟩
      have hch : hex.choose = α := hinj hex.choose hex.choose_spec.1 α hα hex.choose_spec.2
      dsimp only [Q] at hQ0
      rw [dite_eq_left hex, hch] at hQ0
      have hcomp0 : (p α).comp L₁ = 0 :=
        (mul_eq_zero.mp hQ0).resolve_right (C_ne_zero.mpr (pow_ne_zero s₀ (hS0 α hα)))
      calc p α = (p α).comp X := comp_X.symm
        _ = (p α).comp (L₁.comp L₂) := by rw [hL₁₂]
        _ = ((p α).comp L₁).comp L₂ := by rw [comp_assoc]
        _ = 0 := by rw [hcomp0, zero_comp]
    exact hc_ne (funext fun n ↦ (hceq n).trans
      (Finset.sum_eq_zero fun α hα ↦ by simp [hp_zero α hα]))
  refine (Set.finite_lt_nat N₀).subset fun n hn ↦ ?_
  by_contra hn_ge
  have hge : N₀ ≤ n % M + M * (n / M) := by rw [Nat.mod_add_div]; exact not_lt.mp hn_ge
  have hnz := (hdich (n % M) (Nat.mod_lt n hM_pos)).resolve_left (hno_prog (n % M)
    (Nat.mod_lt n hM_pos))
  exact hnz (n / M) hge (by rwa [Nat.mod_add_div])

/-- **Torsion-free-dilation converse over any characteristic-zero field.** If `f = PowerSeries.mk a`
satisfies `IsDCFiniteHomogEq r k S q f` and distinct dilation factors in `S` have no equal positive
powers (`∀ α ∈ S, ∀ β ∈ S, ∀ m > 0, α ^ m = β ^ m → α = β`), then `a` is genuinely $C^2$-finite
(`IsC2FiniteSeq a`). -/
theorem isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj {r k : ℕ} {S : Finset K}
    (hnd : ∀ α ∈ S, ∀ β ∈ S, ∀ m : ℕ, 0 < m → α ^ m = β ^ m → α = β)
    {q : K → Fin (r + 1) → K[X]} {a : ℕ → K}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a)) :
    IsC2FiniteSeq a :=
  isC2FiniteSeq_of_isDCFiniteHomogEq_of_finite_zeros hDC fun _ hc hc_ne ↦
    finite_zeros_of_isExpPolyOfDeg_of_pow_inj hnd hc hc_ne

end ExactOrderConverse

section PositiveDilations

/-- **Finiteness of natural zeros of a nonzero real exponential polynomial with positive bases.**
If `S : Finset ℝ` consists of strictly positive real numbers and `c : ℕ → ℝ` is a nonzero sequence
of the form `c n = ∑ α ∈ S, (p α).eval (n : ℝ) * α ^ n`, then `{n : ℕ | c n = 0}` is finite. -/
theorem finite_zeros_real_expPoly_pos {S : Finset ℝ} (hSpos : ∀ α ∈ S, 0 < α)
    {p : ℝ → ℝ[X]} {c : ℕ → ℝ} (hceq : ∀ n : ℕ, c n = ∑ α ∈ S, (p α).eval (n : ℝ) * α ^ n)
    (hc_ne : c ≠ 0) : {n : ℕ | c n = 0}.Finite :=
  finite_zeros_of_isExpPolyOfDeg_of_pow_inj
    (r := S.sup fun α ↦ (p α).natDegree)
    (fun _ hα _ hβ _ hm hpow ↦ (pow_left_inj₀ (hSpos _ hα).le (hSpos _ hβ).le hm.ne').mp hpow)
    ((isExpPolyOfDeg_iff _ _ _).mpr ⟨fun α hα ↦ (hSpos α hα).ne', p,
      fun _ hα ↦ Finset.le_sup (f := fun β ↦ (p β).natDegree) hα, hceq⟩)
    hc_ne

/-- **Positive-dilation converse over `ℝ`.** If `f = PowerSeries.mk a` over `ℝ` satisfies a
homogeneous $DC$-finite differential-dilation equation over a finite set `S` of strictly positive
real dilations (`∀ α ∈ S, 0 < α`), then `a` is genuinely $C^2$-finite (`IsC2FiniteSeq a`). -/
theorem isC2FiniteSeq_of_isDCFiniteHomogEq_real_pos {r k : ℕ} {S : Finset ℝ}
    (hSpos : ∀ α ∈ S, 0 < α) {q : ℝ → Fin (r + 1) → ℝ[X]} {a : ℕ → ℝ}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a)) : IsC2FiniteSeq a :=
  isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj
    (fun _ hα _ hβ _ hm hpow ↦ (pow_left_inj₀ (hSpos _ hα).le (hSpos _ hβ).le hm.ne').mp hpow) hDC

/-- **Positive-dilation converse over `ℂ`.** If `f = PowerSeries.mk a` over `ℂ` satisfies a
homogeneous $DC$-finite differential-dilation equation whose dilation factors are positive real
numbers (`∀ α ∈ S, α.im = 0 ∧ 0 < α.re`), then `a` is genuinely $C^2$-finite (`IsC2FiniteSeq a`). -/
theorem isC2FiniteSeq_of_isDCFiniteHomogEq_complex_pos {r k : ℕ} {S : Finset ℂ}
    (hSpos : ∀ α ∈ S, α.im = 0 ∧ 0 < α.re) {q : ℂ → Fin (r + 1) → ℂ[X]} {a : ℕ → ℂ}
    (hDC : IsDCFiniteHomogEq r k S q (PowerSeries.mk a)) : IsC2FiniteSeq a := by
  refine isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj (fun α hα β hβ m hm hpow ↦ ?_) hDC
  have hα : (α.re : ℂ) = α :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hSpos α hα).1.symm)
  have hβ : (β.re : ℂ) = β :=
    Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (hSpos β hβ).1.symm)
  have hre_pow : α.re ^ m = β.re ^ m := Complex.ofReal_injective (by
    rw [Complex.ofReal_pow, Complex.ofReal_pow, hα, hβ, hpow])
  have hre_eq : α.re = β.re :=
    (pow_left_inj₀ (hSpos α ‹_›).2.le (hSpos β ‹_›).2.le hm.ne').mp hre_pow
  exact hα.symm.trans ((congrArg Complex.ofReal hre_eq).trans hβ)

end PositiveDilations

/-! ### Part 4: Non-vacuity benchmark on Fibonomial products and $f(X) = X^2$ counterexample -/

section BenchmarkAndCounterexample

/-- Three-element dilation set `{1, (1 + √5) / 2, (1 - √5) / 2}` for the homogeneous $DC$-finite
equation of `fibonomialProdSeq ℝ`, containing the negative conjugate root `(1 - √5) / 2 < 0`. -/
noncomputable def binetDilationSet : Finset ℝ :=
  Finset.cons 1 (Finset.cons Real.goldenRatio {Real.goldenConj} (by
    simp only [Finset.mem_singleton]
    linarith [Real.one_lt_goldenRatio, Real.goldenConj_neg])) (by
    simp only [Finset.mem_cons, Finset.mem_singleton]
    rintro (h | h) <;> linarith [Real.one_lt_goldenRatio, Real.goldenConj_neg])

/-- Definitional unfolding of `binetDilationSet`. -/
theorem binetDilationSet_def :
    binetDilationSet =
      Finset.cons 1 (Finset.cons Real.goldenRatio {Real.goldenConj} (by
        simp only [Finset.mem_singleton]
        linarith [Real.one_lt_goldenRatio, Real.goldenConj_neg])) (by
        simp only [Finset.mem_cons, Finset.mem_singleton]
        rintro (h | h) <;> linarith [Real.one_lt_goldenRatio, Real.goldenConj_neg]) := by rfl

/-- Membership characterization for `binetDilationSet`. -/
@[simp, grind =]
theorem mem_binetDilationSet_iff (α : ℝ) :
    α ∈ binetDilationSet ↔
      α = 1 ∨ α = (1 + Real.sqrt 5) / 2 ∨ α = (1 - Real.sqrt 5) / 2 := by
  simp [binetDilationSet, Real.goldenRatio, Real.goldenConj]

private theorem sum_binetDilationSet {M : Type*} [AddCommMonoid M] (g : ℝ → M) :
    ∑ α ∈ binetDilationSet, g α = g 1 + g Real.goldenRatio + g Real.goldenConj := by
  simp only [binetDilationSet, Finset.sum_cons, Finset.sum_singleton, add_assoc]

/-- **Joint non-vacuity benchmark on `fibonomialProdSeq ℝ`.** Over
`binetDilationSet = {1, (1 + √5) / 2, (1 - √5) / 2}` (which includes the negative dilation
`(1 - √5) / 2 < 0`), the homogeneous differential-dilation equation from
`homog_diff_eq_of_binet_rec` for `fibonomialProdSeq ℝ` satisfies
`IsDCFiniteHomogEq 1 1 binetDilationSet q` together with both the ordinary-point nonvanishing
hypothesis of `isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq` and the power-injectivity hypothesis of
`isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj`. -/
theorem binet_homog_converse_nonvacuous :
    ∃ q : ℝ → Fin 2 → ℝ[X],
      ((1 - Real.sqrt 5) / 2 ∈ binetDilationSet ∧ (1 - Real.sqrt 5) / 2 < 0) ∧
      IsDCFiniteHomogEq 1 1 binetDilationSet q (PowerSeries.mk (fibonomialProdSeq ℝ)) ∧
      (∀ n : ℕ,
        ∑ α ∈ binetDilationSet, (q α (Fin.last 1)).coeff 0 * α ^ (n + (1 + 1)) = 1) ∧
      (∀ α ∈ binetDilationSet, ∀ β ∈ binetDilationSet,
        ∀ m : ℕ, 0 < m → α ^ m = β ^ m → α = β) ∧
      IsC2FiniteOfOrderDeg 2 1 binetDilationSet (fibonomialProdSeq ℝ) ∧
      IsC2FiniteSeq (fibonomialProdSeq ℝ) := by
  classical
  set φ : ℝ := Real.goldenRatio
  set ψ : ℝ := Real.goldenConj
  have h1φ : (1 : ℝ) ≠ φ := Real.one_lt_goldenRatio.ne
  have h1ψ : (1 : ℝ) ≠ ψ := (lt_trans Real.goldenConj_neg zero_lt_one).ne'
  have hφψ : φ ≠ ψ := (lt_trans Real.goldenConj_neg Real.goldenRatio_pos).ne'
  let c₁ : ℝ := 1 / Real.sqrt 5
  let c₂ : ℝ := -(1 / Real.sqrt 5)
  let w₁ : ℝ := -(c₁ * φ ^ 2)
  let w₂ : ℝ := -(c₂ * ψ ^ 2)
  let q : ℝ → Fin 2 → ℝ[X] := fun α j ↦
    if α = 1 then (if (j : ℕ) = 1 then 1 else 0)
    else if α = φ then (if (j : ℕ) = 0 then C w₁ else C w₁ * X)
    else if α = ψ then (if (j : ℕ) = 0 then C w₂ else C w₂ * X)
    else 0
  have ha : ∀ n : ℕ,
      fibonomialProdSeq ℝ (n + 1) = (c₁ * φ ^ (n + 2) + c₂ * ψ ^ (n + 2)) *
        fibonomialProdSeq ℝ n := fun n ↦ by
    rw [fibonomialProdSeq_succ, Real.coe_fib_eq (n + 2)]
    dsimp only [c₁, c₂, φ, ψ]; ring
  have hDC : IsDCFiniteHomogEq 1 1 binetDilationSet q (PowerSeries.mk (fibonomialProdSeq ℝ)) := by
    rw [isDCFiniteHomogEq_iff]
    refine ⟨?_, ⟨1, by simp, by simp [q]⟩, ?_, ?_⟩
    · intro α hα
      rcases (mem_binetDilationSet_iff α).mp hα with rfl | hφ | hψ
      · exact one_ne_zero
      · exact hφ ▸ Real.goldenRatio_ne_zero
      · exact hψ ▸ Real.goldenConj_ne_zero
    · intro α _ t
      dsimp only [q]
      split_ifs <;>
        first | simp | exact (natDegree_C_mul_le _ _).trans (by simp)
    · set f := PowerSeries.mk (fibonomialProdSeq ℝ)
      rw [sum_binetDilationSet, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      dsimp only [q, w₁, w₂, φ, ψ] at *
      simp only [Fin.val_zero, Fin.val_one, one_ne_zero, zero_ne_one, ↓reduceIte,
        h1φ.symm, h1ψ.symm, hφψ.symm, zero_smul, zero_add, one_smul]
      have hterm1 : d⁄dX f = dilatedDeriv (1 : ℝ) 1 f := by simp
      have hsmul (c : ℝ) (α : ℝ) :
          (C (-(c * α ^ 2)) : ℝ[X]) • dilatedDeriv α 0 f +
              (C (-(c * α ^ 2)) * X : ℝ[X]) • dilatedDeriv α 1 f =
            -((c * α ^ 2) • (dilatedDeriv α 0 f + (X : ℝ[X]) • dilatedDeriv α 1 f)) := by
        rw [mul_smul, PowerSeries.polynomial_C_smul, PowerSeries.polynomial_C_smul, ← smul_add,
          neg_smul]
      rw [← hterm1, hsmul c₁ Real.goldenRatio, hsmul c₂ Real.goldenConj]
      have hdiff := homog_diff_eq_of_binet_rec ha
      dsimp only [φ, ψ] at hdiff
      rw [← hdiff]
      abel
  have hord_eq : ∀ n : ℕ,
      ∑ α ∈ binetDilationSet, (q α (Fin.last 1)).coeff 0 * α ^ (n + (1 + 1)) = 1 := fun n ↦ by
    rw [sum_binetDilationSet]
    simp [q, φ, ψ, h1φ.symm, h1ψ.symm, hφψ.symm]
  have hnd : ∀ α ∈ binetDilationSet, ∀ β ∈ binetDilationSet,
      ∀ m : ℕ, 0 < m → α ^ m = β ^ m → α = β := by
    intro α hα β hβ m hm hpow
    have habs : |α| = |β| := (pow_left_inj₀ (abs_nonneg α) (abs_nonneg β) hm.ne').mp (by
      rw [← abs_pow, hpow, abs_pow])
    have habs_φ : |Real.goldenRatio| = Real.goldenRatio := abs_of_pos Real.goldenRatio_pos
    have habs_ψ : |Real.goldenConj| = -Real.goldenConj := abs_of_neg Real.goldenConj_neg
    have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have hψ_lt : -Real.goldenConj < 1 := by linarith [Real.neg_one_lt_goldenConj]
    change α ∈ binetDilationSet at hα
    change β ∈ binetDilationSet at hβ
    rcases (mem_binetDilationSet_iff α).mp hα with rfl | rfl | rfl <;>
      rcases (mem_binetDilationSet_iff β).mp hβ with rfl | rfl | rfl
    · rfl
    · rw [abs_one] at habs; change 1 = |Real.goldenRatio| at habs
      rw [habs_φ] at habs; linarith
    · rw [abs_one] at habs; change 1 = |Real.goldenConj| at habs
      rw [habs_ψ] at habs; linarith
    · rw [abs_one] at habs; change |Real.goldenRatio| = 1 at habs
      rw [habs_φ] at habs; linarith
    · rfl
    · change |Real.goldenRatio| = |Real.goldenConj| at habs
      rw [habs_φ, habs_ψ] at habs; linarith
    · rw [abs_one] at habs; change |Real.goldenConj| = 1 at habs
      rw [habs_ψ] at habs; linarith
    · change |Real.goldenConj| = |Real.goldenRatio| at habs
      rw [habs_ψ, habs_φ] at habs; linarith
    · rfl
  refine ⟨q, ⟨by simp, Real.goldenConj_neg⟩, hDC, hord_eq, hnd,
    isC2FiniteOfOrderDeg_of_isDCFiniteHomogEq hDC (fun n ↦ by rw [hord_eq n]; exact one_ne_zero),
    isC2FiniteSeq_of_isDCFiniteHomogEq_of_pow_inj hnd hDC⟩

/-- Indicator sequence `a = (0, 0, 1, 0, 0, …)` of `n = 2`, whose generating series is `X ^ 2`. -/
def c2SqMonomialSeq (K : Type*) [Semiring K] (n : ℕ) : K := if n = 2 then 1 else 0

/-- Definitional unfolding of `c2SqMonomialSeq`. -/
theorem c2SqMonomialSeq_def (K : Type*) [Semiring K] (n : ℕ) :
    c2SqMonomialSeq K n = if n = 2 then 1 else 0 := by rfl

/-- Evaluation of `c2SqMonomialSeq` at index `n`. -/
@[simp, grind =]
theorem c2SqMonomialSeq_apply (K : Type*) [Semiring K] (n : ℕ) :
    c2SqMonomialSeq K n = if n = 2 then 1 else 0 := by rfl

/-- **Counterexample to the unguarded `r + k` order bound in the converse direction.**
Over any characteristic-zero field `K`, the sequence `a = c2SqMonomialSeq K` (`f(X) = X^2`)
satisfies `f'(X) - f'(-X) = 0` of order `r = 1` and degree `k = 0` (`r + k = 1`) over `S = {1, -1}`,
yet `¬ IsC2FiniteOfOrder 1 a` (because `a 0 = a 1 = 0` and `a 2 = 1`), while `IsC2FiniteOfOrder 3 a`
holds via `a (n + 3) = 0`. -/
theorem counterexample_conv_c2finite_order_bound (K : Type*) [Field K] [CharZero K] :
    let a := c2SqMonomialSeq K
    (∃ (S : Finset K) (q : K → Fin 2 → K[X]),
      (∀ α, α ∈ S ↔ α = 1 ∨ α = -1) ∧ IsDCFiniteHomogEq 1 0 S q (PowerSeries.mk a)) ∧
      ¬ IsC2FiniteOfOrder 1 a ∧ IsC2FiniteOfOrder 3 a := by
  classical
  dsimp only
  have h1_ne_neg1 : (1 : K) ≠ -1 := fun h ↦ two_ne_zero (by linear_combination h : (2 : K) = 0)
  let S : Finset K := {1, -1}
  let q : K → Fin 2 → K[X] := fun α j ↦
    if j = 1 then (if α = 1 then 1 else if α = -1 then -1 else 0) else 0
  have hDC : IsDCFiniteHomogEq 1 0 S q (PowerSeries.mk (c2SqMonomialSeq K)) := by
    rw [isDCFiniteHomogEq_iff]
    refine ⟨?_, ⟨1, Finset.mem_insert_self 1 _, by simp [q]⟩, ?_, ?_⟩
    · intro α hα
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · exact one_ne_zero
      · rw [Finset.mem_singleton.mp hα']; exact neg_ne_zero.mpr one_ne_zero
    · intro α _ t
      fin_cases t <;> [simp [q]; (dsimp only [q]; split_ifs <;> simp)]
    · rw [Finset.sum_pair h1_ne_neg1, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [q, Fin.isValue, zero_ne_one, ↓reduceIte, zero_smul, zero_add, h1_ne_neg1.symm,
        one_smul, neg_one_smul]
      ext n
      rw [map_add, map_neg, map_zero, coeff_dilatedDeriv, coeff_dilatedDeriv]
      simp only [PowerSeries.coeff_mk, c2SqMonomialSeq]
      by_cases hn : n + 1 = 2
      · obtain rfl : n = 1 := by omega
        norm_num
      · simp [hn]
  refine ⟨⟨S, q, fun α ↦ by simp [S], hDC⟩, ?_, ?_⟩
  · intro ha1
    obtain ⟨C, hC⟩ := (isC2FiniteOfOrder_iff_exists_recurrence 1 (c2SqMonomialSeq K)).mp ha1
    obtain ⟨hC_cf, hC_ne, _⟩ := (isC2FiniteRecurrence_iff 1 C (c2SqMonomialSeq K)).mp hC
    have hzero : IsC2FiniteRecurrence 1 C (fun _ ↦ 0) :=
      (isC2FiniteRecurrence_iff 1 C (fun _ ↦ 0)).mpr ⟨hC_cf, hC_ne, fun _ ↦ by simp⟩
    have heq := hC.eq_of_eq_on_lt hzero fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      simp [c2SqMonomialSeq]
    have h2 := congrFun heq 2
    simp [c2SqMonomialSeq] at h2
  · rw [isC2FiniteOfOrder_iff]
    refine ⟨3, le_rfl, ![0, 0, 0, 1], (isC2FiniteRecurrence_iff 3 _ _).mpr
      ⟨fun i ↦ ?_, fun _ ↦ one_ne_zero, fun n ↦ ?_⟩⟩
    · fin_cases i <;>
        first | exact LinearRecurrence.IsCFinite.zero | exact LinearRecurrence.IsCFinite.one
    · rw [Fin.sum_univ_four]
      change (0 : K) * c2SqMonomialSeq K (n + 0) + 0 * c2SqMonomialSeq K (n + 1) +
        0 * c2SqMonomialSeq K (n + 2) + 1 * c2SqMonomialSeq K (n + 3) = 0
      simp only [zero_mul, zero_add, one_mul, c2SqMonomialSeq, show n + 3 ≠ 2 by omega, ↓reduceIte]

end BenchmarkAndCounterexample

end Papers.arxiv_2201_08035
