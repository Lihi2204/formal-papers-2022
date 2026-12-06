module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisa Fermo, Domenico Mezzanotte, Donatella
   Occorsio, "A product integration rule on equispaced nodes for highly oscillating integrals",
   arXiv:2207.08881, https://arxiv.org/abs/2207.08881. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08881.BernsteinStirling
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subinterval Gauss--Legendre Quadrature Error Bounds (`arXiv:2207.08881v1`)

Proofs under standard Lean axioms of the subinterval $m$-point Gauss--Legendre quadrature error
estimates for the oscillatory modified moments of Luisa Fermo, Domenico Mezzanotte, and Donatella
Occorsio (`arXiv:2207.08881v1`, Sections 3.1 and 5):

- Taylor remainder bound on $[-1, 1]$ combined with exactness of the $m$-point Gauss--Legendre rule
  on degree-$(2m - 1)$ products $P_i \cdot T_{m - 1}$ (`abs_subintervalGaussError_le_factorial`),
  yielding the super-exponential bound
  $|\varepsilon_m^{i, h + 1}(y)| \le \frac{4}{m!} (\omega a / N)^m$ valid for all $0 \le i \le m$.
- Explicit and existential subinterval Gauss--Legendre error bounds for $1 \le i \le m$
  (`abs_subintervalGaussError_le`, `theorem32_subintervalGaussError`), together with the uniform
  all-index bound valid for every $0 \le i \le m$ (`abs_subintervalGaussError_all_le`).

## Main declarations
- `Papers.arxiv_2207_08881.abs_subintervalGaussError_le_factorial`,
  `Papers.arxiv_2207_08881.abs_subintervalGaussError_le`,
  `Papers.arxiv_2207_08881.theorem32_subintervalGaussError`,
  `Papers.arxiv_2207_08881.abs_subintervalGaussError_all_le`.

## Source correspondence
- `FMO2022_2.tex` (`arXiv:2207.08881v1`):
  Theorem 3.2 (`FMO2022_2.tex:249–253`) and Section 5 proof of Theorem 3.2
  (`FMO2022_2.tex:348–372`, `abs_subintervalGaussError_le_factorial`,
  `abs_subintervalGaussError_le`, `theorem32_subintervalGaussError`,
  `abs_subintervalGaussError_all_le`).

## Formalization Notes
- In Theorem 3.2 (`FMO2022_2.tex:250`), the printed index range $0 \le i \le m$ makes the
  denominator $\sqrt{2\pi i}$ vanish at $i = 0$ (and the proof at `FMO2022_2.tex:356` restricts to
  $1 \le i \le m - 1$). Accordingly, `abs_subintervalGaussError_le` and
  `theorem32_subintervalGaussError` state the $1 / \sqrt{2\pi i}$ bound for $1 \le i \le m$, while
  `abs_subintervalGaussError_all_le` and `abs_subintervalGaussError_le_factorial` cover all
  $0 \le i \le m$; see `README.md#formalization-notes`.
- The explicit hypotheses `1 ≤ m` and `0 ≤ ω` make explicit the implicit domain conditions of
  $m$-point Gauss--Legendre quadrature, positive denominator $2m - 1$, $N = \lfloor \omega a / \pi
  \rfloor + 1 \ge 1$, and $m + \omega \ge 0$ (`FMO2022_2.tex:236–252, 362`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_08881

open Polynomial

private theorem abs_sub_taylor_sum_le {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {M : ℝ}
    (hderiv : ∀ t : ℝ, |iteratedDeriv m g t| ≤ M) (z : ℝ) :
    |g z - ∑ s ∈ Finset.range m, iteratedDeriv s g 0 / (s.factorial : ℝ) * z ^ s| ≤
      M * |z| ^ m / (m.factorial : ℝ) := by
  induction m generalizing g z with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
        Nat.factorial_zero, Nat.cast_one, div_one]
      simpa [iteratedDeriv_zero] using hderiv z
  | succ m ih =>
      have hg_deriv : ContDiff ℝ (⊤ : ℕ∞) (deriv g) :=
        (by simpa using hg : ContDiff ℝ ((⊤ : ℕ∞) + 1) g).deriv'
      have hderiv' : ∀ t : ℝ, |iteratedDeriv m (deriv g) t| ≤ M := by
        intro t
        rw [← iteratedDeriv_succ']
        exact hderiv t
      let Rm : ℝ → ℝ := fun t ↦
        deriv g t - ∑ s ∈ Finset.range m, iteratedDeriv s (deriv g) 0 / (s.factorial : ℝ) * t ^ s
      let F : ℝ → ℝ := fun t ↦
        g t - ∑ s ∈ Finset.range (m + 1), iteratedDeriv s g 0 / (s.factorial : ℝ) * t ^ s
      have hF0 : F 0 = 0 := by
        simp only [F, Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add,
          iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
          sub_self]
      have hF_deriv : ∀ t : ℝ, HasDerivAt F (Rm t) t := by
        intro t
        have hF_eq : F = fun u : ℝ ↦ g u - (g 0 + ∑ s ∈ Finset.range m,
            iteratedDeriv (s + 1) g 0 / ((s + 1).factorial : ℝ) * u ^ (s + 1)) := by
          ext u
          simp only [F, Finset.sum_range_succ', iteratedDeriv_zero, Nat.factorial_zero,
            Nat.cast_one, div_one, pow_zero, mul_one]
          ring
        have hg_at : HasDerivAt g (deriv g t) t :=
          (hg.differentiable (by simp) t).hasDerivAt
        have hsum_at : HasDerivAt (fun u : ℝ ↦ ∑ s ∈ Finset.range m,
            iteratedDeriv (s + 1) g 0 / ((s + 1).factorial : ℝ) * u ^ (s + 1))
            (∑ s ∈ Finset.range m,
              iteratedDeriv s (deriv g) 0 / (s.factorial : ℝ) * t ^ s) t := by
          refine HasDerivAt.fun_sum fun s _ ↦ ?_
          have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (s + 1))
              (((s + 1 : ℕ) : ℝ) * t ^ s) t := by
            simpa using hasDerivAt_pow (s + 1) t
          have hd_term := hd_pow.const_mul
            (iteratedDeriv (s + 1) g 0 / ((s + 1).factorial : ℝ))
          refine hd_term.congr_deriv ?_
          have hs1 : ((s + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
          rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
          field_simp [hs1]
        have hpoly_at : HasDerivAt (fun u : ℝ ↦ g 0 + ∑ s ∈ Finset.range m,
            iteratedDeriv (s + 1) g 0 / ((s + 1).factorial : ℝ) * u ^ (s + 1))
            (∑ s ∈ Finset.range m,
              iteratedDeriv s (deriv g) 0 / (s.factorial : ℝ) * t ^ s) t :=
          hsum_at.const_add (g 0)
        rw [hF_eq]
        exact hg_at.sub hpoly_at
      have hRm_cont : Continuous Rm := by
        refine hg_deriv.continuous.sub ?_
        fun_prop
      have hftc : ∫ t in (0 : ℝ)..z, Rm t = F z := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
          (hRm_cont.intervalIntegrable _ _), hF0, sub_zero]
      change |F z| ≤ M * |z| ^ (m + 1) / ((m + 1).factorial : ℝ)
      rw [← hftc]
      rcases le_or_gt 0 z with hz | hz
      · have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) z, ‖Rm t‖ ≤ M * t ^ m / (m.factorial : ℝ) := by
          intro t ht
          have ht0 : 0 ≤ t := ht.1.le
          simpa [Real.norm_eq_abs, abs_of_nonneg ht0] using ih hg_deriv hderiv' t
        have hint_bound : IntervalIntegrable (fun t : ℝ ↦ M * t ^ m / (m.factorial : ℝ))
            MeasureTheory.volume 0 z :=
          ((continuous_const.mul (continuous_pow m)).div_const _).intervalIntegrable _ _
        have hle := intervalIntegral.norm_integral_le_of_norm_le hz
          (Filter.Eventually.of_forall fun t ↦ hbound t) hint_bound
        rw [Real.norm_eq_abs] at hle
        have hint_eval : ∫ t in (0 : ℝ)..z, M * t ^ m / (m.factorial : ℝ) =
            M * |z| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          have hrew : (fun t : ℝ ↦ M * t ^ m / (m.factorial : ℝ)) =
              fun t : ℝ ↦ (M / (m.factorial : ℝ)) * t ^ m := by ext t; ring
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_pos.ne'
          rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega),
            sub_zero, abs_of_nonneg hz, Nat.factorial_succ, Nat.cast_mul]
          have hm_cast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hm_cast]
          field_simp [hm1_ne, hmf_ne]
        exact hle.trans_eq hint_eval
      · rw [intervalIntegral.integral_symm, abs_neg]
        have hz_le : z ≤ 0 := hz.le
        have hbound : ∀ t ∈ Set.Ioc z (0 : ℝ),
            ‖Rm t‖ ≤ M * (-t) ^ m / (m.factorial : ℝ) := by
          intro t ht
          have habs : |t| = -t := abs_of_nonpos ht.2
          simpa [Real.norm_eq_abs, habs] using ih hg_deriv hderiv' t
        have hcont_neg : Continuous (fun t : ℝ ↦ M * (-t) ^ m / (m.factorial : ℝ)) :=
          ((continuous_const.mul (continuous_neg.pow m)).div_const _)
        have hle := intervalIntegral.norm_integral_le_of_norm_le hz_le
          (Filter.Eventually.of_forall fun t ↦ hbound t)
          (hcont_neg.intervalIntegrable (μ := MeasureTheory.volume) z 0)
        rw [Real.norm_eq_abs] at hle
        let Φ : ℝ → ℝ := fun t ↦ -(M * (-t) ^ (m + 1) / ((m + 1).factorial : ℝ))
        have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (M * (-t) ^ m / (m.factorial : ℝ)) t := by
          intro t
          have hd1 := (hasDerivAt_pow (m + 1) (-t)).comp t (hasDerivAt_id t).neg
          change HasDerivAt (fun u : ℝ ↦ (-u) ^ (m + 1)) _ t at hd1
          have hd2 := ((hd1.const_mul M).div_const ((m + 1).factorial : ℝ)).neg
          refine hd2.congr_deriv ?_
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          rw [Nat.add_sub_cancel m 1, Nat.factorial_succ, Nat.cast_mul]
          field_simp [hm1]
        have hint_eval : ∫ t in z..(0 : ℝ), M * (-t) ^ m / (m.factorial : ℝ) =
            M * |z| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hΦ_deriv t)
            (hcont_neg.intervalIntegrable (μ := MeasureTheory.volume) z 0)]
          simp only [Φ, neg_zero, zero_pow (Nat.succ_ne_zero m), abs_of_neg hz]
          ring
        exact hle.trans_eq hint_eval

private theorem natDegree_bernsteinPolynomial_le (m ν : ℕ) :
    (bernsteinPolynomial ℝ m ν).natDegree ≤ m := by
  by_cases hν : ν ≤ m
  · rw [bernsteinPolynomial]
    have hd1 : ((m.choose ν : ℝ[X]) * Polynomial.X ^ ν).natDegree ≤ ν := by
      calc ((m.choose ν : ℝ[X]) * Polynomial.X ^ ν).natDegree
          ≤ (m.choose ν : ℝ[X]).natDegree + (Polynomial.X ^ ν : ℝ[X]).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + ν := add_le_add (Polynomial.natDegree_natCast _).le
            (Polynomial.natDegree_X_pow_le ν)
        _ = ν := Nat.zero_add ν
    have hd2 : ((1 - Polynomial.X : ℝ[X]) ^ (m - ν)).natDegree ≤ m - ν := by
      calc ((1 - Polynomial.X : ℝ[X]) ^ (m - ν)).natDegree
          ≤ (m - ν) * (1 - Polynomial.X : ℝ[X]).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ (m - ν) * 1 := by
            gcongr
            compute_degree!
        _ = m - ν := Nat.mul_one _
    calc ((m.choose ν : ℝ[X]) * Polynomial.X ^ ν * (1 - Polynomial.X) ^ (m - ν)).natDegree
        ≤ ((m.choose ν : ℝ[X]) * Polynomial.X ^ ν).natDegree +
            ((1 - Polynomial.X : ℝ[X]) ^ (m - ν)).natDegree := Polynomial.natDegree_mul_le
      _ ≤ ν + (m - ν) := add_le_add hd1 hd2
      _ = m := Nat.add_sub_of_le hν
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hν), Polynomial.natDegree_zero]
    exact Nat.zero_le m

private theorem exists_subintervalBernsteinPoly {a : ℝ} (ha : 0 < a) (ω : ℝ) (m : ℕ)
    (i : Fin (m + 1)) (h : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ m ∧ ∀ z : ℝ,
      P.eval z = Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h z) := by
  let c₀ : ℝ := (subintervalNode a ω h + subintervalStep a ω / 2 + a) / (2 * a)
  let c₁ : ℝ := (subintervalStep a ω / 2) / (2 * a)
  let L : ℝ[X] := Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X
  refine ⟨(bernsteinPolynomial ℝ m i.1).comp L, ?_, fun z ↦ ?_⟩
  · have hL_deg : L.natDegree ≤ 1 := by dsimp only [L]; compute_degree!
    calc ((bernsteinPolynomial ℝ m i.1).comp L).natDegree
        ≤ (bernsteinPolynomial ℝ m i.1).natDegree * L.natDegree := Polynomial.natDegree_comp_le
      _ ≤ m * 1 := Nat.mul_le_mul (natDegree_bernsteinPolynomial_le m i.1) hL_deg
      _ = m := Nat.mul_one m
  · simp only [L, Polynomial.intervalBernstein_def, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1
    simp only [c₀, c₁, unitToSubinterval_def]
    field_simp [ha.ne']
    ring

private theorem abs_subintervalGaussError_le_of_bernstein_bound {a ω : ℝ} (ha : 0 < a)
    (hω : 0 ≤ ω) (k : OscillatoryKernelKind) {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1))
    (h : Fin (subintervalCount a ω)) (y : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Set.Icc (-a) a, Polynomial.intervalBernstein (-a) a m i x ≤ B) :
    |subintervalGaussError k a ω m i h y| ≤
      4 * B * (ω * (a / (subintervalCount a ω : ℝ))) ^ m / (m.factorial : ℝ) := by
  have hab : -a < a := by linarith
  obtain ⟨P, hP_deg, hP_eval⟩ := exists_subintervalBernsteinPoly ha ω m i h.1
  let K : ℝ → ℝ := fun z ↦ k.eval (ω * (y - unitToSubinterval a ω h.1 z))
  have hK_smooth : ContDiff ℝ (⊤ : ℕ∞) K := by
    refine (k.contDiff_eval (⊤ : ℕ∞)).comp ?_
    have haff : (fun z : ℝ ↦ ω * (y - unitToSubinterval a ω h.1 z)) =
        fun z : ℝ ↦ ω * (y - (subintervalNode a ω h.1 + subintervalStep a ω / 2 * (z + 1))) := by
      ext z; rw [unitToSubinterval_def]
    rw [haff]
    fun_prop
  let T : ℝ[X] := ∑ s ∈ Finset.range m,
    Polynomial.C (iteratedDeriv s K 0 / (s.factorial : ℝ)) * Polynomial.X ^ s
  have hT_eval : ∀ z : ℝ,
      T.eval z = ∑ s ∈ Finset.range m, iteratedDeriv s K 0 / (s.factorial : ℝ) * z ^ s := by
    intro z
    simp [T, Polynomial.eval_finsetSum]
  have hT_deg : T.natDegree ≤ m - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    have hs_lt : s < m := Finset.mem_range.mp hs
    calc (Polynomial.C (iteratedDeriv s K 0 / (s.factorial : ℝ)) * Polynomial.X ^ s).natDegree
        ≤ (Polynomial.C (iteratedDeriv s K 0 / (s.factorial : ℝ))).natDegree +
            (Polynomial.X ^ s : ℝ[X]).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + s := add_le_add (Polynomial.natDegree_C _).le (Polynomial.natDegree_X_pow_le s)
      _ ≤ m - 1 := by omega
  have hPT_deg : (P * T).natDegree ≤ 2 * m - 1 := by
    calc (P * T).natDegree
        ≤ P.natDegree + T.natDegree := Polynomial.natDegree_mul_le
      _ ≤ m + (m - 1) := add_le_add hP_deg hT_deg
      _ = 2 * m - 1 := by omega
  let R : ℝ → ℝ := fun z ↦ K z - T.eval z
  let M : ℝ := (ω * (a / (subintervalCount a ω : ℝ))) ^ m
  have hM_nonneg : 0 ≤ M := pow_nonneg (mul_nonneg hω (div_nonneg ha.le (Nat.cast_nonneg _))) m
  have hR_bound : ∀ z ∈ Set.Icc (-1 : ℝ) 1, |R z| ≤ M / (m.factorial : ℝ) := by
    intro z hz
    have hz_abs : |z| ≤ 1 := abs_le.mpr hz
    have hz_pow : |z| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg z) hz_abs
    have htay := abs_sub_taylor_sum_le hK_smooth
      (abs_iteratedDeriv_oscillatoryKernel_subinterval_le ha.le hω k y h.1 m) z
    rw [← hT_eval z] at htay
    calc |R z| ≤ M * |z| ^ m / (m.factorial : ℝ) := htay
      _ ≤ M * 1 / (m.factorial : ℝ) := by gcongr
      _ = M / (m.factorial : ℝ) := by rw [mul_one]
  have hPR_bound : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      |P.eval z * R z| ≤ B * (M / (m.factorial : ℝ)) := by
    intro z hz
    have hx_mem := unitToSubinterval_mem_Icc ha ω h hz
    have hP0 : 0 ≤ P.eval z := by
      rw [hP_eval]
      exact Polynomial.intervalBernstein_nonneg hab m i hx_mem
    have hPB : P.eval z ≤ B := by
      rw [hP_eval]
      exact hB _ hx_mem
    rw [abs_mul, abs_of_nonneg hP0]
    exact mul_le_mul hPB (hR_bound z hz) (abs_nonneg _) hB0
  have hPK_decomp : ∀ z : ℝ, P.eval z * K z = (P * T).eval z + P.eval z * R z := by
    intro z
    simp only [R, Polynomial.eval_mul]
    ring
  have hPT_cont : Continuous (fun z : ℝ ↦ (P * T).eval z) := (P * T).continuous
  have hPR_cont : Continuous (fun z : ℝ ↦ P.eval z * R z) :=
    P.continuous.mul (hK_smooth.continuous.sub T.continuous)
  have herr_eq : subintervalGaussError k a ω m i h y =
      (∫ z in (-1 : ℝ)..1, P.eval z * R z) -
        ∑ j : Fin m, gaussLegendreSymWeight m j *
          (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j)) := by
    rw [subintervalGaussError_def]
    have hint : (∫ z in (-1 : ℝ)..1,
          Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) * K z) =
        (∫ z in (-1 : ℝ)..1, (P * T).eval z) + ∫ z in (-1 : ℝ)..1, P.eval z * R z := by
      have hcongr : (fun z : ℝ ↦
          Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) * K z) =
          fun z : ℝ ↦ (P * T).eval z + P.eval z * R z := by
        ext z
        rw [← hP_eval z, hPK_decomp z]
      rw [hcongr, intervalIntegral.integral_add (hPT_cont.intervalIntegrable _ _)
        (hPR_cont.intervalIntegrable _ _)]
    have hsum : (∑ j : Fin m, gaussLegendreSymWeight m j *
          Polynomial.intervalBernstein (-a) a m i
            (unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)) *
          K (gaussLegendreSymNode m j)) =
        (∑ j : Fin m, gaussLegendreSymWeight m j * (P * T).eval (gaussLegendreSymNode m j)) +
          ∑ j : Fin m, gaussLegendreSymWeight m j *
            (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hP_eval (gaussLegendreSymNode m j), mul_assoc, hPK_decomp]
      ring
    change (∫ z in (-1 : ℝ)..1,
        Polynomial.intervalBernstein (-a) a m i (unitToSubinterval a ω h.1 z) * K z) -
      ∑ j : Fin m, gaussLegendreSymWeight m j *
        Polynomial.intervalBernstein (-a) a m i
          (unitToSubinterval a ω h.1 (gaussLegendreSymNode m j)) *
        K (gaussLegendreSymNode m j) = _
    rw [hint, hsum, integral_eval_eq_sum_gaussLegendreSymWeight hm hPT_deg]
    ring
  rw [herr_eq]
  have hint_le : |∫ z in (-1 : ℝ)..1, P.eval z * R z| ≤ 2 * (B * (M / (m.factorial : ℝ))) := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (f := fun z : ℝ ↦ P.eval z * R z) (C := B * (M / (m.factorial : ℝ))) fun z hz ↦ by
        rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
        rw [Real.norm_eq_abs]
        exact hPR_bound z ⟨hz.1.le, hz.2⟩
    rw [Real.norm_eq_abs] at hle
    have hlen : |(1 : ℝ) - -1| = 2 := by norm_num
    rw [hlen] at hle
    linarith
  have hsum_le : |∑ j : Fin m, gaussLegendreSymWeight m j *
      (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j))| ≤
      2 * (B * (M / (m.factorial : ℝ))) := by
    calc |∑ j : Fin m, gaussLegendreSymWeight m j *
          (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j))|
        ≤ ∑ j : Fin m, |gaussLegendreSymWeight m j *
            (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, gaussLegendreSymWeight m j * (B * (M / (m.factorial : ℝ))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hw_pos := gaussLegendreSymWeight_pos m j
          have hnode_mem := Set.Ioo_subset_Icc_self (gaussLegendreSymNode_mem_Ioo m j)
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_left (hPR_bound _ hnode_mem) hw_pos.le
      _ = (∑ j : Fin m, gaussLegendreSymWeight m j) * (B * (M / (m.factorial : ℝ))) := by
          rw [← Finset.sum_mul]
      _ = 2 * (B * (M / (m.factorial : ℝ))) := by rw [sum_gaussLegendreSymWeight hm]
  calc |(∫ z in (-1 : ℝ)..1, P.eval z * R z) -
        ∑ j : Fin m, gaussLegendreSymWeight m j *
          (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j))|
      ≤ |∫ z in (-1 : ℝ)..1, P.eval z * R z| +
          |∑ j : Fin m, gaussLegendreSymWeight m j *
            (P.eval (gaussLegendreSymNode m j) * R (gaussLegendreSymNode m j))| := abs_sub _ _
    _ ≤ 2 * (B * (M / (m.factorial : ℝ))) + 2 * (B * (M / (m.factorial : ℝ))) :=
        add_le_add hint_le hsum_le
    _ = 4 * B * M / (m.factorial : ℝ) := by ring

/-- Super-exponential factorial-rate bound on the subinterval $m$-point Gauss--Legendre quadrature
error, valid uniformly for all $a > 0$, $\omega \ge 0$, $m \ge 1$, $0 \le i \le m$, $0 \le h < N$,
and $y \in \mathbb{R}$:
$$|\varepsilon_m^{i, h + 1}(y)| \le \frac{4}{m!}\left(\omega \frac{a}{N}\right)^m.$$ -/
theorem abs_subintervalGaussError_le_factorial {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1))
    (h : Fin (subintervalCount a ω)) (y : ℝ) :
    |subintervalGaussError k a ω m i h y| ≤
      4 * (ω * (a / (subintervalCount a ω : ℝ))) ^ m / (m.factorial : ℝ) := by
  have h1 := abs_subintervalGaussError_le_of_bernstein_bound ha hω k hm i h y zero_le_one
    fun x hx ↦ (intervalBernstein_symm_le_one ha m i hx).2
  simpa using h1

private theorem pow_div_factorial_le_exp_mul_pow {m : ℕ} (hm : 1 ≤ m) {ω : ℝ} (hω : 0 ≤ ω) :
    ω ^ m / (m.factorial : ℝ) ≤
      Real.exp (2 * ω) * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m := by
  have hexp : (2 * ω) ^ m / (m.factorial : ℝ) ≤ Real.exp (2 * ω) := by
    calc (2 * ω) ^ m / (m.factorial : ℝ)
        ≤ ∑ s ∈ Finset.range (m + 1), (2 * ω) ^ s / (s.factorial : ℝ) :=
          Finset.single_le_sum (f := fun s : ℕ ↦ (2 * ω) ^ s / (s.factorial : ℝ))
            (fun s _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      _ ≤ Real.exp (2 * ω) := Real.sum_le_exp_of_nonneg (by linarith) (m + 1)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hden_pos : 0 < 2 * (m : ℝ) - 1 := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ ((m : ℝ) + ω) / (2 * (m : ℝ) - 1) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have hhalf_pow : (1 / 2 : ℝ) ^ m ≤ (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m :=
    pow_le_pow_left₀ (by norm_num) hhalf m
  have hsplit : ω ^ m / (m.factorial : ℝ) =
      ((2 * ω) ^ m / (m.factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by
    have hmul : (2 * ω) ^ m * (1 / 2 : ℝ) ^ m = ω ^ m := by
      rw [← mul_pow]
      congr 1
      ring
    calc ω ^ m / (m.factorial : ℝ)
        = ((2 * ω) ^ m * (1 / 2 : ℝ) ^ m) / (m.factorial : ℝ) := by rw [hmul]
      _ = ((2 * ω) ^ m / (m.factorial : ℝ)) * (1 / 2 : ℝ) ^ m := by ring
  rw [hsplit]
  exact mul_le_mul hexp hhalf_pow (by positivity) (Real.exp_pos _).le

private theorem rpow_one_div_two_mul_pow {m : ℕ} (hm : 1 ≤ m) (ω : ℝ) :
    ((m : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m =
      Real.sqrt m * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
  have hexp : (1 : ℝ) / (2 * (m : ℝ)) * (m : ℝ) = (1 : ℝ) / 2 := by
    field_simp [hm_pos.ne']
  rw [hexp, ← Real.sqrt_eq_rpow]

/-- Explicit subinterval $m$-point Gauss--Legendre quadrature error bound for $a > 0$,
$\omega \ge 0$, $m \ge 1$, $1 \le i \le m$, $0 \le h < N$, and $y \in \mathbb{R}$:
$$|\varepsilon_m^{i, h + 1}(y)| \le
\frac{4\sqrt{2\pi}\,e^{2\omega}}{\sqrt{2\pi i}}
\left(\frac{a}{N}\right)^m
\left(m^{\frac{1}{2m}} \cdot \frac{m + \omega}{2m - 1}\right)^m.$$ -/
theorem abs_subintervalGaussError_le {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) (hi : 1 ≤ i.1)
    (h : Fin (subintervalCount a ω)) (y : ℝ) :
    |subintervalGaussError k a ω m i h y| ≤
      (4 * Real.sqrt (2 * Real.pi) * Real.exp (2 * ω) /
          Real.sqrt (2 * Real.pi * (i.1 : ℝ))) *
        (a / (subintervalCount a ω : ℝ)) ^ m *
        ((m : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) *
          (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m := by
  have hi_pos : (0 : ℝ) < i.1 := Nat.cast_pos.mpr hi
  have hB0 : 0 ≤ Real.sqrt m / Real.sqrt i.1 := by positivity
  have herr := abs_subintervalGaussError_le_of_bernstein_bound ha hω k hm i h y hB0
    fun x hx ↦ intervalBernstein_symm_le_sqrt_div ha hm i hi hx
  refine herr.trans ?_
  rw [rpow_one_div_two_mul_pow hm ω, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
  have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hconst : 4 * Real.sqrt (2 * Real.pi) * Real.exp (2 * ω) /
      (Real.sqrt (2 * Real.pi) * Real.sqrt (i.1 : ℝ)) =
      4 * Real.exp (2 * ω) / Real.sqrt (i.1 : ℝ) := by
    field_simp [h2pi_ne, (Real.sqrt_pos.mpr hi_pos).ne']
  rw [hconst]
  have hpow_fac := pow_div_factorial_le_exp_mul_pow hm hω
  calc 4 * (Real.sqrt m / Real.sqrt i.1) * (ω * (a / (subintervalCount a ω : ℝ))) ^ m /
        (m.factorial : ℝ)
      = (4 / Real.sqrt i.1) * (a / (subintervalCount a ω : ℝ)) ^ m * Real.sqrt m *
          (ω ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]
        ring
    _ ≤ (4 / Real.sqrt i.1) * (a / (subintervalCount a ω : ℝ)) ^ m * Real.sqrt m *
          (Real.exp (2 * ω) * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m) := by
        gcongr
    _ = (4 * Real.exp (2 * ω) / Real.sqrt (i.1 : ℝ)) * (a / (subintervalCount a ω : ℝ)) ^ m *
          (Real.sqrt m * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m) := by
        ring

/-- Existential subinterval $m$-point Gauss--Legendre quadrature error bound with a positive
constant $C > 0$ independent of $m$, $y$, $h$, and $i$: for $a > 0$, $\omega \ge 0$, and
$\kappa \in \{\sin, \cos\}$, there exists $C > 0$ such that for all $m \ge 1$, $y \in [-a, a]$,
$0 \le h < N$, and $1 \le i \le m$,
$$|\varepsilon_m^{i, h + 1}(y)| \le \frac{C}{\sqrt{2\pi i}}\left(\frac{a}{N}\right)^m
\left(m^{\frac{1}{2m}} \cdot \frac{m + \omega}{2m - 1}\right)^m.$$ -/
theorem theorem32_subintervalGaussError {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ), 1 ≤ m → ∀ {y : ℝ}, y ∈ Set.Icc (-a) a →
      ∀ (h : Fin (subintervalCount a ω)) (i : Fin (m + 1)), 1 ≤ i.1 →
        |subintervalGaussError k a ω m i h y| ≤
          (C / Real.sqrt (2 * Real.pi * (i.1 : ℝ))) *
            (a / (subintervalCount a ω : ℝ)) ^ m *
            ((m : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ))) *
              (((m : ℝ) + ω) / (2 * (m : ℝ) - 1))) ^ m :=
  ⟨4 * Real.sqrt (2 * Real.pi) * Real.exp (2 * ω), by positivity,
    fun _ hm y _ h i hi ↦ abs_subintervalGaussError_le ha hω k hm i hi h y⟩

/-- Uniform all-index subinterval $m$-point Gauss--Legendre quadrature error bound valid for every
basis index $0 \le i \le m$ (including $i = 0$): for $a > 0$, $\omega \ge 0$, $m \ge 1$,
$0 \le h < N$, and $y \in \mathbb{R}$,
$$|\varepsilon_m^{i, h + 1}(y)| \le 4 e^{2\omega}\left(\frac{a}{N}\right)^m \sqrt{m}
\left(\frac{m + \omega}{2m - 1}\right)^m.$$ -/
theorem abs_subintervalGaussError_all_le {a ω : ℝ} (ha : 0 < a) (hω : 0 ≤ ω)
    (k : OscillatoryKernelKind) {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1))
    (h : Fin (subintervalCount a ω)) (y : ℝ) :
    |subintervalGaussError k a ω m i h y| ≤
      4 * Real.exp (2 * ω) * (a / (subintervalCount a ω : ℝ)) ^ m * Real.sqrt m *
        (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m := by
  have hfac := abs_subintervalGaussError_le_factorial ha hω k hm i h y
  refine hfac.trans ?_
  have hpow_fac := pow_div_factorial_le_exp_mul_pow hm hω
  have hsqrt_m : (1 : ℝ) ≤ Real.sqrt m :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show 1 ^ 2 ≤ m by omega))
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hratio_nonneg : 0 ≤ ((m : ℝ) + ω) / (2 * (m : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  calc 4 * (ω * (a / (subintervalCount a ω : ℝ))) ^ m / (m.factorial : ℝ)
      = 4 * (a / (subintervalCount a ω : ℝ)) ^ m * 1 * (ω ^ m / (m.factorial : ℝ)) := by
        rw [mul_pow]
        ring
    _ ≤ 4 * (a / (subintervalCount a ω : ℝ)) ^ m * Real.sqrt m *
          (Real.exp (2 * ω) * (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m) := by
        gcongr
    _ = 4 * Real.exp (2 * ω) * (a / (subintervalCount a ω : ℝ)) ^ m * Real.sqrt m *
          (((m : ℝ) + ω) / (2 * (m : ℝ) - 1)) ^ m := by
        ring

end Papers.arxiv_2207_08881
