module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niklas Hörnedal, Nicoletta Carabba,
   Apollonas S. Matsoukas-Roubeas, Adolfo del Campo, "Ultimate Speed Limits to the Growth of
   Operator Complexity", arXiv:2202.05006 (v2), https://arxiv.org/abs/2202.05006, DOI:
   https://doi.org/10.1038/s42005-022-00985-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import Papers.arxiv_2202_05006.ComplexityAlgebra
public import Papers.arxiv_2202_05006.DispersionBound
public import Papers.arxiv_2202_05006.KrylovDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Finite-Dimensional Explicit Models Saturating the Krylov Dispersion Bound

Formalization of the finite-dimensional explicit models in Supplementary Note 1 of
*Ultimate Speed Limits to the Growth of Operator Complexity* (`arXiv:2202.05006v2`,
`KCbound.tex:705–746`):
1. The $\mathrm{SU}(2)$ spin-$j$ model ($D = 2j + 1$, integer `twoJ := 2j`) with Lanczos
   coefficients $b_n = \nu\sqrt{n(2j + 1 - n)}$, coherent-state amplitudes $\varphi_n(t)$,
   amplitude ODE and exact identification with `amplitudeFin` / `krylovComplexityFin`, exact
   formulas for $K(t)$, second moment, variance, standard deviation, and dispersion-bound
   saturation (`KCbound.tex:705–741`).
2. Single-qubit ($d = 2$) Pauli realizations with $H = \nu \sigma_3$ giving $D = 3$ ($j = 1$)
   for $\mathcal{O}_0 = (\sigma_1 + \sigma_3)/\sqrt{2}$ and $D = 2$ ($j = 1/2$) for
   $\mathcal{O}_0 = \sigma_1$, plus the general $D = 3$ characterization via
   $[\mathcal{L}, [\tilde{\mathcal{K}}, \mathcal{B}]] = 0 \iff b_1 = b_2$ and closure iff
   $b_1 = b_2$ (`KCbound.tex:743–746`).
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace Matrix
open QuantumInformation

namespace Papers.arxiv_2202_05006

public section

/-! ### 1. $\mathrm{SU}(2)$ Spin-$j$ Model (`KCbound.tex:705–741`) -/

/-- Lanczos hopping coefficients for the $\mathrm{SU}(2)$ spin-$j$ representation ($D = 2j + 1$,
parametrized by `twoJ : ℕ`): $b_n = \nu \sqrt{n(2j + 1 - n)}$ for $n \le 2j$, and $0$ for
$n > 2j$ (`KCbound.tex:718`). -/
def su2Lanczos (twoJ : ℕ) (ν : ℝ) (n : ℕ) : ℝ :=
  if n ≤ twoJ then ν * Real.sqrt ((n : ℝ) * ((twoJ : ℝ) + 1 - n)) else 0

lemma su2Lanczos_def (twoJ : ℕ) (ν : ℝ) :
    su2Lanczos twoJ ν = fun n ↦
      if n ≤ twoJ then ν * Real.sqrt ((n : ℝ) * ((twoJ : ℝ) + 1 - n)) else 0 := by
  unfold su2Lanczos; rfl

@[simp]
lemma su2Lanczos_apply (twoJ : ℕ) (ν : ℝ) (n : ℕ) :
    su2Lanczos twoJ ν n =
      if n ≤ twoJ then ν * Real.sqrt ((n : ℝ) * ((twoJ : ℝ) + 1 - n)) else 0 := by
  unfold su2Lanczos; rfl

lemma su2Lanczos_zero (twoJ : ℕ) (ν : ℝ) : su2Lanczos twoJ ν 0 = 0 := by simp [su2Lanczos_apply]

lemma su2Lanczos_one (twoJ : ℕ) (ν : ℝ) : su2Lanczos twoJ ν 1 = ν * Real.sqrt (twoJ : ℝ) := by
  rcases twoJ with _ | k <;> simp [su2Lanczos_apply]

lemma su2Lanczos_of_gt {twoJ : ℕ} (ν : ℝ) {n : ℕ} (hn : twoJ < n) :
    su2Lanczos twoJ ν n = 0 := by
  simp [su2Lanczos_apply, Nat.not_le_of_gt hn]

lemma su2Lanczos_sq (twoJ : ℕ) (ν : ℝ) {n : ℕ} (hn : n ≤ twoJ + 1) :
    su2Lanczos twoJ ν n ^ 2 = ν ^ 2 * ((n : ℝ) * ((twoJ : ℝ) + 1 - n)) := by
  rw [su2Lanczos_apply]
  split_ifs with h
  · have hnn : 0 ≤ (n : ℝ) * ((twoJ : ℝ) + 1 - n) :=
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast Nat.le_succ_of_le h))
    rw [mul_pow, Real.sq_sqrt hnn]
  · rw [show n = twoJ + 1 by omega]; push_cast; ring

/-- Coherent-state Krylov amplitudes $\varphi_n(t) = \sqrt{\binom{2j}{n}} \sin^n(\nu t)
\cos^{2j - n}(\nu t)$ for the $\mathrm{SU}(2)$ spin-$j$ model (`KCbound.tex:734`). -/
def su2Amp (twoJ : ℕ) (ν : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (Nat.choose twoJ n : ℝ) * Real.sin (ν * t) ^ n * Real.cos (ν * t) ^ (twoJ - n)

lemma su2Amp_def (twoJ : ℕ) (ν : ℝ) (n : ℕ) :
    su2Amp twoJ ν n = fun t ↦ Real.sqrt (Nat.choose twoJ n : ℝ) *
      Real.sin (ν * t) ^ n * Real.cos (ν * t) ^ (twoJ - n) := by
  unfold su2Amp; rfl

@[simp]
lemma su2Amp_apply (twoJ : ℕ) (ν : ℝ) (n : ℕ) (t : ℝ) :
    su2Amp twoJ ν n t = Real.sqrt (Nat.choose twoJ n : ℝ) *
      Real.sin (ν * t) ^ n * Real.cos (ν * t) ^ (twoJ - n) := by
  unfold su2Amp; rfl

/-- Tangent–cosine form of `su2Amp` when $\cos(\nu t) \ne 0$ and $n \le 2j$
(`KCbound.tex:734`). -/
theorem su2Amp_eq_tan_cos (twoJ : ℕ) (ν : ℝ) {n : ℕ} (hn : n ≤ twoJ) {t : ℝ}
    (hcos : Real.cos (ν * t) ≠ 0) :
    su2Amp twoJ ν n t =
      Real.tan (ν * t) ^ n * Real.cos (ν * t) ^ twoJ * Real.sqrt (Nat.choose twoJ n : ℝ) := by
  rw [su2Amp_apply, Real.tan_eq_sin_div_cos, div_pow,
    show Real.cos (ν * t) ^ twoJ = Real.cos (ν * t) ^ n * Real.cos (ν * t) ^ (twoJ - n) by
      rw [← pow_add, Nat.add_sub_cancel' hn]]
  field_simp [pow_ne_zero n hcos]

theorem isLanczosSeq_su2Lanczos (twoJ : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    IsLanczosSeq ((twoJ + 1 : ℕ) : ℕ∞) (su2Lanczos twoJ ν) := by
  rw [isLanczosSeq_iff]
  refine ⟨su2Lanczos_zero twoJ ν, fun n ↦ ?_, fun n hn ↦
    su2Lanczos_of_gt ν (by exact_mod_cast hn)⟩
  rw [su2Lanczos_apply]
  split_ifs <;> [exact mul_nonneg hν (Real.sqrt_nonneg _); exact le_rfl]

theorem isStrictLanczosSeq_su2Lanczos (twoJ : ℕ) {ν : ℝ} (hν : 0 < ν) :
    IsStrictLanczosSeq ((twoJ + 1 : ℕ) : ℕ∞) (su2Lanczos twoJ ν) := by
  rw [isStrictLanczosSeq_iff]
  refine ⟨isLanczosSeq_su2Lanczos twoJ hν.le, fun n hn1 hnD ↦ ?_⟩
  have hnle : n ≤ twoJ := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast hnD)
  rw [su2Lanczos_apply, ite_eq_left_iff.mpr fun h ↦ absurd hnle h]
  refine mul_pos hν (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast hn1) ?_))
  linarith [show (n : ℝ) ≤ twoJ by exact_mod_cast hnle]

theorem isQuadraticLanczos_su2Lanczos (twoJ : ℕ) (ν : ℝ) :
    IsQuadraticLanczos ((twoJ + 1 : ℕ) : ℕ∞) (su2Lanczos twoJ ν)
      (-4 * ν ^ 2) (2 * (twoJ : ℝ) * ν ^ 2) := by
  rw [isQuadraticLanczos_iff]
  intro n hn
  have hnD : n < twoJ + 1 := by exact_mod_cast hn
  rw [su2Lanczos_sq twoJ ν (by omega), su2Lanczos_sq twoJ ν (by omega)]
  push_cast; ring

theorem isComplexityAlgebraClosedFin_su2Lanczos (twoJ : ℕ) (ν : ℝ) :
    IsComplexityAlgebraClosedFin (twoJ + 1) (su2Lanczos twoJ ν)
      (-4 * ν ^ 2) (2 * (twoJ : ℝ) * ν ^ 2) := by
  rw [isComplexityAlgebraClosedFin_iff]
  ext ψ i
  have hi := i.isLt
  simp only [tildeKFin_ofLp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    PiLp.add_apply, PiLp.smul_apply, complexityOpFin_ofLp, smul_eq_mul]
  have h1 : (if (i : ℕ) + 1 < twoJ + 1 then su2Lanczos twoJ ν ((i : ℕ) + 1) ^ 2 else 0) =
      su2Lanczos twoJ ν ((i : ℕ) + 1) ^ 2 := by
    split_ifs <;> [rfl; (rw [su2Lanczos_of_gt ν (by omega)]; norm_num)]
  have h0 : (if 0 < (i : ℕ) then su2Lanczos twoJ ν i ^ 2 else 0) =
      su2Lanczos twoJ ν i ^ 2 := by
    split_ifs with h <;> [rfl; simp [Nat.eq_zero_of_not_pos h]]
  rw [h1, h0, su2Lanczos_sq twoJ ν (by omega), su2Lanczos_sq twoJ ν (by omega)]
  push_cast; ring

theorem algebra_closure_su2Lanczos (twoJ : ℕ) (ν : ℝ) :
    commutatorOp (liouvillianFin (twoJ + 1) (su2Lanczos twoJ ν))
        (conjugateOpFin (twoJ + 1) (su2Lanczos twoJ ν)) =
      tildeKFin (twoJ + 1) (su2Lanczos twoJ ν) ∧
    commutatorOp (tildeKFin (twoJ + 1) (su2Lanczos twoJ ν))
        (liouvillianFin (twoJ + 1) (su2Lanczos twoJ ν)) =
      ((-4 * ν ^ 2 : ℝ) : ℂ) • conjugateOpFin (twoJ + 1) (su2Lanczos twoJ ν) ∧
    commutatorOp (tildeKFin (twoJ + 1) (su2Lanczos twoJ ν))
        (conjugateOpFin (twoJ + 1) (su2Lanczos twoJ ν)) =
      ((-4 * ν ^ 2 : ℝ) : ℂ) • liouvillianFin (twoJ + 1) (su2Lanczos twoJ ν) :=
  algebra_closure (isComplexityAlgebraClosedFin_su2Lanczos twoJ ν)

/-- Normalization of the $\mathrm{SU}(2)$ coherent-state amplitudes:
$\sum_{n=0}^{2j} \varphi_n(t)^2 = (\sin^2(\nu t) + \cos^2(\nu t))^{2j} = 1$. -/
theorem su2_sum_sq_eq_one (twoJ : ℕ) (ν t : ℝ) :
    ∑ n ∈ Finset.range (twoJ + 1), su2Amp twoJ ν n t ^ 2 = 1 := by
  have hbin := add_pow (Real.sin (ν * t) ^ 2) (Real.cos (ν * t) ^ 2) twoJ
  rw [Real.sin_sq_add_cos_sq, one_pow] at hbin
  rw [hbin]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [su2Amp_apply, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul,
    mul_comm n 2, mul_comm (twoJ - n) 2, pow_mul, pow_mul]
  ring

theorem su2_amp_zero_zero (twoJ : ℕ) (ν : ℝ) : su2Amp twoJ ν 0 0 = 1 := by simp

theorem su2_amp_zero_of_ne_zero (twoJ : ℕ) (ν : ℝ) {n : ℕ} (hn : n ≠ 0) :
    su2Amp twoJ ν n 0 = 0 := by simp [hn]

theorem su2_amp_zero (twoJ : ℕ) (ν : ℝ) :
    su2Amp twoJ ν 0 0 = 1 ∧ ∀ n ≠ 0, su2Amp twoJ ν n 0 = 0 :=
  ⟨su2_amp_zero_zero twoJ ν, fun _ hn ↦ su2_amp_zero_of_ne_zero twoJ ν hn⟩

private lemma sqrt_su2_choose_prev (twoJ m : ℕ) (hm : m + 1 ≤ twoJ) :
    Real.sqrt (((m + 1 : ℕ) : ℝ) * ((twoJ : ℝ) + 1 - ((m + 1 : ℕ) : ℝ))) *
        Real.sqrt (Nat.choose twoJ m : ℝ) =
      ((m + 1 : ℕ) : ℝ) * Real.sqrt (Nat.choose twoJ (m + 1) : ℝ) := by
  have hsub : (twoJ : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) = ((twoJ - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnat : (m + 1) * (twoJ - m) * Nat.choose twoJ m =
      (m + 1) ^ 2 * Nat.choose twoJ (m + 1) := by
    rw [mul_assoc, mul_comm (twoJ - m), ← Nat.choose_succ_right_eq]; ring
  have hreal : ((m + 1 : ℕ) : ℝ) * ((twoJ - m : ℕ) : ℝ) * (Nat.choose twoJ m : ℝ) =
      ((m + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose twoJ (m + 1) : ℝ) := by exact_mod_cast hnat
  rw [hsub, ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), hreal,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

private lemma sqrt_su2_choose_succ (twoJ n : ℕ) (hn : n < twoJ) :
    Real.sqrt (((n + 1 : ℕ) : ℝ) * ((twoJ : ℝ) + 1 - ((n + 1 : ℕ) : ℝ))) *
        Real.sqrt (Nat.choose twoJ (n + 1) : ℝ) =
      ((twoJ - n : ℕ) : ℝ) * Real.sqrt (Nat.choose twoJ n : ℝ) := by
  have hsub : (twoJ : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = ((twoJ - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hnat : (n + 1) * (twoJ - n) * Nat.choose twoJ (n + 1) =
      (twoJ - n) ^ 2 * Nat.choose twoJ n := by
    rw [mul_comm (n + 1), mul_assoc, mul_comm (n + 1), Nat.choose_succ_right_eq]; ring
  have hreal : ((n + 1 : ℕ) : ℝ) * ((twoJ - n : ℕ) : ℝ) * (Nat.choose twoJ (n + 1) : ℝ) =
      ((twoJ - n : ℕ) : ℝ) ^ 2 * (Nat.choose twoJ n : ℝ) := by exact_mod_cast hnat
  rw [hsub, ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), hreal,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- Amplitude ODE $\partial_t \varphi_n(t) = b_n \varphi_{n-1}(t) - b_{n+1} \varphi_{n+1}(t)$
for the $\mathrm{SU}(2)$ coherent-state amplitudes `su2Amp twoJ ν n` (`KCbound.tex:312, 734`). -/
theorem su2_hasDerivAt_amp (twoJ : ℕ) (ν : ℝ) {n : ℕ} (hn : n ≤ twoJ) (t : ℝ) :
    HasDerivAt (su2Amp twoJ ν n)
      ((if 0 < n then su2Lanczos twoJ ν n * su2Amp twoJ ν (n - 1) t else 0) -
       (if n + 1 < twoJ + 1 then su2Lanczos twoJ ν (n + 1) * su2Amp twoJ ν (n + 1) t else 0))
      t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ν * s) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ν * s)) (ν * Real.cos (ν * t)) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (ν * t)).comp t hlin
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ν * s)) (-ν * Real.sin (ν * t)) t := by
    simpa [Function.comp_def, mul_comm, mul_neg, neg_mul] using
      (Real.hasDerivAt_cos (ν * t)).comp t hlin
  have hpow := ((hsin.pow n).mul (hcos.pow (twoJ - n))).const_mul
    (Real.sqrt (Nat.choose twoJ n : ℝ))
  have hfun : su2Amp twoJ ν n = fun s ↦ Real.sqrt (Nat.choose twoJ n : ℝ) *
      (Real.sin (ν * s) ^ n * Real.cos (ν * s) ^ (twoJ - n)) :=
    funext fun s ↦ by rw [su2Amp_apply, mul_assoc]
  rw [hfun]
  refine hpow.congr_deriv ?_
  have hleft :
      Real.sqrt (Nat.choose twoJ n : ℝ) *
          (((n : ℝ) * Real.sin (ν * t) ^ (n - 1) * (ν * Real.cos (ν * t))) *
            ((fun s ↦ Real.cos (ν * s)) ^ (twoJ - n)) t) =
        if 0 < n then su2Lanczos twoJ ν n * su2Amp twoJ ν (n - 1) t else 0 := by
    by_cases h0 : 0 < n
    · rcases n with _ | m
      · exact absurd h0 (lt_irrefl 0)
      · dsimp only [Pi.pow_apply]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h), Nat.add_sub_cancel, su2Lanczos_apply,
          ite_eq_left_iff.mpr (fun h ↦ absurd hn h), su2Amp_apply,
          show twoJ - m = (twoJ - (m + 1)) + 1 by omega, pow_succ]
        have hsqrt := sqrt_su2_choose_prev twoJ m hn
        linear_combination (ν * Real.sin (ν * t) ^ m * Real.cos (ν * t) ^ (twoJ - (m + 1)) *
          Real.cos (ν * t)) * (-hsqrt)
    · rw [Nat.eq_zero_of_not_pos h0]; simp
  have hright :
      Real.sqrt (Nat.choose twoJ n : ℝ) *
          (((fun s ↦ Real.sin (ν * s)) ^ n) t *
            (((twoJ - n : ℕ) : ℝ) * Real.cos (ν * t) ^ (twoJ - n - 1) *
              (-ν * Real.sin (ν * t)))) =
        -(if n + 1 < twoJ + 1 then
            su2Lanczos twoJ ν (n + 1) * su2Amp twoJ ν (n + 1) t else 0) := by
    by_cases h1 : n + 1 < twoJ + 1
    · dsimp only [Pi.pow_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), su2Lanczos_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : n + 1 ≤ twoJ) h), su2Amp_apply,
        pow_succ, show twoJ - (n + 1) = twoJ - n - 1 by omega]
      have hsqrt := sqrt_su2_choose_succ twoJ n (by omega)
      linear_combination (ν * Real.sin (ν * t) ^ n * Real.sin (ν * t) *
        Real.cos (ν * t) ^ (twoJ - n - 1)) * hsqrt
    · rw [show n = twoJ by omega]; simp
  rw [mul_add, hleft, hright, sub_eq_add_neg]

/-- Exact identification of `amplitudeFin` for `su2Lanczos twoJ ν` with `su2Amp twoJ ν` by
uniqueness for the linear amplitude ODE $\partial_t u = J u$. -/
theorem amplitudeFin_su2_eq (twoJ : ℕ) (ν : ℝ) (n : Fin (twoJ + 1)) (t : ℝ) :
    amplitudeFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ) n t = su2Amp twoJ ν n t := by
  let D : ℕ := twoJ + 1
  let b : ℕ → ℝ := su2Lanczos twoJ ν
  let Jc : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
    (lanczosAmpOpFin D b).toContinuousLinearMap
  let u : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦
    ∑ k : Fin D, su2Amp twoJ ν k s • EuclideanSpace.single k (1 : ℝ)
  have hu_ofLp (s : ℝ) (k : Fin D) : (u s).ofLp k = su2Amp twoJ ν k s := by
    simp only [u, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hu0 : u 0 = EuclideanSpace.single ⟨0, Nat.succ_pos twoJ⟩ (1 : ℝ) := by
    ext k; rw [hu_ofLp, PiLp.single_apply]
    by_cases hk : (k : ℕ) = 0
    · rw [show k = ⟨0, Nat.succ_pos twoJ⟩ from Fin.ext hk]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Fin.val h) hk,
        su2_amp_zero_of_ne_zero twoJ ν hk]
  have huDeriv (s : ℝ) : HasDerivAt u (Jc (u s)) s := by
    refine (HasDerivAt.fun_sum fun k _ ↦
      (su2_hasDerivAt_amp twoJ ν (Nat.le_of_lt_succ k.isLt) s).smul_const _).congr_deriv ?_
    ext i
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, Jc, LinearMap.coe_toContinuousLinearMap', lanczosAmpOpFin_ofLp]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]; congr 1 <;> split_ifs <;> simp only [hu_ofLp, b]
    · intro k _ hki; simp [hki.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  let g : ℝ → EuclideanSpace ℝ (Fin D) := fun s ↦ ampEvolveFin D b (t - s) (u s)
  have hgDeriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp : HasDerivAt (fun w : ℝ ↦ ampEvolveFin D b (t - w))
        (-(ampEvolveFin D b (t - s) * Jc)) s := by
      simp_rw [ampEvolveFin_def]
      refine ((hasDerivAt_exp_smul_const Jc (t - s)).scomp s
        ((hasDerivAt_const s t).fun_sub (hasDerivAt_id s))).congr_deriv ?_
      simp [Jc]
    refine (hexp.clm_apply (huDeriv s)).congr_deriv ?_
    simp [mul_apply_eq_comp]
  have hconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hgDeriv s).differentiableAt) (fun s ↦ (hgDeriv s).deriv) t 0
  have hut : u t = ampEvolveFin D b t (EuclideanSpace.single ⟨0, Nat.succ_pos twoJ⟩ (1 : ℝ)) := by
    simpa [g, hu0] using hconst
  have hn := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v.ofLp n) hut
  rw [hu_ofLp, ← amplitudeFin_def] at hn
  exact hn.symm

/-- Exact Krylov complexity sum formula for $\mathrm{SU}(2)$ (`KCbound.tex:738`):
$\sum_{n=0}^{2j} n \varphi_n(t)^2 = 2j \sin^2(\nu t)$. -/
theorem su2_complexity_eq (twoJ : ℕ) (ν t : ℝ) :
    ∑ n ∈ Finset.range (twoJ + 1), (n : ℝ) * su2Amp twoJ ν n t ^ 2 =
      (twoJ : ℝ) * Real.sin (ν * t) ^ 2 := by
  rcases twoJ with _ | k
  · simp
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        ((m + 1 : ℕ) : ℝ) * su2Amp (k + 1) ν (m + 1) t ^ 2 =
          ((k + 1 : ℕ) : ℝ) * Real.sin (ν * t) ^ 2 * su2Amp k ν m t ^ 2 := fun m _ ↦ by
      have hsin : (Real.sin (ν * t) ^ (m + 1)) ^ 2 =
          Real.sin (ν * t) ^ 2 * (Real.sin (ν * t) ^ m) ^ 2 := by
        rw [pow_succ (Real.sin (ν * t)) m, mul_pow]; ring
      have hch : ((m + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) (m + 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose k m : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq k m).symm
      rw [su2Amp_apply, su2Amp_apply, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        Nat.succ_sub_succ_eq_sub, hsin]
      linear_combination (Real.sin (ν * t) ^ m) ^ 2 * Real.sin (ν * t) ^ 2 *
        (Real.cos (ν * t) ^ (k - m)) ^ 2 * hch
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, su2_sum_sq_eq_one, mul_one]

/-- Exact finite-dimensional Krylov complexity for the $\mathrm{SU}(2)$ model (`KCbound.tex:738`):
$K(t) = 2j \sin^2(\nu t)$. -/
theorem krylovComplexityFin_su2_eq (twoJ : ℕ) (ν t : ℝ) :
    krylovComplexityFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ) t =
      (twoJ : ℝ) * Real.sin (ν * t) ^ 2 := by
  rw [krylovComplexityFin_def]
  simp_rw [amplitudeFin_su2_eq]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ (n : ℝ) * su2Amp twoJ ν n t ^ 2) (twoJ + 1),
    su2_complexity_eq]

/-- Exact second-moment identity for the $\mathrm{SU}(2)$ model:
$\sum_{n=0}^{2j} n^2 \varphi_n(t)^2 = 2j(2j - 1)\sin^4(\nu t) + 2j \sin^2(\nu t)$. -/
theorem su2_second_moment_eq (twoJ : ℕ) (ν t : ℝ) :
    ∑ n ∈ Finset.range (twoJ + 1), (n : ℝ) ^ 2 * su2Amp twoJ ν n t ^ 2 =
      (twoJ : ℝ) * ((twoJ : ℝ) - 1) * Real.sin (ν * t) ^ 4 +
        (twoJ : ℝ) * Real.sin (ν * t) ^ 2 := by
  have hsplit : ∀ n : ℕ, (n : ℝ) ^ 2 * su2Amp twoJ ν n t ^ 2 =
      ((n * (n - 1) : ℕ) : ℝ) * su2Amp twoJ ν n t ^ 2 + (n : ℝ) * su2Amp twoJ ν n t ^ 2 := by
    intro n; rcases n with _ | m <;> [simp; (push_cast; ring)]
  rw [Finset.sum_congr rfl (fun n _ ↦ hsplit n), Finset.sum_add_distrib, su2_complexity_eq]
  congr 1
  rcases twoJ with _ | _ | k
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_self, Nat.mul_zero, Nat.add_sub_cancel]
    have hterm : ∀ m ∈ Finset.range (k + 1),
        (((m + 1 + 1) * (m + 1) : ℕ) : ℝ) * su2Amp (k + 1 + 1) ν (m + 1 + 1) t ^ 2 =
          ((k + 1 + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sin (ν * t) ^ 4 *
            su2Amp k ν m t ^ 2 := fun m _ ↦ by
      have hsin : (Real.sin (ν * t) ^ (m + 1 + 1)) ^ 2 =
          Real.sin (ν * t) ^ 4 * (Real.sin (ν * t) ^ m) ^ 2 := by
        rw [show m + 1 + 1 = m + 2 by rfl, pow_add, pow_two]; ring
      have h1 : ((m + 2 : ℕ) : ℝ) * (Nat.choose (k + 2) (m + 2) : ℝ) =
          ((k + 2 : ℕ) : ℝ) * (Nat.choose (k + 1) (m + 1) : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (k + 1) (m + 1)).symm
      have h2 : ((m + 1 : ℕ) : ℝ) * (Nat.choose (k + 1) (m + 1) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * (Nat.choose k m : ℝ) := by
        exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq k m).symm
      rw [su2Amp_apply, su2Amp_apply, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
        show k + 1 + 1 - (m + 1 + 1) = k - m by omega, hsin]
      push_cast at h1 h2 ⊢
      linear_combination (Real.sin (ν * t) ^ m) ^ 2 * Real.sin (ν * t) ^ 4 *
        (Real.cos (ν * t) ^ (k - m)) ^ 2 * (((m : ℝ) + 1) * h1 + ((k : ℝ) + 2) * h2)
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, su2_sum_sq_eq_one, mul_one]
    push_cast; ring

private lemma expectationValue_complexityOpFin_comp_self (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D)
    (t : ℝ) :
    QuantumInformation.expectationValue (complexityOpFin D ∘ₗ complexityOpFin D)
        (krylovStateFin D b hD t) =
      ∑ n : Fin D, ((n : ℕ) : ℝ) ^ 2 * amplitudeFin D b hD n t ^ 2 := by
  rw [QuantumInformation.expectationValue_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [RCLike.inner_apply, LinearMap.comp_apply, complexityOpFin_ofLp,
    krylovStateFin_ofLp_eq, map_mul, Complex.conj_ofReal]
  have hIc : Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ)) = 1 := by
    rw [Complex.mul_conj, map_pow, Complex.normSq_I, one_pow, Complex.ofReal_one]
  rw [show ((n : ℕ) : ℂ) * (((n : ℕ) : ℂ) *
        (Complex.I ^ (n : ℕ) * (amplitudeFin D b hD n t : ℂ))) *
        ((starRingEnd ℂ) (Complex.I ^ (n : ℕ)) * (amplitudeFin D b hD n t : ℂ)) =
      (Complex.I ^ (n : ℕ) * (starRingEnd ℂ) (Complex.I ^ (n : ℕ))) *
        (((n : ℕ) : ℂ) ^ 2 * (amplitudeFin D b hD n t : ℂ) ^ 2) by ring, hIc, one_mul]
  norm_cast

lemma variance_complexityOpFin_eq_sum (D : ℕ) (b : ℕ → ℝ) (hD : 0 < D) (t : ℝ) :
    QuantumInformation.variance (complexityOpFin D) (krylovStateFin D b hD t) =
      (∑ n : Fin D, ((n : ℕ) : ℝ) ^ 2 * amplitudeFin D b hD n t ^ 2) -
        krylovComplexityFin D b hD t ^ 2 := by
  rw [(isNormalizedState_krylovStateFin D b hD t).variance_eq_expectationValue_comp_self_sub_sq
      (isSymmetric_complexityOpFin D),
    expectationValue_complexityOpFin_comp_self, ← krylovComplexityFin_eq_expectationValue]

/-- Exact variance of $\mathcal{K}$ for the $\mathrm{SU}(2)$ model (`KCbound.tex:739`):
$\Delta\mathcal{K}(t)^2 = \frac{2j}{4} \sin^2(2\nu t)$. -/
theorem su2_variance_eq (twoJ : ℕ) (ν t : ℝ) :
    QuantumInformation.variance (complexityOpFin (twoJ + 1))
        (krylovStateFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ) t) =
      (twoJ : ℝ) / 4 * Real.sin (2 * ν * t) ^ 2 := by
  rw [variance_complexityOpFin_eq_sum, krylovComplexityFin_su2_eq]
  simp_rw [amplitudeFin_su2_eq]
  rw [Fin.sum_univ_eq_sum_range (fun n ↦ (n : ℝ) ^ 2 * su2Amp twoJ ν n t ^ 2) (twoJ + 1),
    su2_second_moment_eq, show Real.sin (2 * ν * t) = 2 * Real.sin (ν * t) * Real.cos (ν * t) by
      rw [mul_assoc, Real.sin_two_mul]]
  linear_combination (twoJ : ℝ) * Real.sin (ν * t) ^ 2 * (-(Real.cos_sq' (ν * t)))

/-- Exact standard deviation of $\mathcal{K}$ for the $\mathrm{SU}(2)$ model (`KCbound.tex:739`):
$\Delta\mathcal{K}(t) = \sqrt{\frac{j}{2}} |\sin(2\nu t)|
= \sqrt{\frac{2j}{4}} |\sin(2\nu t)|$. -/
theorem su2_stdDev_eq (twoJ : ℕ) (ν t : ℝ) :
    QuantumInformation.stdDev (complexityOpFin (twoJ + 1))
        (krylovStateFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ) t) =
      Real.sqrt ((twoJ : ℝ) / 4) * |Real.sin (2 * ν * t)| := by
  rw [← QuantumInformation.sqrt_variance, su2_variance_eq,
    Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) (by norm_num)), Real.sqrt_sq_eq_abs]

/-- Exact saturation of the Krylov dispersion bound for the $\mathrm{SU}(2)$ spin-$j$ model at all
times (`KCbound.tex:741`): $|\partial_t K(t)| = 2 b_1 \Delta\mathcal{K}(t)$. -/
theorem su2_saturates_dispersion_bound (twoJ : ℕ) {ν : ℝ} (hν : 0 ≤ ν) (t : ℝ) :
    |deriv (krylovComplexityFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ)) t| =
      2 * su2Lanczos twoJ ν 1 * QuantumInformation.stdDev (complexityOpFin (twoJ + 1))
        (krylovStateFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ) t) := by
  have hlin : HasDerivAt (fun s : ℝ ↦ ν * s) ν t := by simpa using (hasDerivAt_id t).const_mul ν
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ν * s)) (ν * Real.cos (ν * t)) t := by
    simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (ν * t)).comp t hlin
  have hKderiv : HasDerivAt
      (krylovComplexityFin (twoJ + 1) (su2Lanczos twoJ ν) (Nat.succ_pos twoJ))
      ((twoJ : ℝ) * ν * Real.sin (2 * ν * t)) t := by
    rw [funext (krylovComplexityFin_su2_eq twoJ ν)]
    refine ((hsin.pow 2).const_mul (twoJ : ℝ)).congr_deriv ?_
    rw [show Real.sin (2 * ν * t) = 2 * Real.sin (ν * t) * Real.cos (ν * t) by
      rw [mul_assoc, Real.sin_two_mul]]
    simp; ring
  rw [hKderiv.deriv, su2_stdDev_eq, su2Lanczos_one, abs_mul, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hν,
    show Real.sqrt ((twoJ : ℝ) / 4) = Real.sqrt (twoJ : ℝ) / 2 by
      rw [Real.sqrt_div (Nat.cast_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
  conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg twoJ)]
  ring

/-! ### 2. Single-Qubit ($d = 2$) Pauli Realizations and $D = 3$ Closure
(`KCbound.tex:743–746`) -/

/-- Normalized Hilbert–Schmidt inner product $\langle A | B \rangle = \frac{1}{2}
\mathrm{Tr}(A^\dagger B)$ on $2 \times 2$ complex matrices (`KCbound.tex:310, 743`). -/
def hsInnerFin2 (A B : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (1 / 2 : ℂ) * traceInner A B

lemma hsInnerFin2_def (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    hsInnerFin2 A B = (1 / 2 : ℂ) * traceInner A B := by unfold hsInnerFin2; rfl

@[simp]
lemma hsInnerFin2_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    hsInnerFin2 A B = (2 : ℂ)⁻¹ * (Aᴴ * B).trace := by
  unfold hsInnerFin2; simp [traceInner_apply]

theorem hsInnerFin2_liouvillianMap {H : Matrix (Fin 2) (Fin 2) ℂ} (hH : H.IsHermitian)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    hsInnerFin2 A (liouvillianMap H B) = hsInnerFin2 (liouvillianMap H A) B := by
  simp only [hsInnerFin2_def, traceInner_liouvillianMap hH A B]

theorem hsInnerFin2_liouvillianMap_self (H : Matrix (Fin 2) (Fin 2) ℂ)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    hsInnerFin2 A (liouvillianMap H A) = 0 := by
  simp only [hsInnerFin2_def, traceInner_liouvillianMap_self H hA, mul_zero]

private lemma hsInnerFin2_sum_basis {D : ℕ} (v : Fin D → Matrix (Fin 2) (Fin 2) ℂ)
    (hv : ∀ i j : Fin D, hsInnerFin2 (v i) (v j) = if i = j then 1 else 0)
    (x y : KrylovSpaceFin D) :
    hsInnerFin2 (∑ k : Fin D, x.ofLp k • v k) (∑ k : Fin D, y.ofLp k • v k) = ⟪x, y⟫_ℂ := by
  rw [hsInnerFin2_def, traceInner_apply, Matrix.conjTranspose_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.mul_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.conjTranspose_smul, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_eq_mul, RCLike.star_def, RCLike.inner_apply]
  rw [Finset.sum_eq_single i]
  · have hii := hv i i
    simp only [hsInnerFin2_def, traceInner_apply, ↓reduceIte] at hii
    linear_combination (y.ofLp i * starRingEnd ℂ (x.ofLp i)) * hii
  · intro j _ hji
    have hij := hv i j
    simp only [hsInnerFin2_def, traceInner_apply, hji.symm, ↓reduceIte] at hij
    linear_combination (starRingEnd ℂ (x.ofLp i) * y.ofLp j) * hij
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Single-qubit Hamiltonian $H = \nu \sigma_3$ (`KCbound.tex:743`). -/
def pauliZHam (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (ν : ℂ) • pauliZMat.map Complex.ofReal

lemma pauliZHam_def (ν : ℝ) :
    pauliZHam ν = (ν : ℂ) • pauliZMat.map Complex.ofReal := by unfold pauliZHam; rfl

lemma isHermitian_pauliZHam (ν : ℝ) : (pauliZHam ν).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZHam_def, Matrix.conjTranspose_apply]

/-- Normalized Krylov basis operators for $H = \nu\sigma_3$ and initial operator
$\mathcal{O}_0 = \frac{1}{\sqrt{2}}(\sigma_1 + \sigma_3)$ ($D = 3$, $j = 1$):
$\mathcal{O}_1 = i\sigma_2$, $\mathcal{O}_2 = \frac{1}{\sqrt{2}}(\sigma_1 - \sigma_3)$
(`KCbound.tex:743`). -/
def qubitD3Basis (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![((Real.sqrt 2)⁻¹ : ℂ) • (pauliXMat.map Complex.ofReal + pauliZMat.map Complex.ofReal),
    Complex.I • pauliYMat,
    ((Real.sqrt 2)⁻¹ : ℂ) • (pauliXMat.map Complex.ofReal - pauliZMat.map Complex.ofReal)] k

lemma qubitD3Basis_def (k : Fin 3) :
    qubitD3Basis k =
      ![((Real.sqrt 2)⁻¹ : ℂ) • (pauliXMat.map Complex.ofReal + pauliZMat.map Complex.ofReal),
        Complex.I • pauliYMat,
        ((Real.sqrt 2)⁻¹ : ℂ) •
          (pauliXMat.map Complex.ofReal - pauliZMat.map Complex.ofReal)] k := by
  unfold qubitD3Basis; rfl

lemma hsInnerFin2_pauliX_add_pauliZ :
    hsInnerFin2 (pauliXMat.map Complex.ofReal + pauliZMat.map Complex.ofReal)
      (pauliXMat.map Complex.ofReal + pauliZMat.map Complex.ofReal) = 2 := by
  simp [hsInnerFin2_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]; norm_num

private lemma inv_sqrt2_eq_half_sqrt2_complex :
    (Real.sqrt 2 : ℂ)⁻¹ = (Real.sqrt 2 : ℂ) / 2 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num)
  rw [eq_div_iff (by norm_num), inv_mul_eq_iff_eq_mul₀ (by norm_cast; positivity), mul_comm]
  exact h2.symm

private lemma complex_I_mul_mul_I (a : ℂ) : Complex.I * (a * Complex.I) = -a := by
  linear_combination a * Complex.I_mul_I

/-- Orthonormality of the $D = 3$ Pauli Krylov basis under `hsInnerFin2` (`KCbound.tex:743`). -/
theorem hsInnerFin2_qubitD3Basis (i j : Fin 3) :
    hsInnerFin2 (qubitD3Basis i) (qubitD3Basis j) = if i = j then 1 else 0 := by
  have hinv1 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 / 2 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv2 : (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * 2) = 1 := by
    rw [← mul_assoc, hinv1]; norm_num
  fin_cases i <;> fin_cases j <;>
    simp [qubitD3Basis_def, hsInnerFin2_apply, Matrix.trace, Fin.sum_univ_two,
      Matrix.mul_apply, one_add_one_eq_two, hinv1, hinv2]; norm_num

/-- Exact Lanczos actions of $\mathcal{L} = [\nu \sigma_3, \cdot]$ on the $D = 3$ basis
`qubitD3Basis`: $b_1 = b_2 = \nu\sqrt{2}$ and termination $A_3 = 0$ (`KCbound.tex:743`). -/
theorem liouvillianMap_pauliZHam_qubitD3Basis (ν : ℝ) :
    liouvillianMap (pauliZHam ν) (qubitD3Basis 0) =
      ((ν * Real.sqrt 2 : ℝ) : ℂ) • qubitD3Basis 1 ∧
    liouvillianMap (pauliZHam ν) (qubitD3Basis 1) =
      ((ν * Real.sqrt 2 : ℝ) : ℂ) • qubitD3Basis 0 +
        ((ν * Real.sqrt 2 : ℝ) : ℂ) • qubitD3Basis 2 ∧
    liouvillianMap (pauliZHam ν) (qubitD3Basis 2) =
      ((ν * Real.sqrt 2 : ℝ) : ℂ) • qubitD3Basis 1 := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hsq : ∀ a : ℂ, a * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) / 2) = a := fun a ↦ by
    linear_combination (a / 2) * hsq2
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZHam_def, qubitD3Basis_def, liouvillianMap_apply, Matrix.mul_apply,
      Fin.sum_univ_two, inv_sqrt2_eq_half_sqrt2_complex, hsq, mul_sub,
      complex_I_mul_mul_I] <;> ring

theorem qubitD3_lanczos_coeffs_eq (ν : ℝ) :
    su2Lanczos 2 ν 1 = ν * Real.sqrt 2 ∧ su2Lanczos 2 ν 2 = ν * Real.sqrt 2 := by
  simp [su2Lanczos_apply]

theorem qubitD3_lanczos_termination (ν : ℝ) :
    liouvillianMap (pauliZHam ν) (qubitD3Basis 2) -
      (su2Lanczos 2 ν 2 : ℂ) • qubitD3Basis 1 = 0 := by
  rw [(liouvillianMap_pauliZHam_qubitD3Basis ν).2.2, (qubitD3_lanczos_coeffs_eq ν).2, sub_self]

/-- Isometric Krylov-to-matrix embedding for the $D = 3$ ($j = 1$) single-qubit Pauli
realization (`KCbound.tex:743`). -/
def qubitD3KrylovMap : KrylovSpaceFin 3 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ψ := ∑ k : Fin 3, ψ.ofLp k • qubitD3Basis k
  map_add' ψ φ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

@[simp]
lemma qubitD3KrylovMap_apply (ψ : KrylovSpaceFin 3) :
    qubitD3KrylovMap ψ = ∑ k : Fin 3, ψ.ofLp k • qubitD3Basis k := by
  unfold qubitD3KrylovMap; rfl

lemma qubitD3KrylovMap_ketFin (k : Fin 3) :
    qubitD3KrylovMap (ketFin 3 k) = qubitD3Basis k := by
  simp [qubitD3KrylovMap_apply]

theorem hsInnerFin2_qubitD3KrylovMap (x y : KrylovSpaceFin 3) :
    hsInnerFin2 (qubitD3KrylovMap x) (qubitD3KrylovMap y) = ⟪x, y⟫_ℂ := by
  rw [qubitD3KrylovMap_apply, qubitD3KrylovMap_apply]
  exact hsInnerFin2_sum_basis qubitD3Basis hsInnerFin2_qubitD3Basis x y

theorem qubitD3KrylovMap_intertwines (ν : ℝ) :
    qubitD3KrylovMap ∘ₗ liouvillianFin 3 (su2Lanczos 2 ν) =
      liouvillianMap (pauliZHam ν) ∘ₗ qubitD3KrylovMap := by
  apply (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.ext
  intro k
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ← ketFin_def,
    LinearMap.comp_apply, LinearMap.comp_apply, qubitD3KrylovMap_ketFin, liouvillianFin_ketFin]
  obtain ⟨h0, h1, h2⟩ := liouvillianMap_pauliZHam_qubitD3Basis ν
  fin_cases k
  · simp [h0]
  · simp [h1, Fin.sum_univ_three, add_comm]
  · simp [h2]

/-- Orthonormal $D = 2$ ($j = 1/2$) Pauli Krylov basis for $H = \nu\sigma_3$ and
$\mathcal{O}_0 = \sigma_1$ (`KCbound.tex:743`). -/
def qubitD2Basis (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![pauliXMat.map Complex.ofReal, Complex.I • pauliYMat] k

lemma qubitD2Basis_def (k : Fin 2) :
    qubitD2Basis k = ![pauliXMat.map Complex.ofReal, Complex.I • pauliYMat] k := by
  unfold qubitD2Basis; rfl

theorem hsInnerFin2_qubitD2Basis (i j : Fin 2) :
    hsInnerFin2 (qubitD2Basis i) (qubitD2Basis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [qubitD2Basis_def, hsInnerFin2_apply, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply];
    norm_num

/-- Exact Lanczos actions of $\mathcal{L} = [\nu\sigma_3, \cdot]$ on `qubitD2Basis`:
$b_1 = 2\nu$ and termination $A_2 = 0$ (`KCbound.tex:743`). -/
theorem liouvillianMap_pauliZHam_qubitD2Basis (ν : ℝ) :
    liouvillianMap (pauliZHam ν) (qubitD2Basis 0) = ((2 * ν : ℝ) : ℂ) • qubitD2Basis 1 ∧
    liouvillianMap (pauliZHam ν) (qubitD2Basis 1) = ((2 * ν : ℝ) : ℂ) • qubitD2Basis 0 := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauliZHam_def, qubitD2Basis_def, liouvillianMap_apply, Matrix.mul_apply,
      Fin.sum_univ_two, mul_sub, complex_I_mul_mul_I] <;> ring

theorem qubitD2_lanczos_coeff_eq (ν : ℝ) : su2Lanczos 1 (2 * ν) 1 = 2 * ν := by
  simp [su2Lanczos_apply]

theorem qubitD2_lanczos_termination (ν : ℝ) :
    liouvillianMap (pauliZHam ν) (qubitD2Basis 1) -
      (su2Lanczos 1 (2 * ν) 1 : ℂ) • qubitD2Basis 0 = 0 := by
  rw [(liouvillianMap_pauliZHam_qubitD2Basis ν).2, qubitD2_lanczos_coeff_eq, sub_self]

/-- Isometric Krylov-to-matrix embedding for the $D = 2$ ($j = 1/2$) single-qubit Pauli
realization (`KCbound.tex:743`). -/
def qubitD2KrylovMap : KrylovSpaceFin 2 →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ψ := ∑ k : Fin 2, ψ.ofLp k • qubitD2Basis k
  map_add' ψ φ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum]

@[simp]
lemma qubitD2KrylovMap_apply (ψ : KrylovSpaceFin 2) :
    qubitD2KrylovMap ψ = ∑ k : Fin 2, ψ.ofLp k • qubitD2Basis k := by
  unfold qubitD2KrylovMap; rfl

lemma qubitD2KrylovMap_ketFin (k : Fin 2) :
    qubitD2KrylovMap (ketFin 2 k) = qubitD2Basis k := by
  simp [qubitD2KrylovMap_apply]

theorem hsInnerFin2_qubitD2KrylovMap (x y : KrylovSpaceFin 2) :
    hsInnerFin2 (qubitD2KrylovMap x) (qubitD2KrylovMap y) = ⟪x, y⟫_ℂ := by
  rw [qubitD2KrylovMap_apply, qubitD2KrylovMap_apply]
  exact hsInnerFin2_sum_basis qubitD2Basis hsInnerFin2_qubitD2Basis x y

theorem qubitD2KrylovMap_intertwines (ν : ℝ) :
    qubitD2KrylovMap ∘ₗ liouvillianFin 2 (su2Lanczos 1 (2 * ν)) =
      liouvillianMap (pauliZHam ν) ∘ₗ qubitD2KrylovMap := by
  apply (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext
  intro k
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ← ketFin_def,
    LinearMap.comp_apply, LinearMap.comp_apply, qubitD2KrylovMap_ketFin, liouvillianFin_ketFin]
  obtain ⟨h0, h1⟩ := liouvillianMap_pauliZHam_qubitD2Basis ν
  fin_cases k
  · simp [h0]
  · simp [h1]

/-- Every $D = 2$ Lanczos sequence coincides with the $\mathrm{SU}(2)$ spin-$1/2$ sequence
with frequency $\nu = b_1$ (`KCbound.tex:743`). -/
theorem dim2_eq_su2Lanczos {b : ℕ → ℝ} (hb : IsLanczosSeq (2 : ℕ∞) b) (n : ℕ) :
    b n = su2Lanczos 1 (b 1) n := by
  rcases n with _ | _ | k
  · rw [hb.b_zero, su2Lanczos_zero]
  · simp [su2Lanczos_apply]
  · have hge : (2 : ℕ∞) ≤ ((k + 2 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    rw [hb.b_ge_dim hge, su2Lanczos_of_gt (b 1) (by omega)]

/-- Every $D = 2$ Krylov trajectory closes the complexity algebra ($j = 1/2$) and trivially
saturates the dispersion bound at all times (`KCbound.tex:743`). -/
theorem dim2_isComplexityAlgebraClosedFin {b : ℕ → ℝ} (hb : IsLanczosSeq (2 : ℕ∞) b) :
    IsComplexityAlgebraClosedFin 2 b (-4 * b 1 ^ 2) (2 * b 1 ^ 2) := by
  have hq : IsQuadraticLanczos (2 : ℕ∞) b (-4 * b 1 ^ 2) (2 * b 1 ^ 2) := by
    rw [isQuadraticLanczos_iff]
    intro n hn
    have h2 : n < 2 := by exact_mod_cast hn
    rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
    · simp [hb.b_zero]
    · have hb2 : b 2 = 0 := hb.b_ge_dim (by norm_num)
      simp [hb2]; ring
  exact (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb _ _).mpr hq

theorem dim2_saturates_dispersion_bound {b : ℕ → ℝ} (hb : IsLanczosSeq (2 : ℕ∞) b) (t : ℝ) :
    |deriv (krylovComplexityFin 2 b (by omega)) t| =
      2 * b 1 * QuantumInformation.stdDev (complexityOpFin 2)
        (krylovStateFin 2 b (by omega) t) := by
  have hfun : b = su2Lanczos 1 (b 1) := funext (dim2_eq_su2Lanczos hb)
  have hsat := su2_saturates_dispersion_bound 1 (hb.b_nonneg 1) t
  rw [su2Lanczos_one, Nat.cast_one, Real.sqrt_one, mul_one] at hsat
  rw [show krylovComplexityFin 2 b (by omega) =
        krylovComplexityFin (1 + 1) (su2Lanczos 1 (b 1)) (Nat.succ_pos 1) by congr 1,
      show krylovStateFin 2 b (by omega) t =
        krylovStateFin (1 + 1) (su2Lanczos 1 (b 1)) (Nat.succ_pos 1) t by congr 1]
  exact hsat

/-- Explicit evaluation of the double commutator $[\mathcal{L}, [\tilde{\mathcal{K}},
\mathcal{B}]]$ on $|\mathcal{O}_0\rangle$ in dimension $D = 3$ (`KCbound.tex:746`):
$[\mathcal{L}, [\tilde{\mathcal{K}}, \mathcal{B}]]|\mathcal{O}_0\rangle =
6 b_1 b_2 (b_2^2 - b_1^2) |\mathcal{O}_2\rangle$. -/
theorem dim3_double_commutator_ketFin_zero {b : ℕ → ℝ} (hb : IsLanczosSeq (3 : ℕ∞) b) :
    commutatorOp (liouvillianFin 3 b) (commutatorOp (tildeKFin 3 b) (conjugateOpFin 3 b))
        (ketFin 3 0) =
      ((6 * b 1 * b 2 * (b 2 ^ 2 - b 1 ^ 2) : ℝ) : ℂ) • ketFin 3 2 := by
  have hM0 : commutatorOp (tildeKFin 3 b) (conjugateOpFin 3 b) (ketFin 3 0) =
      ((2 * (b 2 ^ 2 - 2 * b 1 ^ 2) * b 1 : ℝ) : ℂ) • ketFin 3 1 := by
    rw [commutatorOp_skew, LinearMap.neg_apply, commutator_conjugate_tildeK_ketFin hb 0]
    simp only [Fin.val_zero, zero_add, Nat.reduceLT, ↓reduceDIte, lt_self_iff_false, add_zero,
      ← neg_smul]
    congr 1
    simp only [lanczosSecondDiff_apply, hb.b_zero]; push_cast; ring
  have hM1 : commutatorOp (tildeKFin 3 b) (conjugateOpFin 3 b) (ketFin 3 1) =
      ((2 * (b 1 ^ 2 - 2 * b 2 ^ 2) * b 2 : ℝ) : ℂ) • ketFin 3 2 +
        ((2 * (b 2 ^ 2 - 2 * b 1 ^ 2) * b 1 : ℝ) : ℂ) • ketFin 3 0 := by
    rw [commutatorOp_skew, LinearMap.neg_apply, commutator_conjugate_tildeK_ketFin hb 1]
    simp only [Fin.val_one, neg_add]
    split_ifs <;> try omega
    congr 1 <;> rw [← neg_smul] <;> congr 1 <;>
      (simp only [lanczosSecondDiff_apply, Nat.sub_self, zero_add, Nat.reduceAdd,
        hb.b_zero, hb.b_ge_dim (by norm_num : (3 : ℕ∞) ≤ 3)]; push_cast; ring)
  have hL0 : liouvillianFin 3 b (ketFin 3 0) = (b 1 : ℂ) • ketFin 3 1 := by
    rw [liouvillianFin_ketFin]; ext i; fin_cases i <;> simp
  have hL1 : liouvillianFin 3 b (ketFin 3 1) =
      (b 2 : ℂ) • ketFin 3 2 + (b 1 : ℂ) • ketFin 3 0 := by
    rw [liouvillianFin_ketFin]; ext i; fin_cases i <;> simp
  rw [commutatorOp_apply, hM0, hL0, map_smul, map_smul, hL1, hM1]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, ketFin_ofLp, smul_eq_mul]
  push_cast; ring

private lemma isQuadraticLanczos_dim3_of_eq {b : ℕ → ℝ} (hb : IsLanczosSeq (3 : ℕ∞) b)
    (heq : b 1 = b 2) :
    IsQuadraticLanczos (3 : ℕ∞) b (-2 * b 1 ^ 2) (2 * b 1 ^ 2) := by
  rw [isQuadraticLanczos_iff]
  intro n hn
  have hn3 : n < 3 := by exact_mod_cast hn
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · simp [hb.b_zero]
  · simp [heq]
  · simp [hb.b_ge_dim (by norm_num : (3 : ℕ∞) ≤ 3), heq]; ring

/-- General $D = 3$ double-commutator characterization (`KCbound.tex:746`): for any strict
$D = 3$ Lanczos sequence,
$[\mathcal{L}, [\tilde{\mathcal{K}}, \mathcal{B}]] = 0 \iff b_1 = b_2$. -/
theorem dim3_double_commutator_eq_zero_iff {b : ℕ → ℝ} (hb : IsStrictLanczosSeq (3 : ℕ∞) b) :
    commutatorOp (liouvillianFin 3 b) (commutatorOp (tildeKFin 3 b) (conjugateOpFin 3 b)) = 0 ↔
      b 1 = b 2 := by
  constructor
  · intro h0
    have hk0 := congrArg
      (fun T : KrylovSpaceFin 3 →ₗ[ℂ] KrylovSpaceFin 3 ↦ (T (ketFin 3 0)).ofLp 2) h0
    rw [dim3_double_commutator_ketFin_zero hb.toIsLanczosSeq] at hk0
    simp only [LinearMap.zero_apply, PiLp.zero_apply, PiLp.smul_apply, ketFin_ofLp, ↓reduceIte,
      smul_eq_mul, mul_one] at hk0
    have hre : 6 * b 1 * b 2 * (b 2 ^ 2 - b 1 ^ 2) = 0 := by
      exact_mod_cast congrArg Complex.re hk0
    have hb1 : 0 < b 1 := hb.b_pos le_rfl (by norm_num)
    have hb2 : 0 < b 2 := hb.b_pos (by norm_num) (by norm_num)
    have hprod : b 2 ^ 2 - b 1 ^ 2 = 0 := (mul_eq_zero.mp hre).resolve_left (by nlinarith)
    have hsq : (b 2 - b 1) * (b 2 + b 1) = 0 := by linarith
    linarith [(mul_eq_zero.mp hsq).resolve_right (by linarith)]
  · intro heq
    have hclosed : IsComplexityAlgebraClosedFin 3 b (-2 * b 1 ^ 2) (2 * b 1 ^ 2) :=
      (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb.toIsLanczosSeq _ _).mpr
        (isQuadraticLanczos_dim3_of_eq hb.toIsLanczosSeq heq)
    rw [commutatorOp_tildeKFin_conjugateOpFin hclosed, commutatorOp_smul_right,
      commutatorOp_self, smul_zero]

/-- General $D = 3$ complexity-algebra closure characterization (`KCbound.tex:746`):
for any valid $D = 3$ Lanczos sequence, there exist $\alpha, \gamma \in \mathbb{R}$ with
$\tilde{\mathcal{K}} = \alpha\mathcal{K} + \gamma\mathbb{1}$ iff $b_1 = b_2$. -/
theorem dim3_closed_iff_b1_eq_b2 {b : ℕ → ℝ} (hb : IsLanczosSeq (3 : ℕ∞) b) :
    (∃ α γ : ℝ, IsComplexityAlgebraClosedFin 3 b α γ) ↔ b 1 = b 2 := by
  constructor
  · rintro ⟨α, γ, hclosed⟩
    have hq := (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb α γ).mp hclosed
    rw [isQuadraticLanczos_iff] at hq
    have h0 := hq 0 (by norm_num)
    have h1 := hq 1 (by norm_num)
    have h2 := hq 2 (by norm_num)
    rw [hb.b_zero] at h0; rw [hb.b_ge_dim (by norm_num)] at h2
    norm_num at h0 h1 h2
    have hsq : b 1 ^ 2 = b 2 ^ 2 := by linarith
    have hdiff : (b 1 - b 2) * (b 1 + b 2) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h | h <;> linarith [hb.b_nonneg 1, hb.b_nonneg 2]
  · intro heq
    exact ⟨-2 * b 1 ^ 2, 2 * b 1 ^ 2,
      (isComplexityAlgebraClosedFin_iff_isQuadraticLanczos hb _ _).mpr
        (isQuadraticLanczos_dim3_of_eq hb heq)⟩

/-- Combined $D = 3$ characterization (`KCbound.tex:746`): for a strict $D = 3$ Lanczos sequence,
$[\mathcal{L}, [\tilde{\mathcal{K}}, \mathcal{B}]] = 0$, complexity-algebra closure, and
$b_1 = b_2$ are equivalent. -/
theorem dim3_double_commutator_eq_zero_iff_closed {b : ℕ → ℝ}
    (hb : IsStrictLanczosSeq (3 : ℕ∞) b) :
    commutatorOp (liouvillianFin 3 b) (commutatorOp (tildeKFin 3 b) (conjugateOpFin 3 b)) = 0 ↔
      ∃ α γ : ℝ, IsComplexityAlgebraClosedFin 3 b α γ :=
  (dim3_double_commutator_eq_zero_iff hb).trans (dim3_closed_iff_b1_eq_b2 hb.toIsLanczosSeq).symm

end

end Papers.arxiv_2202_05006
