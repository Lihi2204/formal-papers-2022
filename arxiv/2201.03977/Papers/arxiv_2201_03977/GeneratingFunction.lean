module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2201_03977.Lumpability
public import Papers.arxiv_2201_03977.SpectralPoly

import PaperLib.Analysis.LaplaceTransform.AbelianTheorem
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generating Function PDE, Characteristics, and Laplace Transform (`arXiv:2201.03977v1`, Section 3)

Partial differential equation for $F(z, t)$ via the ray generating functions $G_j(z, t)$,
characteristic integral representation of $F(z, t)$ in terms of $p(0, t)$, Volterra convolution
equation for $p(0, t)$, and Laplace transform $H(\eta)$ in Gauss hypergeometric, rational
spectral-polynomial, and Gamma-ratio forms.

## Source correspondence
Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 3:
* , , ray ODE (lines 528–533): `derivZProbGenFun`,
  `hasDerivAt_rayGenFun_ode_poly`, `hasDerivAt_rayGenFun_ode`, `hasDerivAt_probGenFun_pde_mul_z`,
  `hasDerivAt_probGenFun_pde`, `hasDerivAt_probGenFun_pde_mem_Ioc`.
* , : `probGenFun_char_identity`,
  `probGenFun_eq_integral`, `probGenFun_eq_integral_mem_Ioc`.
* , , ,
  : `laplaceEmptyProb`, `volterra_marginalProb_zero`,
  `integral_exp_neg_mul_ehrenfestKernel_pow`, `laplaceEmptyProb_eq_hypergeometric`,
  `laplaceEmptyProb_eq_two_mul_polyQ_div_polyP`, `laplaceEmptyProb_eq_gamma`.
-/

public section
noncomputable section

namespace Papers.arxiv_2201_03977

open Filter MeasureTheory Set
open scoped BigOperators Topology Nat

section GeneratingFunctionPDE

/-- Spatial partial derivative $\frac{\partial}{\partial z} F(z, t)$ of `probGenFun`. -/
def derivZProbGenFun (N : ℕ) (lam mu z t : ℝ) : ℝ := deriv (fun w ↦ probGenFun N lam mu w t) z

/-- Definitional expansion of `derivZProbGenFun`. -/
theorem derivZProbGenFun_def (N : ℕ) (lam mu z t : ℝ) :
    derivZProbGenFun N lam mu z t = deriv (fun w ↦ probGenFun N lam mu w t) z := by rfl

/-- Spatial derivative of `probGenFun` with respect to $z$. -/
theorem hasDerivAt_probGenFun_left (N : ℕ) (lam mu z t : ℝ) :
    HasDerivAt (fun w ↦ probGenFun N lam mu w t)
      (∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) * z ^ k.val * marginalProb N lam mu k.succ t) z := by
  rw [funext fun w ↦ probGenFun_eq_zero_add_sum N lam mu w t]
  simpa using (hasDerivAt_const z (marginalProb N lam mu 0 t)).fun_add
    (HasDerivAt.fun_sum fun (k : Fin N) _ ↦ by
      simpa [Nat.add_sub_cancel, mul_assoc] using
        (hasDerivAt_pow (k.val + 1) z).mul_const (marginalProb N lam mu k.succ t))

/-- Explicit sum formula for `derivZProbGenFun`. -/
theorem derivZProbGenFun_eq_sum (N : ℕ) (lam mu z t : ℝ) :
    derivZProbGenFun N lam mu z t =
      ∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) * z ^ k.val * marginalProb N lam mu k.succ t :=
  (hasDerivAt_probGenFun_left N lam mu z t).deriv

/-- Spatial derivative of `rayGenFun` with respect to $z$. -/
theorem hasDerivAt_rayGenFun_left (N d : ℕ) (lam mu : ℝ) (C : Matrix (Fin d) (Fin d) ℝ)
    (l₀ j : Fin d) (z t : ℝ) :
    HasDerivAt (fun w ↦ rayGenFun N d lam mu C l₀ j w t)
      (∑ k : Fin N, ((k.val + 1 : ℕ) : ℝ) * z ^ k.val *
        jointProb N d lam mu C l₀ k.succ j t) z := by
  rw [funext fun w ↦ rayGenFun_def N d lam mu C l₀ j w t]
  exact HasDerivAt.fun_sum fun (k : Fin N) _ ↦ by
    simpa [Nat.add_sub_cancel, mul_assoc] using
      (hasDerivAt_pow (k.val + 1) z).mul_const (jointProb N d lam mu C l₀ k.succ j t)

private lemma sum_marginalGenerator_pos_mul {N : ℕ} (lam mu : ℝ) {k : Fin (N + 1)}
    (hk : 1 ≤ k.val) (g : Fin (N + 1) → ℝ) :
    (∑ r : Fin (N + 1), marginalGenerator N lam mu k r * g r) =
      mu * ((N + k.val : ℕ) : ℝ) * g ⟨k.val - 1, by omega⟩ -
        (lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) * g k +
        lam * ((N - k.val : ℕ) : ℝ) * g ⟨min (k.val + 1) N, by omega⟩ := by
  let rdown : Fin (N + 1) := ⟨k.val - 1, by omega⟩
  by_cases hkN : k.val = N
  · rw [Finset.sum_eq_add rdown k (by simp [rdown, Fin.ext_iff]; omega)
      (fun r _ hr ↦ by
        rw [marginalGenerator_apply_of_abs_gt_one lam mu
          ⟨fun h ↦ hr.2 (Fin.ext h), by have : r.val ≠ k.val - 1 := fun h ↦ hr.1 (Fin.ext h); omega,
            by omega⟩, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      marginalGenerator_apply_down lam mu hk (by dsimp [rdown]; omega),
      marginalGenerator_apply_pos_diag lam mu hk, show N - k.val = 0 by omega, Nat.cast_zero]; ring
  · let rup : Fin (N + 1) := ⟨k.val + 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ ({rdown, k, rup} : Finset (Fin (N + 1))))]
    · rw [Finset.sum_insert (by simp [rdown, rup, Fin.ext_iff]; omega),
        Finset.sum_insert (by simp [rup, Fin.ext_iff]), Finset.sum_singleton,
        marginalGenerator_apply_down lam mu hk (by dsimp [rdown]; omega),
        marginalGenerator_apply_pos_diag lam mu hk, marginalGenerator_apply_up lam mu rfl,
        show (⟨min (k.val + 1) N, by omega⟩ : Fin (N + 1)) = rup from
          Fin.ext (Nat.min_eq_left (by omega))]; ring
    · intro r _ hr; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      rw [marginalGenerator_apply_of_abs_gt_one lam mu ⟨fun h ↦ hr.2.1 (Fin.ext h),
        by have : r.val ≠ k.val - 1 := fun h ↦ hr.1 (Fin.ext h); omega,
        fun h ↦ hr.2.2 (Fin.ext h)⟩, zero_mul]

/-- Denominator-free ray generating function ODE for $1 \le N$ and all $z, t \in \mathbb{R}$. -/
theorem hasDerivAt_rayGenFun_ode_poly {N d : ℕ} (hN : 1 ≤ N) (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l₀ j : Fin d) (z t : ℝ) :
    HasDerivAt (fun s ↦ rayGenFun N d lam mu C l₀ j z s)
      ((1 - z) * (mu + lam * z) * deriv (fun w ↦ rayGenFun N d lam mu C l₀ j w t) z +
        (N : ℝ) * (1 - z) * (mu - lam * z) *
          (∑ m : Fin N, z ^ m.val * jointProb N d lam mu C l₀ m.succ j t) -
        ((N + 1 : ℕ) : ℝ) * mu * jointProb N d lam mu C l₀ ⟨1, by omega⟩ j t +
        z * ∑ l : Fin d, C l j * lam * (N : ℝ) * jointProb N d lam mu C l₀ 0 l t) t := by
  rw [funext fun s ↦ rayGenFun_def N d lam mu C l₀ j z s,
    (hasDerivAt_rayGenFun_left N d lam mu C l₀ j z t).deriv]
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin N) _ ↦
    (hasDerivAt_jointProb N d lam mu C l₀ k.succ j t).const_mul (z ^ (k.val + 1))).congr_deriv ?_
  rw [Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _, Finset.sum_comm, Fin.sum_univ_succ]
  set p := jointProb N d lam mu C l₀
  have hr0 : (∑ k : Fin N, z ^ (k.val + 1) * ∑ l : Fin d,
        p 0 l t * starGenerator N d lam mu C (0, l) (k.succ, j)) =
      z * ∑ l : Fin d, C l j * lam * (N : ℝ) * p 0 l t := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · simp only [Fin.succ_mk, zero_add, pow_one]; congr 1; exact Finset.sum_congr rfl fun l _ ↦ by
        rw [starGenerator_apply_zero_one hN lam mu C l j]; ring
    · intro k _ hk0; have hkv : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ ↦ by
        rw [starGenerator_apply_zero_of_two_le lam mu C l j (by dsimp; omega), mul_zero])
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinner : ∀ m : Fin N, (∑ k : Fin N, z ^ (k.val + 1) * ∑ l : Fin d,
        p m.succ l t * starGenerator N d lam mu C (m.succ, l) (k.succ, j)) =
      p m.succ j t * ((1 - z) * ((mu + lam * z) * (((m.val + 1 : ℕ) : ℝ) * z ^ m.val) +
        (N : ℝ) * (mu - lam * z) * z ^ m.val)) -
        p m.succ j t * starGenerator N d lam mu C (m.succ, j) (0, j) := fun m ↦ by
    have hl : ∀ k : Fin N, (∑ l : Fin d,
          p m.succ l t * starGenerator N d lam mu C (m.succ, l) (k.succ, j)) =
        p m.succ j t * starGenerator N d lam mu C (m.succ, j) (k.succ, j) :=
      fun k ↦ Finset.sum_eq_single j (fun l _ hlj ↦ by
        rw [starGenerator_apply_pos_of_ne_ray lam mu C (by dsimp; omega) hlj, mul_zero])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)
    simp_rw [hl, ← mul_left_comm (p m.succ j t), ← Finset.mul_sum]; rw [← mul_sub]; congr 1
    have hsg : ∀ s : Fin (N + 1), starGenerator N d lam mu C (m.succ, j) (s, j) =
        marginalGenerator N lam mu m.succ s := fun _ ↦ by
      simp [starGenerator_def, marginalGenerator_def]
    rw [show (∑ k : Fin N, z ^ (k.val + 1) * starGenerator N d lam mu C (m.succ, j) (k.succ, j)) =
        (∑ s : Fin (N + 1), marginalGenerator N lam mu m.succ s * z ^ s.val) -
          starGenerator N d lam mu C (m.succ, j) (0, j) by
      rw [Fin.sum_univ_succ, ← hsg 0, Fin.val_zero, pow_zero, mul_one, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hsg k.succ, Fin.val_succ, mul_comm],
      sum_marginalGenerator_pos_mul lam mu (Nat.succ_le_succ (Nat.zero_le _)) (fun s ↦ z ^ s.val)]
    simp only [Fin.val_succ, Nat.add_sub_cancel]
    by_cases hmN : m.val + 1 = N
    · rw [hmN, Nat.sub_self]; push_cast [← hmN]; ring
    · rw [Nat.min_eq_left (by omega), Nat.cast_sub (by omega : m.val + 1 ≤ N)]; push_cast; ring
  have hs0 : (∑ m : Fin N, p m.succ j t * starGenerator N d lam mu C (m.succ, j) (0, j)) =
      ((N + 1 : ℕ) : ℝ) * mu * p ⟨1, by omega⟩ j t := by
    rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
    · rw [starGenerator_apply_pos_down lam mu C (by dsimp; omega) rfl j]
      simp only [Fin.succ_mk, zero_add]; ring
    · intro m _ hm0; have hmv : m.val ≠ 0 := fun h ↦ hm0 (Fin.ext h)
      rw [starGenerator_apply_pos_of_abs_gt_one lam mu C (by dsimp; omega) (by dsimp; simp; omega),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcomb : (∑ m : Fin N, p m.succ j t *
        ((1 - z) * ((mu + lam * z) * (((m.val + 1 : ℕ) : ℝ) * z ^ m.val) +
          (N : ℝ) * (mu - lam * z) * z ^ m.val))) =
      (1 - z) * (mu + lam * z) * (∑ m : Fin N, ((m.val + 1 : ℕ) : ℝ) * z ^ m.val * p m.succ j t) +
        (N : ℝ) * (1 - z) * (mu - lam * z) * (∑ m : Fin N, z ^ m.val * p m.succ j t) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hr0, Finset.sum_congr rfl fun m _ ↦ hinner m, Finset.sum_sub_distrib, hs0, hcomb]; ring

/-- Ray generating function differential equation for $1 \le N$ and $z \ne 0$. -/
theorem hasDerivAt_rayGenFun_ode {N d : ℕ} (hN : 1 ≤ N) (lam mu : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (l₀ j : Fin d) {z : ℝ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ rayGenFun N d lam mu C l₀ j z s)
      ((1 - z) * (mu + lam * z) * deriv (fun w ↦ rayGenFun N d lam mu C l₀ j w t) z +
        (N : ℝ) / z * (1 - z) * (mu - lam * z) * rayGenFun N d lam mu C l₀ j z t -
        ((N + 1 : ℕ) : ℝ) * mu * jointProb N d lam mu C l₀ ⟨1, by omega⟩ j t +
        z * ∑ l : Fin d, C l j * lam * (N : ℝ) * jointProb N d lam mu C l₀ 0 l t) t := by
  refine (hasDerivAt_rayGenFun_ode_poly hN lam mu C l₀ j z t).congr_deriv ?_
  rw [← show rayGenFun N d lam mu C l₀ j z t / z =
      ∑ m : Fin N, z ^ m.val * jointProb N d lam mu C l₀ m.succ j t by
    rw [rayGenFun_def, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; field_simp [hz]]
  field_simp [hz]

/-- Denominator-free PDE for `probGenFun` on $\mathbb{R} \times \mathbb{R}$. -/
theorem hasDerivAt_probGenFun_pde_mul_z (N : ℕ) (lam mu z t : ℝ) :
    HasDerivAt (fun s ↦ z * probGenFun N lam mu z s)
      ((1 - z) * (-mu * (N : ℝ) * marginalProb N lam mu 0 t +
        (N : ℝ) * (mu - lam * z) * probGenFun N lam mu z t +
        z * (mu + lam * z) * deriv (fun w ↦ probGenFun N lam mu w t) z)) t := by
  by_cases hN : N = 0
  · subst hN
    have h0 : HasDerivAt (marginalProb 0 lam mu 0) 0 t :=
      (hasDerivAt_marginalProb 0 lam mu 0 t).congr_deriv
        (by rw [Fin.sum_univ_one, marginalGenerator_apply_zero_zero]; simp)
    simp_rw [show ∀ w s, probGenFun 0 lam mu w s = marginalProb 0 lam mu 0 s from fun _ _ ↦ by
      rw [probGenFun_eq_zero_add_sum]; simp, deriv_const]
    simpa using h0.const_mul z
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    let C₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    have hC₁ : ProbabilityTheory.IsStochasticMatrix C₁ := by
      rw [ProbabilityTheory.isStochasticMatrix_iff]
      exact ⟨fun i j ↦ by fin_cases i; fin_cases j; simp [C₁], fun i ↦ by fin_cases i; simp [C₁]⟩
    have hp0 : ∀ s, jointProb N 1 lam mu C₁ 0 0 0 s = marginalProb N lam mu 0 s := fun s ↦ by
      rw [← sumJointProb_eq_marginalProb lam mu hC₁ 0 0 s, sumJointProb_def, Fin.sum_univ_one]
    have hG : ∀ w s, rayGenFun N 1 lam mu C₁ 0 0 w s =
        probGenFun N lam mu w s - marginalProb N lam mu 0 s := fun w s ↦ by
      have hd := probGenFun_eq_sum_rayGenFun (N := N) lam mu hC₁ 0 w s
      rw [Fin.sum_univ_one, hp0 s] at hd; linarith
    have hsum := ((hasDerivAt_jointProb_zero hN1 lam mu C₁ 0 0 t).fun_add
      (hasDerivAt_rayGenFun_ode_poly hN1 lam mu C₁ 0 0 z t)).const_mul z
    rw [show (fun s ↦ z * (jointProb N 1 lam mu C₁ 0 0 0 s + rayGenFun N 1 lam mu C₁ 0 0 z s))
        = fun s ↦ z * probGenFun N lam mu z s from funext fun s ↦ by
      rw [probGenFun_eq_sum_rayGenFun lam mu hC₁ 0 z s, Fin.sum_univ_one]] at hsum
    refine hsum.congr_deriv ?_
    rw [Fin.sum_univ_one, show C₁ 0 0 = 1 from rfl, hp0 t,
      show (fun w ↦ rayGenFun N 1 lam mu C₁ 0 0 w t) =
        fun w ↦ probGenFun N lam mu w t - marginalProb N lam mu 0 t from funext fun w ↦ hG w t,
      deriv_sub_const]
    have hG_sum : z * (∑ m : Fin N, z ^ m.val * jointProb N 1 lam mu C₁ 0 m.succ 0 t) =
        probGenFun N lam mu z t - marginalProb N lam mu 0 t := by
      rw [← hG z t, rayGenFun_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']; ring
    linear_combination (N : ℝ) * (1 - z) * (mu - lam * z) * hG_sum

/-- Partial differential equation for $F(z, t)$ for every $z \ne 0$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_probGenFun_pde (N : ℕ) (lam mu : ℝ) {z : ℝ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ probGenFun N lam mu z s)
      ((1 - z) * (-mu * ((N : ℝ) / z) * marginalProb N lam mu 0 t +
        ((N : ℝ) / z) * (mu - lam * z) * probGenFun N lam mu z t +
        (mu + lam * z) * deriv (fun w ↦ probGenFun N lam mu w t) z)) t := by
  have h := (hasDerivAt_probGenFun_pde_mul_z N lam mu z t).const_mul z⁻¹
  rw [show (fun s ↦ z⁻¹ * (z * probGenFun N lam mu z s)) = fun s ↦ probGenFun N lam mu z s from
    funext fun _ ↦ by field_simp [hz]] at h
  exact h.congr_deriv (by field_simp [hz])

/-- Specialization of `hasDerivAt_probGenFun_pde` to $z \in (0, 1]$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_probGenFun_pde_mem_Ioc (N : ℕ) (lam mu : ℝ) {z : ℝ} (hz : z ∈ Set.Ioc 0 1)
    (t : ℝ) :
    HasDerivAt (fun s ↦ probGenFun N lam mu z s)
      ((1 - z) * (-mu * ((N : ℝ) / z) * marginalProb N lam mu 0 t +
        ((N : ℝ) / z) * (mu - lam * z) * probGenFun N lam mu z t +
        (mu + lam * z) * derivZProbGenFun N lam mu z t)) t := by
  rw [derivZProbGenFun_def]; exact hasDerivAt_probGenFun_pde N lam mu hz.1.ne' t

end GeneratingFunctionPDE

section CharacteristicSolution

private def charU (lam mu z t y : ℝ) : ℝ :=
  (z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)

private def charD (lam mu z t y : ℝ) : ℝ :=
  (z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)

private def charMode (N : ℕ) (lam mu z t : ℝ) (k : Fin (N + 1)) (y : ℝ) : ℝ :=
  Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
    charU lam mu z t y ^ (N + k.val) * charD lam mu z t y ^ (N - k.val)

private def charPsi (N : ℕ) (lam mu z t y : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), charMode N lam mu z t k y * marginalProb N lam mu k y

private lemma hasDerivAt_charU (lam mu z t y : ℝ) :
    HasDerivAt (charU lam mu z t) (-(lam * charU lam mu z t y + mu * charD lam mu z t y)) y := by
  have hlin : HasDerivAt (fun s ↦ (t - s) * (lam + mu)) (-(lam + mu)) y := by
    simpa using ((hasDerivAt_const y t).sub (hasDerivAt_id' y)).mul_const (lam + mu)
  exact ((hlin.exp.const_mul (z * lam + mu)).add_const (mu * (z - 1))).congr_deriv
    (by simp only [charU, charD]; ring)

private lemma hasDerivAt_charD (lam mu z t y : ℝ) :
    HasDerivAt (charD lam mu z t) (-(lam * charU lam mu z t y + mu * charD lam mu z t y)) y := by
  have hlin : HasDerivAt (fun s ↦ (t - s) * (lam + mu)) (-(lam + mu)) y := by
    simpa using ((hasDerivAt_const y t).sub (hasDerivAt_id' y)).mul_const (lam + mu)
  exact ((hlin.exp.const_mul (z * lam + mu)).sub_const (lam * (z - 1))).congr_deriv
    (by simp only [charU, charD]; ring)

private lemma hasDerivAt_charMode {N : ℕ} (hN : 1 ≤ N) (lam mu z t : ℝ)
    (k : Fin (N + 1)) (y : ℝ) :
    HasDerivAt (charMode N lam mu z t k)
      (Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
        ((lam * ((N - k.val : ℕ) : ℝ) + mu * ((N + k.val : ℕ) : ℝ)) *
            charU lam mu z t y ^ (N + k.val) * charD lam mu z t y ^ (N - k.val) -
          lam * ((N - k.val : ℕ) : ℝ) *
            charU lam mu z t y ^ (N + k.val + 1) * charD lam mu z t y ^ (N - k.val - 1) -
          mu * ((N + k.val : ℕ) : ℝ) *
            charU lam mu z t y ^ (N + k.val - 1) * charD lam mu z t y ^ (N - k.val + 1))) y := by
  have hlin : HasDerivAt (fun s ↦ 2 * (N : ℝ) * s * (lam + mu)) (2 * (N : ℝ) * (lam + mu)) y := by
    simpa using ((hasDerivAt_id' y).const_mul (2 * (N : ℝ))).mul_const (lam + mu)
  refine (((hlin.exp.congr_deriv (mul_comm _ _)).fun_mul
    ((hasDerivAt_charU lam mu z t y).fun_pow (N + k.val))).fun_mul
    ((hasDerivAt_charD lam mu z t y).fun_pow (N - k.val))).congr_deriv ?_
  set U := charU lam mu z t y; set D := charD lam mu z t y
  have hUk : U ^ (N + k.val - 1) * U = U ^ (N + k.val) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hDk : ((N - k.val : ℕ) : ℝ) * (D ^ (N - k.val - 1) * D) =
      ((N - k.val : ℕ) : ℝ) * D ^ (N - k.val) := by
    by_cases hkn : k.val = N; · simp [hkn]
    · rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [pow_succ _ (N + k.val), pow_succ _ (N - k.val), Nat.cast_add N k.val]
  rw [Nat.cast_sub (Nat.le_of_lt_succ k.isLt)] at hDk ⊢
  linear_combination
    -Real.exp (2 * (N : ℝ) * y * (lam + mu)) * ((N : ℝ) + (k.val : ℝ)) * lam *
      D ^ (N - k.val) * hUk -
    Real.exp (2 * (N : ℝ) * y * (lam + mu)) * mu * U ^ (N + k.val) * hDk

private lemma hasDerivAt_charPsi {N : ℕ} (hN : 1 ≤ N) (lam mu z t y : ℝ) :
    HasDerivAt (charPsi N lam mu z t)
      (-mu * (N : ℝ) * (1 - z) * (lam + mu) * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
        charD lam mu z t y ^ N * charU lam mu z t y ^ (N - 1) * marginalProb N lam mu 0 y) y := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun (k : Fin (N + 1)) _ ↦
    (hasDerivAt_charMode hN lam mu z t k y).fun_mul
      (hasDerivAt_marginalProb N lam mu k y)).congr_deriv ?_
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k r ↦ charMode N lam mu z t k y *
      (marginalProb N lam mu r y * marginalGenerator N lam mu r k))]
  simp_rw [show ∀ k : Fin (N + 1), (∑ r : Fin (N + 1), charMode N lam mu z t r y *
        (marginalProb N lam mu k y * marginalGenerator N lam mu k r)) =
      marginalProb N lam mu k y *
        ∑ r : Fin (N + 1), marginalGenerator N lam mu k r * charMode N lam mu z t r y from
    fun _ ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single (0 : Fin (N + 1))]
  · let r0 : Fin (N + 1) := 0; let r1 : Fin (N + 1) := ⟨1, by omega⟩
    rw [Finset.sum_eq_add r0 r1 (by simp [r0, r1, Fin.ext_iff])
      (fun r _ hr ↦ by
        rw [marginalGenerator_apply_of_abs_gt_one lam mu ⟨fun h ↦ hr.1 (Fin.ext h),
          by dsimp [r0]; omega, fun h ↦ hr.2 (Fin.ext h)⟩, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h),
      marginalGenerator_apply_zero_zero, marginalGenerator_apply_up lam mu (by dsimp [r1])]
    dsimp [r0, r1, charMode]
    have hUD : charU lam mu z t y - charD lam mu z t y = -(lam + mu) * (1 - z) := by
      simp only [charU, charD]; ring
    rw [show charU lam mu z t y ^ N = charU lam mu z t y ^ (N - 1) * charU lam mu z t y by
      rw [← pow_succ, Nat.sub_add_cancel hN], pow_succ _ N]
    linear_combination mu * (N : ℝ) * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
      charD lam mu z t y ^ N * charU lam mu z t y ^ (N - 1) * marginalProb N lam mu 0 y * hUD
  · intro k _ hk0
    have hk_pos : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr fun h ↦ hk0 (Fin.ext h)
    have hk_le : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    rw [sum_marginalGenerator_pos_mul lam mu hk_pos (fun r ↦ charMode N lam mu z t r y)]
    dsimp [charMode]
    rw [show N + (k.val - 1) = N + k.val - 1 by omega,
      show N - (k.val - 1) = N - k.val + 1 by omega]
    by_cases hkN : k.val = N
    · rw [hkN, Nat.sub_self, Nat.cast_zero]; ring
    · rw [Nat.min_eq_left (by omega), show N + (k.val + 1) = N + k.val + 1 by omega,
        show N - (k.val + 1) = N - k.val - 1 by omega]; ring
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Denominator-free characteristic integral identity for $F(z, t)$. -/
theorem probGenFun_char_identity (N : ℕ) (lam mu z t : ℝ) :
    (lam + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (lam + mu)) * z ^ N *
        probGenFun N lam mu z t =
      ((mu * (z - 1) + (z * lam + mu) * Real.exp (t * (lam + mu))) *
        (lam * (1 - z) + (z * lam + mu) * Real.exp (t * (lam + mu)))) ^ N -
      mu * (N : ℝ) * (1 - z) * (lam + mu) *
        ∫ y in (0 : ℝ)..t,
          marginalProb N lam mu 0 y * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
            ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
            ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1) := by
  by_cases hN : N = 0
  · subst hN
    have hgen0 : marginalGenerator 0 lam mu = 0 := by
      ext i j; fin_cases i; fin_cases j; simp [marginalGenerator_def]
    simp [probGenFun_eq_zero_add_sum, marginalProb_def, hgen0]
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    let rhsDeriv : ℝ → ℝ := fun y ↦
      -mu * (N : ℝ) * (1 - z) * (lam + mu) * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
        charD lam mu z t y ^ N * charU lam mu z t y ^ (N - 1) * marginalProb N lam mu 0 y
    have hcont : Continuous rhsDeriv :=
      (by dsimp [charD, charU]; fun_prop : Continuous fun y ↦
        -mu * (N : ℝ) * (1 - z) * (lam + mu) * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
          charD lam mu z t y ^ N * charU lam mu z t y ^ (N - 1)).mul
        (continuous_marginalProb N lam mu 0)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ ↦ hasDerivAt_charPsi hN1 lam mu z t y) (hcont.intervalIntegrable 0 t)
    have hPsit : charPsi N lam mu z t t =
        (lam + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (lam + mu)) * z ^ N *
          probGenFun N lam mu z t := by
      dsimp [charPsi, charMode]; rw [probGenFun_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show charU lam mu z t t = z * (lam + mu) by simp [charU]; ring,
        show charD lam mu z t t = lam + mu by simp [charD]; ring, mul_pow, pow_add z N k.val,
        show (lam + mu) ^ (2 * N) = (lam + mu) ^ (N + k.val) * (lam + mu) ^ (N - k.val) by
          rw [← pow_add]; congr 1; omega]; ring
    have hPsi0 : charPsi N lam mu z t 0 =
        ((mu * (z - 1) + (z * lam + mu) * Real.exp (t * (lam + mu))) *
          (lam * (1 - z) + (z * lam + mu) * Real.exp (t * (lam + mu)))) ^ N := by
      dsimp [charPsi]; rw [Finset.sum_eq_single (0 : Fin (N + 1))]
      · dsimp [charMode, charU, charD]; rw [marginalProb_zero_eq]
        simp only [mul_zero, zero_mul, Real.exp_zero, one_mul, sub_zero, mul_one, ← mul_pow]
        congr 1; ring
      · intro k _ hk0; rw [marginalProb_zero_of_ne_zero lam mu hk0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hint_eq : ∫ y in (0 : ℝ)..t, rhsDeriv y = -mu * (N : ℝ) * (1 - z) * (lam + mu) *
        ∫ y in (0 : ℝ)..t, marginalProb N lam mu 0 y * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
          ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
          ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [rhsDeriv, charD, charU]; ring
    rw [hPsit, hPsi0, hint_eq] at hftc; linarith

/-- Explicit integral representation of $F(z, t)$ for $\lambda, \mu > 0$ and $z \ne 0$. -/
theorem probGenFun_eq_integral {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {z : ℝ} (hz : z ≠ 0) (t : ℝ) :
    probGenFun N lam mu z t =
      (((mu * (z - 1) + (z * lam + mu) * Real.exp (t * (lam + mu))) *
          (lam * (1 - z) + (z * lam + mu) * Real.exp (t * (lam + mu)))) /
        ((lam + mu) ^ 2 * Real.exp (2 * t * (lam + mu)) * z)) ^ N -
      (mu * (N : ℝ) * (1 - z)) / (z ^ N * (lam + mu) ^ (2 * N - 1)) *
        ∫ y in (0 : ℝ)..t,
          marginalProb N lam mu 0 y * Real.exp (-2 * (N : ℝ) * (t - y) * (lam + mu)) *
            ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
            ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1) := by
  have hcne : lam + mu ≠ 0 := (add_pos hlam hmu).ne'
  have hzne : z ^ N ≠ 0 := pow_ne_zero N hz
  have hden_ne : (lam + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (lam + mu)) * z ^ N ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero (2 * N) hcne) (Real.exp_ne_zero _)) hzne
  have hpow_den : ((lam + mu) ^ 2 * Real.exp (2 * t * (lam + mu)) * z) ^ N =
      (lam + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (lam + mu)) * z ^ N := by
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.exp_nat_mul]; congr 2; rw [Real.exp_eq_exp]; ring
  have hNpow : (N : ℝ) * (lam + mu) ^ (2 * N) =
      (N : ℝ) * ((lam + mu) ^ (2 * N - 1) * (lam + mu)) := by
    by_cases hN0 : N = 0; · simp [hN0]
    · rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  apply mul_left_cancel₀ hden_ne
  rw [probGenFun_char_identity N lam mu z t, div_pow, hpow_den,
    mul_sub ((lam + mu) ^ (2 * N) * Real.exp (2 * (N : ℝ) * t * (lam + mu)) * z ^ N),
    mul_div_cancel₀ _ hden_ne]; congr 1
  set I₁ := ∫ y in (0 : ℝ)..t,
    marginalProb N lam mu 0 y * Real.exp (-2 * (N : ℝ) * (t - y) * (lam + mu)) *
      ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
      ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1)
  rw [← show Real.exp (2 * (N : ℝ) * t * (lam + mu)) * I₁ =
      ∫ y in (0 : ℝ)..t, marginalProb N lam mu 0 y * Real.exp (2 * (N : ℝ) * y * (lam + mu)) *
        ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
        ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1) by
    dsimp [I₁]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp : Real.exp (2 * (N : ℝ) * t * (lam + mu)) *
        Real.exp (-2 * (N : ℝ) * (t - y) * (lam + mu)) =
        Real.exp (2 * (N : ℝ) * y * (lam + mu)) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination marginalProb N lam mu 0 y *
      ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
      ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1) * hexp]
  calc mu * (N : ℝ) * (1 - z) * (lam + mu) * (Real.exp (2 * (N : ℝ) * t * (lam + mu)) * I₁)
      = mu * ((N : ℝ) * ((lam + mu) ^ (2 * N - 1) * (lam + mu))) * (1 - z) /
          (lam + mu) ^ (2 * N - 1) * (Real.exp (2 * (N : ℝ) * t * (lam + mu)) * I₁) := by
        field_simp [pow_ne_zero (2 * N - 1) hcne]
    _ = _ := by rw [← hNpow]; field_simp [hzne, pow_ne_zero (2 * N - 1) hcne]

/-- Specialization of `probGenFun_eq_integral` to $z \in (0, 1]$ and $t \in \mathbb{R}$. -/
theorem probGenFun_eq_integral_mem_Ioc {N : ℕ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    {z : ℝ} (hz : z ∈ Set.Ioc 0 1) (t : ℝ) :
    probGenFun N lam mu z t =
      (((mu * (z - 1) + (z * lam + mu) * Real.exp (t * (lam + mu))) *
          (lam * (1 - z) + (z * lam + mu) * Real.exp (t * (lam + mu)))) /
        ((lam + mu) ^ 2 * Real.exp (2 * t * (lam + mu)) * z)) ^ N -
      (mu * (N : ℝ) * (1 - z)) / (z ^ N * (lam + mu) ^ (2 * N - 1)) *
        ∫ y in (0 : ℝ)..t,
          marginalProb N lam mu 0 y * Real.exp (-2 * (N : ℝ) * (t - y) * (lam + mu)) *
            ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) - lam * (z - 1)) ^ N *
            ((z * lam + mu) * Real.exp ((t - y) * (lam + mu)) + mu * (z - 1)) ^ (N - 1) :=
  probGenFun_eq_integral hlam hmu hz.1.ne' t

end CharacteristicSolution

section LaplaceEmptyProb

open Polynomial

/-- Laplace transform $H(\eta) = \int_0^\infty e^{-\eta t} p(0, t)\,dt$ of $p(0, t)$. -/
def laplaceEmptyProb (N : ℕ) (lam mu η : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * marginalProb N lam mu 0 t

/-- Definitional expansion of `laplaceEmptyProb`. -/
theorem laplaceEmptyProb_def (N : ℕ) (lam mu η : ℝ) :
    laplaceEmptyProb N lam mu η =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * marginalProb N lam mu 0 t := by rfl

private lemma hasDerivAt_const_mul_exp (a t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (a * u)) (a * Real.exp (a * t)) t := by
  have h : HasDerivAt (fun u ↦ a * u) (a * 1) t := (hasDerivAt_id' t).const_mul a
  rw [mul_one] at h; exact h.exp.congr_deriv (mul_comm _ _)

private lemma tendsto_zero_of_abs_le_exp {g : ℝ → ℝ} (C : ℝ) {s : ℝ} (hs : 0 < s)
    (h : ∀ t ≥ 0, |g t| ≤ C * Real.exp (-s * t)) : Tendsto g atTop (𝓝 0) := by
  have hb : Tendsto (fun t ↦ C * Real.exp (-s * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Tendsto.const_mul_atTop hs tendsto_id)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by rw [← neg_zero]; exact hb.neg) hb ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using neg_le_of_abs_le (h t ht)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using le_of_abs_le (h t ht)

private lemma integrableOn_sum_Ioi {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Set.Ioi 0)) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioi 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    have h1 : IntegrableOn (f a) (Set.Ioi 0) := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) (Set.Ioi 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr_fun (fun _ _ ↦ by simp [Finset.sum_insert has]) measurableSet_Ioi

private lemma setIntegral_Ioi_pos_of_pos_at {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_int : IntegrableOn g (Set.Ioi 0)) (hg_nn : ∀ t > 0, 0 ≤ g t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (hgt₀ : 0 < g t₀) :
    0 < ∫ t in Set.Ioi (0 : ℝ), g t := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hg_cont.continuousAt.eventually (Ioi_mem_nhds (half_lt_self hgt₀)))
  let δ' := min (δ / 2) 1; have hδ' : 0 < δ' := lt_min (half_pos hδ) one_pos
  have hsub : Set.Ioc t₀ (t₀ + δ') ⊆ Set.Ioi (0 : ℝ) :=
    fun _ hx ↦ Set.mem_Ioi.mpr (by linarith [hx.1])
  have hle1 : ∫ t in Set.Ioc t₀ (t₀ + δ'), g t ≤ ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine setIntegral_mono_set hg_int ?_ hsub.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hg_nn t ht.out
  have hle2 : ∫ _ in Set.Ioc t₀ (t₀ + δ'), (g t₀ / 2) ≤ ∫ t in Set.Ioc t₀ (t₀ + δ'), g t :=
    setIntegral_mono_on (integrableOn_const (by simp)) (hg_int.mono_set hsub) measurableSet_Ioc
      fun t ht ↦ (hball (by
        rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]
        linarith [ht.2, min_le_left (δ / 2) 1])).le
  have hcpos : 0 < ∫ _ in Set.Ioc t₀ (t₀ + δ'), (g t₀ / 2) := by
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, subset_univ,
      inf_of_le_right, Real.volume_real_Ioc, add_sub_cancel_left, smul_eq_mul]; positivity
  linarith

/-- Integrability of $t \mapsto e^{-\eta t} p(0, t)$ on $(0, \infty)$. -/
theorem integrableOn_laplaceEmptyProb {N : ℕ} {lam mu η : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hη : 0 < η) :
    IntegrableOn (fun t ↦ Real.exp (-η * t) * marginalProb N lam mu 0 t) (Set.Ioi 0) :=
  (integrableOn_exp_neg_mul_mul_of_bound (continuous_marginalProb N lam mu 0).aestronglyMeasurable
    (fun _ ht ↦ by
      rw [abs_of_nonneg (marginalProb_nonneg hlam hmu 0 ht.le)]
      exact marginalProb_le_one hlam hmu 0 ht.le) hη).congr_fun
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

/-- Strict positivity $H(\eta) > 0$ for $\lambda, \mu \ge 0$ and $\eta > 0$. -/
theorem laplaceEmptyProb_pos {N : ℕ} {lam mu η : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hη : 0 < η) : 0 < laplaceEmptyProb N lam mu η :=
  setIntegral_Ioi_pos_of_pos_at
    ((by fun_prop : Continuous fun t ↦ Real.exp (-η * t)).mul (continuous_marginalProb N lam mu 0))
    (integrableOn_laplaceEmptyProb hlam hmu hη)
    (fun _ ht ↦ mul_nonneg (Real.exp_pos _).le (marginalProb_nonneg hlam hmu 0 ht.le))
    le_rfl (by simp)

/-- Volterra convolution equation for $p(0, t)$ when $1 \le N$ and $\mu \ne 0$. -/
theorem volterra_marginalProb_zero {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) {mu : ℝ} (hmu : mu ≠ 0)
    (t : ℝ) :
    ((1 - Real.exp (-t * (lam + mu))) * (mu + lam * Real.exp (-t * (lam + mu)))) ^ N =
      (N : ℝ) * (lam + mu) *
        ∫ y in (0 : ℝ)..t, marginalProb N lam mu 0 y *
          (Real.exp (-(t - y) * (lam + mu)) * (mu + lam * Real.exp (-(t - y) * (lam + mu))) *
            ((1 - Real.exp (-(t - y) * (lam + mu))) *
              (mu + lam * Real.exp (-(t - y) * (lam + mu)))) ^ (N - 1)) := by
  have hchar := probGenFun_char_identity N lam mu 0 t
  rw [zero_pow (by omega : N ≠ 0), mul_zero, zero_mul] at hchar
  simp only [zero_sub, sub_zero, zero_mul, zero_add, mul_one, mul_neg, sub_neg_eq_add] at hchar
  set c := lam + mu
  have hexp_id : ∀ u : ℝ,
      mu * Real.exp (2 * u) * ((1 - Real.exp (-u)) * (mu + lam * Real.exp (-u))) =
        (mu * Real.exp u + lam) * (-mu + mu * Real.exp u) := fun u ↦ by
    calc mu * Real.exp (2 * u) * ((1 - Real.exp (-u)) * (mu + lam * Real.exp (-u)))
        = mu * (Real.exp u - Real.exp u * Real.exp (-u)) *
            (mu * Real.exp u + lam * (Real.exp u * Real.exp (-u))) := by
          rw [show Real.exp (2 * u) = Real.exp u * Real.exp u by rw [← Real.exp_add]; congr 1; ring]
          ring
      _ = (mu * Real.exp u + lam) * (-mu + mu * Real.exp u) := by
          rw [show Real.exp u * Real.exp (-u) = 1 by rw [← Real.exp_add]; simp]; ring
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero N hmu) (Real.exp_ne_zero (2 * (N : ℝ) * t * c)))
  have hlhs : mu ^ N * Real.exp (2 * (N : ℝ) * t * c) *
      ((1 - Real.exp (-t * c)) * (mu + lam * Real.exp (-t * c))) ^ N =
      ((-mu + mu * Real.exp (t * c)) * (lam + mu * Real.exp (t * c))) ^ N := by
    rw [show Real.exp (2 * (N : ℝ) * t * c) = Real.exp (2 * (t * c)) ^ N by
      rw [← Real.exp_nat_mul]; congr 1; ring, ← mul_pow, ← mul_pow,
      show -t * c = -(t * c) by ring, hexp_id (t * c)]; congr 1; ring
  set I₁ := ∫ y in (0 : ℝ)..t, marginalProb N lam mu 0 y *
    (Real.exp (-(t - y) * c) * (mu + lam * Real.exp (-(t - y) * c)) *
      ((1 - Real.exp (-(t - y) * c)) * (mu + lam * Real.exp (-(t - y) * c))) ^ (N - 1))
  have hrhs : mu ^ N * Real.exp (2 * (N : ℝ) * t * c) * ((N : ℝ) * c * I₁) =
      mu * (N : ℝ) * c * ∫ y in (0 : ℝ)..t,
        marginalProb N lam mu 0 y * Real.exp (2 * (N : ℝ) * y * c) *
          (mu * Real.exp ((t - y) * c) + lam) ^ N *
          (mu * Real.exp ((t - y) * c) + -mu) ^ (N - 1) := by
    rw [show mu ^ N = mu * mu ^ (N - 1) by conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ'],
      show mu * mu ^ (N - 1) * Real.exp (2 * (N : ℝ) * t * c) * ((N : ℝ) * c * I₁) =
        mu * (N : ℝ) * c * (mu ^ (N - 1) * Real.exp (2 * (N : ℝ) * t * c) * I₁) by ring]
    congr 1; dsimp [I₁]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    let u := (t - y) * c
    have hsplit : Real.exp (2 * (N : ℝ) * t * c) = Real.exp (2 * (N : ℝ) * y * c) *
        (Real.exp u * Real.exp u * Real.exp (2 * u) ^ (N - 1)) := by
      rw [← Real.exp_nat_mul]; simp only [← Real.exp_add]; congr 1
      dsimp [u]; rw [show (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hN]; ring]; ring
    have heu : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
    have hf1 : Real.exp u * (mu + lam * Real.exp (-u)) = mu * Real.exp u + lam := by
      linear_combination lam * heu
    have hpowN : (mu * Real.exp u + lam) * (mu * Real.exp u + lam) ^ (N - 1) =
        (mu * Real.exp u + lam) ^ N := by rw [← pow_succ', Nat.sub_add_cancel hN]
    have hker : mu ^ (N - 1) * Real.exp (2 * u) ^ (N - 1) *
        ((1 - Real.exp (-u)) * (mu + lam * Real.exp (-u))) ^ (N - 1) =
        (mu * Real.exp u + lam) ^ (N - 1) * (mu * Real.exp u + -mu) ^ (N - 1) := by
      rw [← mul_pow, ← mul_pow, hexp_id u, mul_pow]; congr 2; ring
    rw [show -(t - y) * c = -u by dsimp [u]; ring, hsplit]
    calc mu ^ (N - 1) * (Real.exp (2 * (N : ℝ) * y * c) *
          (Real.exp u * Real.exp u * Real.exp (2 * u) ^ (N - 1))) *
          (marginalProb N lam mu 0 y * (Real.exp (-u) * (mu + lam * Real.exp (-u)) *
            ((1 - Real.exp (-u)) * (mu + lam * Real.exp (-u))) ^ (N - 1)))
        = marginalProb N lam mu 0 y * Real.exp (2 * (N : ℝ) * y * c) *
            (Real.exp u * Real.exp (-u)) * (Real.exp u * (mu + lam * Real.exp (-u))) *
            (mu ^ (N - 1) * Real.exp (2 * u) ^ (N - 1) *
              ((1 - Real.exp (-u)) * (mu + lam * Real.exp (-u))) ^ (N - 1)) := by ring
      _ = _ := by
          rw [heu, hf1, hker]
          linear_combination marginalProb N lam mu 0 y * Real.exp (2 * (N : ℝ) * y * c) *
            (mu * Real.exp u + -mu) ^ (N - 1) * hpowN
  rw [hlhs, hrhs, sub_eq_zero.mp hchar.symm]

private lemma abs_one_sub_exp_pow_le_one {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) (m : ℕ) :
    |(1 - Real.exp (-c * t)) ^ m| ≤ 1 := by
  rw [abs_pow]; have h1 : Real.exp (-c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact pow_le_one₀ (abs_nonneg _)
    (by rw [abs_of_nonneg (by linarith)]; linarith [Real.exp_pos (-c * t)])

private lemma integrableOn_exp_neg_mul_one_sub_exp_pow {s c : ℝ} (hs : 0 < s) (hc : 0 < c) (m : ℕ) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * (1 - Real.exp (-c * t)) ^ m) (Set.Ioi 0) :=
  (integrableOn_exp_neg_mul_mul_of_bound (by fun_prop : Continuous _).aestronglyMeasurable
    (fun _ ht ↦ abs_one_sub_exp_pow_le_one hc.le ht.le m) hs).congr_fun
    (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi

/-- Beta-type Laplace integral identity: for $s, c > 0$ and $m \in \mathbb{N}$,
$\int_0^\infty e^{-s t} (1 - e^{-c t})^m \, dt = \frac{m!}{c \, (s / c)_{m + 1}}$. -/
theorem integral_exp_neg_mul_one_sub_exp_pow (m : ℕ) {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (1 - Real.exp (-c * t)) ^ m =
      (m.factorial : ℝ) / (c * (ascPochhammer ℝ (m + 1)).eval (s / c)) := by
  induction m generalizing s with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add,
      ascPochhammer_one, eval_X]
    simpa [neg_mul, mul_div_cancel₀ _ hc.ne'] using integral_exp_neg_mul_Ioi hs
  | succ m ih =>
    let g : ℝ → ℝ := fun t ↦ -(1 / s) * Real.exp (-s * t) * (1 - Real.exp (-c * t)) ^ (m + 1)
    let g' : ℝ → ℝ := fun t ↦ Real.exp (-s * t) * (1 - Real.exp (-c * t)) ^ (m + 1) -
      ((m + 1 : ℝ) * c / s) * (Real.exp (-(s + c) * t) * (1 - Real.exp (-c * t)) ^ m)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
      have hd1 : HasDerivAt (fun u ↦ -(1 / s) * Real.exp (-s * u)) (Real.exp (-s * t)) t :=
        ((hasDerivAt_const_mul_exp (-s) t).const_mul (-(1 / s))).congr_deriv
          (by field_simp [hs.ne'])
      have hsub : HasDerivAt (fun u ↦ 1 - Real.exp (-c * u)) (c * Real.exp (-c * t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_const_mul_exp (-c) t)).congr_deriv (by ring)
      refine (hd1.fun_mul (hsub.fun_pow (m + 1))).congr_deriv ?_; dsimp [g']
      rw [show Real.exp (-(s + c) * t) = Real.exp (-s * t) * Real.exp (-c * t) by
        rw [← Real.exp_add]; congr 1; ring]; push_cast; ring
    have hgtend : Tendsto g atTop (𝓝 0) := tendsto_zero_of_abs_le_exp (1 / s) hs fun t ht ↦ by
      dsimp [g]; rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hs),
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (abs_one_sub_exp_pow_le_one hc.le ht (m + 1))
    have hint1 := integrableOn_exp_neg_mul_one_sub_exp_pow hs hc (m + 1)
    have hint2 := (integrableOn_exp_neg_mul_one_sub_exp_pow (by positivity : 0 < s + c) hc m
      ).const_mul ((m + 1 : ℝ) * c / s)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) hgtend
    rw [show g 0 = 0 by simp [g], sub_zero, show ∫ t in Set.Ioi (0 : ℝ), g' t =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-s * t) * (1 - Real.exp (-c * t)) ^ (m + 1)) -
        ((m + 1 : ℝ) * c / s) * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(s + c) * t) * (1 - Real.exp (-c * t)) ^ m by
      dsimp [g']; rw [integral_sub hint1 hint2, integral_const_mul]] at hftc
    rw [sub_eq_zero.mp hftc, ih (by positivity : 0 < s + c),
      show (ascPochhammer ℝ (m + 1 + 1)).eval (s / c) =
        (s / c) * (ascPochhammer ℝ (m + 1)).eval ((s + c) / c) by
        rw [show (s + c) / c = s / c + 1 by field_simp [hc.ne'],
          ascPochhammer_eval_succ, ← ascPochhammer_succ_eval],
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hp1 : 0 < (ascPochhammer ℝ (m + 1)).eval ((s + c) / c) :=
      ascPochhammer_pos _ _ (by positivity)
    field_simp [hs.ne', hc.ne', hp1.ne']

private lemma ascPochhammer_eval_mul_shift (a : ℝ) (k n : ℕ) :
    (ascPochhammer ℝ k).eval a * (ascPochhammer ℝ n).eval (a + (k : ℝ)) =
      (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ k).eval (a + (n : ℝ)) := by
  have h1 := congr_arg (fun p : Polynomial ℝ ↦ p.eval a) (ascPochhammer_mul (S := ℝ) k n)
  have h2 := congr_arg (fun p : Polynomial ℝ ↦ p.eval a) (ascPochhammer_mul (S := ℝ) n k)
  simp only [eval_mul, eval_comp, eval_add, eval_X, eval_natCast] at h1 h2
  rw [add_comm k n] at h1; exact h1.trans h2.symm

private def laplaceEhrenfestKernel (n : ℕ) (lam mu ρ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ρ * t) *
    ((1 - Real.exp (-t * (lam + mu))) * (mu + lam * Real.exp (-t * (lam + mu)))) ^ n

private lemma ehrenfestKernel_expand (n : ℕ) {lam mu : ℝ} (hmu : mu ≠ 0) (ρ t : ℝ) :
    Real.exp (-ρ * t) *
        ((1 - Real.exp (-t * (lam + mu))) * (mu + lam * Real.exp (-t * (lam + mu)))) ^ n =
      ∑ k ∈ Finset.range (n + 1), mu ^ n * (n.choose k : ℝ) * (lam / mu) ^ k *
        (Real.exp (-(ρ + (k : ℝ) * (lam + mu)) * t) * (1 - Real.exp (-(lam + mu) * t)) ^ n) := by
  set c := lam + mu
  rw [mul_pow, show mu + lam * Real.exp (-t * c) = mu * ((lam / mu) * Real.exp (-t * c) + 1) by
    field_simp [hmu]; ring, mul_pow, add_pow]
  simp only [one_pow, mul_one, mul_pow, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexpk : Real.exp (-ρ * t) * Real.exp (-t * c) ^ k = Real.exp (-(ρ + (k : ℝ) * c) * t) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [show -c * t = -t * c by ring]
  linear_combination mu ^ n * (n.choose k : ℝ) * (lam / mu) ^ k *
    (1 - Real.exp (-t * c)) ^ n * hexpk

private lemma integrableOn_ehrenfestKernel (n : ℕ) {lam mu ρ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hρ : 0 < ρ) :
    IntegrableOn (fun t ↦ Real.exp (-ρ * t) *
      ((1 - Real.exp (-t * (lam + mu))) * (mu + lam * Real.exp (-t * (lam + mu)))) ^ n)
      (Set.Ioi 0) :=
  (integrableOn_sum_Ioi (Finset.range (n + 1)) fun k _ ↦
    (integrableOn_exp_neg_mul_one_sub_exp_pow (by positivity) (add_pos hlam hmu) n).const_mul
      (mu ^ n * (n.choose k : ℝ) * (lam / mu) ^ k)).congr_fun
    (fun t _ ↦ (ehrenfestKernel_expand n hmu.ne' ρ t).symm) measurableSet_Ioi

private lemma laplaceEhrenfestKernel_eq_sum (n : ℕ) {lam mu ρ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hρ : 0 < ρ) :
    laplaceEhrenfestKernel n lam mu ρ =
      ∑ k ∈ Finset.range (n + 1), mu ^ n * (n.choose k : ℝ) * (lam / mu) ^ k *
        ((n.factorial : ℝ) / ((lam + mu) *
          (ascPochhammer ℝ (n + 1)).eval ((ρ + (k : ℝ) * (lam + mu)) / (lam + mu)))) := by
  have hc : 0 < lam + mu := add_pos hlam hmu
  rw [laplaceEhrenfestKernel]; simp_rw [ehrenfestKernel_expand n hmu.ne' ρ]
  rw [integral_finsetSum _ fun k _ ↦
    (integrableOn_exp_neg_mul_one_sub_exp_pow (by positivity) hc n).const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_const_mul, integral_exp_neg_mul_one_sub_exp_pow n (by positivity) hc]

private lemma laplaceEhrenfestKernel_pos (n : ℕ) {lam mu ρ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hρ : 0 < ρ) :
    0 < laplaceEhrenfestKernel n lam mu ρ := by
  have hc : 0 < lam + mu := add_pos hlam hmu
  rw [laplaceEhrenfestKernel_eq_sum n hlam hmu hρ]
  refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
  · have hp := ascPochhammer_pos (n + 1) ((ρ + (k : ℝ) * (lam + mu)) / (lam + mu)) (by positivity)
    positivity
  · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.cast_zero, zero_mul,
      add_zero]
    have hp := ascPochhammer_pos (n + 1) (ρ / (lam + mu)) (by positivity)
    exact mul_pos (pow_pos hmu n) (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (mul_pos hc hp))

/-- Laplace transform of the $n$-th power of the Ehrenfest kernel factor. -/
theorem integral_exp_neg_mul_ehrenfestKernel_pow (n : ℕ) {lam mu ρ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hρ : 0 < ρ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-ρ * t) *
        ((1 - Real.exp (-t * (lam + mu))) * (mu + lam * Real.exp (-t * (lam + mu)))) ^ n =
      mu ^ n * ((n.factorial : ℝ) /
          ((lam + mu) * (ascPochhammer ℝ (n + 1)).eval (ρ / (lam + mu)))) *
        ordinaryHypergeometric (-(n : ℝ)) (ρ / (lam + mu))
          ((n : ℝ) + 1 + ρ / (lam + mu)) (-lam / mu) := by
  change laplaceEhrenfestKernel n lam mu ρ = _
  rw [laplaceEhrenfestKernel_eq_sum n hlam hmu hρ,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose, Finset.mul_sum]
  set c := lam + mu; have hc : 0 < c := add_pos hlam hmu
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (ρ + (k : ℝ) * c) / c = ρ / c + (k : ℝ) by field_simp [hc.ne']]
  have hp1 : 0 < (ascPochhammer ℝ (n + 1)).eval (ρ / c + (k : ℝ)) :=
    ascPochhammer_pos _ _ (by positivity)
  have hp2 : 0 < (ascPochhammer ℝ (n + 1)).eval (ρ / c) := ascPochhammer_pos _ _ (by positivity)
  have hp3 : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) + 1 + ρ / c) :=
    ascPochhammer_pos _ _ (by positivity)
  have hpoch := ascPochhammer_eval_mul_shift (ρ / c) k (n + 1)
  rw [show ρ / c + ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 + ρ / c by push_cast; ring] at hpoch
  have hdiv : 1 / (ascPochhammer ℝ (n + 1)).eval (ρ / c + (k : ℝ)) =
      (1 / (ascPochhammer ℝ (n + 1)).eval (ρ / c)) *
        ((ascPochhammer ℝ k).eval (ρ / c) / (ascPochhammer ℝ k).eval ((n : ℝ) + 1 + ρ / c)) := by
    rw [div_mul_div_comm, one_mul, div_eq_div_iff hp1.ne' (mul_ne_zero hp2.ne' hp3.ne')]
    linarith [hpoch]
  have hpow : (-1 : ℝ) ^ k * (-lam / mu) ^ k = (lam / mu) ^ k := by rw [← mul_pow]; congr 1; ring
  calc mu ^ n * (n.choose k : ℝ) * (lam / mu) ^ k *
        ((n.factorial : ℝ) / (c * (ascPochhammer ℝ (n + 1)).eval (ρ / c + (k : ℝ))))
      = mu ^ n * ((n.factorial : ℝ) / c) * (1 / (ascPochhammer ℝ (n + 1)).eval (ρ / c + (k : ℝ))) *
          ((n.choose k : ℝ) * (lam / mu) ^ k) := by ring
    _ = _ := by rw [hdiv, ← hpow]; ring

private lemma integrableOn_volterra_exp {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y ≥ 0, |f y| ≤ 1) {η r : ℝ} (hη : 0 < η) (hr : 0 < r) :
    IntegrableOn (fun t ↦ Real.exp (-η * t) *
      ∫ y in (0 : ℝ)..t, f y * Real.exp (-r * (t - y))) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * (∫ y in (0 : ℝ)..t, f y * Real.exp (-r * (t - y))) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * f t) * (1 / (η + r)) := by
  let F : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..t, f y * Real.exp (r * y)
  have hcont_fy : Continuous fun y ↦ f y * Real.exp (r * y) := hf_cont.mul (by fun_prop)
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t * Real.exp (r * t)) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hcont_fy.intervalIntegrable 0 t)
      (hcont_fy.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_fy.continuousAt
  have hF_cont : Continuous F := Differentiable.continuous fun s ↦ (hF_deriv s).differentiableAt
  have hconv_eq : ∀ t : ℝ,
      (∫ y in (0 : ℝ)..t, f y * Real.exp (-r * (t - y))) = Real.exp (-r * t) * F t := fun t ↦ by
    dsimp [F]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    have hexp : Real.exp (-r * t) * Real.exp (r * y) = Real.exp (-r * (t - y)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination f y * hexp.symm
  have hF_bound : ∀ t ≥ 0, |Real.exp (-r * t) * F t| ≤ 1 / r := fun t ht ↦ by
    rw [← hconv_eq t, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
      (f := fun y ↦ f y * Real.exp (-r * (t - y))) (g := fun y ↦ Real.exp (-r * (t - y))) ht
      (Filter.Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        simpa using mul_le_mul_of_nonneg_right (hf_bdd y hy.1.le) (Real.exp_pos _).le)
      ((by fun_prop : Continuous fun y ↦ Real.exp (-r * (t - y))).intervalIntegrable 0 t)
    have hexp_int : (∫ y in (0 : ℝ)..t, Real.exp (-r * (t - y))) = (1 - Real.exp (-r * t)) / r := by
      have hd : ∀ y ∈ Set.uIcc (0 : ℝ) t, HasDerivAt
          (fun u ↦ (1 / r) * Real.exp (-r * (t - u))) (Real.exp (-r * (t - y))) y := fun y _ ↦ by
        have hl : HasDerivAt (fun u ↦ -r * (t - u)) r y :=
          (((hasDerivAt_const y t).sub (hasDerivAt_id' y)).const_mul (-r)).congr_deriv (by ring)
        exact (hl.exp.const_mul (1 / r)).congr_deriv (by field_simp [hr.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable 0 t)]
      simp only [sub_self, sub_zero, mul_zero, Real.exp_zero, mul_one]; ring
    exact hnorm.trans (hexp_int.le.trans
      (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-r * t)]) hr.le))
  have hint1 : IntegrableOn (fun t ↦ Real.exp (-η * t) * (Real.exp (-r * t) * F t)) (Set.Ioi 0) :=
    (integrableOn_exp_neg_mul_mul_of_bound (f := fun t ↦ Real.exp (-r * t) * F t)
      (by fun_prop : Continuous fun t ↦ Real.exp (-r * t) * F t).aestronglyMeasurable
      (fun t ht ↦ hF_bound t ht.le) hη).congr_fun
      (fun t _ ↦ by dsimp; rw [← neg_mul]) measurableSet_Ioi
  refine ⟨hint1.congr_fun (fun t _ ↦ by rw [hconv_eq t]) measurableSet_Ioi, ?_⟩
  let G : ℝ → ℝ := fun t ↦ -(1 / (η + r)) * Real.exp (-(η + r) * t) * F t
  let G' : ℝ → ℝ := fun t ↦
    Real.exp (-η * t) * (Real.exp (-r * t) * F t) - (1 / (η + r)) * (Real.exp (-η * t) * f t)
  have hG_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt G (G' t) t := fun t _ ↦ by
    have hd1 : HasDerivAt (fun u ↦ -(1 / (η + r)) * Real.exp (-(η + r) * u))
        (Real.exp (-(η + r) * t)) t :=
      ((hasDerivAt_const_mul_exp (-(η + r)) t).const_mul (-(1 / (η + r)))).congr_deriv
        (by field_simp [(by positivity : η + r ≠ 0)])
    refine (hd1.fun_mul (hF_deriv t)).congr_deriv ?_; dsimp [G']
    have hexp2 : Real.exp (-r * t) * Real.exp (r * t) = 1 := by rw [← Real.exp_add]; simp
    rw [show Real.exp (-(η + r) * t) = Real.exp (-η * t) * Real.exp (-r * t) by
      rw [← Real.exp_add]; congr 1; ring]
    linear_combination -(1 / (η + r)) * Real.exp (-η * t) * f t * hexp2
  have hG_tendsto : Tendsto G atTop (𝓝 0) :=
    tendsto_zero_of_abs_le_exp (1 / ((η + r) * r)) hη fun t ht ↦ by
      rw [show G t = -(1 / (η + r)) * Real.exp (-η * t) * (Real.exp (-r * t) * F t) by
        dsimp [G]; rw [show -(η + r) * t = -η * t + -r * t by ring, Real.exp_add]; ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / (η + r)),
        abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (hF_bound t ht) (by positivity)).trans_eq
        (by field_simp [(by positivity : η + r ≠ 0), hr.ne'])
  have hint2 : IntegrableOn (fun t ↦ (1 / (η + r)) * (Real.exp (-η * t) * f t)) (Set.Ioi 0) :=
    ((integrableOn_exp_neg_mul_mul_of_bound hf_cont.aestronglyMeasurable
      (fun t ht ↦ hf_bdd t ht.le) hη).congr_fun
      (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi).const_mul _
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hG_deriv (hint1.sub hint2) hG_tendsto
  rw [show G 0 = 0 by simp [G, F], sub_zero, show ∫ t in Set.Ioi (0 : ℝ), G' t =
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * (Real.exp (-r * t) * F t)) -
      (1 / (η + r)) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * f t by
    dsimp [G']; rw [integral_sub hint1 hint2, integral_const_mul]] at hftc
  simp_rw [hconv_eq]; linarith [sub_eq_zero.mp hftc]

private lemma laplace_volterra_exp_poly {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_bdd : ∀ y ≥ 0, |f y| ≤ 1) {η ρ₀ c : ℝ} (hη : 0 < η) (hρ₀ : 0 < ρ₀) (hc : 0 ≤ c)
    (P : Polynomial ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) *
        (∫ y in (0 : ℝ)..t, f y * (Real.exp (-ρ₀ * (t - y)) * P.eval (Real.exp (-c * (t - y))))) =
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-η * t) * f t) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(η + ρ₀) * u) * P.eval (Real.exp (-c * u)) := by
  have hP_eval : ∀ u : ℝ, Real.exp (-ρ₀ * u) * P.eval (Real.exp (-c * u)) =
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * Real.exp (-(ρ₀ + (m : ℝ) * c) * u) :=
    fun u ↦ by
      rw [P.eval_eq_sum_range, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hexp : Real.exp (-ρ₀ * u) * Real.exp (-c * u) ^ m =
          Real.exp (-(ρ₀ + (m : ℝ) * c) * u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      linear_combination P.coeff m * hexp
  have hinterior : ∀ t : ℝ, Real.exp (-η * t) *
        (∫ y in (0 : ℝ)..t, f y * (Real.exp (-ρ₀ * (t - y)) * P.eval (Real.exp (-c * (t - y))))) =
      ∑ m ∈ Finset.range (P.natDegree + 1), P.coeff m * (Real.exp (-η * t) *
        ∫ y in (0 : ℝ)..t, f y * Real.exp (-(ρ₀ + (m : ℝ) * c) * (t - y))) := fun t ↦ by
    have hcongr_int : (∫ y in (0 : ℝ)..t,
          f y * (Real.exp (-ρ₀ * (t - y)) * P.eval (Real.exp (-c * (t - y))))) =
        ∫ y in (0 : ℝ)..t, ∑ m ∈ Finset.range (P.natDegree + 1),
          P.coeff m * (f y * Real.exp (-(ρ₀ + (m : ℝ) * c) * (t - y))) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [hP_eval (t - y), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr_int,
      intervalIntegral.integral_finsetSum fun m _ ↦ (by fun_prop : Continuous fun y ↦
        P.coeff m * (f y * Real.exp (-(ρ₀ + (m : ℝ) * c) * (t - y)))).intervalIntegrable 0 t,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  have hrhs_eval : ∀ u : ℝ, Real.exp (-(η + ρ₀) * u) * P.eval (Real.exp (-c * u)) =
      ∑ m ∈ Finset.range (P.natDegree + 1),
        P.coeff m * Real.exp (-(η + (ρ₀ + (m : ℝ) * c)) * u) := fun u ↦ by
    rw [show Real.exp (-(η + ρ₀) * u) = Real.exp (-η * u) * Real.exp (-ρ₀ * u) by
      rw [← Real.exp_add]; congr 1; ring, mul_assoc, hP_eval u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hexp : Real.exp (-η * u) * Real.exp (-(ρ₀ + (m : ℝ) * c) * u) =
        Real.exp (-(η + (ρ₀ + (m : ℝ) * c)) * u) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination P.coeff m * hexp
  simp_rw [hinterior, hrhs_eval]
  rw [integral_finsetSum _ fun m _ ↦
      (integrableOn_volterra_exp hf_cont hf_bdd hη (by positivity)).1.const_mul _,
    integral_finsetSum _ fun m _ ↦ by
      have hpos : 0 < η + (ρ₀ + (m : ℝ) * c) := by positivity
      exact ((integrableOn_exp_neg_mul_Ioi hpos).congr_fun
        (fun _ _ ↦ by rw [neg_mul]) measurableSet_Ioi).const_mul _,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul, (integrableOn_volterra_exp hf_cont hf_bdd hη (by positivity)).2,
    integral_const_mul]
  have hint_exp := integral_exp_neg_mul_Ioi (by positivity : 0 < η + (ρ₀ + (m : ℝ) * c))
  simp only [neg_mul] at hint_exp ⊢; rw [hint_exp]; ring

private lemma laplace_volterra_identity {N : ℕ} (hN : 1 ≤ N) {lam mu η : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hη : 0 < η) :
    laplaceEhrenfestKernel N lam mu η =
      (N : ℝ) * (lam + mu) * laplaceEmptyProb N lam mu η *
        (mu * laplaceEhrenfestKernel (N - 1) lam mu (η + (lam + mu)) +
          lam * laplaceEhrenfestKernel (N - 1) lam mu (η + 2 * (lam + mu))) ∧
    0 < mu * laplaceEhrenfestKernel (N - 1) lam mu (η + (lam + mu)) +
      lam * laplaceEhrenfestKernel (N - 1) lam mu (η + 2 * (lam + mu)) := by
  have hc : 0 < lam + mu := add_pos hlam hmu
  let m := N - 1; let P : Polynomial ℝ := (C mu + C lam * X) * ((1 - X) * (C mu + C lam * X)) ^ m
  have hvolt : ∀ t : ℝ, Real.exp (-η * t) * ((1 - Real.exp (-t * (lam + mu))) *
        (mu + lam * Real.exp (-t * (lam + mu)))) ^ N =
      (N : ℝ) * (lam + mu) * (Real.exp (-η * t) * ∫ y in (0 : ℝ)..t,
        marginalProb N lam mu 0 y * (Real.exp (-(lam + mu) * (t - y)) *
          P.eval (Real.exp (-(lam + mu) * (t - y))))) := fun t ↦ by
    have hint_P : (∫ y in (0 : ℝ)..t, marginalProb N lam mu 0 y *
          (Real.exp (-(t - y) * (lam + mu)) * (mu + lam * Real.exp (-(t - y) * (lam + mu))) *
            ((1 - Real.exp (-(t - y) * (lam + mu))) *
              (mu + lam * Real.exp (-(t - y) * (lam + mu)))) ^ (N - 1))) =
        ∫ y in (0 : ℝ)..t, marginalProb N lam mu 0 y *
          (Real.exp (-(lam + mu) * (t - y)) * P.eval (Real.exp (-(lam + mu) * (t - y)))) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        dsimp [P, m]; simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_sub, eval_one]
        rw [show -(lam + mu) * (t - y) = -(t - y) * (lam + mu) by ring]; ring
    rw [volterra_marginalProb_zero hN lam hmu.ne' t, hint_P]; ring
  have hlhs := congr_arg (fun g : ℝ → ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), g t) (_root_.funext hvolt)
  rw [integral_const_mul, laplace_volterra_exp_poly (continuous_marginalProb N lam mu 0)
    (fun y hy ↦ by
      rw [abs_of_nonneg (marginalProb_nonneg hlam.le hmu.le 0 hy)]
      exact marginalProb_le_one hlam.le hmu.le 0 hy) hη hc hc.le P, ← laplaceEmptyProb_def] at hlhs
  have hrhs_split : (∫ u in Set.Ioi (0 : ℝ),
        Real.exp (-(η + (lam + mu)) * u) * P.eval (Real.exp (-(lam + mu) * u))) =
      mu * laplaceEhrenfestKernel m lam mu (η + (lam + mu)) +
        lam * laplaceEhrenfestKernel m lam mu (η + 2 * (lam + mu)) := by
    have hsplit : ∀ u : ℝ,
        Real.exp (-(η + (lam + mu)) * u) * P.eval (Real.exp (-(lam + mu) * u)) =
          mu * (Real.exp (-(η + (lam + mu)) * u) *
              ((1 - Real.exp (-u * (lam + mu))) * (mu + lam * Real.exp (-u * (lam + mu)))) ^ m) +
            lam * (Real.exp (-(η + 2 * (lam + mu)) * u) *
              ((1 - Real.exp (-u * (lam + mu))) * (mu + lam * Real.exp (-u * (lam + mu)))) ^ m) :=
      fun u ↦ by
        dsimp [P]; simp only [eval_mul, eval_add, eval_C, eval_X, eval_pow, eval_sub, eval_one]
        rw [show -(lam + mu) * u = -u * (lam + mu) by ring,
          show Real.exp (-(η + 2 * (lam + mu)) * u) =
            Real.exp (-(η + (lam + mu)) * u) * Real.exp (-u * (lam + mu))
            by rw [← Real.exp_add]; congr 1; ring]; ring
    simp_rw [hsplit]
    rw [integral_add ((integrableOn_ehrenfestKernel m hlam hmu (by positivity)).const_mul mu)
      ((integrableOn_ehrenfestKernel m hlam hmu (by positivity)).const_mul lam),
      integral_const_mul, integral_const_mul]; rfl
  rw [hrhs_split] at hlhs
  refine ⟨by rw [laplaceEhrenfestKernel]; dsimp only [m] at hlhs; linarith [hlhs],
    add_pos (mul_pos hmu (laplaceEhrenfestKernel_pos _ hlam hmu (by positivity)))
      (mul_pos hlam (laplaceEhrenfestKernel_pos _ hlam hmu (by positivity)))⟩

/-- Gauss hypergeometric closed form for $H(\eta)$ when $1 \le N$ and $\lambda, \mu, \eta > 0$. -/
theorem laplaceEmptyProb_eq_hypergeometric {N : ℕ} (hN : 1 ≤ N) {lam mu η : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hη : 0 < η) :
    laplaceEmptyProb N lam mu η =
      (mu * ordinaryHypergeometric (-(N : ℝ)) (η / (lam + mu))
          (1 + (N : ℝ) + η / (lam + mu)) (-lam / mu)) /
        (η * mu * ordinaryHypergeometric (1 - (N : ℝ)) (1 + η / (lam + mu))
            (1 + (N : ℝ) + η / (lam + mu)) (-lam / mu) +
          (η * lam * (η + lam + mu) / ((lam + mu) * ((N : ℝ) + 1) + η)) *
            ordinaryHypergeometric (1 - (N : ℝ)) (2 + η / (lam + mu))
              (2 + (N : ℝ) + η / (lam + mu)) (-lam / mu)) := by
  let m := N - 1; have hmN : m + 1 = N := Nat.sub_add_cancel hN
  obtain ⟨hlhs_int, hsum_pos⟩ := laplace_volterra_identity hN hlam hmu hη
  dsimp only [laplaceEhrenfestKernel] at hlhs_int hsum_pos
  rw [show N - 1 = m from rfl, integral_exp_neg_mul_ehrenfestKernel_pow N hlam hmu hη,
    integral_exp_neg_mul_ehrenfestKernel_pow m hlam hmu (by positivity : 0 < η + (lam + mu)),
    integral_exp_neg_mul_ehrenfestKernel_pow m hlam hmu (by positivity : 0 < η + 2 * (lam + mu))]
    at hlhs_int
  rw [show N - 1 = m from rfl,
    integral_exp_neg_mul_ehrenfestKernel_pow m hlam hmu (by positivity : 0 < η + (lam + mu)),
    integral_exp_neg_mul_ehrenfestKernel_pow m hlam hmu (by positivity : 0 < η + 2 * (lam + mu))]
    at hsum_pos
  set c := lam + mu; have hc : 0 < c := add_pos hlam hmu
  set a := η / c; have hm_cast : (m : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hmN
  rw [hmN, show (η + c) / c = 1 + a by dsimp [a]; field_simp [hc.ne']; ring,
    show (η + 2 * c) / c = 2 + a by dsimp [a]; field_simp [hc.ne']; ring,
    show -(m : ℝ) = 1 - (N : ℝ) by linarith,
    show (m : ℝ) + 1 + (1 + a) = 1 + (N : ℝ) + a by linarith,
    show (m : ℝ) + 1 + (2 + a) = 2 + (N : ℝ) + a by linarith] at hlhs_int hsum_pos
  rw [show (N : ℝ) + 1 + a = 1 + (N : ℝ) + a by ring] at hlhs_int
  set F0 := ordinaryHypergeometric (-(N : ℝ)) a (1 + (N : ℝ) + a) (-lam / mu)
  set F1 := ordinaryHypergeometric (1 - (N : ℝ)) (1 + a) (1 + (N : ℝ) + a) (-lam / mu)
  set F2 := ordinaryHypergeometric (1 - (N : ℝ)) (2 + a) (2 + (N : ℝ) + a) (-lam / mu)
  have hp_1a : 0 < (ascPochhammer ℝ N).eval (1 + a) :=
    ascPochhammer_pos N (1 + a) (by positivity : 0 < 1 + η / c)
  have hp_2a : 0 < (ascPochhammer ℝ N).eval (2 + a) :=
    ascPochhammer_pos N (2 + a) (by positivity : 0 < 2 + η / c)
  have hratio_2a : 1 / (ascPochhammer ℝ N).eval (2 + a) =
      (1 / (ascPochhammer ℝ N).eval (1 + a)) * ((η + lam + mu) / (c * ((N : ℝ) + 1) + η)) := by
    have hpoch_2a : (1 + a) * (ascPochhammer ℝ N).eval (2 + a) =
        (ascPochhammer ℝ N).eval (1 + a) * (1 + a + (N : ℝ)) := by
      rw [show 2 + a = (1 + a) + 1 by ring, ascPochhammer_eval_succ]
    have hden_ne : c * ((N : ℝ) + 1) + η ≠ 0 := by positivity
    have h1aN_ne : 1 + a + (N : ℝ) ≠ 0 := by dsimp [a]; positivity
    rw [show (η + lam + mu) / (c * ((N : ℝ) + 1) + η) = (1 + a) / (1 + a + (N : ℝ)) by
      dsimp [a, c]; field_simp [hc.ne', hden_ne, h1aN_ne]; ring]
    field_simp [hp_2a.ne', hp_1a.ne', h1aN_ne]; linarith [hpoch_2a]
  let pref := mu ^ m * (m.factorial : ℝ) / (c * (ascPochhammer ℝ N).eval (1 + a))
  have hpref_pos : 0 < pref :=
    div_pos (mul_pos (pow_pos hmu m) (Nat.cast_pos.mpr (Nat.factorial_pos m))) (mul_pos hc hp_1a)
  have hrhs_fac :
      mu * (mu ^ m * ((m.factorial : ℝ) / (c * (ascPochhammer ℝ N).eval (1 + a))) * F1) +
        lam * (mu ^ m * ((m.factorial : ℝ) / (c * (ascPochhammer ℝ N).eval (2 + a))) * F2) =
      (pref / η) * (η * mu * F1 + (η * lam * (η + lam + mu) / (c * ((N : ℝ) + 1) + η)) * F2) := by
    rw [div_mul_eq_div_mul_one_div (m.factorial : ℝ) c ((ascPochhammer ℝ N).eval (2 + a)),
      hratio_2a]
    dsimp [pref]; field_simp [hη.ne', hc.ne', hp_1a.ne']
  have hlhs_fac : mu ^ N * ((N.factorial : ℝ) / (c * (ascPochhammer ℝ (N + 1)).eval a)) * F0 =
      (N : ℝ) * c * (pref / η) * (mu * F0) := by
    have hpN1 : c * (ascPochhammer ℝ (N + 1)).eval a = η * (ascPochhammer ℝ N).eval (1 + a) := by
      have h := ascPochhammer_eval_succ N a; rw [← ascPochhammer_succ_eval] at h
      rw [← h, add_comm 1 a]; dsimp [a]; rw [← mul_assoc, mul_div_cancel₀ η hc.ne']
    rw [hpN1, show (N.factorial : ℝ) = (N : ℝ) * (m.factorial : ℝ) by
        conv_lhs => rw [← hmN, Nat.factorial_succ]; rw [Nat.cast_mul, hmN],
      show mu ^ N = mu ^ m * mu by conv_lhs => rw [← hmN, pow_succ]]
    dsimp [pref]; field_simp [hη.ne', hc.ne', hp_1a.ne']
  rw [hrhs_fac] at hlhs_int hsum_pos; rw [hlhs_fac] at hlhs_int
  have hD_pos := pos_of_mul_pos_right hsum_pos (div_pos hpref_pos hη).le
  have heq_main : mu * F0 = laplaceEmptyProb N lam mu η *
      (η * mu * F1 + (η * lam * (η + lam + mu) / (c * ((N : ℝ) + 1) + η)) * F2) :=
    mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N).ne'
      hc.ne') (div_pos hpref_pos hη).ne') (by linarith [hlhs_int])
  rw [heq_main, mul_div_cancel_right₀ _ hD_pos.ne']

private lemma pow_four_mu_mul_ascPochhammer_eval (m : ℕ) (mu a : ℝ) :
    (4 * mu) ^ m * (ascPochhammer ℝ m).eval a =
      ∏ r ∈ Finset.range m, (4 * mu * a + 4 * mu * (r : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ascPochhammer_succ_eval, Finset.prod_range_succ, ← ih]; ring

/-- Rational formula $H(\eta) = \frac{2 Q(\eta)}{P(\eta)}$ when $\lambda = \mu > 0$. -/
theorem laplaceEmptyProb_eq_two_mul_polyQ_div_polyP (N : ℕ) {mu η : ℝ} (hmu : 0 < mu) (hη : 0 < η) :
    laplaceEmptyProb N mu mu η = 2 * (polyQ N mu).eval η / (polyP N mu).eval η := by
  by_cases hN : N = 0
  · subst hN; rw [laplaceEmptyProb_def]
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        have hsum := sum_marginalProb_eq_one (N := 0) hmu.le hmu.le ht.out.le
        rw [show marginalProb 0 mu mu 0 t = 1 by simpa using hsum, mul_one, neg_mul],
      integral_exp_neg_mul_Ioi hη, eval_polyQ, eval_polyP]
    simp only [Finset.range_zero, Finset.prod_empty]; field_simp [hη.ne']; ring
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    let m := N - 1; have hmN : m + 1 = N := Nat.sub_add_cancel hN1
    have h4mu : 0 < 4 * mu := by positivity
    have hL_symm : ∀ (n : ℕ) {ρ : ℝ}, 0 < ρ → laplaceEhrenfestKernel n mu mu ρ =
        mu ^ n * ((n.factorial : ℝ) / (4 * mu * (ascPochhammer ℝ (n + 1)).eval (ρ / (4 * mu)))) :=
      fun n ρ hρ ↦ by
        dsimp [laplaceEhrenfestKernel]
        simp_rw [show ∀ t : ℝ, Real.exp (-ρ * t) *
            ((1 - Real.exp (-t * (mu + mu))) * (mu + mu * Real.exp (-t * (mu + mu)))) ^ n =
            mu ^ n * (Real.exp (-ρ * t) * (1 - Real.exp (-(4 * mu) * t)) ^ n) from fun t ↦ by
          rw [show (1 - Real.exp (-t * (mu + mu))) * (mu + mu * Real.exp (-t * (mu + mu))) =
            mu * (1 - Real.exp (-(4 * mu) * t)) by
            rw [show Real.exp (-(4 * mu) * t) =
              Real.exp (-t * (mu + mu)) * Real.exp (-t * (mu + mu))
              by rw [← Real.exp_add]; congr 1; ring]; ring, mul_pow]; ring]
        rw [integral_const_mul, integral_exp_neg_mul_one_sub_exp_pow n hρ h4mu]
    obtain ⟨hlhs, _⟩ := laplace_volterra_identity hN1 hmu hmu hη
    rw [show N - 1 = m from rfl, hL_symm N hη, hL_symm m (by positivity : 0 < η + (mu + mu)),
      hL_symm m (by positivity : 0 < η + 2 * (mu + mu)), hmN,
      show η + (mu + mu) = η + 2 * mu by ring, show η + 2 * (mu + mu) = η + 4 * mu by ring] at hlhs
    have hpQ : (4 * mu) ^ N * (ascPochhammer ℝ N).eval ((η + 2 * mu) / (4 * mu)) =
        (polyQ N mu).eval η := by
      rw [pow_four_mu_mul_ascPochhammer_eval, eval_polyQ]
      exact Finset.prod_congr rfl fun r _ ↦ by field_simp [h4mu.ne']; ring
    have hpQE : (4 * mu) ^ N * (ascPochhammer ℝ N).eval ((η + 4 * mu) / (4 * mu)) =
        (polyQEven N mu).eval η := by
      rw [pow_four_mu_mul_ascPochhammer_eval, eval_polyQEven]
      exact Finset.prod_congr rfl fun r _ ↦ by field_simp [h4mu.ne']; ring
    have h4pow : (4 * mu) ^ N ≠ 0 := by positivity
    have hd1 : 4 * mu * (ascPochhammer ℝ (N + 1)).eval (η / (4 * mu)) =
        η * (polyQEven N mu).eval η / (4 * mu) ^ N := by
      rw [show (ascPochhammer ℝ (N + 1)).eval (η / (4 * mu)) =
        (η / (4 * mu)) * (ascPochhammer ℝ N).eval ((η + 4 * mu) / (4 * mu)) by
        rw [show (η + 4 * mu) / (4 * mu) = η / (4 * mu) + 1 by field_simp [h4mu.ne'],
          ascPochhammer_eval_succ, ← ascPochhammer_succ_eval], ← hpQE]
      field_simp [h4pow, h4mu.ne']
    have hQpos : 0 < (polyQ N mu).eval η := by
      rw [eval_polyQ]; exact Finset.prod_pos fun _ _ ↦ by positivity
    have hQEpos : 0 < (polyQEven N mu).eval η := by
      rw [eval_polyQEven]; exact Finset.prod_pos fun _ _ ↦ by positivity
    rw [hd1, show 4 * mu * (ascPochhammer ℝ N).eval ((η + 2 * mu) / (4 * mu)) =
        4 * mu * (polyQ N mu).eval η / (4 * mu) ^ N by rw [← hpQ]; field_simp [h4pow],
      show 4 * mu * (ascPochhammer ℝ N).eval ((η + 4 * mu) / (4 * mu)) =
        4 * mu * (polyQEven N mu).eval η / (4 * mu) ^ N by rw [← hpQE]; field_simp [h4pow],
      show (N.factorial : ℝ) = (N : ℝ) * (m.factorial : ℝ) by
        conv_lhs => rw [← hmN, Nat.factorial_succ]; rw [Nat.cast_mul, hmN],
      show mu ^ N = mu * mu ^ m by conv_lhs => rw [← hmN, pow_succ'],
      show mu + mu = 2 * mu by ring] at hlhs
    rw [eval_polyP, ← eval_polyQ, ← eval_polyQEven]
    field_simp [hη.ne', hmu.ne', pow_ne_zero m hmu.ne', h4pow, hQpos.ne', hQEpos.ne',
      (add_pos hQpos hQEpos).ne', Nat.cast_ne_zero.mpr hN,
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)] at hlhs ⊢
    linarith [hlhs]

/-- Gamma-ratio closed form for $H(\eta)$ when $\lambda = \mu > 0$ and $\eta > 0$. -/
theorem laplaceEmptyProb_eq_gamma (N : ℕ) {mu η : ℝ} (hmu : 0 < mu) (hη : 0 < η) :
    laplaceEmptyProb N mu mu η =
      (2 / η) *
        (Real.Gamma (1 + η / (4 * mu)) * Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu))) /
        (Real.Gamma (1 + η / (4 * mu)) * Real.Gamma ((N : ℝ) + 1 / 2 + η / (4 * mu)) +
          Real.Gamma ((N : ℝ) + 1 + η / (4 * mu)) * Real.Gamma (1 / 2 + η / (4 * mu))) := by
  rw [laplaceEmptyProb_eq_two_mul_polyQ_div_polyP N hmu hη,
    (two_mul_polyQ_div_polyP_eq_gamma hmu hη).symm]

end LaplaceEmptyProb

end Papers.arxiv_2201_03977
