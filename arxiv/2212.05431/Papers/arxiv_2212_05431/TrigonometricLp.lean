/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05431.OrliczLuxemburg

import Papers.arxiv_2212_05431.TrigonometricSubsystems
import Papers.arxiv_2212_05431.BonamiKiener
import Papers.arxiv_2212_05431.TrigonometricLpOne

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypercontractive `L^p`–`L^2` Bounds for Trigonometric Subsystems

Section 3 (Corollary 3.2, Eq. (3.5)) of `arXiv:2212.05431`:
- `integral_sq_trig_dyadic_sum`: exact `L^2(0, 1)` norm identity for positive-frequency cosine
  sums with arbitrary phase shifts,
- `trig_subsystem_lp_ell2_le`: sharp `L^p`–`ℓ^2` hypercontractive bound for all `d : ℕ`,
- `trig_subsystem_lp_l2_sqrt_two_le`: dimension-free `L^p`–`L^2` bound with factor `√2`,
- `trig_subsystem_lp_l2_le`: Corollary 3.2 (Eq. (3.5)) for all `1 ≤ d` with exact constant
  `2 ^ (d - 1) * (p - 1) ^ (d / 2)`.
-/

public section

open Filter Finset MeasureTheory Set Topology

namespace Papers.arxiv_2212_05431

private noncomputable abbrev dyadicCos (n : ℕ) (x₀ x : ℝ) : ℝ :=
  Real.cos (2 * Real.pi * (n : ℝ) * (x + x₀))

private theorem integrableOn_Ioo_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioo 0 1) volume := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact hf.intervalIntegrable 0 1

private theorem integrableOn_cos_phase (r : ℤ) (φ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * (r : ℝ) * x + φ)) (Ioo 0 1) volume :=
  integrableOn_Ioo_of_continuous (Real.continuous_cos.comp
    ((continuous_const.mul continuous_id).add continuous_const))

private theorem integral_cos_add_phase_Ioo {r : ℤ} (hr : r ≠ 0) (φ : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, Real.cos (2 * Real.pi * (r : ℝ) * x + φ) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hc : 2 * Real.pi * (r : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hr)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.sin (2 * Real.pi * (r : ℝ) * t + φ) / (2 * Real.pi * (r : ℝ)))
        (Real.cos (2 * Real.pi * (r : ℝ) * x + φ)) x := fun x _ ↦ by
    simpa [mul_div_cancel_right₀ _ hc] using ((Real.hasDerivAt_sin
      (2 * Real.pi * (r : ℝ) * x + φ)).comp x (((hasDerivAt_id x).const_mul
        (2 * Real.pi * (r : ℝ))).add_const φ)).div_const (2 * Real.pi * (r : ℝ))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1),
    show 2 * Real.pi * (r : ℝ) * 1 + φ = φ + (r : ℝ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]; simp

private def finDyadicFilter (N n : ℕ) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun k ↦ k.1 ∈ dyadicSupport n)

private theorem dyadicSupport_subset_range (S : Finset ℕ) :
    ∀ n ∈ S, dyadicSupport n ⊆ Finset.range (S.sup (fun n ↦ Nat.log 2 n + 1) + 1) :=
  fun _ hn _ hk ↦ mem_range.mpr (by
    have := mem_range.mp (mem_filter.mp hk).1
    have := le_sup (f := fun n ↦ Nat.log 2 n + 1) hn
    omega)

private theorem dyadicSupport_nonempty_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (dyadicSupport n).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]; intro hemp
  have := dyadicWeight_eq_zero_iff.mp (by simp [dyadicWeight_def, hemp] : dyadicWeight n = 0)
  omega

private theorem sum_finDyadicFilter {N n : ℕ} (hSN : dyadicSupport n ⊆ Finset.range N)
    (f : ℕ → ℝ) : (∑ k ∈ finDyadicFilter N n, f k.1) = ∑ k ∈ dyadicSupport n, f k :=
  sum_bij (fun k _ ↦ k.1) (fun _ hk ↦ (mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, mem_range.mp (hSN hk)⟩, mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩)
    fun _ _ ↦ rfl

private theorem card_finDyadicFilter {N n : ℕ} (hSN : dyadicSupport n ⊆ Finset.range N) :
    (finDyadicFilter N n).card = (dyadicSupport n).card :=
  card_bij (fun k _ ↦ k.1) (fun _ hk ↦ (mem_filter.mp hk).2) (fun _ _ _ _ h ↦ Fin.ext h)
    fun k hk ↦ ⟨⟨k, mem_range.mp (hSN hk)⟩, mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

private theorem continuous_finsetSum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

section Corollary32

private theorem integral_cos_shift_mul_cos_shift_Ioo {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (α β : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, dyadicCos k α x * dyadicCos m β x =
      if k = m then (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (k : ℝ) * (α - β)) else 0 := by
  have hprod : (fun x : ℝ ↦ dyadicCos k α x * dyadicCos m β x) = fun x ↦
      (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x +
        2 * Real.pi * ((k : ℝ) * α - (m : ℝ) * β)) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi *
        (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x + 2 * Real.pi * ((k : ℝ) * α + (m : ℝ) * β)) := by
    ext x; dsimp only [dyadicCos]; have h2 := Real.two_mul_cos_mul_cos
      (2 * Real.pi * (k : ℝ) * (x + α)) (2 * Real.pi * (m : ℝ) * (x + β))
    rw [show 2 * Real.pi * (k : ℝ) * (x + α) - 2 * Real.pi * (m : ℝ) * (x + β) = 2 * Real.pi *
          (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x + 2 * Real.pi * ((k : ℝ) * α - (m : ℝ) * β) by
          push_cast; ring, show 2 * Real.pi * (k : ℝ) * (x + α) + 2 * Real.pi * (m : ℝ) * (x + β) =
          2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x +
          2 * Real.pi * ((k : ℝ) * α + (m : ℝ) * β) by push_cast; ring] at h2; linarith
  rw [hprod, integral_add ((integrableOn_cos_phase _ _).const_mul _)
      ((integrableOn_cos_phase _ _).const_mul _), integral_const_mul, integral_const_mul,
    integral_cos_add_phase_Ioo (by omega : (k : ℤ) + (m : ℤ) ≠ 0), mul_zero, add_zero]
  split_ifs with hkm
  · subst hkm; simp [Real.volume_real_Ioo]; congr 1; ring
  · rw [integral_cos_add_phase_Ioo (by omega : (k : ℤ) - (m : ℤ) ≠ 0), mul_zero]

/-- Exact `L^2(0, 1)` norm identity for positive-frequency cosine sums with arbitrary shifts. -/
theorem integral_sq_trig_dyadic_sum (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (b x_shift : ℕ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 =
      (1 / 2 : ℝ) * ∑ n ∈ S, b n ^ 2 := by
  have hint_prod : ∀ q ∈ S ×ˢ S, IntegrableOn (fun x ↦ (b q.1 * b q.2) *
      (dyadicCos q.1 (x_shift q.1) x * dyadicCos q.2 (x_shift q.2) x)) (Ioo 0 1) volume :=
    fun _ _ ↦ integrableOn_Ioo_of_continuous (continuous_const.mul
      ((Real.continuous_cos.comp (continuous_const.mul (continuous_id.add_const _))).mul
        (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add_const _)))))
  rw [show (fun x ↦ (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) =
      fun x ↦ ∑ q ∈ S ×ˢ S, (b q.1 * b q.2) * (dyadicCos q.1 (x_shift q.1) x *
        dyadicCos q.2 (x_shift q.2) x) by
      ext x; rw [sum_product, sq, sum_mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum (S ×ˢ S) hint_prod, sum_product]
  refine (sum_congr rfl fun k hk ↦ ?_).trans (mul_sum _ _ _).symm
  rw [show ∑ m ∈ S, ∫ x in Ioo (0 : ℝ) 1, (b k * b m) *
      (dyadicCos k (x_shift k) x * dyadicCos m (x_shift m) x) =
      ∑ m ∈ S, if k = m then (1 / 2 : ℝ) * b k ^ 2 else 0 from sum_congr rfl fun m hm ↦ by
      rw [integral_const_mul, integral_cos_shift_mul_cos_shift_Ioo (hS k hk) (hS m hm)]
      split_ifs with hkm
      · subst hkm; simp only [sub_self, mul_zero, Real.cos_zero]; ring
      · simp, sum_ite_eq S k]; simp [hk]

private theorem complex_two_point_hypercontractive (u v : ℂ) {p : ℝ} (hp : 2 ≤ p) :
    ((‖u + (Real.sqrt (p - 1))⁻¹ • v‖ ^ p +
      ‖u - (Real.sqrt (p - 1))⁻¹ • v‖ ^ p) / 2) ^ (1 / p) ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  set ρ : ℝ := (Real.sqrt (p - 1))⁻¹; have hρ_nn : 0 ≤ ρ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set w : ℂ := ρ • v; have hw_norm : ‖w‖ = ρ * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg hρ_nn]
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  set A₀ : ℝ := ‖u‖ ^ 2 + ‖w‖ ^ 2; set s₀ : ℝ := 2 * (u.re * w.re + u.im * w.im)
  set D : ℝ := |s₀|; set M : ℝ := 2 * ‖u‖ * ‖w‖; have hM_nn : 0 ≤ M := by positivity
  have hDM : D ≤ M := by
    have hcs : D ^ 2 ≤ M ^ 2 := by
      dsimp only [D, M, s₀]; rw [sq_abs]
      nlinarith [sq_nonneg (u.re * w.im - u.im * w.re), hsq u, hsq w]
    nlinarith [abs_nonneg s₀]
  have hAM_nn : 0 ≤ A₀ - M := by dsimp only [A₀, M]; nlinarith [sq_nonneg (‖u‖ - ‖w‖)]
  have hsum_rpow : (A₀ + s₀) ^ (p / 2) + (A₀ - s₀) ^ (p / 2) ≤
      (A₀ + M) ^ (p / 2) + (A₀ - M) ^ (p / 2) := by
    rw [show (A₀ + s₀) ^ (p / 2) + (A₀ - s₀) ^ (p / 2) = (A₀ + D) ^ (p / 2) + (A₀ - D) ^ (p / 2) by
      rcases abs_cases s₀ with ⟨h, _⟩ | ⟨h, _⟩; · simp [D, h]
      · dsimp only [D]; rw [h]; ring_nf]
    rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
    · rw [← hM0, le_antisymm (hDM.trans_eq hM0.symm) (abs_nonneg s₀)]
    · let α : ℝ := (M + D) / (2 * M); let β : ℝ := (M - D) / (2 * M)
      have hα0 : 0 ≤ α := div_nonneg (by linarith [abs_nonneg s₀]) (by positivity)
      have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by positivity)
      have hαβ : α + β = 1 := by dsimp only [α, β]; rw [← add_div]; field_simp [hMpos.ne']; ring
      have hc := convexOn_rpow (by linarith : 1 ≤ p / 2)
      have hc1 := hc.2 (mem_Ici.mpr (by linarith [hAM_nn] : 0 ≤ A₀ + M)) (mem_Ici.mpr hAM_nn)
        hα0 hβ0 hαβ
      have hc2 := hc.2 (mem_Ici.mpr (by linarith [hAM_nn] : 0 ≤ A₀ + M)) (mem_Ici.mpr hAM_nn)
        hβ0 hα0 (by linarith)
      simp only [smul_eq_mul,
        show α * (A₀ + M) + β * (A₀ - M) = A₀ + D by dsimp [α, β]; field_simp [hMpos.ne']; ring,
        show β * (A₀ + M) + α * (A₀ - M) = A₀ - D by dsimp [α, β]; field_simp [hMpos.ne']; ring]
        at hc1 hc2
      linarith [show (α + β) * (A₀ + M) ^ (p / 2) + (β + α) * (A₀ - M) ^ (p / 2) =
        (A₀ + M) ^ (p / 2) + (A₀ - M) ^ (p / 2) by rw [hαβ, add_comm β α, hαβ]; ring]
  have hrpow_sq : ∀ r : ℝ, 0 ≤ r → (r ^ 2) ^ (p / 2) = r ^ p := fun r hr ↦ by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; congr 1; ring
  have h1 : ‖u + w‖ ^ p + ‖u - w‖ ^ p = (A₀ + s₀) ^ (p / 2) + (A₀ - s₀) ^ (p / 2) := by
    rw [← hrpow_sq ‖u + w‖ (norm_nonneg _), ← hrpow_sq ‖u - w‖ (norm_nonneg _)]
    congr 2 <;> [have h := hsq (u + w); have h := hsq (u - w)] <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h <;>
      dsimp only [A₀, s₀] <;> linarith [h, hsq u, hsq w]
  have h2 : (A₀ + M) ^ (p / 2) + (A₀ - M) ^ (p / 2) =
      |‖u‖ + ρ * ‖v‖| ^ p + |‖u‖ - ρ * ‖v‖| ^ p := by
    rw [← hrpow_sq |‖u‖ + ρ * ‖v‖| (abs_nonneg _), ← hrpow_sq |‖u‖ - ρ * ‖v‖| (abs_nonneg _),
      sq_abs, sq_abs, ← hw_norm]; congr 2 <;> dsimp only [A₀, M] <;> ring
  exact (Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_right (by linarith) zero_le_two) (by positivity)).trans
    (two_point_hypercontractive (a := ‖u‖) (b := ‖v‖) hp)

private theorem integral_Ioo_split_half {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in Ioo (0 : ℝ) 1, g x =
      (1 / 2 : ℝ) * ∫ y in Ioo (0 : ℝ) 1, (g ((1 / 2) * y) + g ((1 / 2) * y + 1 / 2)) := by
  have h1 : ∫ y in (0 : ℝ)..1, g ((1 / 2) * y) = 2 * ∫ x in (0 : ℝ)..(1 / 2), g x := by
    rw [intervalIntegral.integral_comp_mul_left g (by norm_num)]; norm_num
  have h2 : ∫ y in (0 : ℝ)..1, g ((1 / 2) * y + 1 / 2) = 2 * ∫ x in (1 / 2 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_mul_left (fun z ↦ g (z + 1 / 2)) (by norm_num),
      intervalIntegral.integral_comp_add_right g (1 / 2)]; norm_num
  have hi1 : IntervalIntegrable (fun y ↦ g ((1 / 2) * y)) volume 0 1 :=
    (hg.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun y ↦ g ((1 / 2) * y + 1 / 2)) volume 0 1 :=
    (hg.comp ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable 0 1
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add hi1 hi2, h1, h2, ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 (1 / 2))
      (hg.intervalIntegrable (1 / 2) 1), ← mul_assoc]; norm_num

private theorem continuous_lp_add_le_Ioo {u v : ℝ → ℝ} (hu_cont : Continuous u)
    (hv_cont : Continuous v) (hu_nn : ∀ x, 0 ≤ u x) (hv_nn : ∀ x, 0 ≤ v x) {q : ℝ} (hq : 1 ≤ q) :
    (∫ x in Ioo (0 : ℝ) 1, (u x + v x) ^ q) ^ (1 / q) ≤
      (∫ x in Ioo (0 : ℝ) 1, u x ^ q) ^ (1 / q) + (∫ x in Ioo (0 : ℝ) 1, v x ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set A : ℝ := (∫ x in Ioo (0 : ℝ) 1, u x ^ q) ^ (1 / q)
  set B : ℝ := (∫ x in Ioo (0 : ℝ) 1, v x ^ q) ^ (1 / q)
  have hIu_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, u x ^ q :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ Real.rpow_nonneg (hu_nn x) q
  have hIv_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, v x ^ q :=
    setIntegral_nonneg measurableSet_Ioo fun x _ ↦ Real.rpow_nonneg (hv_nn x) q
  have hA_pow : A ^ q = ∫ x in Ioo (0 : ℝ) 1, u x ^ q := by
    dsimp only [A]; rw [← Real.rpow_mul hIu_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hB_pow : B ^ q = ∫ x in Ioo (0 : ℝ) 1, v x ^ q := by
    dsimp only [B]; rw [← Real.rpow_mul hIv_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set Aε : ℝ := A + ε / 2; set Bε : ℝ := B + ε / 2
  have hAε : 0 < Aε := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hIu_nn _) (half_pos hε)
  have hBε : 0 < Bε := add_pos_of_nonneg_of_pos (Real.rpow_nonneg hIv_nn _) (half_pos hε)
  have hSε : 0 < Aε + Bε := add_pos hAε hBε
  let α : ℝ := Aε / (Aε + Bε); let β : ℝ := Bε / (Aε + Bε)
  have hα0 : 0 ≤ α := div_nonneg hAε.le hSε.le; have hβ0 : 0 ≤ β := div_nonneg hBε.le hSε.le
  have hαβ : α + β = 1 := by dsimp only [α, β]; rw [← add_div, div_self hSε.ne']
  have hpt : ∀ x : ℝ, ((u x + v x) / (Aε + Bε)) ^ q ≤
      α * (u x / Aε) ^ q + β * (v x / Bε) ^ q := fun x ↦ by
    have hcomb : α * (u x / Aε) + β * (v x / Bε) = (u x + v x) / (Aε + Bε) := by
      dsimp only [α, β]; rw [div_mul_div_comm, mul_comm Aε (u x), mul_div_mul_right _ _ hAε.ne',
        div_mul_div_comm, mul_comm Bε (v x), mul_div_mul_right _ _ hBε.ne', add_div]
    simpa only [smul_eq_mul, hcomb] using (convexOn_rpow hq).2
      (mem_Ici.mpr (div_nonneg (hu_nn x) hAε.le)) (mem_Ici.mpr (div_nonneg (hv_nn x) hBε.le))
      hα0 hβ0 hαβ
  have hint_u : IntegrableOn (fun x ↦ u x ^ q) (Ioo 0 1) volume :=
    integrableOn_Ioo_of_continuous (Continuous.rpow_const hu_cont fun _ ↦ Or.inr hq0.le)
  have hint_v : IntegrableOn (fun x ↦ v x ^ q) (Ioo 0 1) volume :=
    integrableOn_Ioo_of_continuous (Continuous.rpow_const hv_cont fun _ ↦ Or.inr hq0.le)
  have hint_uv : IntegrableOn (fun x ↦ (u x + v x) ^ q) (Ioo 0 1) volume :=
    integrableOn_Ioo_of_continuous
      (Continuous.rpow_const (hu_cont.add hv_cont) fun _ ↦ Or.inr hq0.le)
  have hint_lhs : IntegrableOn (fun x ↦ ((u x + v x) / (Aε + Bε)) ^ q) (Ioo 0 1) volume := by
    simp_rw [Real.div_rpow (add_nonneg (hu_nn _) (hv_nn _)) hSε.le, div_eq_mul_inv]
    exact hint_uv.mul_const _
  have hint_rhs1 : IntegrableOn (fun x ↦ α * (u x / Aε) ^ q) (Ioo 0 1) volume := by
    simp_rw [Real.div_rpow (hu_nn _) hAε.le, div_eq_mul_inv]; exact (hint_u.mul_const _).const_mul α
  have hint_rhs2 : IntegrableOn (fun x ↦ β * (v x / Bε) ^ q) (Ioo 0 1) volume := by
    simp_rw [Real.div_rpow (hv_nn _) hBε.le, div_eq_mul_inv]; exact (hint_v.mul_const _).const_mul β
  have hI_le : ∫ x in Ioo (0 : ℝ) 1, ((u x + v x) / (Aε + Bε)) ^ q ≤ 1 :=
    (integral_mono (f := fun x ↦ ((u x + v x) / (Aε + Bε)) ^ q)
      (g := fun x ↦ α * (u x / Aε) ^ q + β * (v x / Bε) ^ q) hint_lhs
      (hint_rhs1.add hint_rhs2) hpt).trans (by
      rw [integral_add hint_rhs1 hint_rhs2, integral_const_mul, integral_const_mul]
      simp_rw [Real.div_rpow (hu_nn _) hAε.le, Real.div_rpow (hv_nn _) hBε.le, div_eq_mul_inv,
        integral_mul_const, ← hA_pow, ← hB_pow]
      have h1 : A ^ q / Aε ^ q ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hAε q)).mpr
        (Real.rpow_le_rpow (Real.rpow_nonneg hIu_nn _) (by dsimp [Aε]; linarith) hq0.le)
      have h2 : B ^ q / Bε ^ q ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hBε q)).mpr
        (Real.rpow_le_rpow (Real.rpow_nonneg hIv_nn _) (by dsimp [Bε]; linarith) hq0.le)
      simp_rw [← div_eq_mul_inv]; nlinarith)
  have hI_mul : ∫ x in Ioo (0 : ℝ) 1, (u x + v x) ^ q ≤ (Aε + Bε) ^ q := by
    simp_rw [Real.div_rpow (add_nonneg (hu_nn _) (hv_nn _)) hSε.le, div_eq_mul_inv,
      integral_mul_const] at hI_le
    simpa using (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hSε q)).mp hI_le
  exact (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      Real.rpow_nonneg (add_nonneg (hu_nn x) (hv_nn x)) q) hI_mul (by positivity)).trans_eq (by
    rw [← Real.rpow_mul hSε.le, mul_one_div_cancel hq0.ne', Real.rpow_one]
    dsimp only [Aε, Bε]; ring)

private noncomputable def dyadicExp (k : ℕ) (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (2 : ℝ) ^ k * x : ℝ) : ℂ) * Complex.I)

private noncomputable def evalAnalyticDyadic {N : ℕ} (c : Finset (Fin N) → ℂ) (x : ℝ) : ℂ :=
  ∑ A ∈ Finset.univ.powerset, c A * ∏ k ∈ A, dyadicExp k.1 x

private theorem continuous_evalAnalyticDyadic {N : ℕ} (c : Finset (Fin N) → ℂ) :
    Continuous (evalAnalyticDyadic c) := by
  classical
  have hprod : ∀ B : Finset (Fin N), Continuous (fun x : ℝ ↦ ∏ k ∈ B, dyadicExp k.1 x) := fun B ↦ by
    induction B using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k B hk ihB =>
      simp only [prod_insert hk]
      exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).mul ihB
  have hsum : ∀ s : Finset (Finset (Fin N)),
      Continuous (fun x : ℝ ↦ ∑ A ∈ s, c A * ∏ k ∈ A, dyadicExp k.1 x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert A s hA ih => simp only [sum_insert hA]; exact (continuous_const.mul (hprod A)).add ih
  exact hsum Finset.univ.powerset

private theorem powerset_fin_succ_partition {N : ℕ} {α : Type*} [AddCommMonoid α]
    (F : Finset (Fin (N + 1)) → α) :
    ∑ A ∈ (Finset.univ : Finset (Fin (N + 1))).powerset, F A =
      (∑ T ∈ (Finset.univ : Finset (Fin N)).powerset, F (T.map (Fin.succEmb N))) +
        ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset, F (insert 0 (T.map (Fin.succEmb N))) := by
  have hpart : (Finset.univ : Finset (Finset (Fin (N + 1)))) =
      (Finset.univ.filter fun A : Finset (Fin (N + 1)) ↦ (0 : Fin (N + 1)) ∉ A) ∪
        (Finset.univ.filter fun A : Finset (Fin (N + 1)) ↦ (0 : Fin (N + 1)) ∈ A) := by
    ext A; by_cases h : (0 : Fin (N + 1)) ∈ A <;> simp [h]
  rw [Finset.powerset_univ, Finset.powerset_univ, hpart,
    sum_union (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]; congr 1
  · symm; refine sum_bij (fun (T : Finset (Fin N)) _ ↦ T.map (Fin.succEmb N))
      (fun _ _ ↦ by simp [Fin.succ_ne_zero])
      (fun _ _ _ _ h ↦ Finset.map_injective (Fin.succEmb N) h) ?_ (fun _ _ ↦ rfl)
    intro A hA; simp only [mem_filter, Finset.mem_univ, true_and] at hA
    refine ⟨Finset.univ.filter fun j : Fin N ↦ j.succ ∈ A, Finset.mem_univ _, ?_⟩
    ext i; simp only [Finset.mem_map, mem_filter, Finset.mem_univ, true_and, Fin.coe_succEmb]
    exact ⟨by rintro ⟨j, hj, rfl⟩; exact hj, fun hi ↦
      Fin.cases (fun h0 ↦ absurd h0 hA) (fun j hj ↦ ⟨j, hj, rfl⟩) i hi⟩
  · symm; refine sum_bij (fun (T : Finset (Fin N)) _ ↦ insert 0 (T.map (Fin.succEmb N)))
      (fun _ _ ↦ by simp) (fun T₁ _ T₂ _ h ↦ by
        ext j
        simpa [Fin.succ_ne_zero] using congrArg (fun A : Finset (Fin (N + 1)) ↦ j.succ ∈ A) h)
      ?_ (fun _ _ ↦ rfl)
    intro A hA; simp only [mem_filter, Finset.mem_univ, true_and] at hA
    refine ⟨Finset.univ.filter fun j : Fin N ↦ j.succ ∈ A, Finset.mem_univ _, ?_⟩
    ext i; simp only [Finset.mem_insert, Finset.mem_map, mem_filter, Finset.mem_univ, true_and,
      Fin.coe_succEmb]
    exact ⟨by rintro (rfl | ⟨j, hj, rfl⟩); exacts [hA, hj], fun hi ↦
      Fin.cases (fun _ ↦ Or.inl rfl) (fun j hj ↦ Or.inr ⟨j, hj, rfl⟩) i hi⟩

private theorem analytic_dyadic_hypercontractive (N : ℕ) (c : Finset (Fin N) → ℂ) {p : ℝ}
    (hp : 2 ≤ p) :
    (∫ x in Ioo (0 : ℝ) 1,
      ‖evalAnalyticDyadic (fun A ↦ ((Real.sqrt (p - 1))⁻¹ : ℂ) ^ A.card * c A) x‖ ^ p) ^ (1 / p) ≤
      (∑ A ∈ Finset.univ.powerset, ‖c A‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  set ρ : ℝ := (Real.sqrt (p - 1))⁻¹
  induction N with
  | zero =>
    have hemp : (Finset.univ : Finset (Fin 0)).powerset = {∅} := by decide
    simp only [evalAnalyticDyadic, hemp, sum_singleton, Finset.card_empty, pow_zero, one_mul,
      Finset.prod_empty, mul_one]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  | succ N ih =>
    let c₀ : Finset (Fin N) → ℂ := fun T ↦ c (T.map (Fin.succEmb N))
    let c₁ : Finset (Fin N) → ℂ := fun T ↦ c (insert 0 (T.map (Fin.succEmb N)))
    let d : Finset (Fin (N + 1)) → ℂ := fun A ↦ (ρ : ℂ) ^ A.card * c A
    let f₀ : ℝ → ℂ := evalAnalyticDyadic (fun T ↦ (ρ : ℂ) ^ T.card * c₀ T)
    let f₁ : ℝ → ℂ := evalAnalyticDyadic (fun T ↦ (ρ : ℂ) ^ T.card * c₁ T)
    let e_half : ℝ → ℂ := fun y ↦ Complex.exp (((Real.pi * y : ℝ) : ℂ) * Complex.I)
    have hexp_two_pi_nat : ∀ m : ℕ, Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
      fun m ↦ by rw [Complex.exp_nat_mul, show (2 * (Real.pi : ℂ) * Complex.I) =
        (Real.pi : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; norm_num
    have hexp_succ_L : ∀ (j : Fin N) (y : ℝ), dyadicExp j.succ.1 ((1 / 2) * y) = dyadicExp j.1 y :=
      fun j y ↦ by dsimp only [dyadicExp]; congr 2; push_cast; rw [Fin.val_succ, pow_succ]; ring
    have hexp_succ_R : ∀ (j : Fin N) (y : ℝ),
        dyadicExp j.succ.1 ((1 / 2) * y + 1 / 2) = dyadicExp j.1 y := fun j y ↦ by
      dsimp only [dyadicExp]
      rw [show (((2 * Real.pi * (2 : ℝ) ^ j.succ.1 * ((1 / 2) * y + 1 / 2) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (2 : ℝ) ^ j.1 * y : ℝ) : ℂ) * Complex.I) +
          ((2 ^ j.1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; rw [Fin.val_succ, pow_succ]; ring,
        Complex.exp_add, hexp_two_pi_nat (2 ^ j.1), mul_one]
    have hexp_zero_L : ∀ y : ℝ, dyadicExp 0 ((1 / 2) * y) = e_half y := fun y ↦ by
      dsimp only [dyadicExp, e_half]; congr 2; push_cast; ring
    have hexp_zero_R : ∀ y : ℝ, dyadicExp 0 ((1 / 2) * y + 1 / 2) = -e_half y := fun y ↦ by
      dsimp only [dyadicExp, e_half]
      rw [show (((2 * Real.pi * (2 : ℝ) ^ 0 * ((1 / 2) * y + 1 / 2) : ℝ) : ℂ) * Complex.I) =
        (((Real.pi * y : ℝ) : ℂ) * Complex.I) + Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    have hcard_ins : ∀ T : Finset (Fin N), (insert (0 : Fin (N + 1)) (T.map (Fin.succEmb N))).card =
        T.card + 1 := fun T ↦ by rw [card_insert_of_notMem (by simp [Fin.succ_ne_zero]), card_map]
    have heval_L : ∀ y : ℝ,
        evalAnalyticDyadic d ((1 / 2) * y) = f₀ y + ρ • (e_half y * f₁ y) := fun y ↦ by
      dsimp only [evalAnalyticDyadic, f₀, f₁]
      rw [powerset_fin_succ_partition, Complex.real_smul, mul_sum, mul_sum]; congr 1
      · refine sum_congr rfl fun T _ ↦ ?_; dsimp only [d, c₀]; rw [card_map, Finset.prod_map]
        congr 1; exact prod_congr rfl fun j _ ↦ hexp_succ_L j y
      · refine sum_congr rfl fun T _ ↦ ?_; dsimp only [d, c₁]
        rw [hcard_ins, pow_succ', prod_insert (by simp [Fin.succ_ne_zero]), Finset.prod_map,
          Fin.val_zero, hexp_zero_L, show (∏ j ∈ T, dyadicExp ((Fin.succEmb N j).1) ((1 / 2) * y)) =
            ∏ j ∈ T, dyadicExp j.1 y from prod_congr rfl fun j _ ↦ hexp_succ_L j y]; ring
    have heval_R : ∀ y : ℝ,
        evalAnalyticDyadic d ((1 / 2) * y + 1 / 2) = f₀ y - ρ • (e_half y * f₁ y) := fun y ↦ by
      dsimp only [evalAnalyticDyadic, f₀, f₁]
      rw [powerset_fin_succ_partition, Complex.real_smul, mul_sum, mul_sum, sub_eq_add_neg,
        ← sum_neg_distrib]; congr 1
      · refine sum_congr rfl fun T _ ↦ ?_; dsimp only [d, c₀]; rw [card_map, Finset.prod_map]
        congr 1; exact prod_congr rfl fun j _ ↦ hexp_succ_R j y
      · refine sum_congr rfl fun T _ ↦ ?_; dsimp only [d, c₁]
        rw [hcard_ins, pow_succ', prod_insert (by simp [Fin.succ_ne_zero]), Finset.prod_map,
          Fin.val_zero, hexp_zero_R,
          show (∏ j ∈ T, dyadicExp ((Fin.succEmb N j).1) ((1 / 2) * y + 1 / 2)) =
            ∏ j ∈ T, dyadicExp j.1 y from prod_congr rfl fun j _ ↦ hexp_succ_R j y]; ring
    have hpt : ∀ y : ℝ, (‖evalAnalyticDyadic d ((1 / 2) * y)‖ ^ p +
        ‖evalAnalyticDyadic d ((1 / 2) * y + 1 / 2)‖ ^ p) / 2 ≤
        (‖f₀ y‖ ^ 2 + ‖f₁ y‖ ^ 2) ^ (p / 2) := fun y ↦ by
      rw [heval_L, heval_R]
      have h2 := Real.rpow_le_rpow (by positivity)
        (complex_two_point_hypercontractive (f₀ y) (e_half y * f₁ y) hp) hp0.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne', Real.rpow_one,
        ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * p = p / 2 by ring, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul] at h2
    have hg_cont : Continuous (fun x ↦ ‖evalAnalyticDyadic d x‖ ^ p) :=
      Continuous.rpow_const (continuous_evalAnalyticDyadic d).norm fun _ ↦ Or.inr hp0.le
    have hf₀_cont : Continuous (fun y ↦ ‖f₀ y‖ ^ 2) := (continuous_evalAnalyticDyadic _).norm.pow 2
    have hf₁_cont : Continuous (fun y ↦ ‖f₁ y‖ ^ 2) := (continuous_evalAnalyticDyadic _).norm.pow 2
    have hsplit : ∫ x in Ioo (0 : ℝ) 1, ‖evalAnalyticDyadic d x‖ ^ p ≤
        ∫ y in Ioo (0 : ℝ) 1, (‖f₀ y‖ ^ 2 + ‖f₁ y‖ ^ 2) ^ (p / 2) := by
      rw [integral_Ioo_split_half hg_cont, ← integral_const_mul]
      exact integral_mono
        ((integrableOn_Ioo_of_continuous ((hg_cont.comp (continuous_const.mul continuous_id)).add
          (hg_cont.comp ((continuous_const.mul continuous_id).add continuous_const)))).const_mul _)
        (integrableOn_Ioo_of_continuous
          (Continuous.rpow_const (hf₀_cont.add hf₁_cont) fun _ ↦ Or.inr (by positivity)))
        fun y ↦ by simpa [div_eq_inv_mul] using hpt y
    have hmink := continuous_lp_add_le_Ioo hf₀_cont hf₁_cont (fun _ ↦ sq_nonneg _)
      (fun _ ↦ sq_nonneg _) (by linarith : 1 ≤ p / 2)
    have hrpow_norm_sq : ∀ (f : ℝ → ℂ) (y : ℝ), (‖f y‖ ^ 2) ^ (p / 2) = ‖f y‖ ^ p := fun f y ↦ by
      rw [← Real.rpow_natCast ‖f y‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    simp only [hrpow_norm_sq, show 1 / (p / 2) = 2 / p by field_simp] at hmink
    have hih : ∀ g : Finset (Fin N) → ℂ, (∫ x in Ioo (0 : ℝ) 1,
        ‖evalAnalyticDyadic (fun T ↦ (ρ : ℂ) ^ T.card * g T) x‖ ^ p) ^ (2 / p) ≤
        ∑ T ∈ Finset.univ.powerset, ‖g T‖ ^ 2 := fun g ↦ by
      have h := Real.rpow_le_rpow (by positivity) (ih g) zero_le_two
      rw [← Real.rpow_mul (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _), ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (1 / p) * (2 : ℝ) = 2 / p by ring, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num,
        Real.rpow_one] at h
      simpa only [ρ, Complex.ofReal_inv] using h
    have hstep2 : (∫ x in Ioo (0 : ℝ) 1, ‖evalAnalyticDyadic d x‖ ^ p) ^ (2 / p) ≤
        ∑ A ∈ Finset.univ.powerset, ‖c A‖ ^ 2 := by
      rw [powerset_fin_succ_partition (fun A ↦ ‖c A‖ ^ 2)]
      exact ((Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) hsplit (by positivity)).trans hmink).trans
        (add_le_add (hih c₀) (hih c₁))
    have hfinal := Real.rpow_le_rpow (by positivity) hstep2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_mul (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _), show (2 / p) * (1 / 2 : ℝ) = 1 / p by field_simp]
      at hfinal
    simpa only [d, ρ, Complex.ofReal_inv] using hfinal

/-- **Sharp `L^p`–`ℓ^2` hypercontractive bound for trigonometric subsystems (all `d : ℕ`)**:
for any `d : ℕ`, `p > 2`, finite set `S` with `∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d`, and arbitrary
coefficients `b` and shifts `x_shift`, `‖T‖_p ≤ (p - 1) ^ (d / 2) * (∑_{n ∈ S} b_n^2) ^ (1 / 2)`. -/
theorem trig_subsystem_lp_ell2_le {d : ℕ} {p : ℝ} (hp : 2 < p)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d) (b x_shift : ℕ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1,
      |∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))| ^ p) ^ (1 / p) ≤
      (p - 1) ^ ((d : ℝ) / 2) * (∑ n ∈ S, b n ^ 2) ^ (1 / 2 : ℝ) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  set σ : ℝ := Real.sqrt (p - 1); have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hp1
  have hσ_ge1 : 1 ≤ σ := Real.one_le_sqrt.mpr (by linarith)
  let N : ℕ := S.sup (fun n ↦ Nat.log 2 n + 1) + 1; have hSN := dyadicSupport_subset_range S
  let valA : Finset (Fin N) → ℕ := fun A ↦ ∑ k ∈ A, 2 ^ k.1
  let a : Finset (Fin N) → ℂ := fun A ↦ if valA A ∈ S ∧ A.Nonempty then (b (valA A) : ℂ) *
    Complex.exp (((2 * Real.pi * (valA A : ℝ) * x_shift (valA A) : ℝ) : ℂ) * Complex.I) else 0
  let c : Finset (Fin N) → ℂ := fun A ↦ (σ : ℂ) ^ A.card * a A
  have had_eq : (fun A ↦ ((Real.sqrt (p - 1))⁻¹ : ℂ) ^ A.card * c A) = a := by
    ext A; dsimp only [c, σ]
    rw [← mul_assoc, ← mul_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hσ_pos.ne', Complex.ofReal_one, one_pow, one_mul]
  have hval_filter : ∀ n ∈ S, valA (finDyadicFilter N n) = n := fun n hn ↦ by
    have hr : ((valA (finDyadicFilter N n) : ℕ) : ℝ) = (n : ℝ) := by
      dsimp only [valA]; push_cast
      exact (sum_finDyadicFilter (hSN n hn) (fun k ↦ (2 : ℝ) ^ k)).trans
        (by exact_mod_cast sum_two_pow_dyadicSupport n)
    exact Nat.cast_injective hr
  have hfilter_val : ∀ A : Finset (Fin N), finDyadicFilter N (valA A) = A := fun A ↦ by
    have hmap : valA A = ∑ j ∈ A.map Fin.valEmbedding, 2 ^ j := by simp [valA]
    ext k; simp only [finDyadicFilter, mem_filter, Finset.mem_univ, true_and, hmap,
      dyadicSupport_sum_two_pow, Finset.mem_map]
    exact ⟨by rintro ⟨j, hj, hjk⟩; exact Fin.ext hjk ▸ hj, fun hk ↦ ⟨k, hk, rfl⟩⟩
  have hre_eq : ∀ x : ℝ, (evalAnalyticDyadic a x).re =
      ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n)) := fun x ↦ by
    dsimp only [evalAnalyticDyadic]; rw [Complex.re_sum, Finset.powerset_univ]; symm
    refine sum_bij_ne_zero (fun n _ _ ↦ finDyadicFilter N n) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun n₁ hn₁ _ n₂ hn₂ _ heq ↦ by rw [← hval_filter n₁ hn₁, ← hval_filter n₂ hn₂, heq]) ?_ ?_
    · intro A _ hne
      have hcond : valA A ∈ S ∧ A.Nonempty := by by_contra hnot; simp [a, hnot] at hne
      exact ⟨valA A, hcond.1, fun h0 ↦ hne (by
        simp only [a, hcond.1, hcond.2, and_self, ↓reduceIte]
        have hcos : (((b (valA A) : ℂ) * Complex.exp (((2 * Real.pi * (valA A : ℝ) *
            x_shift (valA A) : ℝ) : ℂ) * Complex.I)) * ∏ k ∈ A, dyadicExp k.1 x).re =
            b (valA A) * Real.cos (2 * Real.pi * (valA A : ℝ) * (x + x_shift (valA A))) := by
          dsimp only [dyadicExp]
          rw [← Complex.exp_sum, mul_assoc (b (valA A) : ℂ), ← Complex.exp_add,
            show (((2 * Real.pi * (valA A : ℝ) * x_shift (valA A) : ℝ) : ℂ) * Complex.I) +
              ∑ k ∈ A, (((2 * Real.pi * (2 : ℝ) ^ k.1 * x : ℝ) : ℂ) * Complex.I) =
              ((2 * Real.pi * (valA A : ℝ) * (x + x_shift (valA A)) : ℝ) : ℂ) * Complex.I by
              have hreal : 2 * Real.pi * (valA A : ℝ) * x_shift (valA A) +
                  ∑ k ∈ A, 2 * Real.pi * (2 : ℝ) ^ k.1 * x =
                  2 * Real.pi * (valA A : ℝ) * (x + x_shift (valA A)) := by
                dsimp only [valA]; push_cast
                simp_rw [mul_assoc (2 * Real.pi), ← mul_sum, ← sum_mul]; ring
              rw [← hreal]; push_cast; rw [add_mul, sum_mul],
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
            zero_mul, sub_zero]
        rw [hcos, h0]), hfilter_val A⟩
    · intro n hn _
      have hne_f : (finDyadicFilter N n).Nonempty := by
        rw [← card_pos, card_finDyadicFilter (hSN n hn)]
        exact card_pos.mpr (dyadicSupport_nonempty_of_pos (hS n hn).1)
      simp only [a, hval_filter n hn, hn, hne_f, and_self, ↓reduceIte, dyadicExp]
      rw [← Complex.exp_sum, mul_assoc (b n : ℂ), ← Complex.exp_add,
        show (((2 * Real.pi * (n : ℝ) * x_shift n : ℝ) : ℂ) * Complex.I) +
          ∑ k ∈ finDyadicFilter N n, (((2 * Real.pi * (2 : ℝ) ^ k.1 * x : ℝ) : ℂ) * Complex.I) =
          ((2 * Real.pi * (n : ℝ) * (x + x_shift n) : ℝ) : ℂ) * Complex.I by
          have hn_x : (n : ℝ) * x = ∑ k ∈ finDyadicFilter N n, (2 : ℝ) ^ k.1 * x := by
            conv_lhs => rw [← sum_two_pow_dyadicSupport n]
            push_cast; rw [sum_mul, ← sum_finDyadicFilter (hSN n hn) (fun k ↦ (2 : ℝ) ^ k * x)]
          have hreal : 2 * Real.pi * (n : ℝ) * x_shift n +
              ∑ k ∈ finDyadicFilter N n, 2 * Real.pi * (2 : ℝ) ^ k.1 * x =
              2 * Real.pi * (n : ℝ) * (x + x_shift n) := by
            simp_rw [mul_assoc (2 * Real.pi), ← mul_sum, ← hn_x]; ring
          rw [← hreal]; push_cast; rw [add_mul, sum_mul],
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
  have hlhs_le : (∫ x in Ioo (0 : ℝ) 1,
      |∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))| ^ p) ^ (1 / p) ≤
      (∫ x in Ioo (0 : ℝ) 1, ‖evalAnalyticDyadic a x‖ ^ p) ^ (1 / p) :=
    Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (integral_mono
        (integrableOn_Ioo_of_continuous (Continuous.rpow_const
          (continuous_finsetSum_real S fun n _ ↦ continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add_const _)))).norm
          fun _ ↦ Or.inr hp0.le))
        (integrableOn_Ioo_of_continuous (Continuous.rpow_const
          (continuous_evalAnalyticDyadic a).norm fun _ ↦ Or.inr hp0.le))
        fun x ↦ Real.rpow_le_rpow (abs_nonneg _)
          (by rw [← hre_eq x]; exact Complex.abs_re_le_norm _) hp0.le) (by positivity)
  have hsum_c : ∑ A ∈ Finset.univ.powerset, ‖c A‖ ^ 2 ≤
      ((p - 1) ^ ((d : ℝ) / 2)) ^ 2 * ∑ n ∈ S, b n ^ 2 := by
    have hσ_d : σ ^ d = (p - 1) ^ ((d : ℝ) / 2) := by
      dsimp only [σ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hp1.le]
      congr 1; ring
    have hbij : ∑ A ∈ Finset.univ.powerset, ‖c A‖ ^ 2 =
        ∑ n ∈ S, (σ ^ (finDyadicFilter N n).card) ^ 2 * b n ^ 2 := by
      rw [Finset.powerset_univ]; symm
      refine sum_bij_ne_zero (fun n _ _ ↦ finDyadicFilter N n) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun n₁ hn₁ _ n₂ hn₂ _ heq ↦ by rw [← hval_filter n₁ hn₁, ← hval_filter n₂ hn₂, heq]) ?_ ?_
      · intro A _ hne
        have hcond : valA A ∈ S ∧ A.Nonempty := by by_contra hnot; simp [c, a, hnot] at hne
        refine ⟨valA A, hcond.1, fun h0 ↦ hne ?_, hfilter_val A⟩; rw [hfilter_val A] at h0
        simpa only [c, a, hcond.1, hcond.2, and_self, ↓reduceIte, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, sq_abs] using h0
      · intro n hn _
        have hne_f : (finDyadicFilter N n).Nonempty := by
          rw [← card_pos, card_finDyadicFilter (hSN n hn)]
          exact card_pos.mpr (dyadicSupport_nonempty_of_pos (hS n hn).1)
        simp only [c, a, hval_filter n hn, hn, hne_f, and_self, ↓reduceIte, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hσ_pos.le, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one, mul_pow, sq_abs]
    rw [hbij, mul_sum, ← hσ_d]
    refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcard_le : (finDyadicFilter N n).card ≤ d := by
      rw [card_finDyadicFilter (hSN n hn), ← dyadicWeight_def]; exact (hS n hn).2
    exact pow_le_pow_left₀ (pow_nonneg hσ_pos.le _) (pow_le_pow_right₀ hσ_ge1 hcard_le) 2
  have hah := analytic_dyadic_hypercontractive N c hp.le; rw [had_eq] at hah
  exact ((hlhs_le.trans hah).trans (Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_c
    (by norm_num))).trans_eq (by
    rw [Real.mul_rpow (sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Real.rpow_natCast ((p - 1) ^ ((d : ℝ) / 2)) 2,
      ← Real.rpow_mul (Real.rpow_nonneg hp1.le _), Nat.cast_ofNat,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one])

/-- **Sharp dimension-free `L^p`–`L^2` bound for trigonometric subsystems (all `d : ℕ`)**:
for any `d : ℕ`, `p > 2`, finite set `S` with
`∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d`, and arbitrary shifts `x_shift`,
`‖T‖_p ≤ √2 * (p - 1) ^ (d / 2) * ‖T‖_2`. -/
theorem trig_subsystem_lp_l2_sqrt_two_le {d : ℕ} {p : ℝ} (hp : 2 < p)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ d) (b x_shift : ℕ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1,
      |∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))| ^ p) ^ (1 / p) ≤
      Real.sqrt 2 * (p - 1) ^ ((d : ℝ) / 2) * (∫ x in Ioo (0 : ℝ) 1,
          (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^
            (1 / 2 : ℝ) := by
  have hl2 : (∑ n ∈ S, b n ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt 2 * (∫ x in Ioo (0 : ℝ) 1,
      (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^ (1 / 2 : ℝ) := by
    rw [integral_sq_trig_dyadic_sum S (fun n hn ↦ (hS n hn).1) b x_shift,
      Real.mul_rpow (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _), Real.sqrt_eq_rpow,
      ← mul_assoc, ← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  exact (trig_subsystem_lp_ell2_le hp S hS b x_shift).trans_eq (by rw [hl2]; ring)

/-- **Corollary 3.2 (Eq. (3.5)) with exact `2 ^ (d - 1) * (p - 1) ^ (d / 2)` constant**:
for all `1 ≤ d`, `p > 2`, finite set `S` with `∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n = d`, and
arbitrary shifts `x_shift : ℕ → ℝ`, `‖T‖_p ≤ 2 ^ (d - 1) * (p - 1) ^ (d / 2) * ‖T‖_2`. -/
theorem trig_subsystem_lp_l2_le {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 2 < p)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n = d) (b x_shift : ℕ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1,
      |∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))| ^ p) ^ (1 / p) ≤
      (2 : ℝ) ^ (d - 1) * (p - 1) ^ ((d : ℝ) / 2) * (∫ x in Ioo (0 : ℝ) 1,
          (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^
            (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.sub_self, pow_zero, one_mul, Nat.cast_one]
    exact trig_d1_lp_l2_le hp S hS b x_shift
      (integral_sq_trig_dyadic_sum S (fun n hn ↦ (hS n hn).1) b x_shift)
  · have hsqrt : Real.sqrt 2 ≤ (2 : ℝ) ^ (d - 1) := by
      have h1 : Real.sqrt 2 ≤ (2 : ℝ) ^ (1 : ℕ) := by
        rw [pow_one, Real.sqrt_le_iff]; norm_num
      exact h1.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    exact (trig_subsystem_lp_l2_sqrt_two_le hp S (fun n hn ↦ ⟨(hS n hn).1, (hS n hn).2.le⟩)
      b x_shift).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) _))

end Corollary32

end Papers.arxiv_2212_05431

end
