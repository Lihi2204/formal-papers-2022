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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hypercontractive `L^p`–`L^2` Bound for `d = 1` Trigonometric Subsystems

Auxiliary exact `d = 1` hypercontractive `L^p`–`L^2` bound `‖T‖_p ≤ (p - 1) ^ (1 / 2) * ‖T‖_2`
for `p > 2` used in `Papers.arxiv_2212_05431.trig_subsystem_lp_l2_le` (Corollary 3.2, Eq. (3.5) of
`arXiv:2212.05431`).

## Main declarations

* `Papers.arxiv_2212_05431.trig_d1_lp_l2_le`: sharp `(p - 1) ^ (1 / 2)` bound for `d = 1` lacunary
  cosine sums.
-/

public section
open Filter Finset MeasureTheory Set Topology
namespace Papers.arxiv_2212_05431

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

private theorem dyadicSupport_subset_range (S : Finset ℕ) :
    ∀ n ∈ S, dyadicSupport n ⊆ Finset.range (S.sup (fun n ↦ Nat.log 2 n + 1) + 1) :=
  fun _ hn _ hk ↦ mem_range.mpr (by
    have := mem_range.mp (mem_filter.mp hk).1
    have := le_sup (f := fun n ↦ Nat.log 2 n + 1) hn
    omega)

private theorem continuous_finsetSum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private theorem integral_cos_phase_mul_cos_phase_Ioo {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (φ ψ : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1,
      Real.cos (2 * Real.pi * (k : ℝ) * x + φ) * Real.cos (2 * Real.pi * (m : ℝ) * x + ψ) =
      if k = m then (1 / 2 : ℝ) * Real.cos (φ - ψ) else 0 := by
  have hprod : (fun x : ℝ ↦
      Real.cos (2 * Real.pi * (k : ℝ) * x + φ) * Real.cos (2 * Real.pi * (m : ℝ) * x + ψ)) =
      fun x ↦ (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x +
        (φ - ψ)) + (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x +
        (φ + ψ)) := by
    ext x
    have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * (k : ℝ) * x + φ)
      (2 * Real.pi * (m : ℝ) * x + ψ)
    rw [show (2 * Real.pi * (k : ℝ) * x + φ) - (2 * Real.pi * (m : ℝ) * x + ψ) =
          2 * Real.pi * (((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * x + (φ - ψ) by push_cast; ring,
      show (2 * Real.pi * (k : ℝ) * x + φ) + (2 * Real.pi * (m : ℝ) * x + ψ) =
          2 * Real.pi * (((k : ℤ) + (m : ℤ) : ℤ) : ℝ) * x + (φ + ψ) by push_cast; ring] at h2
    linarith
  rw [hprod, integral_add ((integrableOn_cos_phase _ _).const_mul _)
      ((integrableOn_cos_phase _ _).const_mul _), integral_const_mul, integral_const_mul,
    integral_cos_add_phase_Ioo (by omega : (k : ℤ) + (m : ℤ) ≠ 0), mul_zero, add_zero]
  split_ifs with hkm
  · subst hkm; simp [Real.volume_real_Ioo]
  · rw [integral_cos_add_phase_Ioo (by omega : (k : ℤ) - (m : ℤ) ≠ 0), mul_zero]

private theorem integral_sq_sum_cos_phase_eq {ι : Type*} (s : Finset ι) (freq : ι → ℕ)
    (hfreq_pos : ∀ i ∈ s, 1 ≤ freq i) (hfreq_inj : Set.InjOn freq s) (coeff phase : ι → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1,
      (∑ i ∈ s, coeff i * Real.cos (2 * Real.pi * (freq i : ℝ) * x + phase i)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i ∈ s, coeff i ^ 2 := by
  classical
  have hint : ∀ q ∈ s ×ˢ s, IntegrableOn (fun x ↦ (coeff q.1 * coeff q.2) *
      (Real.cos (2 * Real.pi * (freq q.1 : ℝ) * x + phase q.1) *
       Real.cos (2 * Real.pi * (freq q.2 : ℝ) * x + phase q.2))) (Ioo 0 1) volume := fun q _ ↦
    integrableOn_Ioo_of_continuous (continuous_const.mul
      ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)).mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const))))
  rw [show (fun x ↦ (∑ i ∈ s, coeff i *
        Real.cos (2 * Real.pi * (freq i : ℝ) * x + phase i)) ^ 2) =
      fun x ↦ ∑ q ∈ s ×ˢ s, (coeff q.1 * coeff q.2) *
        (Real.cos (2 * Real.pi * (freq q.1 : ℝ) * x + phase q.1) *
         Real.cos (2 * Real.pi * (freq q.2 : ℝ) * x + phase q.2)) by
      ext x; rw [sum_product, sq, sum_mul_sum]
      exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum (s ×ˢ s) hint, sum_product]
  refine (sum_congr rfl fun i hi ↦ ?_).trans (mul_sum _ _ _).symm
  dsimp only
  rw [show ∑ j ∈ s, ∫ x in Ioo (0 : ℝ) 1, (coeff i * coeff j) *
      (Real.cos (2 * Real.pi * (freq i : ℝ) * x + phase i) *
       Real.cos (2 * Real.pi * (freq j : ℝ) * x + phase j)) =
      ∑ j ∈ s, if i = j then (1 / 2 : ℝ) * coeff i ^ 2 else 0 from sum_congr rfl fun j hj ↦ by
      rw [integral_const_mul,
        integral_cos_phase_mul_cos_phase_Ioo (hfreq_pos i hi) (hfreq_pos j hj)]
      by_cases hij : i = j
      · subst hij; simp [sub_self, Real.cos_zero]; ring
      · have hne : freq i ≠ freq j := fun h ↦ hij (hfreq_inj hi hj h)
        simp [hij, hne], sum_ite_eq s i]
  simp [hi]

private theorem exists_two_pow_of_dyadicWeight_eq_one {n : ℕ} (_hn1 : 1 ≤ n)
    (hw : dyadicWeight n = 1) : ∃ k : ℕ, n = 2 ^ k := by
  have hc : (dyadicSupport n).card = 1 := hw
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc
  have hsum := sum_two_pow_dyadicSupport n
  rw [hk, Finset.sum_singleton] at hsum
  exact ⟨k, hsum.symm⟩

private theorem sum_sq_eq_diag_add_two_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 =
      ∑ i ∈ s, f i ^ 2 + 2 * ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 < p.2), f p.1 * f p.2 := by
  have hsplit : s ×ˢ s = (s ×ˢ s).filter (fun p ↦ p.1 = p.2) ∪
      ((s ×ˢ s).filter (fun p ↦ p.1 < p.2) ∪ (s ×ˢ s).filter (fun p ↦ p.2 < p.1)) := by
    ext ⟨a, b⟩; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨ha, hb⟩; rcases lt_trichotomy a b with h | h | h
      · exact Or.inr (Or.inl ⟨⟨ha, hb⟩, h⟩)
      · exact Or.inl ⟨⟨ha, hb⟩, h⟩
      · exact Or.inr (Or.inr ⟨⟨ha, hb⟩, h⟩)
    · tauto
  have hd1 : Disjoint ((s ×ˢ s).filter (fun p ↦ p.1 = p.2))
      ((s ×ˢ s).filter (fun p ↦ p.1 < p.2) ∪ (s ×ˢ s).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1
    rcases Finset.mem_union.mp h2 with h2 | h2
    · simp only [Finset.mem_filter] at h2; exact ne_of_lt h2.2 h1.2
    · simp only [Finset.mem_filter] at h2; exact ne_of_lt h2.2 h1.2.symm
  have hd2 : Disjoint ((s ×ˢ s).filter (fun p ↦ p.1 < p.2))
      ((s ×ˢ s).filter (fun p ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; exact absurd h2.2 (lt_asymm h1.2)
  have hdiag : ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 = p.2), f p.1 * f p.2 = ∑ i ∈ s, f i ^ 2 :=
    sum_bij (fun p _ ↦ p.1) (fun _ hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ by
        have h1 := (mem_filter.mp hp₁).2; have h2 := (mem_filter.mp hp₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2)))
      (fun i hi ↦ ⟨(i, i), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩)
      fun p hp ↦ by rw [(mem_filter.mp hp).2, sq]
  have hswap : ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.2 < p.1), f p.1 * f p.2 =
      ∑ p ∈ (s ×ˢ s).filter (fun p ↦ p.1 < p.2), f p.1 * f p.2 :=
    sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        have h := mem_filter.mp hp; have hp' := mem_product.mp h.1
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hp'.2, hp'.1⟩, h.2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ by
        have h := mem_filter.mp hp; have hp' := mem_product.mp h.1
        exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hp'.2, hp'.1⟩, h.2⟩, rfl⟩)
      fun p _ ↦ mul_comm _ _
  rw [sq, sum_mul_sum, ← sum_product']
  conv_lhs => rw [hsplit, sum_union hd1, sum_union hd2, hdiag, hswap]
  ring

private theorem trig_d1_l4_le (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n = 1)
    (b x_shift : ℕ → ℝ)
    (hL2 : ∫ x in Ioo (0 : ℝ) 1,
        (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 =
      (1 / 2 : ℝ) * ∑ n ∈ S, b n ^ 2) :
    ∫ x in Ioo (0 : ℝ) 1,
        (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 4 ≤
      5 * (∫ x in Ioo (0 : ℝ) 1,
          (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^ 2 := by
  let S_lt : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p ↦ p.1 < p.2)
  let c₀ : ℝ := (1 / 2 : ℝ) * ∑ n ∈ S, b n ^ 2
  have hc₀_eq : c₀ = ∫ x in Ioo (0 : ℝ) 1,
      (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 :=
    hL2.symm
  let ι := ℕ ⊕ (ℕ × ℕ)
  let s₁₂ : Finset ι := S.image Sum.inl ∪ S_lt.image Sum.inr
  let freq₁₂ : ι → ℕ := Sum.elim (fun n ↦ 2 * n) (fun p ↦ p.1 + p.2)
  let coeff₁₂ : ι → ℝ := Sum.elim (fun n ↦ (1 / 2 : ℝ) * b n ^ 2) (fun p ↦ b p.1 * b p.2)
  let phase₁₂ : ι → ℝ := Sum.elim (fun n ↦ 2 * Real.pi * (2 * n : ℝ) * x_shift n)
    (fun p ↦ 2 * Real.pi * (p.1 : ℝ) * x_shift p.1 + 2 * Real.pi * (p.2 : ℝ) * x_shift p.2)
  let f₁₂ : ℝ → ℝ := fun x ↦ ∑ i ∈ s₁₂, coeff₁₂ i *
    Real.cos (2 * Real.pi * (freq₁₂ i : ℝ) * x + phase₁₂ i)
  let f₃ : ℝ → ℝ := fun x ↦ ∑ p ∈ S_lt, (b p.1 * b p.2) * Real.cos (2 * Real.pi *
    ((p.2 - p.1 : ℕ) : ℝ) * x +
      (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1))
  have hf_sq : ∀ x : ℝ,
      (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 =
        c₀ + (f₁₂ x + f₃ x) := fun x ↦ by
    rw [sum_sq_eq_diag_add_two_lt S (fun n ↦ b n * Real.cos (2 * Real.pi * (n : ℝ) *
      (x + x_shift n)))]
    have hdiag : ∑ n ∈ S, (b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 =
        c₀ + ∑ n ∈ S, ((1 / 2 : ℝ) * b n ^ 2) *
          Real.cos (2 * Real.pi * ((2 * n : ℕ) : ℝ) * x +
            2 * Real.pi * (2 * n : ℝ) * x_shift n) := by
      simp_rw [c₀, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n _ ↦ ?_
      have hcos2 := Real.cos_sq' (2 * Real.pi * (n : ℝ) * (x + x_shift n))
      have hcos_add := Real.cos_two_mul (2 * Real.pi * (n : ℝ) * (x + x_shift n))
      have harg : 2 * (2 * Real.pi * (n : ℝ) * (x + x_shift n)) =
          2 * Real.pi * ((2 * n : ℕ) : ℝ) * x + 2 * Real.pi * (2 * n : ℝ) * x_shift n := by
        push_cast; ring
      rw [mul_pow, Real.cos_sq, harg]; ring
    have hcross : 2 * ∑ p ∈ S_lt, (b p.1 * Real.cos (2 * Real.pi * (p.1 : ℝ) * (x + x_shift p.1))) *
        (b p.2 * Real.cos (2 * Real.pi * (p.2 : ℝ) * (x + x_shift p.2))) =
        (∑ p ∈ S_lt, (b p.1 * b p.2) * Real.cos (2 * Real.pi * ((p.1 + p.2 : ℕ) : ℝ) * x +
          (2 * Real.pi * (p.1 : ℝ) * x_shift p.1 + 2 * Real.pi * (p.2 : ℝ) * x_shift p.2))) +
          f₃ x := by
      dsimp only [f₃]; rw [mul_sum, ← sum_add_distrib]; refine sum_congr rfl fun p hp ↦ ?_
      have hle : p.1 ≤ p.2 := (mem_filter.mp hp).2.le
      have h2 := Real.two_mul_cos_mul_cos (2 * Real.pi * (p.2 : ℝ) * (x + x_shift p.2))
        (2 * Real.pi * (p.1 : ℝ) * (x + x_shift p.1))
      have ha : (2 * Real.pi * (p.2 : ℝ) * (x + x_shift p.2)) +
          (2 * Real.pi * (p.1 : ℝ) * (x + x_shift p.1)) =
          2 * Real.pi * ((p.1 + p.2 : ℕ) : ℝ) * x +
            (2 * Real.pi * (p.1 : ℝ) * x_shift p.1 + 2 * Real.pi * (p.2 : ℝ) * x_shift p.2) := by
        push_cast; ring
      have hb : (2 * Real.pi * (p.2 : ℝ) * (x + x_shift p.2)) -
          (2 * Real.pi * (p.1 : ℝ) * (x + x_shift p.1)) =
          2 * Real.pi * ((p.2 - p.1 : ℕ) : ℝ) * x +
            (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1) := by
        rw [Nat.cast_sub hle]; ring
      rw [ha, hb] at h2
      have hsub : b p.1 * b p.2 *
          Real.cos (2 * Real.pi * ((p.2 - p.1 : ℕ) : ℝ) * x +
            (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1)) =
          2 * (b p.1 * Real.cos (2 * Real.pi * (p.1 : ℝ) * (x + x_shift p.1))) *
            (b p.2 * Real.cos (2 * Real.pi * (p.2 : ℝ) * (x + x_shift p.2))) -
          (b p.1 * b p.2) * Real.cos (2 * Real.pi * ((p.1 + p.2 : ℕ) : ℝ) * x +
            (2 * Real.pi * (p.1 : ℝ) * x_shift p.1 + 2 * Real.pi * (p.2 : ℝ) * x_shift p.2)) := by
        calc b p.1 * b p.2 *
              Real.cos (2 * Real.pi * ((p.2 - p.1 : ℕ) : ℝ) * x +
                (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1))
            = b p.1 * b p.2 * (2 * Real.cos (2 * Real.pi * (p.2 : ℝ) * (x + x_shift p.2)) *
                Real.cos (2 * Real.pi * (p.1 : ℝ) * (x + x_shift p.1)) -
                Real.cos (2 * Real.pi * ((p.1 + p.2 : ℕ) : ℝ) * x +
                  (2 * Real.pi * (p.1 : ℝ) * x_shift p.1 +
                    2 * Real.pi * (p.2 : ℝ) * x_shift p.2))) := by
                rw [h2]; ring
          _ = _ := by ring
      linarith
    have hdisj : Disjoint (S.image Sum.inl) (S_lt.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases mem_image.mp h1 with ⟨n, _, hn⟩; rcases mem_image.mp h2 with ⟨p, _, hp⟩
      cases (hn.trans hp.symm)
    have hf₁₂ : f₁₂ x = (∑ n ∈ S, ((1 / 2 : ℝ) * b n ^ 2) *
          Real.cos (2 * Real.pi * ((2 * n : ℕ) : ℝ) * x +
            2 * Real.pi * (2 * n : ℝ) * x_shift n)) +
        ∑ p ∈ S_lt, (b p.1 * b p.2) * Real.cos (2 * Real.pi * ((p.1 + p.2 : ℕ) : ℝ) * x +
          (2 * Real.pi * (p.1 : ℝ) * x_shift p.1 + 2 * Real.pi * (p.2 : ℝ) * x_shift p.2)) := by
      dsimp only [f₁₂, s₁₂]
      rw [sum_union hdisj, sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
        sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
      rfl
    rw [hdiag, hcross, hf₁₂]; ring
  have hf₁₂_cont : Continuous f₁₂ := continuous_finsetSum_real s₁₂ fun i _ ↦
    continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  have hf₃_cont : Continuous f₃ := continuous_finsetSum_real S_lt fun p _ ↦
    continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.mul continuous_id).add continuous_const))
  have hfreq₁₂_pos : ∀ i ∈ s₁₂, 1 ≤ freq₁₂ i := fun i hi ↦ by
    rcases mem_union.mp hi with h1 | h2
    · rcases mem_image.mp h1 with ⟨n, hn, rfl⟩; have := (hS n hn).1; dsimp [freq₁₂]; omega
    · rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
      have hp' := mem_product.mp (mem_filter.mp hp).1
      have := (hS p.1 hp'.1).1; dsimp [freq₁₂]; omega
  have hfreq₁₂_inj : Set.InjOn freq₁₂ s₁₂ := by
    have h_inl_inr : ∀ n ∈ S, ∀ p ∈ S_lt, 2 * n ≠ p.1 + p.2 := fun n hn p hp heq ↦ by
      have hp' := mem_product.mp (mem_filter.mp hp).1
      have hplt := (mem_filter.mp hp).2
      obtain ⟨k, rfl⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS n hn).1 (hS n hn).2
      obtain ⟨j₁, hj₁⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS p.1 hp'.1).1 (hS p.1 hp'.1).2
      obtain ⟨j₂, hj₂⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS p.2 hp'.2).1 (hS p.2 hp'.2).2
      rw [hj₁, hj₂] at hplt
      have hjne : j₁ ≠ j₂ := fun h ↦ by subst h; omega
      have hpow_eq : (2 : ℕ) ^ (k + 1) = ∑ a ∈ ({j₁, j₂} : Finset ℕ), 2 ^ a := by
        rw [sum_pair hjne, pow_succ', ← hj₁, ← hj₂]; exact heq
      have hsup := congrArg dyadicSupport hpow_eq
      rw [dyadicSupport_two_pow, dyadicSupport_sum_two_pow] at hsup
      have hcard := congrArg Finset.card hsup
      rw [Finset.card_singleton, Finset.card_pair hjne] at hcard; omega
    intro i₁ hi₁ i₂ hi₂ heq
    rcases mem_union.mp hi₁ with h1 | h1 <;> rcases mem_union.mp hi₂ with h2 | h2
    · rcases mem_image.mp h1 with ⟨n₁, _, rfl⟩; rcases mem_image.mp h2 with ⟨n₂, _, rfl⟩
      dsimp [freq₁₂] at heq; congr 1; omega
    · rcases mem_image.mp h1 with ⟨n, hn, rfl⟩; rcases mem_image.mp h2 with ⟨p, hp, rfl⟩
      exact absurd heq (h_inl_inr n hn p hp)
    · rcases mem_image.mp h1 with ⟨p, hp, rfl⟩; rcases mem_image.mp h2 with ⟨n, hn, rfl⟩
      exact absurd heq.symm (h_inl_inr n hn p hp)
    · rcases mem_image.mp h1 with ⟨p₁, hp₁, rfl⟩; rcases mem_image.mp h2 with ⟨p₂, hp₂, rfl⟩
      dsimp only [freq₁₂, Sum.elim_inr] at heq
      have hp₁' := mem_product.mp (mem_filter.mp hp₁).1
      have hp₂' := mem_product.mp (mem_filter.mp hp₂).1
      have hplt₁ := (mem_filter.mp hp₁).2; have hplt₂ := (mem_filter.mp hp₂).2
      obtain ⟨a₁, ha₁⟩ :=
        exists_two_pow_of_dyadicWeight_eq_one (hS p₁.1 hp₁'.1).1 (hS p₁.1 hp₁'.1).2
      obtain ⟨b₁, hb₁⟩ :=
        exists_two_pow_of_dyadicWeight_eq_one (hS p₁.2 hp₁'.2).1 (hS p₁.2 hp₁'.2).2
      obtain ⟨a₂, ha₂⟩ :=
        exists_two_pow_of_dyadicWeight_eq_one (hS p₂.1 hp₂'.1).1 (hS p₂.1 hp₂'.1).2
      obtain ⟨b₂, hb₂⟩ :=
        exists_two_pow_of_dyadicWeight_eq_one (hS p₂.2 hp₂'.2).1 (hS p₂.2 hp₂'.2).2
      rw [ha₁, hb₁] at hplt₁; rw [ha₂, hb₂] at hplt₂
      have hne₁ : a₁ ≠ b₁ := fun h ↦ by subst h; omega
      have hne₂ : a₂ ≠ b₂ := fun h ↦ by subst h; omega
      have hsum_eq : ∑ u ∈ ({a₁, b₁} : Finset ℕ), 2 ^ u = ∑ u ∈ ({a₂, b₂} : Finset ℕ), 2 ^ u := by
        rw [sum_pair hne₁, sum_pair hne₂, ← ha₁, ← hb₁, ← ha₂, ← hb₂]; exact heq
      have hsup := congrArg dyadicSupport hsum_eq
      rw [dyadicSupport_sum_two_pow, dyadicSupport_sum_two_pow] at hsup
      have ha_lt₁ : a₁ < b₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hplt₁
      have ha_lt₂ : a₂ < b₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hplt₂
      have hmem₁ : a₁ ∈ ({a₂, b₂} : Finset ℕ) := hsup ▸ mem_insert_self a₁ {b₁}
      have hmem₂ : b₁ ∈ ({a₂, b₂} : Finset ℕ) := hsup ▸ mem_insert_of_mem (mem_singleton_self b₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
      have hpair : p₁ = p₂ := by
        rcases hmem₁ with rfl | rfl <;> rcases hmem₂ with rfl | rfl
        · omega
        · exact Prod.ext (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)
        · omega
        · omega
      rw [hpair]
  have hfreq₃_pos : ∀ p ∈ S_lt, 1 ≤ p.2 - p.1 := fun p hp ↦ by
    have := (mem_filter.mp hp).2; omega
  have hfreq₃_inj : Set.InjOn (fun p : ℕ × ℕ ↦ p.2 - p.1) S_lt := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have hp₁' := mem_product.mp (mem_filter.mp hp₁).1
    have hp₂' := mem_product.mp (mem_filter.mp hp₂).1
    have hplt₁ := (mem_filter.mp hp₁).2; have hplt₂ := (mem_filter.mp hp₂).2
    obtain ⟨a₁, ha₁⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS p₁.1 hp₁'.1).1 (hS p₁.1 hp₁'.1).2
    obtain ⟨b₁, hb₁⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS p₁.2 hp₁'.2).1 (hS p₁.2 hp₁'.2).2
    obtain ⟨a₂, ha₂⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS p₂.1 hp₂'.1).1 (hS p₂.1 hp₂'.1).2
    obtain ⟨b₂, hb₂⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS p₂.2 hp₂'.2).1 (hS p₂.2 hp₂'.2).2
    rw [ha₁, hb₁] at hplt₁; rw [ha₂, hb₂] at hplt₂
    have ha_lt₁ : a₁ < b₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hplt₁
    have ha_lt₂ : a₂ < b₂ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hplt₂
    have hf₁ : p₁.2 - p₁.1 = 2 ^ a₁ * (2 ^ (b₁ - a₁) - 1) := by
      rw [ha₁, hb₁, Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' ha_lt₁.le]
    have hf₂ : p₂.2 - p₂.1 = 2 ^ a₂ * (2 ^ (b₂ - a₂) - 1) := by
      rw [ha₂, hb₂, Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' ha_lt₂.le]
    have hmul_eq : 2 ^ a₁ * (2 ^ (b₁ - a₁) - 1) = 2 ^ a₂ * (2 ^ (b₂ - a₂) - 1) :=
      hf₁.symm.trans (heq.trans hf₂)
    have hodd₁ : (2 ^ (b₁ - a₁) - 1) % 2 = 1 := by
      have : 2 ≤ 2 ^ (b₁ - a₁) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ b₁ - a₁)
      have hev : 2 ^ (b₁ - a₁) % 2 = 0 := by
        rw [show b₁ - a₁ = (b₁ - a₁ - 1) + 1 by omega, pow_succ]; omega
      omega
    have hodd₂ : (2 ^ (b₂ - a₂) - 1) % 2 = 1 := by
      have : 2 ≤ 2 ^ (b₂ - a₂) := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 1 ≤ b₂ - a₂)
      have hev : 2 ^ (b₂ - a₂) % 2 = 0 := by
        rw [show b₂ - a₂ = (b₂ - a₂ - 1) + 1 by omega, pow_succ]; omega
      omega
    have ha_eq : a₁ = a₂ := by
      rcases lt_trichotomy a₁ a₂ with h | h | h
      · have hdvd : 2 ^ a₁ * (2 ^ (b₁ - a₁) - 1) =
            2 ^ a₁ * (2 ^ (a₂ - a₁) * (2 ^ (b₂ - a₂) - 1)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]; exact hmul_eq
        have hcan := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a₁) hdvd
        have hev : 2 ^ (a₂ - a₁) % 2 = 0 := by
          rw [show a₂ - a₁ = (a₂ - a₁ - 1) + 1 by omega, pow_succ]; omega
        have hev2 : (2 ^ (a₂ - a₁) * (2 ^ (b₂ - a₂) - 1)) % 2 = 0 := by
          rw [Nat.mul_mod, hev]; simp
        omega
      · exact h
      · have hdvd : 2 ^ a₂ * (2 ^ (b₂ - a₂) - 1) =
            2 ^ a₂ * (2 ^ (a₁ - a₂) * (2 ^ (b₁ - a₁) - 1)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' h.le]; exact hmul_eq.symm
        have hcan := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a₂) hdvd
        have hev : 2 ^ (a₁ - a₂) % 2 = 0 := by
          rw [show a₁ - a₂ = (a₁ - a₂ - 1) + 1 by omega, pow_succ]; omega
        have hev2 : (2 ^ (a₁ - a₂) * (2 ^ (b₁ - a₁) - 1)) % 2 = 0 := by
          rw [Nat.mul_mod, hev]; simp
        omega
    subst ha_eq
    have hu_eq : 2 ^ (b₁ - a₁) - 1 = 2 ^ (b₂ - a₁) - 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a₁) hmul_eq
    have hpow_sub : 2 ^ (b₁ - a₁) = 2 ^ (b₂ - a₁) := by
      have h1 : 1 ≤ 2 ^ (b₁ - a₁) := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (b₂ - a₁) := Nat.one_le_two_pow
      omega
    have hb_eq : b₁ = b₂ := by
      have := (Nat.pow_right_injective (by omega : 2 ≤ 2)) hpow_sub; omega
    subst hb_eq
    exact Prod.ext (ha₁.trans ha₂.symm) (hb₁.trans hb₂.symm)
  have hf₁₂_sq : ∫ x in Ioo (0 : ℝ) 1, f₁₂ x ^ 2 ≤ c₀ ^ 2 := by
    rw [integral_sq_sum_cos_phase_eq s₁₂ freq₁₂ hfreq₁₂_pos hfreq₁₂_inj coeff₁₂ phase₁₂]
    have hdisj : Disjoint (S.image Sum.inl) (S_lt.image Sum.inr) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases mem_image.mp h1 with ⟨_, _, h1'⟩; rcases mem_image.mp h2 with ⟨_, _, h2'⟩
      cases (h1'.trans h2'.symm)
    dsimp only [s₁₂]
    rw [sum_union hdisj, sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h),
      sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]
    have hsum_bd : ∑ n ∈ S, coeff₁₂ (Sum.inl n) ^ 2 + ∑ p ∈ S_lt, coeff₁₂ (Sum.inr p) ^ 2 ≤
        (1 / 2 : ℝ) * (∑ n ∈ S, b n ^ 2) ^ 2 := by
      rw [sum_sq_eq_diag_add_two_lt S (fun n ↦ b n ^ 2)]
      simp only [coeff₁₂, Sum.elim_inl, Sum.elim_inr, mul_pow]
      have hdiag : ∑ n ∈ S, (1 / 2 : ℝ) ^ 2 * (b n ^ 2) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ n ∈ S, (b n ^ 2) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun n _ ↦ by nlinarith [sq_nonneg (b n ^ 2)]
      have hcross : ∑ p ∈ S_lt, b p.1 ^ 2 * b p.2 ^ 2 =
          (1 / 2 : ℝ) * (2 * ∑ p ∈ S_lt, b p.1 ^ 2 * b p.2 ^ 2) := by
        rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
      linarith
    calc (1 / 2 : ℝ) * (∑ i ∈ S, coeff₁₂ (Sum.inl i) ^ 2 + ∑ p ∈ S_lt, coeff₁₂ (Sum.inr p) ^ 2)
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (∑ n ∈ S, b n ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
      _ = c₀ ^ 2 := by dsimp only [c₀]; ring
  have hf₃_sq : ∫ x in Ioo (0 : ℝ) 1, f₃ x ^ 2 ≤ c₀ ^ 2 := by
    rw [integral_sq_sum_cos_phase_eq S_lt (fun p ↦ p.2 - p.1) hfreq₃_pos hfreq₃_inj]
    have hsum_bd : ∑ p ∈ S_lt, (b p.1 * b p.2) ^ 2 ≤ (1 / 2 : ℝ) * (∑ n ∈ S, b n ^ 2) ^ 2 := by
      rw [sum_sq_eq_diag_add_two_lt S (fun n ↦ b n ^ 2)]
      have hnn : 0 ≤ ∑ n ∈ S, (b n ^ 2) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
      have heq : ∑ p ∈ S_lt, (b p.1 * b p.2) ^ 2 = ∑ p ∈ S_lt, b p.1 ^ 2 * b p.2 ^ 2 :=
        sum_congr rfl fun _ _ ↦ by ring
      linarith
    calc (1 / 2 : ℝ) * ∑ p ∈ S_lt, (b p.1 * b p.2) ^ 2
        ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (∑ n ∈ S, b n ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (by norm_num)
      _ = c₀ ^ 2 := by dsimp only [c₀]; ring
  have hf₁₂_int : ∫ x in Ioo (0 : ℝ) 1, f₁₂ x = 0 := by
    have hi : ∀ i ∈ s₁₂, IntegrableOn (fun x ↦ coeff₁₂ i *
        Real.cos (2 * Real.pi * (freq₁₂ i : ℝ) * x + phase₁₂ i)) (Ioo 0 1) volume := fun i _ ↦
      integrableOn_Ioo_of_continuous (continuous_const.mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)))
    dsimp only [f₁₂]; rw [integral_finsetSum s₁₂ hi]
    refine sum_eq_zero fun i hi' ↦ ?_
    have hz : ((freq₁₂ i : ℤ)) ≠ 0 := by have := hfreq₁₂_pos i hi'; omega
    rw [integral_const_mul,
      show (fun x : ℝ ↦ Real.cos (2 * Real.pi * (freq₁₂ i : ℝ) * x + phase₁₂ i)) =
        fun x ↦ Real.cos (2 * Real.pi * ((freq₁₂ i : ℤ) : ℝ) * x + phase₁₂ i) by rfl,
      integral_cos_add_phase_Ioo hz, mul_zero]
  have hf₃_int : ∫ x in Ioo (0 : ℝ) 1, f₃ x = 0 := by
    have hi : ∀ p ∈ S_lt, IntegrableOn (fun x ↦ (b p.1 * b p.2) * Real.cos (2 * Real.pi *
        ((p.2 - p.1 : ℕ) : ℝ) * x +
          (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1)))
        (Ioo 0 1) volume := fun p _ ↦
      integrableOn_Ioo_of_continuous (continuous_const.mul
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).add continuous_const)))
    dsimp only [f₃]; rw [integral_finsetSum S_lt hi]
    refine sum_eq_zero fun p hp ↦ ?_
    have hz : ((p.2 - p.1 : ℕ) : ℤ) ≠ 0 := by have := hfreq₃_pos p hp; omega
    rw [integral_const_mul,
      show (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((p.2 - p.1 : ℕ) : ℝ) * x +
          (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1))) =
        fun x ↦ Real.cos (2 * Real.pi * (((p.2 - p.1 : ℕ) : ℤ) : ℝ) * x +
          (2 * Real.pi * (p.2 : ℝ) * x_shift p.2 - 2 * Real.pi * (p.1 : ℝ) * x_shift p.1)) by
        rfl,
      integral_cos_add_phase_Ioo hz, mul_zero]
  have hf₄_eq : (fun x ↦ (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) *
      (x + x_shift n))) ^ 4) =
      fun x ↦ (c₀ ^ 2 + 2 * c₀ * (f₁₂ x + f₃ x)) + (f₁₂ x + f₃ x) ^ 2 := by
    ext x
    rw [show (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 4 =
      ((∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^ 2 by ring,
      hf_sq x]; ring
  rw [← hc₀_eq, hf₄_eq]
  have hi_c0 : IntegrableOn (fun _ : ℝ ↦ c₀ ^ 2) (Ioo 0 1) volume :=
    integrableOn_const (hs := measure_Ioo_lt_top.ne)
  have hi_lin : IntegrableOn (fun x ↦ 2 * c₀ * (f₁₂ x + f₃ x)) (Ioo 0 1) volume :=
    integrableOn_Ioo_of_continuous (continuous_const.mul (hf₁₂_cont.add hf₃_cont))
  have hi_sq : IntegrableOn (fun x ↦ (f₁₂ x + f₃ x) ^ 2) (Ioo 0 1) volume :=
    integrableOn_Ioo_of_continuous ((hf₁₂_cont.add hf₃_cont).pow 2)
  have hi_f12 : IntegrableOn f₁₂ (Ioo 0 1) volume := integrableOn_Ioo_of_continuous hf₁₂_cont
  have hi_f3 : IntegrableOn f₃ (Ioo 0 1) volume := integrableOn_Ioo_of_continuous hf₃_cont
  have hadd1 : ∫ x in Ioo (0 : ℝ) 1, ((c₀ ^ 2 + 2 * c₀ * (f₁₂ x + f₃ x)) + (f₁₂ x + f₃ x) ^ 2) =
      (∫ x in Ioo (0 : ℝ) 1, (c₀ ^ 2 + 2 * c₀ * (f₁₂ x + f₃ x))) +
      (∫ x in Ioo (0 : ℝ) 1, (f₁₂ x + f₃ x) ^ 2) :=
    integral_add (hi_c0.add hi_lin) hi_sq
  have hadd2 : ∫ x in Ioo (0 : ℝ) 1, (c₀ ^ 2 + 2 * c₀ * (f₁₂ x + f₃ x)) =
      (∫ _ in Ioo (0 : ℝ) 1, c₀ ^ 2) + (∫ x in Ioo (0 : ℝ) 1, 2 * c₀ * (f₁₂ x + f₃ x)) :=
    integral_add hi_c0 hi_lin
  have hadd3 : ∫ x in Ioo (0 : ℝ) 1, (f₁₂ x + f₃ x) =
      (∫ x in Ioo (0 : ℝ) 1, f₁₂ x) + (∫ x in Ioo (0 : ℝ) 1, f₃ x) :=
    integral_add hi_f12 hi_f3
  rw [hadd1, hadd2, integral_const_mul, hadd3, hf₁₂_int, hf₃_int, add_zero, mul_zero, add_zero,
    setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, smul_eq_mul,
    one_mul]
  have hsq_le : ∫ x in Ioo (0 : ℝ) 1, (f₁₂ x + f₃ x) ^ 2 ≤
      ∫ x in Ioo (0 : ℝ) 1, (2 * f₁₂ x ^ 2 + 2 * f₃ x ^ 2) :=
    integral_mono hi_sq
      ((integrableOn_Ioo_of_continuous (continuous_const.mul (hf₁₂_cont.pow 2))).add
        (integrableOn_Ioo_of_continuous (continuous_const.mul (hf₃_cont.pow 2))))
      fun x ↦ by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f₁₂ x - f₃ x)]
  have hadd4 : ∫ x in Ioo (0 : ℝ) 1, (2 * f₁₂ x ^ 2 + 2 * f₃ x ^ 2) =
      (∫ x in Ioo (0 : ℝ) 1, 2 * f₁₂ x ^ 2) + (∫ x in Ioo (0 : ℝ) 1, 2 * f₃ x ^ 2) :=
    integral_add (integrableOn_Ioo_of_continuous (continuous_const.mul (hf₁₂_cont.pow 2)))
      (integrableOn_Ioo_of_continuous (continuous_const.mul (hf₃_cont.pow 2)))
  rw [hadd4, integral_const_mul, integral_const_mul] at hsq_le
  linarith

private def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

private theorem oddDoubleFact_mul_two_pow_mul_factorial (m : ℕ) :
    oddDoubleFact m * 2 ^ m * Nat.factorial m = Nat.factorial (2 * m) := by
  induction m with
  | zero => simp [oddDoubleFact]
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, oddDoubleFact, pow_succ]
    calc (2 * m + 1) * oddDoubleFact m * (2 ^ m * 2) * ((m + 1) * Nat.factorial m)
        = (2 * m + 1) * (2 * (m + 1)) * (oddDoubleFact m * 2 ^ m * Nat.factorial m) := by ring
      _ = (2 * m + 1) * (2 * m + 1 + 1) * Nat.factorial (2 * m) := by rw [ih]; ring
      _ = (2 * m + 1 + 1) * ((2 * m + 1) * Nat.factorial (2 * m)) := by ring

private theorem two_pow_mul_factorial_le_factorial_two_mul (j : ℕ) :
    2 ^ j * Nat.factorial j ≤ Nat.factorial (2 * j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, pow_succ]
    have h1 : 2 * (j + 1) ≤ (2 * j + 1 + 1) * (2 * j + 1) := by nlinarith
    nlinarith [Nat.zero_le (Nat.factorial j), Nat.zero_le (2 ^ j)]

private theorem choose_two_mul_mul_oddDoubleFact_le (m j : ℕ) (hj : j ≤ m) :
    Nat.choose (2 * m) (2 * j) * oddDoubleFact (m - j) ≤ oddDoubleFact m * Nat.choose m j := by
  have hpos : 0 < (2 ^ (m - j) * Nat.factorial (m - j)) * (2 ^ j * Nat.factorial j) := by
    positivity
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  have h1 := oddDoubleFact_mul_two_pow_mul_factorial (m - j)
  have h2 := oddDoubleFact_mul_two_pow_mul_factorial m
  have h3 := two_pow_mul_factorial_le_factorial_two_mul j
  have hc1 : Nat.choose (2 * m) (2 * j) * Nat.factorial (2 * j) * Nat.factorial (2 * (m - j)) =
      Nat.factorial (2 * m) := by
    rw [show 2 * (m - j) = 2 * m - 2 * j by omega]
    exact Nat.choose_mul_factorial_mul_factorial (by omega : 2 * j ≤ 2 * m)
  have hc2 : Nat.choose m j * Nat.factorial j * Nat.factorial (m - j) = Nat.factorial m :=
    Nat.choose_mul_factorial_mul_factorial hj
  have hpow : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hj]
  have hle_lhs : Nat.choose (2 * m) (2 * j) * oddDoubleFact (m - j) *
      (2 ^ (m - j) * Nat.factorial (m - j) * (2 ^ j * Nat.factorial j)) ≤
      Nat.choose (2 * m) (2 * j) * (oddDoubleFact (m - j) * 2 ^ (m - j) * Nat.factorial (m - j)) *
        Nat.factorial (2 * j) := by
    calc Nat.choose (2 * m) (2 * j) * oddDoubleFact (m - j) *
          (2 ^ (m - j) * Nat.factorial (m - j) * (2 ^ j * Nat.factorial j))
        = Nat.choose (2 * m) (2 * j) * (oddDoubleFact (m - j) * 2 ^ (m - j) *
            Nat.factorial (m - j)) * (2 ^ j * Nat.factorial j) := by ring
      _ ≤ Nat.choose (2 * m) (2 * j) * (oddDoubleFact (m - j) * 2 ^ (m - j) *
            Nat.factorial (m - j)) * Nat.factorial (2 * j) := by
          gcongr
  have heq_lhs : Nat.choose (2 * m) (2 * j) *
      (oddDoubleFact (m - j) * 2 ^ (m - j) * Nat.factorial (m - j)) * Nat.factorial (2 * j) =
      Nat.factorial (2 * m) := by
    rw [h1]
    calc Nat.choose (2 * m) (2 * j) * Nat.factorial (2 * (m - j)) * Nat.factorial (2 * j)
        = Nat.choose (2 * m) (2 * j) * Nat.factorial (2 * j) * Nat.factorial (2 * (m - j)) := by
          ring
      _ = Nat.factorial (2 * m) := hc1
  have heq_rhs : oddDoubleFact m * Nat.choose m j *
      (2 ^ (m - j) * Nat.factorial (m - j) * (2 ^ j * Nat.factorial j)) =
      Nat.factorial (2 * m) := by
    calc oddDoubleFact m * Nat.choose m j *
          (2 ^ (m - j) * Nat.factorial (m - j) * (2 ^ j * Nat.factorial j))
        = oddDoubleFact m * (2 ^ (m - j) * 2 ^ j) *
            (Nat.choose m j * Nat.factorial j * Nat.factorial (m - j)) := by ring
      _ = oddDoubleFact m * 2 ^ m * Nat.factorial m := by rw [hpow, hc2]
      _ = Nat.factorial (2 * m) := h2
  exact hle_lhs.trans_eq (heq_lhs.trans heq_rhs.symm)

private theorem rademacher_finBool_even_moment_le (N : ℕ) (c : Fin N → ℝ) (m : ℕ) :
    (1 / (2 : ℝ) ^ N) * ∑ ε : Fin N → Bool, (∑ k : Fin N, c k * boolSign (ε k)) ^ (2 * m) ≤
      (oddDoubleFact m : ℝ) * (∑ k : Fin N, c k ^ 2) ^ m := by
  induction N generalizing m with
  | zero =>
    simp only [pow_zero, div_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
      Fin.sum_univ_zero]
    cases m with
    | zero => simp [oddDoubleFact]
    | succ m => simp [oddDoubleFact]
  | succ N ih =>
    let e : (Fin (N + 1) → Bool) ≃ (Fin N → Bool) × Bool :=
      ⟨fun ε ↦ (Fin.init ε, ε (Fin.last N)), fun p ↦ Fin.snoc p.1 p.2,
        fun ε ↦ by ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init],
        fun p ↦ by ext <;> simp⟩
    have hsum_eq : ∑ ε : Fin (N + 1) → Bool,
        (∑ k : Fin (N + 1), c k * boolSign (ε k)) ^ (2 * m) =
        ∑ ε : Fin N → Bool,
          ((∑ k : Fin N, c k.castSucc * boolSign (ε k) + c (Fin.last N)) ^ (2 * m) +
           (∑ k : Fin N, c k.castSucc * boolSign (ε k) - c (Fin.last N)) ^ (2 * m)) := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [Fintype.sum_bool]
      have hterm : ∀ b : Bool, (∑ k : Fin (N + 1), c k * boolSign (e.symm (ε, b) k)) =
          (∑ k : Fin N, c k.castSucc * boolSign (ε k)) + c (Fin.last N) * boolSign b := fun b ↦ by
        rw [Fin.sum_univ_castSucc]; congr 1
        · exact Finset.sum_congr rfl fun k _ ↦ by simp [e]
        · simp [e]
      rw [hterm true, hterm false, boolSign_true, boolSign_false, mul_one, mul_neg_one,
        ← sub_eq_add_neg]
    have hpow_avg : ∀ u v : ℝ, (u + v) ^ (2 * m) + (u - v) ^ (2 * m) =
        2 * ∑ j ∈ Finset.range (m + 1),
          (Nat.choose (2 * m) (2 * j) : ℝ) * u ^ (2 * (m - j)) * v ^ (2 * j) := fun u v ↦ by
      rw [add_pow, sub_eq_add_neg, add_pow, ← Finset.sum_add_distrib]
      have hterm : ∀ k ∈ Finset.range (2 * m + 1),
          u ^ k * v ^ (2 * m - k) * ↑((2 * m).choose k) +
            u ^ k * (-v) ^ (2 * m - k) * ↑((2 * m).choose k) =
            if Even (2 * m - k) then
              2 * ((Nat.choose (2 * m) k : ℝ) * u ^ k * v ^ (2 * m - k))
            else 0 := fun k _ ↦ by
        split_ifs with hev
        · rw [hev.neg_pow]; ring
        · rw [(Nat.not_even_iff_odd.mp hev).neg_pow]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.mul_sum]; symm
      refine Finset.sum_bij (fun j _ ↦ 2 * (m - j))
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, ⟨j, by omega⟩⟩)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
        (fun k hk ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨t, ht⟩ := hk.2
          refine ⟨t, Finset.mem_range.mpr (by omega), by omega⟩)
        fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hsub : 2 * m - 2 * (m - j) = 2 * j := by omega
          have hc : Nat.choose (2 * m) (2 * (m - j)) = Nat.choose (2 * m) (2 * j) := by
            rw [← Nat.choose_symm (by omega : 2 * (m - j) ≤ 2 * m), hsub]
          rw [hsub, hc]
    have hsplit : ∑ ε : Fin N → Bool,
        ((∑ k : Fin N, c k.castSucc * boolSign (ε k) + c (Fin.last N)) ^ (2 * m) +
         (∑ k : Fin N, c k.castSucc * boolSign (ε k) - c (Fin.last N)) ^ (2 * m)) =
        2 * ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
          (c (Fin.last N) ^ 2) ^ j *
          ∑ ε : Fin N → Bool, (∑ k : Fin N, c k.castSucc * boolSign (ε k)) ^ (2 * (m - j)) := by
      simp_rw [hpow_avg, ← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ε _ ↦ ?_
      rw [← pow_mul]; ring
    rw [hsum_eq, hsplit]
    have hscale : (1 / (2 : ℝ) ^ (N + 1)) * (2 * ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (2 * m) (2 * j) : ℝ) * (c (Fin.last N) ^ 2) ^ j *
        ∑ ε : Fin N → Bool, (∑ k : Fin N, c k.castSucc * boolSign (ε k)) ^ (2 * (m - j))) =
        ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * (c (Fin.last N) ^ 2) ^ j *
          ((1 / (2 : ℝ) ^ N) * ∑ ε : Fin N → Bool,
            (∑ k : Fin N, c k.castSucc * boolSign (ε k)) ^ (2 * (m - j))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ]; field_simp
    rw [hscale]
    have hsum_le : ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) *
        (c (Fin.last N) ^ 2) ^ j * ((1 / (2 : ℝ) ^ N) * ∑ ε : Fin N → Bool,
          (∑ k : Fin N, c k.castSucc * boolSign (ε k)) ^ (2 * (m - j))) ≤
        ∑ j ∈ Finset.range (m + 1), ((oddDoubleFact m : ℝ) * (Nat.choose m j : ℝ)) *
          ((c (Fin.last N) ^ 2) ^ j * (∑ k : Fin N, c k.castSucc ^ 2) ^ (m - j)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hih := ih (fun k ↦ c k.castSucc) (m - j)
      have hmul := mul_le_mul_of_nonneg_left hih (by positivity :
        0 ≤ (Nat.choose (2 * m) (2 * j) : ℝ) * (c (Fin.last N) ^ 2) ^ j)
      have hc : (Nat.choose (2 * m) (2 * j) : ℝ) * (oddDoubleFact (m - j) : ℝ) ≤
          (oddDoubleFact m : ℝ) * (Nat.choose m j : ℝ) := by
        exact_mod_cast choose_two_mul_mul_oddDoubleFact_le m j (by omega)
      have hpow_nn : 0 ≤ (c (Fin.last N) ^ 2) ^ j * (∑ k : Fin N, c k.castSucc ^ 2) ^ (m - j) :=
        mul_nonneg (by positivity) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      calc (Nat.choose (2 * m) (2 * j) : ℝ) * (c (Fin.last N) ^ 2) ^ j *
            ((1 / (2 : ℝ) ^ N) * ∑ ε : Fin N → Bool,
              (∑ k : Fin N, c k.castSucc * boolSign (ε k)) ^ (2 * (m - j)))
          ≤ (Nat.choose (2 * m) (2 * j) : ℝ) * (c (Fin.last N) ^ 2) ^ j *
              ((oddDoubleFact (m - j) : ℝ) * (∑ k : Fin N, c k.castSucc ^ 2) ^ (m - j)) := hmul
        _ = ((Nat.choose (2 * m) (2 * j) : ℝ) * (oddDoubleFact (m - j) : ℝ)) *
              ((c (Fin.last N) ^ 2) ^ j * (∑ k : Fin N, c k.castSucc ^ 2) ^ (m - j)) := by ring
        _ ≤ ((oddDoubleFact m : ℝ) * (Nat.choose m j : ℝ)) *
              ((c (Fin.last N) ^ 2) ^ j * (∑ k : Fin N, c k.castSucc ^ 2) ^ (m - j)) :=
            mul_le_mul_of_nonneg_right hc hpow_nn
    refine hsum_le.trans_eq ?_
    rw [Fin.sum_univ_castSucc, add_comm (∑ k : Fin N, c k.castSucc ^ 2) (c (Fin.last N) ^ 2),
      add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; ring

private theorem trig_d1_even_moment_le (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n = 1) (b x_shift : ℕ → ℝ)
    (hL2 : ∫ x in Ioo (0 : ℝ) 1,
        (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 =
      (1 / 2 : ℝ) * ∑ n ∈ S, b n ^ 2)
    (m : ℕ) (hm : 1 ≤ m) :
    ∫ x in Ioo (0 : ℝ) 1,
        (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ (2 * m) ≤
      (oddDoubleFact m : ℝ) * (2 : ℝ) ^ m * (∫ x in Ioo (0 : ℝ) 1,
        (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^ m := by
  let p : ℝ := ((2 * m : ℕ) : ℝ)
  have hp1 : 1 < p := by change (1 : ℝ) < ((2 * m : ℕ) : ℝ); exact_mod_cast (by omega : 1 < 2 * m)
  have hp0 : 0 < p := by positivity
  have hΦ : IsPaperYoungFunction (fun t ↦ t ^ p) := isPaperYoungFunction_rpow hp1
  have hdom := trig_subsystem_luxemburgNormUnit_le_of_dyadicWeight_le_one hΦ S
    (fun n hn ↦ ⟨(hS n hn).1, (hS n hn).2.le⟩) b x_shift
  have hT_meas : Measurable (fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) *
      (x + x_shift n))) :=
    Finset.measurable_sum S fun n _ ↦ measurable_const.mul
      (Real.measurable_cos.comp (measurable_const.mul (measurable_id.add_const _)))
  have hT_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 1),
      |∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))| ≤ M :=
    ⟨∑ n ∈ S, |b n|, Eventually.of_forall fun x ↦ (abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ ↦ (abs_mul _ _).trans_le
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)))⟩
  have hW_meas : Measurable (fun x ↦ ∑ n ∈ S, b n * walshFun n x) :=
    Finset.measurable_sum S fun n _ ↦ measurable_const.mul (measurable_walshFun n)
  have hW_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 1),
      |∑ n ∈ S, b n * walshFun n x| ≤ M :=
    ⟨∑ n ∈ S, |b n|, Eventually.of_forall fun x ↦ (abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun n _ ↦ by rw [abs_mul, abs_walshFun, mul_one])⟩
  rw [luxemburgNormUnit_rpow hp1 hT_meas.aestronglyMeasurable hT_bdd,
    luxemburgNormUnit_rpow hp1 hW_meas.aestronglyMeasurable hW_bdd] at hdom
  have hpow_le := Real.rpow_le_rpow (by positivity) hdom hp0.le
  rw [← Real.rpow_mul (setIntegral_nonneg measurableSet_Ioo
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (setIntegral_nonneg measurableSet_Ioo
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at hpow_le
  have hpow_eq : ∀ f : ℝ → ℝ, (fun x ↦ |f x| ^ p) = fun x ↦ f x ^ (2 * m) := fun f ↦ by
    ext x; dsimp only [p]; rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
  rw [hpow_eq, hpow_eq] at hpow_le
  let N : ℕ := S.sup (fun n ↦ Nat.log 2 n + 1) + 1
  have hSN := dyadicSupport_subset_range S
  let c : Fin N → ℝ := fun k ↦ if (2 ^ k.1) ∈ S then b (2 ^ k.1) else 0
  have hwalsh_eq : ∀ x : ℝ, (∑ n ∈ S, b n * walshFun n x) ^ (2 * m) =
      (∑ k : Fin N, c k * rademacherFun (k.1 + 1) x) ^ (2 * m) := fun x ↦ by
    congr 1; symm
    refine Finset.sum_bij_ne_zero (fun k _ _ ↦ 2 ^ k.1)
      (fun k _ hne ↦ by by_contra hn; simp [c, hn] at hne)
      (fun k₁ _ _ k₂ _ _ h ↦ Fin.ext (Nat.pow_right_injective (by omega : 2 ≤ 2) h)) ?_ ?_
    · intro n hn hne
      obtain ⟨k, hk_eq⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS n hn).1 (hS n hn).2
      have hkN : k < N := Finset.mem_range.mp (hSN (2 ^ k) (hk_eq ▸ hn) (by simp))
      refine ⟨⟨k, hkN⟩, Finset.mem_univ _, fun h0 ↦ hne ?_, hk_eq.symm⟩
      simp only [c, ← hk_eq, hn, ↓reduceIte] at h0
      rw [hk_eq, walshFun_two_pow, ← hk_eq]
      exact h0
    · intro k _ hne
      have hn : 2 ^ k.1 ∈ S := by by_contra h; simp [c, h] at hne
      simp [c, hn, walshFun_two_pow]
  have hbridge : ∫ x in Ioo (0 : ℝ) 1, (∑ k : Fin N, c k * rademacherFun (k.1 + 1) x) ^ (2 * m) =
      (1 / (2 : ℝ) ^ N) * ∑ ε : Fin N → Bool, (∑ k : Fin N, c k * boolSign (ε k)) ^ (2 * m) :=
    integral_rademacher_comp_eq_finBool N (fun v ↦ (∑ k : Fin N, c k * v k) ^ (2 * m))
  have hsum_c : ∑ k : Fin N, c k ^ 2 = ∑ n ∈ S, b n ^ 2 := by
    symm; refine Finset.sum_bij_ne_zero (fun n hn _ ↦ ⟨Nat.log 2 n, by
        obtain ⟨k, hk_eq⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS n hn).1 (hS n hn).2
        rw [hk_eq, Nat.log_pow (by omega : 1 < 2)]
        exact Finset.mem_range.mp (hSN (2 ^ k) (hk_eq ▸ hn) (by simp))⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun n₁ hn₁ _ n₂ hn₂ _ h ↦ by
        obtain ⟨k₁, hk₁⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS n₁ hn₁).1 (hS n₁ hn₁).2
        obtain ⟨k₂, hk₂⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS n₂ hn₂).1 (hS n₂ hn₂).2
        have h' := congrArg Fin.val h
        simp only [hk₁, hk₂, Nat.log_pow (by omega : 1 < 2)] at h'; rw [hk₁, hk₂, h'])
      (fun k _ hne ↦ by
        have hn : 2 ^ k.1 ∈ S := by by_contra h; simp [c, h] at hne
        refine ⟨2 ^ k.1, hn, fun h0 ↦ hne ?_, ?_⟩
        · simp [c, hn, h0]
        · ext; simp [Nat.log_pow (by omega : 1 < 2)])
      (fun n hn _ ↦ by
        obtain ⟨k, hk_eq⟩ := exists_two_pow_of_dyadicWeight_eq_one (hS n hn).1 (hS n hn).2
        simp only [hk_eq, Nat.log_pow (by omega : 1 < 2)]
        simp [c, ← hk_eq, hn])
  have hl2 : ∑ n ∈ S, b n ^ 2 = 2 * ∫ x in Ioo (0 : ℝ) 1,
      (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 := by
    rw [hL2]; ring
  simp_rw [hwalsh_eq] at hpow_le
  rw [hbridge] at hpow_le
  refine hpow_le.trans ((rademacher_finBool_even_moment_le N c m).trans_eq ?_)
  rw [hsum_c, hl2, mul_pow]; ring

private theorem continuous_lp_interp_Ioo {f : ℝ → ℝ} (hf : Continuous f)
    {p₀ p₁ p : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < p₁) (hle₀ : p₀ ≤ p) (hle₁ : p ≤ p₁) :
    (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) ^ (1 / p) ≤
      ((∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₀) ^ (1 / p₀)) ^
          ((1 / p - 1 / p₁) / (1 / p₀ - 1 / p₁)) *
        ((∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₁) ^ (1 / p₁)) ^
          ((1 / p₀ - 1 / p) / (1 / p₀ - 1 / p₁)) := by
  have hp : 0 < p := hp₀.trans_le hle₀
  have hp1_pos : 0 < p₁ := hp₀.trans hp₁
  let t : ℝ := (1 / p₀ - 1 / p) / (1 / p₀ - 1 / p₁)
  have hden : 0 < 1 / p₀ - 1 / p₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hp₀ hp₁)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp₀ hle₀)) hden.le
  have ht1 : t ≤ 1 := (div_le_one hden).mpr (sub_le_sub_left
    (one_div_le_one_div_of_le hp hle₁) _)
  have h1mt_eq : 1 - t = (1 / p - 1 / p₁) / (1 / p₀ - 1 / p₁) := by
    dsimp only [t]; field_simp [hden.ne']; ring
  rw [← h1mt_eq]
  let A : ℝ := (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₀) ^ (1 / p₀)
  let B : ℝ := (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₁) ^ (1 / p₁)
  have hIA : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₀ :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIB : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₁ :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIA _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hIB _
  have hI_le : ∀ ε : ℝ, 0 < ε →
      (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) ^ (1 / p) ≤ (A + ε) ^ (1 - t) * (B + ε) ^ t := by
    intro ε hε
    have hAε : 0 < A + ε := add_pos_of_nonneg_of_pos hA_nn hε
    have hBε : 0 < B + ε := add_pos_of_nonneg_of_pos hB_nn hε
    let α : ℝ := (1 - t) * p / p₀
    let β : ℝ := t * p / p₁
    have hα0 : 0 ≤ α := div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) hp.le) hp₀.le
    have hβ0 : 0 ≤ β := div_nonneg (mul_nonneg ht0 hp.le) hp1_pos.le
    have hαβ : α + β = 1 := by
      dsimp only [α, β, t]
      field_simp [hp₀.ne', hp₁.ne', hp.ne', hp1_pos.ne', hden.ne']; ring
    let C : ℝ := (A + ε) ^ (1 - t) * (B + ε) ^ t
    have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hAε _) (Real.rpow_pos_of_pos hBε _)
    have hpt : ∀ x : ℝ, (|f x| / C) ^ p ≤ α * (|f x| / (A + ε)) ^ p₀ + β * (|f x| / (B + ε)) ^ p₁ :=
      fun x ↦ by
        have hrew : (|f x| / C) ^ p =
            ((|f x| / (A + ε)) ^ p₀) ^ α * ((|f x| / (B + ε)) ^ p₁) ^ β := by
          have hnum : |f x| ^ ((1 - t) * p) * |f x| ^ (t * p) = |f x| ^ p := by
            rw [← Real.rpow_add' (abs_nonneg (f x)) (by ring_nf; exact hp.ne'),
              show (1 - t) * p + t * p = p by ring]
          have hdenC : (A + ε) ^ ((1 - t) * p) * (B + ε) ^ (t * p) = C ^ p := by
            dsimp only [C]
            rw [Real.mul_rpow (Real.rpow_nonneg hAε.le _) (Real.rpow_nonneg hBε.le _),
              ← Real.rpow_mul hAε.le, ← Real.rpow_mul hBε.le]
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hAε.le),
            ← Real.rpow_mul (div_nonneg (abs_nonneg _) hBε.le),
            show p₀ * α = (1 - t) * p by dsimp [α]; field_simp [hp₀.ne'],
            show p₁ * β = t * p by dsimp [β]; field_simp [hp1_pos.ne'],
            Real.div_rpow (abs_nonneg _) hC.le, Real.div_rpow (abs_nonneg _) hAε.le,
            Real.div_rpow (abs_nonneg _) hBε.le, div_mul_div_comm, hnum, hdenC]
        rw [hrew]
        exact Real.geom_mean_le_arith_mean2_weighted hα0 hβ0
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hAε.le) _)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hBε.le) _) hαβ
    have hi_p : IntegrableOn (fun x ↦ |f x| ^ p) (Ioo 0 1) volume :=
      integrableOn_Ioo_of_continuous (Continuous.rpow_const hf.norm fun _ ↦ Or.inr hp.le)
    have hi_0 : IntegrableOn (fun x ↦ |f x| ^ p₀) (Ioo 0 1) volume :=
      integrableOn_Ioo_of_continuous (Continuous.rpow_const hf.norm fun _ ↦ Or.inr hp₀.le)
    have hi_1 : IntegrableOn (fun x ↦ |f x| ^ p₁) (Ioo 0 1) volume :=
      integrableOn_Ioo_of_continuous (Continuous.rpow_const hf.norm fun _ ↦ Or.inr hp1_pos.le)
    have hi_lhs : IntegrableOn (fun x ↦ (|f x| / C) ^ p) (Ioo 0 1) volume := by
      simp_rw [Real.div_rpow (abs_nonneg _) hC.le, div_eq_mul_inv]; exact hi_p.mul_const _
    have hi_r0 : IntegrableOn (fun x ↦ α * (|f x| / (A + ε)) ^ p₀) (Ioo 0 1) volume := by
      simp_rw [Real.div_rpow (abs_nonneg _) hAε.le, div_eq_mul_inv]
      exact (hi_0.mul_const _).const_mul α
    have hi_r1 : IntegrableOn (fun x ↦ β * (|f x| / (B + ε)) ^ p₁) (Ioo 0 1) volume := by
      simp_rw [Real.div_rpow (abs_nonneg _) hBε.le, div_eq_mul_inv]
      exact (hi_1.mul_const _).const_mul β
    have hmono := integral_mono hi_lhs (hi_r0.add hi_r1) hpt
    have hadd_eq : (∫ x in Ioo (0 : ℝ) 1,
        (α * (|f x| / (A + ε)) ^ p₀ + β * (|f x| / (B + ε)) ^ p₁)) =
        (∫ x in Ioo (0 : ℝ) 1, α * (|f x| / (A + ε)) ^ p₀) +
        (∫ x in Ioo (0 : ℝ) 1, β * (|f x| / (B + ε)) ^ p₁) :=
      integral_add hi_r0 hi_r1
    change ∫ x in Ioo (0 : ℝ) 1, (|f x| / C) ^ p ≤
      ∫ x in Ioo (0 : ℝ) 1, (α * (|f x| / (A + ε)) ^ p₀ + β * (|f x| / (B + ε)) ^ p₁) at hmono
    rw [hadd_eq, integral_const_mul, integral_const_mul] at hmono
    simp_rw [Real.div_rpow (abs_nonneg _) hAε.le, Real.div_rpow (abs_nonneg _) hBε.le,
      Real.div_rpow (abs_nonneg _) hC.le, div_eq_mul_inv, integral_mul_const] at hmono
    have hA_pow : A ^ p₀ = ∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₀ := by
      dsimp only [A]; rw [← Real.rpow_mul hIA, one_div_mul_cancel hp₀.ne', Real.rpow_one]
    have hB_pow : B ^ p₁ = ∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₁ := by
      dsimp only [B]; rw [← Real.rpow_mul hIB, one_div_mul_cancel hp1_pos.ne', Real.rpow_one]
    have h1 : (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₀) * ((A + ε) ^ p₀)⁻¹ ≤ 1 := by
      rw [← hA_pow, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hAε _)]
      exact Real.rpow_le_rpow hA_nn (by linarith) hp₀.le
    have h2 : (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₁) * ((B + ε) ^ p₁)⁻¹ ≤ 1 := by
      rw [← hB_pow, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hBε _)]
      exact Real.rpow_le_rpow hB_nn (by linarith) hp1_pos.le
    have hdivC : (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) * (C ^ p)⁻¹ ≤ 1 := by
      calc (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) * (C ^ p)⁻¹
          ≤ α * ((∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₀) * ((A + ε) ^ p₀)⁻¹) +
            β * ((∫ x in Ioo (0 : ℝ) 1, |f x| ^ p₁) * ((B + ε) ^ p₁)⁻¹) := hmono
        _ ≤ α * 1 + β * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 hα0)
            (mul_le_mul_of_nonneg_left h2 hβ0)
        _ = 1 := by linarith
    have hCp : ∫ x in Ioo (0 : ℝ) 1, |f x| ^ p ≤ C ^ p :=
      (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hC _)).mp hdivC |>.trans_eq (one_mul _)
    exact (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) hCp (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hC.le, mul_one_div_cancel hp.ne', Real.rpow_one])
  have hcont : Continuous (fun ε : ℝ ↦ (A + ε) ^ (1 - t) * (B + ε) ^ t) :=
    ((continuous_const.add continuous_id).rpow_const fun x ↦ Or.inr (sub_nonneg.mpr ht1)).mul
      ((continuous_const.add continuous_id).rpow_const fun x ↦ Or.inr ht0)
  have htend : Tendsto (fun ε : ℝ ↦ (A + ε) ^ (1 - t) * (B + ε) ^ t)
      (𝓝[Set.Ioi 0] 0) (𝓝 ((A + 0) ^ (1 - t) * (B + 0) ^ t)) :=
    hcont.continuousAt.continuousWithinAt
  rw [add_zero, add_zero] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hI_le ε hε)

private theorem continuous_lp_le_of_le {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) :
    (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) ^ (1 / p) ≤
      (∫ x in Ioo (0 : ℝ) 1, |f x| ^ q) ^ (1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  let A : ℝ := (∫ x in Ioo (0 : ℝ) 1, |f x| ^ q) ^ (1 / q)
  have hI : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, |f x| ^ q :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hI _
  have hI_le : ∀ ε : ℝ, 0 < ε → (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) ^ (1 / p) ≤ A + ε := by
    intro ε hε
    have hAε : 0 < A + ε := add_pos_of_nonneg_of_pos hA_nn hε
    have h1 : ∀ x : ℝ, (|f x| / (A + ε)) ^ p ≤
        (p / q) * (|f x| / (A + ε)) ^ q + (1 - p / q) * 1 := fun x ↦ by
      have hdiv : p / q ≤ 1 := (div_le_one hq).mpr hpq
      have h0 : 0 ≤ p / q := div_nonneg hp.le hq.le
      have hrew : (|f x| / (A + ε)) ^ p = ((|f x| / (A + ε)) ^ q) ^ (p / q) * 1 ^ (1 - p / q) := by
        rw [Real.one_rpow, mul_one, ← Real.rpow_mul (div_nonneg (abs_nonneg _) hAε.le),
          mul_div_cancel₀ _ hq.ne']
      rw [hrew]
      exact Real.geom_mean_le_arith_mean2_weighted h0 (sub_nonneg.mpr hdiv)
        (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hAε.le) _) zero_le_one (by ring)
    have hi_p : IntegrableOn (fun x ↦ |f x| ^ p) (Ioo 0 1) volume :=
      integrableOn_Ioo_of_continuous (Continuous.rpow_const hf.norm fun _ ↦ Or.inr hp.le)
    have hi_q : IntegrableOn (fun x ↦ |f x| ^ q) (Ioo 0 1) volume :=
      integrableOn_Ioo_of_continuous (Continuous.rpow_const hf.norm fun _ ↦ Or.inr hq.le)
    have hi_lhs : IntegrableOn (fun x ↦ (|f x| / (A + ε)) ^ p) (Ioo 0 1) volume := by
      simp_rw [Real.div_rpow (abs_nonneg _) hAε.le, div_eq_mul_inv]; exact hi_p.mul_const _
    have hi_rq : IntegrableOn (fun x ↦ (p / q) * (|f x| / (A + ε)) ^ q) (Ioo 0 1) volume := by
      simp_rw [Real.div_rpow (abs_nonneg _) hAε.le, div_eq_mul_inv]
      exact (hi_q.mul_const _).const_mul _
    have hi_c : IntegrableOn (fun _ : ℝ ↦ (1 - p / q) * 1) (Ioo 0 1) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hmono := integral_mono hi_lhs (hi_rq.add hi_c) h1
    have hadd_eq : (∫ x in Ioo (0 : ℝ) 1, ((p / q) * (|f x| / (A + ε)) ^ q + (1 - p / q) * 1)) =
        (∫ x in Ioo (0 : ℝ) 1, (p / q) * (|f x| / (A + ε)) ^ q) +
        (∫ _ in Ioo (0 : ℝ) 1, (1 - p / q) * 1) :=
      integral_add hi_rq hi_c
    change ∫ x in Ioo (0 : ℝ) 1, (|f x| / (A + ε)) ^ p ≤
      ∫ x in Ioo (0 : ℝ) 1, ((p / q) * (|f x| / (A + ε)) ^ q + (1 - p / q) * 1) at hmono
    rw [hadd_eq, integral_const_mul, setIntegral_const, Real.volume_real_Ioo, sub_zero,
      max_eq_left zero_le_one, smul_eq_mul, one_mul] at hmono
    simp_rw [Real.div_rpow (abs_nonneg _) hAε.le, div_eq_mul_inv, integral_mul_const] at hmono
    have hA_pow : A ^ q = ∫ x in Ioo (0 : ℝ) 1, |f x| ^ q := by
      dsimp only [A]; rw [← Real.rpow_mul hI, one_div_mul_cancel hq.ne', Real.rpow_one]
    have hq_le : (∫ x in Ioo (0 : ℝ) 1, |f x| ^ q) * ((A + ε) ^ q)⁻¹ ≤ 1 := by
      rw [← hA_pow, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hAε _)]
      exact Real.rpow_le_rpow hA_nn (by linarith) hq.le
    have hp_le : (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) * ((A + ε) ^ p)⁻¹ ≤ 1 := by
      have hpq_nn : 0 ≤ p / q := div_nonneg hp.le hq.le
      calc (∫ x in Ioo (0 : ℝ) 1, |f x| ^ p) * ((A + ε) ^ p)⁻¹
          ≤ (p / q) * ((∫ x in Ioo (0 : ℝ) 1, |f x| ^ q) * ((A + ε) ^ q)⁻¹) +
              (1 - p / q) * 1 := hmono
        _ ≤ (p / q) * 1 + (1 - p / q) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hq_le hpq_nn) le_rfl
        _ = 1 := by ring
    have hp_mul := (mul_inv_le_iff₀ (Real.rpow_pos_of_pos hAε _)).mp hp_le |>.trans_eq (one_mul _)
    exact (Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) hp_mul (by positivity)).trans_eq
      (by rw [← Real.rpow_mul hAε.le, mul_one_div_cancel hp.ne', Real.rpow_one])
  have htend : Tendsto (fun ε : ℝ ↦ A + ε) (𝓝[Set.Ioi 0] 0) (𝓝 (A + 0)) :=
    (continuous_const.add continuous_id).continuousAt.continuousWithinAt
  rw [add_zero] at htend
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall hI_le)

private theorem oddDoubleFact_tail_bound :
    ∀ m : ℕ, 6 ≤ m → 2 ^ (m + 1) * oddDoubleFact (m + 1) ≤ (2 * m - 1) ^ (m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simp [oddDoubleFact]
  | succ m hm ih =>
    have hstep : 2 * (2 * m + 3) * (2 * m - 1) ^ (m + 1) ≤ (2 * (m + 1) - 1) ^ (m + 2) := by
      have heq : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
      rw [heq]
      set a : ℕ := 2 * m - 1
      have ha_eq : 2 * m + 3 = a + 4 := by simp only [a]; omega
      have hm_eq_a : 2 * m = a + 1 := by simp only [a]; omega
      rw [ha_eq]
      have hbin : a ^ (m - 1) * (a ^ 2 + (m + 1) * 2 * a + 2 * m * (m + 1)) ≤
          (a + 2) ^ (m + 1) := by
        have hsum : ∑ k ∈ ({m + 1, m, m - 1} : Finset ℕ),
            a ^ k * 2 ^ (m + 1 - k) * (m + 1).choose k ≤ (a + 2) ^ (m + 1) := by
          rw [add_pow]
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega))
            (fun _ _ _ ↦ Nat.zero_le _)
        have hm_ne1 : m + 1 ∉ ({m, m - 1} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        have hm_ne2 : m ∉ ({m - 1} : Finset ℕ) := by
          simp only [Finset.mem_singleton]; omega
        rw [Finset.sum_insert hm_ne1, Finset.sum_insert hm_ne2, Finset.sum_singleton] at hsum
        have hm1 : m + 1 - (m + 1) = 0 := by omega
        have hm0 : m + 1 - m = 1 := by omega
        have hm2 : m + 1 - (m - 1) = 2 := by omega
        have hch1 : (m + 1).choose m = m + 1 := by
          rw [← Nat.choose_symm (by omega : m ≤ m + 1), hm0, Nat.choose_one_right]
        have hch2 : 4 * (m + 1).choose (m - 1) = 2 * m * (m + 1) := by
          rw [← Nat.choose_symm (by omega : m - 1 ≤ m + 1), hm2]
          have hchoose2 := Nat.choose_two_right (m + 1)
          have hdvd : 2 ∣ (m + 1) * m := mul_comm (m + 1) m ▸ (Nat.even_mul_succ_self m).two_dvd
          have hdiv := Nat.div_mul_cancel hdvd
          rw [Nat.add_sub_cancel] at hchoose2
          rw [hchoose2, show 4 * ((m + 1) * m / 2) = 2 * ((m + 1) * m / 2 * 2) by ring, hdiv]
          ring
        rw [hm1, hm0, hm2, Nat.choose_self, hch1] at hsum
        have hp1 : a ^ (m + 1) = a ^ (m - 1) * a ^ 2 := by rw [← pow_add]; congr 1; omega
        have hp2 : a ^ m = a ^ (m - 1) * a := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_add, pow_one]
        calc a ^ (m - 1) * (a ^ 2 + (m + 1) * 2 * a + 2 * m * (m + 1))
            = a ^ (m - 1) * a ^ 2 + a ^ (m - 1) * a * 2 * (m + 1) +
                a ^ (m - 1) * (4 * (m + 1).choose (m - 1)) := by rw [hch2]; ring
          _ = a ^ (m + 1) * 2 ^ 0 * 1 + (a ^ m * 2 ^ 1 * (m + 1) +
                a ^ (m - 1) * 2 ^ 2 * (m + 1).choose (m - 1)) := by
              rw [← hp1, ← hp2]; ring
          _ ≤ (a + 2) ^ (m + 1) := hsum
      have hcore : 2 * (a + 4) * a ^ 2 ≤ (a + 2) * (a ^ 2 + (m + 1) * 2 * a + 2 * m * (m + 1)) := by
        have h1 : 2 * m * (m + 1) ≥ 7 * (a + 1) := by nlinarith
        nlinarith
      have h2m : 2 * (a + 4) * a ^ (m + 1) ≤
          (a + 2) * (a ^ (m - 1) * (a ^ 2 + (m + 1) * 2 * a + 2 * m * (m + 1))) := by
        have hp1 : a ^ (m + 1) = a ^ (m - 1) * a ^ 2 := by rw [← pow_add]; congr 1; omega
        rw [hp1]
        calc 2 * (a + 4) * (a ^ (m - 1) * a ^ 2)
            = a ^ (m - 1) * (2 * (a + 4) * a ^ 2) := by ring
          _ ≤ a ^ (m - 1) * ((a + 2) * (a ^ 2 + (m + 1) * 2 * a + 2 * m * (m + 1))) :=
              Nat.mul_le_mul_left _ hcore
          _ = (a + 2) * (a ^ (m - 1) * (a ^ 2 + (m + 1) * 2 * a + 2 * m * (m + 1))) := by ring
      rw [pow_succ' (a + 2) (m + 1)]
      exact h2m.trans (Nat.mul_le_mul_left (a + 2) hbin)
    have hind : 2 ^ (m + 2) * oddDoubleFact (m + 2) =
        2 * (2 * m + 3) * (2 ^ (m + 1) * oddDoubleFact (m + 1)) := by
      rw [pow_succ', oddDoubleFact, show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; ring
    rw [hind]
    exact (Nat.mul_le_mul_left _ ih).trans hstep

private theorem log_inv_sub_one_tangent_le {u ustar : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2)
    (hus0 : 0 < ustar) (hus1 : ustar < 1 / 2) :
    Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (u - ustar) ≤
      Real.log (1 / u - 1) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 / t - 1)
  let g' : ℝ → ℝ := fun t ↦ -1 / (t * (1 - t))
  have hg_deriv : ∀ t : ℝ, 0 < t → t < 1 / 2 → HasDerivAt g (g' t) t := fun t ht0 ht1 ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 / s - 1) (-1 / t ^ 2) t := by
      simpa [neg_div, one_div] using ((hasDerivAt_inv ht0.ne').sub_const (1 : ℝ))
    have hpos : 1 / t - 1 ≠ 0 := by
      have : 1 < 1 / t := (one_lt_div ht0).mpr (by linarith)
      linarith
    have hlog := (Real.hasDerivAt_log hpos).comp t hinner
    refine hlog.congr_deriv ?_
    dsimp only [g']; field_simp [ht0.ne', (by linarith : 1 - t ≠ 0)]
  rcases lt_trichotomy u ustar with hlt | rfl | hgt
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun t ht ↦ (hg_deriv t (hu0.trans_le ht.1)
        (ht.2.trans_lt hus1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv t (hu0.trans ht.1) (ht.2.trans hus1))
    have hc_prod : c * (1 - c) < ustar * (1 - ustar) := by
      nlinarith [hc_mem.1, hc_mem.2, hus1]
    have hc_pos : 0 < c * (1 - c) := mul_pos (hu0.trans hc_mem.1) (by linarith [hc_mem.2, hus1])
    have hus_pos : 0 < ustar * (1 - ustar) := mul_pos hus0 (by linarith)
    have hgp : g' c < g' ustar := by
      dsimp only [g']; rw [neg_div, neg_div, neg_lt_neg_iff]
      exact one_div_lt_one_div_of_lt hc_pos hc_prod
    have hmul : g' ustar * (u - ustar) ≤ g' c * (u - ustar) :=
      mul_le_mul_of_nonpos_right hgp.le (by linarith)
    have hsub : g u - g ustar = g' c * (u - ustar) := by
      rw [eq_div_iff (by linarith : ustar - u ≠ 0)] at hc_eq
      linear_combination hc_eq
    linarith
  · simp
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun t ht ↦ (hg_deriv t (hus0.trans_le ht.1)
        (ht.2.trans_lt hu1)).continuousAt.continuousWithinAt)
      (fun t ht ↦ hg_deriv t (hus0.trans ht.1) (ht.2.trans hu1))
    have hc_prod : ustar * (1 - ustar) < c * (1 - c) := by
      nlinarith [hc_mem.1, hc_mem.2, hu1]
    have hc_pos : 0 < c * (1 - c) := mul_pos (hus0.trans hc_mem.1) (by linarith [hc_mem.2, hu1])
    have hus_pos : 0 < ustar * (1 - ustar) := mul_pos hus0 (by linarith)
    have hgp : g' ustar < g' c := by
      dsimp only [g']; rw [neg_div, neg_div, neg_lt_neg_iff]
      exact one_div_lt_one_div_of_lt hus_pos hc_prod
    have hmul : g' ustar * (u - ustar) ≤ g' c * (u - ustar) :=
      mul_le_mul_of_nonneg_right hgp.le (by linarith)
    have hsub : g u - g ustar = g' c * (u - ustar) := by
      rw [eq_div_iff (by linarith : u - ustar ≠ 0)] at hc_eq
      exact hc_eq.symm
    linarith

private theorem exp_eight_bound {x : ℝ} (hx : -8 ≤ x) : (1 + x / 8) ^ 8 ≤ Real.exp x := by
  have h1 : 0 ≤ 1 + x / 8 := by linarith
  have h2 := pow_le_pow_left₀ h1 (add_comm 1 (x / 8) ▸ Real.add_one_le_exp (x / 8)) 8
  rwa [← Real.exp_nat_mul, show ((8 : ℕ) : ℝ) * (x / 8) = x by push_cast; ring] at h2
private theorem rpow_inv_nat_le {x b : ℝ} {n : ℕ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hn : n ≠ 0)
    (hle : x ≤ b ^ n) : x ^ (1 / (n : ℝ)) ≤ b :=
  (Real.rpow_le_rpow hx hle (by positivity)).trans_eq
    (by rw [← Real.rpow_natCast b n, ← Real.rpow_mul hb,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one])
private theorem pow_inv_left_eq (c₀ c₁ : ℝ) {u₀ u₁ : ℝ} (h : u₀ ≠ u₁) :
    c₀ ^ ((u₀ - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - u₀) / (u₀ - u₁)) = c₀ := by
  rw [div_self (sub_ne_zero.mpr h), sub_self, zero_div, Real.rpow_one, Real.rpow_zero, mul_one]
private theorem pow_inv_right_eq (c₀ c₁ : ℝ) {u₀ u₁ : ℝ} (h : u₀ ≠ u₁) :
    c₀ ^ ((u₁ - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - u₁) / (u₀ - u₁)) = c₁ := by
  rw [sub_self, zero_div, div_self (sub_ne_zero.mpr h), Real.rpow_zero, Real.rpow_one, one_mul]

private theorem affine_interp_le_tangent {c₀ c₁ u₀ u₁ ua ub ustar u : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hu_lt : u₁ < u₀)
    (_hua : ua ∈ Icc u₁ u₀) (_hub : ub ∈ Icc u₁ u₀) (hu : u ∈ Icc ub ua)
    (hu_pos : 0 < u) (hu_half : u < 1 / 2) (hus0 : 0 < ustar) (hus1 : ustar < 1 / 2)
    (h_a : c₀ ^ ((ua - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - ua) / (u₀ - u₁)) ≤
      (1 / ustar - 1) * (1 + ((-1 / (ustar * (1 - ustar))) * (ua - ustar)) / 8) ^ 8)
    (h_b : c₀ ^ ((ub - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - ub) / (u₀ - u₁)) ≤
      (1 / ustar - 1) * (1 + ((-1 / (ustar * (1 - ustar))) * (ub - ustar)) / 8) ^ 8)
    (hx_a : -8 ≤ (-1 / (ustar * (1 - ustar))) * (ua - ustar))
    (hx_b : -8 ≤ (-1 / (ustar * (1 - ustar))) * (ub - ustar)) :
    c₀ ^ ((u - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - u) / (u₀ - u₁)) ≤ 1 / u - 1 := by
  have hden : 0 < u₀ - u₁ := sub_pos.mpr hu_lt
  have hus_gt1 : 0 < 1 / ustar - 1 := by
    have : 1 < 1 / ustar := (one_lt_div hus0).mpr (by linarith)
    linarith
  have hu_gt1 : 0 < 1 / u - 1 := by
    have : 1 < 1 / u := (one_lt_div hu_pos).mpr (by linarith)
    linarith
  have hlog_a : ((ua - u₁) / (u₀ - u₁)) * Real.log c₀ +
      ((u₀ - ua) / (u₀ - u₁)) * Real.log c₁ ≤
      Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (ua - ustar) := by
    have ha_pos : 0 < c₀ ^ ((ua - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - ua) / (u₀ - u₁)) :=
      mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hc₁ _)
    have hle := h_a.trans (mul_le_mul_of_nonneg_left (exp_eight_bound hx_a) hus_gt1.le)
    have hlog := Real.log_le_log ha_pos hle
    rw [Real.log_mul (Real.rpow_pos_of_pos hc₀ _).ne' (Real.rpow_pos_of_pos hc₁ _).ne',
      Real.log_rpow hc₀, Real.log_rpow hc₁,
      Real.log_mul hus_gt1.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog
  have hlog_b : ((ub - u₁) / (u₀ - u₁)) * Real.log c₀ +
      ((u₀ - ub) / (u₀ - u₁)) * Real.log c₁ ≤
      Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (ub - ustar) := by
    have hb_pos : 0 < c₀ ^ ((ub - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - ub) / (u₀ - u₁)) :=
      mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hc₁ _)
    have hle := h_b.trans (mul_le_mul_of_nonneg_left (exp_eight_bound hx_b) hus_gt1.le)
    have hlog := Real.log_le_log hb_pos hle
    rw [Real.log_mul (Real.rpow_pos_of_pos hc₀ _).ne' (Real.rpow_pos_of_pos hc₁ _).ne',
      Real.log_rpow hc₀, Real.log_rpow hc₁,
      Real.log_mul hus_gt1.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    exact hlog
  have hlog_u : ((u - u₁) / (u₀ - u₁)) * Real.log c₀ +
      ((u₀ - u) / (u₀ - u₁)) * Real.log c₁ ≤
      Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (u - ustar) := by
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with hba | hba
    · have heq : u = ua := le_antisymm hu.2 (hba ▸ hu.1)
      subst heq; exact hlog_a
    · let θ : ℝ := (u - ub) / (ua - ub)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hba.le)
      have hθ1 : θ ≤ 1 := (div_le_one (sub_pos.mpr hba)).mpr (sub_le_sub_right hu.2 ub)
      have hcomb : θ * ua + (1 - θ) * ub = u := by
        dsimp only [θ]; field_simp [(sub_pos.mpr hba).ne']; ring
      have h1 := mul_le_mul_of_nonneg_left hlog_a hθ0
      have h2 := mul_le_mul_of_nonneg_left hlog_b (sub_nonneg.mpr hθ1)
      have hadd := add_le_add h1 h2
      have heqL : θ * (((ua - u₁) / (u₀ - u₁)) * Real.log c₀ +
            ((u₀ - ua) / (u₀ - u₁)) * Real.log c₁) +
          (1 - θ) * (((ub - u₁) / (u₀ - u₁)) * Real.log c₀ +
            ((u₀ - ub) / (u₀ - u₁)) * Real.log c₁) =
          ((u - u₁) / (u₀ - u₁)) * Real.log c₀ + ((u₀ - u) / (u₀ - u₁)) * Real.log c₁ := by
        rw [← hcomb]; field_simp [hden.ne']; ring
      have heqR : θ * (Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (ua - ustar)) +
          (1 - θ) * (Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (ub - ustar)) =
          Real.log (1 / ustar - 1) + (-1 / (ustar * (1 - ustar))) * (u - ustar) := by
        rw [← hcomb]; ring
      linarith
  have hlog_fin := hlog_u.trans (log_inv_sub_one_tangent_le hu_pos hu_half hus0 hus1)
  have hlhs_pos : 0 < c₀ ^ ((u - u₁) / (u₀ - u₁)) * c₁ ^ ((u₀ - u) / (u₀ - u₁)) :=
    mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hc₁ _)
  rw [← Real.log_le_log_iff hlhs_pos hu_gt1,
    Real.log_mul (Real.rpow_pos_of_pos hc₀ _).ne' (Real.rpow_pos_of_pos hc₁ _).ne',
    Real.log_rpow hc₀, Real.log_rpow hc₁]
  exact hlog_fin

/-- Sharp `d = 1` hypercontractive `L^p`–`L^2` bound `‖T‖_p ≤ (p - 1) ^ (1 / 2) * ‖T‖_2` for
`p > 2` and arbitrary shifts `x_shift`. -/
theorem trig_d1_lp_l2_le {p : ℝ} (hp : 2 < p)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n = 1) (b x_shift : ℕ → ℝ)
    (hL2 : ∫ x in Ioo (0 : ℝ) 1,
        (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2 =
      (1 / 2 : ℝ) * ∑ n ∈ S, b n ^ 2) :
    (∫ x in Ioo (0 : ℝ) 1,
      |∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))| ^ p) ^ (1 / p) ≤
      (p - 1) ^ (1 / 2 : ℝ) * (∫ x in Ioo (0 : ℝ) 1,
          (∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))) ^ 2) ^
            (1 / 2 : ℝ) := by
  let T : ℝ → ℝ := fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * (x + x_shift n))
  have hT_cont : Continuous T := continuous_finsetSum_real S fun n _ ↦
    continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_id.add_const _)))
  have hI2_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, T x ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  let N₂ : ℝ := (∫ x in Ioo (0 : ℝ) 1, T x ^ 2) ^ (1 / 2 : ℝ)
  have hN₂_nn : 0 ≤ N₂ := Real.rpow_nonneg hI2_nn _
  have hN₂_sq : (∫ x in Ioo (0 : ℝ) 1, |T x| ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) = N₂ := by
    simp only [Real.rpow_two, sq_abs]; rfl
  have heven_norm : ∀ m : ℕ, 1 ≤ m →
      (∫ x in Ioo (0 : ℝ) 1, |T x| ^ ((2 * m : ℕ) : ℝ)) ^ (1 / ((2 * m : ℕ) : ℝ)) ≤
        (((oddDoubleFact m : ℝ) * (2 : ℝ) ^ m) ^ (1 / (m : ℝ))) ^ (1 / 2 : ℝ) * N₂ := by
    intro m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2m0 : ((2 * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow := trig_d1_even_moment_le S hS b x_shift hL2 m hm
    have heq : (fun x ↦ |T x| ^ ((2 * m : ℕ) : ℝ)) = fun x ↦ T x ^ (2 * m) := by
      ext x; rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]
    rw [heq]
    have hpow' := Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
        by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      hpow (by positivity : (0 : ℝ) ≤ 1 / ((2 * m : ℕ) : ℝ))
    refine hpow'.trans_eq ?_
    have hbase : ((oddDoubleFact m : ℝ) * 2 ^ m) ^ (1 / ((2 * m : ℕ) : ℝ)) =
        (((oddDoubleFact m : ℝ) * 2 ^ m) ^ (1 / (m : ℝ))) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_mul (by positivity), Nat.cast_mul, Nat.cast_ofNat]; congr 1; field_simp
    have hT2 : ((∫ x in Ioo (0 : ℝ) 1, T x ^ 2) ^ m) ^ (1 / ((2 * m : ℕ) : ℝ)) = N₂ := by
      dsimp only [N₂]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hI2_nn, Nat.cast_mul, Nat.cast_ofNat]
      congr 1; field_simp
    rw [Real.mul_rpow (by positivity) (pow_nonneg hI2_nn _), hbase, hT2]
  have h4_norm : (∫ x in Ioo (0 : ℝ) 1, |T x| ^ (4 : ℝ)) ^ (1 / (4 : ℝ)) ≤
      ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) * N₂ := by
    have h4 := trig_d1_l4_le S hS b x_shift hL2
    have heq : (fun x ↦ |T x| ^ (4 : ℝ)) = fun x ↦ T x ^ 4 := by
      ext x; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rw [heq]
    have h4' := Real.rpow_le_rpow (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
      by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact pow_nonneg (sq_nonneg _) _) h4
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    refine h4'.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (∫ x in Ioo (0 : ℝ) 1, T x ^ 2) 2, ← Real.rpow_mul hI2_nn]
    norm_num [N₂]
  have hinterp_step : ∀ {p₀ p₁ : ℝ} {c₀ c₁ : ℝ}, 0 < p₀ → p₀ < p₁ → 0 ≤ c₀ → 0 ≤ c₁ →
      p₀ ≤ p → p ≤ p₁ →
      (∫ x in Ioo (0 : ℝ) 1, |T x| ^ p₀) ^ (1 / p₀) ≤ c₀ ^ (1 / 2 : ℝ) * N₂ →
      (∫ x in Ioo (0 : ℝ) 1, |T x| ^ p₁) ^ (1 / p₁) ≤ c₁ ^ (1 / 2 : ℝ) * N₂ →
      (c₀ ^ ((1 / p - 1 / p₁) / (1 / p₀ - 1 / p₁)) *
        c₁ ^ ((1 / p₀ - 1 / p) / (1 / p₀ - 1 / p₁)) ≤ p - 1) →
      (∫ x in Ioo (0 : ℝ) 1, |T x| ^ p) ^ (1 / p) ≤ (p - 1) ^ (1 / 2 : ℝ) * N₂ := by
    intro p₀ p₁ c₀ c₁ hp₀ hp₁ hc₀ hc₁ hle₀ hle₁ hnorm₀ hnorm₁ hc_le
    let α : ℝ := (1 / p - 1 / p₁) / (1 / p₀ - 1 / p₁)
    let β : ℝ := (1 / p₀ - 1 / p) / (1 / p₀ - 1 / p₁)
    have hden : 0 < 1 / p₀ - 1 / p₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hp₀ hp₁)
    have hα0 : 0 ≤ α :=
      div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (hp₀.trans_le hle₀) hle₁)) hden.le
    have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp₀ hle₀)) hden.le
    have hαβ : α + β = 1 := by dsimp only [α, β]; rw [← add_div, div_eq_one_iff_eq hden.ne']; ring
    have hi := continuous_lp_interp_Ioo hT_cont hp₀ hp₁ hle₀ hle₁
    have hmul := mul_le_mul
      (Real.rpow_le_rpow (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hnorm₀ hα0)
      (Real.rpow_le_rpow (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hnorm₁ hβ0)
      (Real.rpow_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioo
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) _)
      (Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hc₀ _) hN₂_nn) _)
    refine (hi.trans hmul).trans ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hc₀ _) hN₂_nn,
      Real.mul_rpow (Real.rpow_nonneg hc₁ _) hN₂_nn,
      ← Real.rpow_mul hc₀, ← Real.rpow_mul hc₁,
      mul_mul_mul_comm, ← Real.rpow_add' hN₂_nn (by linarith : α + β ≠ 0), hαβ, Real.rpow_one,
      mul_comm (1 / 2 : ℝ) α, mul_comm (1 / 2 : ℝ) β, Real.rpow_mul hc₀, Real.rpow_mul hc₁,
      ← Real.mul_rpow (Real.rpow_nonneg hc₀ _) (Real.rpow_nonneg hc₁ _)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hc₀ _) (Real.rpow_nonneg hc₁ _))
        hc_le (by norm_num)) hN₂_nn
  rcases le_or_gt p 4 with hp4 | hp4
  · refine hinterp_step (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 4)
      zero_le_one (by positivity) hp.le hp4 ?_ h4_norm ?_
    · simpa using hN₂_sq.le
    · rw [Real.one_rpow, one_mul]
      have hp_pos : 0 < p := by linarith
      have hsub_pos : 0 < p - 1 := by linarith
      have hlog5 : Real.log 5 < 2 := by
        have hlt : (5 : ℝ) < Real.exp 2 := by
          have := Real.exp_one_gt_d9
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          nlinarith
        exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hlt
      let g : ℝ → ℝ := fun t ↦ t * Real.log (t - 1) - (t - 2) * Real.log 5
      let g' : ℝ → ℝ := fun t ↦ Real.log (t - 1) + t / (t - 1) - Real.log 5
      have hg_deriv : ∀ t : ℝ, 2 ≤ t → HasDerivAt g (g' t) t := fun t ht ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log (s - 1))
            (1 * Real.log (t - 1) + t * ((t - 1)⁻¹ * 1)) t :=
          (hasDerivAt_id t).mul ((Real.hasDerivAt_log (by linarith)).comp t
            ((hasDerivAt_id t).sub_const 1))
        have h2 : HasDerivAt (fun s : ℝ ↦ (s - 2) * Real.log 5) (1 * Real.log 5) t :=
          ((hasDerivAt_id t).sub_const 2).mul_const (Real.log 5)
        refine (h1.sub h2).congr_deriv ?_
        dsimp only [g']; rw [div_eq_mul_inv]; ring
      have hg'_pos : ∀ t : ℝ, 2 ≤ t → 0 < g' t := fun t ht ↦ by
        have hsum : 2 ≤ Real.log (t - 1) + t / (t - 1) := by
          have hexp : 1 - (t - 1)⁻¹ ≤ Real.log (t - 1) := by
            have := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith) : 0 < (t - 1)⁻¹)
            rw [Real.log_inv] at this
            linarith
          have hadd : (1 - (t - 1)⁻¹) + t / (t - 1) = 2 := by
            have hne : t - 1 ≠ 0 := by linarith
            field_simp [hne]; ring
          linarith
        dsimp only [g']; linarith
      have hg_nonneg : 0 ≤ g p := by
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hp
          (fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ hg_deriv t ht.1.le)
        have h0 : g 2 = 0 := by dsimp [g]; norm_num
        rw [h0, sub_zero, eq_div_iff (by linarith)] at hc_eq
        have hgp : 0 < g' c := hg'_pos c hc_mem.1.le
        nlinarith [hc_eq.symm]
      have hexp_eq : (1 / 2 - 1 / p) / (1 / 2 - 1 / 4) = 2 * (p - 2) / p := by
        field_simp [hp_pos.ne']; ring
      rw [hexp_eq, ← Real.log_le_log_iff (Real.rpow_pos_of_pos (by positivity) _) hsub_pos,
        Real.log_rpow (by positivity), Real.log_rpow (by norm_num)]
      have hg_expand : (2 * (p - 2) / p) * ((1 / 2 : ℝ) * Real.log 5) ≤ Real.log (p - 1) := by
        have h1 : (p - 2) * Real.log 5 ≤ p * Real.log (p - 1) := by
          dsimp [g] at hg_nonneg; linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / p)
        refine (by field_simp [hp_pos.ne'] :
          (2 * (p - 2) / p) * ((1 / 2 : ℝ) * Real.log 5) =
            (1 / p) * ((p - 2) * Real.log 5)).trans_le
          (h2.trans_eq (by field_simp [hp_pos.ne']))
      exact hg_expand
  · rcases le_or_gt p 12 with hp12 | hp12
    · have hc3 : (∫ x in Ioo (0 : ℝ) 1, |T x| ^ (6 : ℝ)) ^ (1 / (6 : ℝ)) ≤
          ((120 : ℝ) ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) * N₂ := by
        have h := heven_norm 3 (by omega); norm_num [oddDoubleFact] at h; simpa using h
      have hc4 : (∫ x in Ioo (0 : ℝ) 1, |T x| ^ (8 : ℝ)) ^ (1 / (8 : ℝ)) ≤
          ((1680 : ℝ) ^ (1 / 4 : ℝ)) ^ (1 / 2 : ℝ) * N₂ := by
        have h := heven_norm 4 (by omega); norm_num [oddDoubleFact] at h; simpa using h
      have hc5 : (∫ x in Ioo (0 : ℝ) 1, |T x| ^ (10 : ℝ)) ^ (1 / (10 : ℝ)) ≤
          ((30240 : ℝ) ^ (1 / 5 : ℝ)) ^ (1 / 2 : ℝ) * N₂ := by
        have h := heven_norm 5 (by omega); norm_num [oddDoubleFact] at h; simpa using h
      have hc6 : (∫ x in Ioo (0 : ℝ) 1, |T x| ^ (12 : ℝ)) ^ (1 / (12 : ℝ)) ≤
          ((665280 : ℝ) ^ (1 / 6 : ℝ)) ^ (1 / 2 : ℝ) * N₂ := by
        have h := heven_norm 6 (by omega); norm_num [oddDoubleFact] at h; simpa using h
      rcases le_or_gt p 6 with hp6 | hp6
      · refine hinterp_step (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 6)
          (by positivity) (by positivity) hp4.le hp6 h4_norm hc3 ?_
        have hpow_mid : ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ (((5 / 24 : ℝ) - 1 / 6) / (1 / 4 - 1 / 6)) *
            ((120 : ℝ) ^ (1 / 3 : ℝ)) ^ (((1 / 4 : ℝ) - 5 / 24) / (1 / 4 - 1 / 6)) =
            (1800000 : ℝ) ^ (1 / ((12 : ℕ) : ℝ)) := by
          rw [show ((5 / 24 : ℝ) - 1 / 6) / (1 / 4 - 1 / 6) = 1 / 2 by norm_num,
            show ((1 / 4 : ℝ) - 5 / 24) / (1 / 4 - 1 / 6) = 1 / 2 by norm_num,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
            show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 3 * (1 / 12 : ℝ) by norm_num,
            show (1 / 3 : ℝ) * (1 / 2 : ℝ) = 2 * (1 / 12 : ℝ) by norm_num,
            Real.rpow_mul (by norm_num), Real.rpow_mul (by norm_num),
            ← Real.mul_rpow (by positivity) (by positivity)]
          norm_num
        rcases le_or_gt p (24 / 5) with hp24 | hp24
        · exact (affine_interp_le_tangent (c₀ := 5 ^ (1 / 2 : ℝ))
            (c₁ := (120 : ℝ) ^ (1 / 3 : ℝ)) (u₀ := 1 / 4) (u₁ := 1 / 6) (ua := 1 / 4)
            (ub := 5 / 24) (ustar := 9 / 40) (u := 1 / p) (by positivity) (by positivity)
            (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
            ⟨by have := one_div_le_one_div_of_le (by linarith : (0 : ℝ) < p) hp24
                linarith,
             one_div_le_one_div_of_le (by norm_num) hp4.le⟩
            (by positivity) (by rw [one_div_lt (by linarith) (by norm_num)]; linarith)
            (by norm_num) (by norm_num)
            (by rw [pow_inv_left_eq _ _ (by norm_num)]
                exact rpow_inv_nat_le (n := 2) (by norm_num) (by norm_num) (by omega) (by norm_num))
            (by rw [hpow_mid]
                exact rpow_inv_nat_le (n := 12) (by norm_num) (by norm_num) (by omega)
                  (by norm_num))
            (by norm_num) (by norm_num)).trans_eq (by simp)
        · exact (affine_interp_le_tangent (c₀ := 5 ^ (1 / 2 : ℝ))
            (c₁ := (120 : ℝ) ^ (1 / 3 : ℝ)) (u₀ := 1 / 4) (u₁ := 1 / 6) (ua := 5 / 24)
            (ub := 1 / 6) (ustar := 3 / 16) (u := 1 / p) (by positivity) (by positivity)
            (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
            ⟨one_div_le_one_div_of_le (by linarith) hp6,
             by have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 24 / 5) hp24.le
                linarith⟩
            (by positivity) (by rw [one_div_lt (by linarith) (by norm_num)]; linarith)
            (by norm_num) (by norm_num)
            (by rw [hpow_mid]
                exact rpow_inv_nat_le (n := 12) (by norm_num) (by norm_num) (by omega)
                  (by norm_num))
            (by rw [pow_inv_right_eq _ _ (by norm_num)]
                exact rpow_inv_nat_le (n := 3) (by norm_num) (by norm_num) (by omega) (by norm_num))
            (by norm_num) (by norm_num)).trans_eq (by simp)
      · rcases le_or_gt p 8 with hp8 | hp8
        · refine hinterp_step (by norm_num : (0 : ℝ) < 6) (by norm_num : (6 : ℝ) < 8)
            (by positivity) (by positivity) hp6.le hp8 hc3 hc4 ?_
          exact (affine_interp_le_tangent (c₀ := (120 : ℝ) ^ (1 / 3 : ℝ))
            (c₁ := (1680 : ℝ) ^ (1 / 4 : ℝ)) (u₀ := 1 / 6) (u₁ := 1 / 8) (ua := 1 / 6)
            (ub := 1 / 8) (ustar := 7 / 48) (u := 1 / p) (by positivity) (by positivity)
            (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
            ⟨one_div_le_one_div_of_le (by linarith) hp8,
             one_div_le_one_div_of_le (by norm_num) hp6.le⟩
            (by positivity) (by rw [one_div_lt (by linarith) (by norm_num)]; linarith)
            (by norm_num) (by norm_num)
            (by rw [pow_inv_left_eq _ _ (by norm_num)]
                exact rpow_inv_nat_le (n := 3) (by norm_num) (by norm_num) (by omega) (by norm_num))
            (by rw [pow_inv_right_eq _ _ (by norm_num)]
                exact rpow_inv_nat_le (n := 4) (by norm_num) (by norm_num) (by omega) (by norm_num))
            (by norm_num) (by norm_num)).trans_eq (by simp)
        · rcases le_or_gt p 10 with hp10 | hp10
          · refine hinterp_step (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) < 10)
              (by positivity) (by positivity) hp8.le hp10 hc4 hc5 ?_
            exact (affine_interp_le_tangent (c₀ := (1680 : ℝ) ^ (1 / 4 : ℝ))
              (c₁ := (30240 : ℝ) ^ (1 / 5 : ℝ)) (u₀ := 1 / 8) (u₁ := 1 / 10) (ua := 1 / 8)
              (ub := 1 / 10) (ustar := 9 / 80) (u := 1 / p) (by positivity) (by positivity)
              (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
              ⟨one_div_le_one_div_of_le (by linarith) hp10,
               one_div_le_one_div_of_le (by norm_num) hp8.le⟩
              (by positivity) (by rw [one_div_lt (by linarith) (by norm_num)]; linarith)
              (by norm_num) (by norm_num)
              (by rw [pow_inv_left_eq _ _ (by norm_num)]
                  exact rpow_inv_nat_le (n := 4) (by norm_num) (by norm_num) (by omega)
                    (by norm_num))
              (by rw [pow_inv_right_eq _ _ (by norm_num)]
                  exact rpow_inv_nat_le (n := 5) (by norm_num) (by norm_num) (by omega)
                    (by norm_num))
              (by norm_num) (by norm_num)).trans_eq (by simp)
          · refine hinterp_step (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) < 12)
              (by positivity) (by positivity) hp10.le hp12 hc5 hc6 ?_
            exact (affine_interp_le_tangent (c₀ := (30240 : ℝ) ^ (1 / 5 : ℝ))
              (c₁ := (665280 : ℝ) ^ (1 / 6 : ℝ)) (u₀ := 1 / 10) (u₁ := 1 / 12) (ua := 1 / 10)
              (ub := 1 / 12) (ustar := 11 / 120) (u := 1 / p) (by positivity) (by positivity)
              (by norm_num) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
              ⟨one_div_le_one_div_of_le (by linarith) hp12,
               one_div_le_one_div_of_le (by norm_num) hp10.le⟩
              (by positivity) (by rw [one_div_lt (by linarith) (by norm_num)]; linarith)
              (by norm_num) (by norm_num)
              (by rw [pow_inv_left_eq _ _ (by norm_num)]
                  exact rpow_inv_nat_le (n := 5) (by norm_num) (by norm_num) (by omega)
                    (by norm_num))
              (by rw [pow_inv_right_eq _ _ (by norm_num)]
                  exact rpow_inv_nat_le (n := 6) (by norm_num) (by norm_num) (by omega)
                    (by norm_num))
              (by norm_num) (by norm_num)).trans_eq (by simp)
    · let m : ℕ := Nat.floor (p / 2)
      have hm6 : 6 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
      have hp_lt : p < ((2 * (m + 1) : ℕ) : ℝ) := by
        have hlt := Nat.lt_floor_add_one (p / 2)
        push_cast [m]; linarith
      have hm_le : (2 * (m : ℝ) - 1) ≤ p - 1 := by
        have hle := Nat.floor_le (by linarith : 0 ≤ p / 2)
        change (m : ℝ) ≤ p / 2 at hle; linarith
      have hmono := continuous_lp_le_of_le hT_cont (by linarith : 0 < p) hp_lt.le
      have hev := heven_norm (m + 1) (by omega)
      have htail : ((oddDoubleFact (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1)) ^ (1 / ((m + 1 : ℕ) : ℝ)) ≤
          2 * (m : ℝ) - 1 := by
        have hnat : (oddDoubleFact (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1) ≤
            (2 * (m : ℝ) - 1) ^ (m + 1) := by
          have := oddDoubleFact_tail_bound m hm6
          rw [mul_comm]
          have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [← hcast]
          exact_mod_cast this
        have hm_nn : 0 ≤ 2 * (m : ℝ) - 1 := by
          have : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm6
          linarith
        exact rpow_inv_nat_le (by positivity) hm_nn (by omega) hnat
      have hfin_c : (((oddDoubleFact (m + 1) : ℝ) * (2 : ℝ) ^ (m + 1)) ^
          (1 / ((m + 1 : ℕ) : ℝ))) ^ (1 / 2 : ℝ) ≤ (p - 1) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (htail.trans hm_le) (by norm_num)
      exact (hmono.trans hev).trans (mul_le_mul_of_nonneg_right hfin_c hN₂_nn)
end Papers.arxiv_2212_05431
end
