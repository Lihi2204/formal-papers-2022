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
public import Papers.arxiv_2212_05431.DirichletPolynomials

import Papers.arxiv_2212_05431.TrigonometricSubsystems

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 3 Counterexamples for Inhomogeneous Bounds and Dirichlet Ratios

Refutations of two further Section 3 claims in `arXiv:2212.05431` (`main.tex`):

1. **`counterexample_trig_subsystem_inhomog_uniform_shift`**: For inhomogeneous sums
   (`1 ≤ dyadicWeight n ≤ 3`), the sharp `2 ^ (d - 1) = 4` constant of Corollary 3.1
   (Eq. (3.2)) fails even when all shifts are identically zero (`x_n = 0`) and
   `Φ(t) = t ^ p` (matching a Chebyshev degree-3 Walsh combination against `x = 1 / 3` on
   even-exponent frequencies `4 ^ k`).
2. **`counterexample_dirichlet_tendsto_atTop`**: Around Eq. (3.7) of `main.tex`, even
   when `Φ` is an `IsPaperYoungFunction` with `0 < Φ 1` and divergent tail integral
   `\int_1^\infty dt / \Phi(t) = \infty`, the norm ratio `‖D_{2^n}^T‖_Φ / ‖D_{2^n}^W‖_Φ`
   need not tend to `∞` as `n → ∞` (we construct an explicit piecewise-linear Young function
   with `‖D_{2^n}^T‖_Φ ≤ 2 ‖D_{2^n}^W‖_Φ` along arbitrarily large `n`, complementing the
   unboundedness theorem `not_bdd_dirichlet_luxemburgNormUnit_ratio_of_not_integrableOn_Ioi`).
-/

public section

open Filter Finset MeasureTheory Set Topology

namespace Papers.arxiv_2212_05431

section InhomogD3Counterexample

private theorem powersetCard_one_eq_image (T : Finset ℕ) :
    T.powersetCard 1 = T.image (fun k ↦ ({k} : Finset ℕ)) := by
  ext C; simp only [mem_powersetCard, Finset.mem_image, card_eq_one]
  exact ⟨fun ⟨hC, a, ha⟩ ↦ ⟨a, hC (by rw [ha]; exact mem_singleton_self a), ha.symm⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨by rw [← h]; exact singleton_subset_iff.mpr ha, a, h.symm⟩⟩

private theorem sum_powersetCard_two_sq_one (T : Finset ℕ) (r : ℕ → ℝ)
    (hr : ∀ k ∈ T, r k ^ 2 = 1) :
    2 * ∑ B ∈ T.powersetCard 2, ∏ k ∈ B, r k = (∑ k ∈ T, r k) ^ 2 - (T.card : ℝ) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ℕ).powersetCard 2 = ∅ := by decide
    simp [he]
  | @insert a T ha ih =>
    have hT : ∀ k ∈ T, r k ^ 2 = 1 := fun k hk ↦ hr k (mem_insert_of_mem hk)
    have hdisj : Disjoint (T.powersetCard 2) ((T.powersetCard 1).image (insert a)) :=
      Finset.disjoint_left.mpr fun B hB1 hB2 ↦ by
        rcases mem_image.mp hB2 with ⟨C, _, rfl⟩
        exact ha ((mem_powersetCard.mp hB1).1 (mem_insert_self a C))
    have hinj : Set.InjOn (insert a) (T.powersetCard 1 : Set (Finset ℕ)) :=
      fun C₁ h₁ C₂ h₂ heq ↦ by
        have h₁' : C₁ ∈ T.powersetCard 1 := Finset.mem_coe.mp h₁
        have h₂' : C₂ ∈ T.powersetCard 1 := Finset.mem_coe.mp h₂
        have hC₁ : a ∉ C₁ := fun h ↦ ha ((mem_powersetCard.mp h₁').1 h)
        have hC₂ : a ∉ C₂ := fun h ↦ ha ((mem_powersetCard.mp h₂').1 h)
        ext x; by_cases hx : x = a
        · subst hx; simp [hC₁, hC₂]
        · have := congrArg (x ∈ ·) heq; simpa [mem_insert, hx] using this
    rw [powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj, mul_add, ih hT]
    have himg1 : ∑ C ∈ T.powersetCard 1, ∏ k ∈ insert a C, r k = r a * ∑ k ∈ T, r k := by
      have hprod : ∑ C ∈ T.powersetCard 1, ∏ k ∈ insert a C, r k =
          r a * ∑ C ∈ T.powersetCard 1, ∏ k ∈ C, r k := by
        rw [mul_sum]; refine sum_congr rfl fun C hC ↦ ?_
        exact prod_insert (fun h ↦ ha ((mem_powersetCard.mp hC).1 h))
      rw [hprod, powersetCard_one_eq_image,
        sum_image (fun x _ y _ h ↦ Finset.singleton_injective h)]
      simp only [Finset.prod_singleton]
    have hra : r a ^ 2 = 1 := hr a (mem_insert_self a T)
    rw [himg1, sum_insert ha, card_insert_of_notMem ha]; push_cast; linarith

private theorem sum_powersetCard_three_sq_one (T : Finset ℕ) (r : ℕ → ℝ)
    (hr : ∀ k ∈ T, r k ^ 2 = 1) :
    6 * ∑ A ∈ T.powersetCard 3, ∏ k ∈ A, r k =
      (∑ k ∈ T, r k) ^ 3 - (3 * (T.card : ℝ) - 2) * (∑ k ∈ T, r k) := by
  induction T using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ℕ).powersetCard 3 = ∅ := by decide
    simp [he]
  | @insert a T ha ih =>
    have hT : ∀ k ∈ T, r k ^ 2 = 1 := fun k hk ↦ hr k (mem_insert_of_mem hk)
    have hdisj : Disjoint (T.powersetCard 3) ((T.powersetCard 2).image (insert a)) :=
      Finset.disjoint_left.mpr fun B hB1 hB2 ↦ by
        rcases mem_image.mp hB2 with ⟨C, _, rfl⟩
        exact ha ((mem_powersetCard.mp hB1).1 (mem_insert_self a C))
    have hinj : Set.InjOn (insert a) (T.powersetCard 2 : Set (Finset ℕ)) :=
      fun C₁ h₁ C₂ h₂ heq ↦ by
        have h₁' : C₁ ∈ T.powersetCard 2 := Finset.mem_coe.mp h₁
        have h₂' : C₂ ∈ T.powersetCard 2 := Finset.mem_coe.mp h₂
        have hC₁ : a ∉ C₁ := fun h ↦ ha ((mem_powersetCard.mp h₁').1 h)
        have hC₂ : a ∉ C₂ := fun h ↦ ha ((mem_powersetCard.mp h₂').1 h)
        ext x; by_cases hx : x = a
        · subst hx; simp [hC₁, hC₂]
        · have := congrArg (x ∈ ·) heq; simpa [mem_insert, hx] using this
    rw [powersetCard_succ_insert ha, sum_union hdisj, sum_image hinj, mul_add, ih hT]
    have himg2 : ∑ C ∈ T.powersetCard 2, ∏ k ∈ insert a C, r k =
        r a * ∑ C ∈ T.powersetCard 2, ∏ k ∈ C, r k := by
      rw [mul_sum]; refine sum_congr rfl fun C hC ↦ ?_
      exact prod_insert (fun h ↦ ha ((mem_powersetCard.mp hC).1 h))
    have hra : r a ^ 2 = 1 := hr a (mem_insert_self a T)
    rw [himg2, sum_insert ha, card_insert_of_notMem ha]; push_cast
    linear_combination 3 * r a * sum_powersetCard_two_sq_one T r hT +
      (-3 * ∑ k ∈ T, r k - r a) * hra

private theorem continuous_finset_sum' {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a S ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a S, f i x) = fun x ↦ f a x + ∑ i ∈ S, f i x := by
      ext x; exact sum_insert ha
    rw [hfun]
    exact (hf a (mem_insert_self a S)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **Counterexample for Corollary 3.1 (Eq. (3.2)) at `d = 3` with zero phase shifts**:
for inhomogeneous sums (`1 ≤ dyadicWeight n ≤ 3`), the sharp `2 ^ (d - 1) = 4` constant of
Eq. (3.2) fails even when all shifts are identically zero (`x_n = 0`) and `Φ(t) = t ^ p`. -/
theorem counterexample_trig_subsystem_inhomog_uniform_shift :
    ∃ (Φ : ℝ → ℝ) (S : Finset ℕ) (b : ℕ → ℝ),
      IsPaperYoungFunction Φ ∧ (∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 3) ∧
      (2 : ℝ) ^ (3 - 1 : ℕ) * luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) <
        luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * x)) := by
  let U := Finset.range 16
  let S₁ : Finset ℕ := U.image (fun k ↦ 4 ^ k)
  let S₃ : Finset ℕ := (U.powersetCard 3).image (fun A ↦ ∑ k ∈ A, 4 ^ k)
  let S : Finset ℕ := S₁ ∪ S₃
  let c₁ : ℝ := (-3 : ℝ) / 16 + 4 * 46 / 16 ^ 3
  let c₃ : ℝ := (24 : ℝ) / 16 ^ 3
  let b : ℕ → ℝ := fun n ↦ if n ∈ S₁ then c₁ else if n ∈ S₃ then c₃ else 0
  have hsum4 : ∀ A : Finset ℕ, ∑ k ∈ A, (4 : ℕ) ^ k = ∑ j ∈ A.image (2 * ·), 2 ^ j := fun A ↦ by
    rw [sum_image (fun x _ y _ h ↦ by omega)]
    exact sum_congr rfl fun k _ ↦ by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have hS₁_w : ∀ n ∈ S₁, dyadicWeight n = 1 := fun n hn ↦ by
    rcases mem_image.mp hn with ⟨k, _, rfl⟩
    rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
    exact dyadicWeight_two_pow (2 * k)
  have hS₃_w : ∀ n ∈ S₃, dyadicWeight n = 3 := fun n hn ↦ by
    rcases mem_image.mp hn with ⟨A, hA, rfl⟩
    rw [dyadicWeight_def, hsum4, dyadicSupport_sum_two_pow,
      Finset.card_image_of_injective _ (fun x y h ↦ by omega)]
    exact (mem_powersetCard.mp hA).2
  have hdisj : Disjoint S₁ S₃ := disjoint_left.mpr fun n h1 h3 ↦ by
    have := hS₁_w n h1; have := hS₃_w n h3; omega
  have hS_mem : ∀ n ∈ S, 1 ≤ n ∧ dyadicWeight n ≤ 3 := fun n hn ↦ by
    have hw : dyadicWeight n = 1 ∨ dyadicWeight n = 3 := by
      rcases mem_union.mp hn with h1 | h3
      · exact Or.inl (hS₁_w n h1)
      · exact Or.inr (hS₃_w n h3)
    have h0 : n ≠ 0 := mt dyadicWeight_eq_zero_iff.mpr (by omega)
    omega
  have h4_inj : Set.InjOn (fun k : ℕ ↦ 4 ^ k) ↑U := fun x _ y _ h ↦ by
    have heq : (2 : ℕ) ^ (2 * x) = 2 ^ (2 * y) := by
      simpa [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul] using h
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) heq; omega
  have hsum4_inj : Set.InjOn (fun A : Finset ℕ ↦ ∑ k ∈ A, 4 ^ k) ↑(U.powersetCard 3) :=
    fun A _ B _ h ↦ by
      have him : dyadicSupport (∑ k ∈ A, 4 ^ k) = dyadicSupport (∑ k ∈ B, 4 ^ k) :=
        dyadicSupport_injective.eq_iff.mpr h
      rw [hsum4 A, hsum4 B, dyadicSupport_sum_two_pow, dyadicSupport_sum_two_pow] at him
      ext x; have hx := congrArg ((2 * x) ∈ ·) him; simpa [Finset.mem_image] using hx
  have hW_bd : ∀ x : ℝ, |∑ n ∈ S, b n * walshFun n x| ≤ 1 := fun x ↦ by
    have hsplit : ∑ n ∈ S, b n * walshFun n x =
        c₁ * ∑ k ∈ U, MeasureTheory.rademacherFun (2 * k + 1) x +
          c₃ * ∑ A ∈ U.powersetCard 3, ∏ k ∈ A, MeasureTheory.rademacherFun (2 * k + 1) x := by
      rw [sum_union hdisj]
      have hs1 : ∑ n ∈ S₁, b n * walshFun n x =
          c₁ * ∑ k ∈ U, MeasureTheory.rademacherFun (2 * k + 1) x := by
        rw [sum_image h4_inj, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
        have hmem : 4 ^ k ∈ S₁ := Finset.mem_image_of_mem _ hk
        simp only [b, hmem, ↓reduceIte]
        rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul],
          MeasureTheory.walshFun_two_pow]
      have hs3 : ∑ n ∈ S₃, b n * walshFun n x =
          c₃ * ∑ A ∈ U.powersetCard 3, ∏ k ∈ A, MeasureTheory.rademacherFun (2 * k + 1) x := by
        rw [sum_image hsum4_inj, mul_sum]; refine sum_congr rfl fun A hA ↦ ?_
        have hmem : ∑ k ∈ A, 4 ^ k ∈ S₃ := Finset.mem_image_of_mem _ hA
        have hnot : (∑ k ∈ A, 4 ^ k) ∉ S₁ := disjoint_right.mp hdisj hmem
        simp only [b, hnot, hmem, ↓reduceIte]
        rw [walshFun_eq_prod_dyadicSupport, hsum4, dyadicSupport_sum_two_pow,
          prod_image (fun x _ y _ h ↦ by omega)]
      rw [hs1, hs3]
    let r : ℕ → ℝ := fun k ↦ MeasureTheory.rademacherFun (2 * k + 1) x
    have hr2 : ∀ k ∈ U, r k ^ 2 = 1 := fun k _ ↦ by
      dsimp only [r]; rw [← sq_abs, MeasureTheory.abs_rademacherFun, one_pow]
    let s : ℝ := ∑ k ∈ U, r k
    have hs3_eq := sum_powersetCard_three_sq_one U r hr2
    have hcardU : (U.card : ℝ) = 16 := by norm_num [U]
    have hW_eq : ∑ n ∈ S, b n * walshFun n x = 4 * (s / 16) ^ 3 - 3 * (s / 16) := by
      rw [hsplit]; change c₁ * s + c₃ * ∑ A ∈ U.powersetCard 3, ∏ k ∈ A, r k = _
      rw [hcardU] at hs3_eq; dsimp only [c₁, c₃]; linarith
    have hs_bd : |s| ≤ 16 := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ k ∈ U, |r k| = 1 := fun k _ ↦ MeasureTheory.abs_rademacherFun _ _
      rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]; norm_num
    have ht2 : (s / 16) ^ 2 ≤ 1 := by
      have hs2 : s ^ 2 ≤ 16 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      linarith
    have hsq : (4 * (s / 16) ^ 3 - 3 * (s / 16)) ^ 2 ≤ 1 := by
      have hid : (4 * (s / 16) ^ 3 - 3 * (s / 16)) ^ 2 =
          1 - (1 - (s / 16) ^ 2) * (1 - 4 * (s / 16) ^ 2) ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg (1 - 4 * (s / 16) ^ 2)]
    rw [hW_eq, ← sq_le_one_iff_abs_le_one]; exact hsq
  let T : ℝ → ℝ := fun x ↦ ∑ n ∈ S, b n * Real.cos (2 * Real.pi * (n : ℝ) * x)
  have hT_cont : Continuous T := continuous_finset_sum' S _ fun _ _ ↦
    continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have h4_mod : ∀ k : ℕ, 4 ^ k % 3 = 1 := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ]; omega
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hT_third : T (1 / 3) = 283 / 64 := by
    dsimp only [T]; rw [sum_union hdisj, sum_image h4_inj, sum_image hsum4_inj]
    have hs1 : ∑ k ∈ U, b (4 ^ k) * Real.cos (2 * Real.pi * ((4 ^ k : ℕ) : ℝ) * (1 / 3)) =
        16 * c₁ * (-1 / 2) := by
      have hterm : ∀ k ∈ U, b (4 ^ k) * Real.cos (2 * Real.pi * ((4 ^ k : ℕ) : ℝ) * (1 / 3)) =
          c₁ * (-1 / 2) := fun k hk ↦ by
        have hmem : 4 ^ k ∈ S₁ := Finset.mem_image_of_mem _ hk
        simp only [b, hmem, ↓reduceIte]; congr 1
        obtain ⟨q, hq⟩ : ∃ q : ℕ, 4 ^ k = 3 * q + 1 := ⟨4 ^ k / 3, by have := h4_mod k; omega⟩
        rw [hq]; push_cast
        have harg : 2 * Real.pi * (3 * (q : ℝ) + 1) * (1 / 3) =
            2 * Real.pi / 3 + (q : ℝ) * (2 * Real.pi) := by ring
        rw [harg, (Real.cos_periodic.nat_mul q) (2 * Real.pi / 3), hcos_2pi3]
      rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]; ring
    have hs3 : ∑ A ∈ U.powersetCard 3, b (∑ k ∈ A, 4 ^ k) *
          Real.cos (2 * Real.pi * ((∑ k ∈ A, 4 ^ k : ℕ) : ℝ) * (1 / 3)) =
        (Nat.choose 16 3 : ℝ) * c₃ := by
      have hterm : ∀ A ∈ U.powersetCard 3, b (∑ k ∈ A, 4 ^ k) *
            Real.cos (2 * Real.pi * ((∑ k ∈ A, 4 ^ k : ℕ) : ℝ) * (1 / 3)) = c₃ := fun A hA ↦ by
        have hmem : ∑ k ∈ A, 4 ^ k ∈ S₃ := Finset.mem_image_of_mem _ hA
        have hnot : (∑ k ∈ A, 4 ^ k) ∉ S₁ := disjoint_right.mp hdisj hmem
        simp only [b, hnot, hmem, ↓reduceIte]
        have hmod0 : (∑ k ∈ A, 4 ^ k) % 3 = 0 := by
          rw [Finset.sum_nat_mod, sum_congr rfl (fun k _ ↦ h4_mod k), sum_const,
            (mem_powersetCard.mp hA).2]; norm_num
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
        rw [hq]; push_cast
        have harg : 2 * Real.pi * (3 * (q : ℝ)) * (1 / 3) = 0 + (q : ℝ) * (2 * Real.pi) := by ring
        rw [harg, (Real.cos_periodic.nat_mul q) 0, Real.cos_zero, mul_one]
      rw [sum_congr rfl hterm, sum_const, card_powersetCard, card_range, nsmul_eq_mul]
    have hch : Nat.choose 16 3 = 560 := by decide
    rw [hs1, hs3, hch]; dsimp only [c₁, c₃]; norm_num
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hT_cont.continuousAt (1 / 5) (by norm_num)
  let δ' : ℝ := min δ (1 / 6)
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 6 := min_le_right _ _
  have hI_sub : Ioo (1 / 3 - δ') (1 / 3 + δ') ⊆ Ioo 0 1 := fun x hx ↦
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hT_low : ∀ x ∈ Ioo (1 / 3 - δ') (1 / 3 + δ'), (42 / 10 : ℝ) ≤ |T x| := fun x hx ↦ by
    have hx_ball : x ∈ Metric.ball (1 / 3) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1, min_le_left δ (1 / 6)], by linarith [hx.2, min_le_left δ (1 / 6)]⟩
    have hdiff := hδ_ball hx_ball; rw [Real.dist_eq, abs_lt] at hdiff
    have hTx : (42 / 10 : ℝ) ≤ T x := by linarith
    exact hTx.trans (le_abs_self _)
  obtain ⟨p0, hp0⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1 : ℝ) < 42 / 41)).eventually_gt_atTop (1 / (2 * δ'))).exists
  let p : ℕ := max p0 2
  have hp_pow : 1 < (42 / 41 : ℝ) ^ p * (2 * δ') := by
    have hp0' : 1 / (2 * δ') < (42 / 41 : ℝ) ^ p :=
      hp0.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
    exact (div_lt_iff₀ (by positivity : 0 < 2 * δ')).mp hp0'
  let Φ : ℝ → ℝ := fun t ↦ t ^ (p : ℝ)
  have hΦ : IsPaperYoungFunction Φ :=
    isPaperYoungFunction_rpow (by exact_mod_cast (by omega : 1 < p))
  refine ⟨Φ, S, b, hΦ, hS_mem, ?_⟩
  have hW_int : IntegrableOn (fun x ↦ Φ (|∑ n ∈ S, b n * walshFun n x| / 1)) (Ioo 0 1) volume := by
    refine Integrable.of_bound (μ := volume.restrict (Ioo 0 1)) ?_ 1 ?_
    · exact (Measurable.pow_const (Measurable.div_const (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun n _ ↦ measurable_const.mul
          (MeasureTheory.measurable_walshFun n))) 1) _).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, div_one, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_one (abs_nonneg _) (hW_bd x) (by positivity)
  have hW_norm : luxemburgNormUnit Φ (fun x ↦ ∑ n ∈ S, b n * walshFun n x) ≤ 1 := by
    refine luxemburgNormUnit_le_of_integral_le_one hΦ zero_lt_one hW_int ?_
    calc ∫ x in Ioo (0 : ℝ) 1, Φ (|∑ n ∈ S, b n * walshFun n x| / 1)
        ≤ ∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on hW_int (integrableOn_const (hs := measure_Ioo_lt_top.ne))
            measurableSet_Ioo fun x _ ↦ by
              rw [div_one]; exact Real.rpow_le_one (abs_nonneg _) (hW_bd x) (by positivity)
      _ = 1 := by simp [Real.volume_real_Ioo]
  have hT_norm : 4 < luxemburgNormUnit Φ T := by
    by_contra hle; push Not at hle
    have hT_bdd : ∃ M : ℝ, ∀ᵐ x ∂volume.restrict (Ioo 0 1), |T x| ≤ M :=
      ⟨∑ n ∈ S, |b n|, Eventually.of_forall fun x ↦ (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun n _ ↦ by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))⟩
    obtain ⟨lam, hlam0, hlam_lt, hint, hlam_int⟩ :=
      exists_lt_integral_le_one_of_luxemburgNormUnit_lt hΦ
        (hT_cont.continuousOn.aestronglyMeasurable measurableSet_Ioo) hT_bdd
        (c := 41 / 10) (by linarith)
    have hsub : ∫ _ in Ioo (1 / 3 - δ') (1 / 3 + δ'), (42 / 41 : ℝ) ^ p ≤
        ∫ x in Ioo (1 / 3 - δ') (1 / 3 + δ'), Φ (|T x| / lam) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hint.mono_set hI_sub) measurableSet_Ioo fun x hx ↦ ?_
      have hquot : (42 / 41 : ℝ) ≤ |T x| / lam := by
        rw [le_div_iff₀ hlam0]
        calc (42 / 41 : ℝ) * lam ≤ (42 / 41 : ℝ) * (41 / 10) :=
              mul_le_mul_of_nonneg_left hlam_lt.le (by positivity)
          _ = 42 / 10 := by norm_num
          _ ≤ |T x| := hT_low x hx
      simpa [Φ, Real.rpow_natCast] using
        Real.rpow_le_rpow (by positivity) hquot (by positivity : (0 : ℝ) ≤ (p : ℝ))
    have hsub2 : ∫ x in Ioo (1 / 3 - δ') (1 / 3 + δ'), Φ (|T x| / lam) ≤
        ∫ x in Ioo (0 : ℝ) 1, Φ (|T x| / lam) :=
      setIntegral_mono_set hint (Eventually.of_forall fun x ↦
        Real.rpow_nonneg (div_nonneg (abs_nonneg _) hlam0.le) _)
        (Eventually.of_forall fun _ hx ↦ hI_sub hx)
    have hconst : ∫ _ in Ioo (1 / 3 - δ') (1 / 3 + δ'), (42 / 41 : ℝ) ^ p =
        (42 / 41 : ℝ) ^ p * (2 * δ') := by
      rw [setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, max_eq_left (by linarith)]
      ring
    linarith [hconst ▸ hsub.trans hsub2, hp_pow]
  rw [show (2 : ℝ) ^ (3 - 1 : ℕ) = 4 by norm_num]; linarith

end InhomogD3Counterexample

section DirichletTendstoCounterexample

private def counterPair : ℕ → ℕ × ℕ
  | 0 => (0, 2)
  | k + 1 =>
    let (m, S) := counterPair k
    let E := 2 * (S + m + k + 2)
    let S' := S + 2 ^ (E + 2)
    (m + 2 * S', S')

private def counterM (k : ℕ) : ℕ := (counterPair k).1
private def counterS (k : ℕ) : ℕ := (counterPair k).2
private def counterE (k : ℕ) : ℕ := 2 * (counterS k + counterM k + k + 2)

private theorem counterM_zero : counterM 0 = 0 := rfl
private theorem counterS_zero : counterS 0 = 2 := rfl

private theorem counterS_succ (k : ℕ) :
    counterS (k + 1) = counterS k + 2 ^ (counterE k + 2) := rfl

private theorem counterM_succ (k : ℕ) :
    counterM (k + 1) = counterM k + 2 * counterS (k + 1) := rfl

private theorem counterS_ge_two (k : ℕ) : 2 ≤ counterS k := by
  induction k with
  | zero => decide
  | succ k ih => rw [counterS_succ]; exact Nat.le_add_right_of_le ih

private theorem counterM_strictMono : StrictMono counterM :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [counterM_succ]; have := counterS_ge_two (k + 1); omega

private theorem four_mul_le_counterM (k : ℕ) : 4 * k ≤ counterM k := by
  induction k with
  | zero => simp [counterM_zero]
  | succ k ih =>
    rw [counterM_succ]; have := counterS_ge_two (k + 1); omega

private theorem lt_two_pow_counterM (k : ℕ) : k < 2 ^ counterM k := by
  by_cases hk : k = 0
  · subst hk; simp
  · exact lt_of_lt_of_le (by have := four_mul_le_counterM k; omega) Nat.lt_two_pow_self.le

private theorem counterS_eq_two_add_sum (k : ℕ) :
    (counterS k : ℝ) = 2 + ∑ j ∈ Finset.range k, (2 : ℝ) ^ (counterE j + 2) := by
  induction k with
  | zero => simp [counterS_zero]
  | succ k ih =>
    rw [counterS_succ, Finset.sum_range_succ (fun j ↦ (2 : ℝ) ^ (counterE j + 2)) k,
      Nat.cast_add, ih, Nat.cast_pow, Nat.cast_ofNat]; ring

private noncomputable def counterPhi0 (t : ℝ) : ℝ :=
  if t ≤ 1 then t ^ 2 else 2 * t - 1

private noncomputable def counterPhi (t : ℝ) : ℝ :=
  counterPhi0 t +
    ∑ k ∈ Finset.range (Nat.ceil t),
      (2 : ℝ) ^ (counterE k + 2) * max (t - (2 : ℝ) ^ counterM k) 0

private theorem counterPhi_eq_sum_range {t : ℝ} {N : ℕ} (_ht : 0 ≤ t) (hN : Nat.ceil t ≤ N) :
    counterPhi t = counterPhi0 t +
      ∑ k ∈ Finset.range N, (2 : ℝ) ^ (counterE k + 2) * max (t - (2 : ℝ) ^ counterM k) 0 := by
  dsimp only [counterPhi]; congr 1
  refine Finset.sum_subset (f := fun k ↦ (2 : ℝ) ^ (counterE k + 2) *
    max (t - (2 : ℝ) ^ counterM k) 0) (Finset.range_mono hN) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have htk : t ≤ (k : ℝ) := (Nat.le_ceil t).trans (Nat.cast_le.mpr hk)
  have hlt : t ≤ (2 : ℝ) ^ counterM k := by
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.cast_zero] at htk; rw [counterM_zero, pow_zero]; linarith
    · exact htk.trans (by exact_mod_cast (lt_two_pow_counterM k).le)
  rw [max_eq_right (sub_nonpos.mpr hlt), mul_zero]

private theorem counterPhi0_convexOn : ConvexOn ℝ (Set.Ici 0) counterPhi0 := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only [counterPhi0, smul_eq_mul]
  by_cases hx1 : x ≤ 1 <;> by_cases hy1 : y ≤ 1 <;> by_cases hxy1 : a * x + b * y ≤ 1 <;>
    simp only [hx1, hy1, hxy1, ↓reduceIte]
  · nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  · exfalso; have := mul_le_mul_of_nonneg_left hx1 ha
    have := mul_le_mul_of_nonneg_left hy1 hb; linarith
  · let u : ℝ := 1 - x; let v : ℝ := y - 1
    have hu : 0 ≤ u := sub_nonneg.mpr hx1
    have hv : 0 ≤ v := sub_nonneg.mpr (le_of_not_ge hy1)
    have hdiff : 0 ≤ a * u - b * v := by dsimp only [u, v]; linarith
    have hid : a * x ^ 2 + b * (2 * y - 1) - (a * x + b * y) ^ 2 =
        a * u ^ 2 - (a * u - b * v) ^ 2 := by
      dsimp only [u, v]; have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hsq : (a * u - b * v) ^ 2 ≤ a * u ^ 2 := by
      have h1' : (a * u - b * v) ^ 2 ≤ (a * u) ^ 2 :=
        sq_le_sq' (by nlinarith) (by nlinarith)
      have ha1 : a ≤ 1 := by linarith
      have h2' : (a * u) ^ 2 ≤ a * u ^ 2 := by
        rw [mul_pow]; nlinarith [mul_nonneg ha (sq_nonneg u)]
      exact h1'.trans h2'
    linarith
  · nlinarith [sq_nonneg (x - 1)]
  · let u : ℝ := 1 - y; let v : ℝ := x - 1
    have hu : 0 ≤ u := sub_nonneg.mpr hy1
    have hv : 0 ≤ v := sub_nonneg.mpr (le_of_not_ge hx1)
    have hdiff : 0 ≤ b * u - a * v := by dsimp only [u, v]; linarith
    have hid : a * (2 * x - 1) + b * y ^ 2 - (a * x + b * y) ^ 2 =
        b * u ^ 2 - (b * u - a * v) ^ 2 := by
      dsimp only [u, v]; have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    have hsq : (b * u - a * v) ^ 2 ≤ b * u ^ 2 := by
      have h1' : (b * u - a * v) ^ 2 ≤ (b * u) ^ 2 :=
        sq_le_sq' (by nlinarith) (by nlinarith)
      have hb1 : b ≤ 1 := by linarith
      have h2' : (b * u) ^ 2 ≤ b * u ^ 2 := by
        rw [mul_pow]; nlinarith [mul_nonneg hb (sq_nonneg u)]
      exact h1'.trans h2'
    linarith
  · nlinarith [sq_nonneg (y - 1)]
  · exfalso
    have hx' : 1 < x := lt_of_not_ge hx1; have hy' : 1 < y := lt_of_not_ge hy1
    have hpos : 0 < a * (x - 1) + b * (y - 1) := by
      by_cases ha0 : a = 0
      · subst ha0; nlinarith
      · have : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        nlinarith [mul_nonneg hb (sub_nonneg.mpr hy'.le)]
    linarith
  · linarith

private theorem counterPhi_convexOn : ConvexOn ℝ (Set.Ici 0) counterPhi := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let N : ℕ := max (Nat.ceil x) (max (Nat.ceil y) (Nat.ceil (a * x + b * y)))
  have hx0 : 0 ≤ x := hx; have hy0 : 0 ≤ y := hy
  have hxy0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  have hNx : Nat.ceil x ≤ N := le_max_left _ _
  have hNy : Nat.ceil y ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hNxy : Nat.ceil (a * x + b * y) ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  dsimp only [smul_eq_mul]
  rw [counterPhi_eq_sum_range hx0 hNx, counterPhi_eq_sum_range hy0 hNy,
    counterPhi_eq_sum_range hxy0 hNxy]
  have h0 := counterPhi0_convexOn.2 hx hy ha hb hab
  dsimp only [smul_eq_mul] at h0
  have hsum_le : ∑ k ∈ Finset.range N, (2 : ℝ) ^ (counterE k + 2) *
        max ((a * x + b * y) - (2 : ℝ) ^ counterM k) 0 ≤
      a * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (counterE k + 2) * max (x - (2 : ℝ) ^ counterM k) 0 +
      b * ∑ k ∈ Finset.range N, (2 : ℝ) ^ (counterE k + 2) * max (y - (2 : ℝ) ^ counterM k) 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hmax : max ((a * x + b * y) - (2 : ℝ) ^ counterM k) 0 ≤
        a * max (x - (2 : ℝ) ^ counterM k) 0 + b * max (y - (2 : ℝ) ^ counterM k) 0 := by
      have hlin : (a * x + b * y) - (2 : ℝ) ^ counterM k =
          a * (x - (2 : ℝ) ^ counterM k) + b * (y - (2 : ℝ) ^ counterM k) := by
        have : (a + b) * (2 : ℝ) ^ counterM k = (2 : ℝ) ^ counterM k := by rw [hab, one_mul]
        linarith
      rw [hlin]
      exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
        (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
    calc (2 : ℝ) ^ (counterE k + 2) * max ((a * x + b * y) - (2 : ℝ) ^ counterM k) 0
        ≤ (2 : ℝ) ^ (counterE k + 2) *
            (a * max (x - (2 : ℝ) ^ counterM k) 0 + b * max (y - (2 : ℝ) ^ counterM k) 0) :=
          mul_le_mul_of_nonneg_left hmax (by positivity)
      _ = a * ((2 : ℝ) ^ (counterE k + 2) * max (x - (2 : ℝ) ^ counterM k) 0) +
          b * ((2 : ℝ) ^ (counterE k + 2) * max (y - (2 : ℝ) ^ counterM k) 0) := by ring
  linarith

private theorem counterPhi_nonneg_all (t : ℝ) : 0 ≤ counterPhi t := by
  dsimp only [counterPhi, counterPhi0]
  refine add_nonneg (by split_ifs with h <;> [exact sq_nonneg t; linarith])
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _))

private theorem isPaperYoungFunction_counterPhi : IsPaperYoungFunction counterPhi := by
  refine ⟨counterPhi_convexOn, ?_, fun t _ ↦ counterPhi_nonneg_all t, ?_, ?_⟩
  · simp [counterPhi, counterPhi0]
  · have hcongr : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), counterPhi t / t = t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have ht0 : 0 ≤ t := ht.1.le
      have htle : t ≤ 1 := ht.2.le
      rw [counterPhi_eq_sum_range ht0 (N := 1) (Nat.ceil_le.mpr (htle.trans (by norm_num)))]
      simp only [Finset.sum_range_one, counterM_zero, pow_zero, counterPhi0, htle, ↓reduceIte,
        max_eq_right (sub_nonpos.mpr htle), mul_zero, add_zero, sq,
        mul_div_cancel_right₀ _ ht.1.ne']
    exact continuousWithinAt_id.tendsto.congr' (hcongr.mono fun _ h ↦ h.symm)
  · rw [Filter.tendsto_atTop_atTop]
    intro C
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop C).exists
    refine ⟨(2 : ℝ) ^ counterM (k + 1), fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hM_step : counterM k + 1 ≤ counterM (k + 1) := by
      rw [counterM_succ]; have := counterS_ge_two (k + 1); omega
    have hhalf : (2 : ℝ) ^ counterM k ≤ t / 2 := by
      have hpow : (2 : ℝ) ^ (counterM k + 1) ≤ t :=
        (pow_le_pow_right₀ (by norm_num) hM_step).trans ht
      rw [pow_succ'] at hpow; linarith
    have hk_lt_t : (k : ℝ) < t := by
      have hnat : k < 2 ^ counterM (k + 1) :=
        (lt_two_pow_counterM k).trans (Nat.pow_lt_pow_right (by norm_num)
          (counterM_strictMono (Nat.lt_succ_self k)))
      have hreal : (k : ℝ) < (2 : ℝ) ^ counterM (k + 1) := by exact_mod_cast hnat
      exact hreal.trans_le ht
    have hterm_ge : (2 : ℝ) ^ (counterE k + 1) * t ≤ counterPhi t := by
      have hphi0_nn : 0 ≤ counterPhi0 t := by
        dsimp only [counterPhi0]; split_ifs <;> linarith [sq_nonneg t]
      have hmem : k ∈ Finset.range (Nat.ceil t) := Finset.mem_range.mpr (Nat.lt_ceil.mpr hk_lt_t)
      have hsingle : (2 : ℝ) ^ (counterE k + 2) * max (t - (2 : ℝ) ^ counterM k) 0 ≤
          ∑ j ∈ Finset.range (Nat.ceil t),
            (2 : ℝ) ^ (counterE j + 2) * max (t - (2 : ℝ) ^ counterM j) 0 :=
        Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ (counterE j + 2) *
            max (t - (2 : ℝ) ^ counterM j) 0)
          (fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _)) hmem
      have hsub : t / 2 ≤ max (t - (2 : ℝ) ^ counterM k) 0 :=
        (by linarith : t / 2 ≤ t - (2 : ℝ) ^ counterM k).trans (le_max_left _ _)
      have h2k : (2 : ℝ) ^ (counterE k + 1) * t = (2 : ℝ) ^ (counterE k + 2) * (t / 2) := by
        rw [pow_succ (2 : ℝ) (counterE k + 1)]; ring
      dsimp only [counterPhi]
      linarith [mul_le_mul_of_nonneg_left hsub
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (counterE k + 2))]
    have hpow_ge : C ≤ (2 : ℝ) ^ (counterE k + 1) :=
      hk.trans (pow_le_pow_right₀ (by norm_num) (by dsimp only [counterE]; omega))
    exact hpow_ge.trans ((le_div_iff₀ ht_pos).mpr hterm_ge)

private theorem counterPhi_le_counterS_mul {k : ℕ} {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ (2 : ℝ) ^ counterM k) : counterPhi t ≤ (counterS k : ℝ) * t := by
  let N := max (Nat.ceil t) k
  rw [counterPhi_eq_sum_range ht0 (le_max_left (Nat.ceil t) k)]
  have h0 : counterPhi0 t ≤ 2 * t := by
    dsimp only [counterPhi0]; split_ifs with h1 <;> [nlinarith; linarith]
  have hsum : ∑ j ∈ Finset.range N, (2 : ℝ) ^ (counterE j + 2) * max (t - (2 : ℝ) ^ counterM j) 0 ≤
      (∑ j ∈ Finset.range k, (2 : ℝ) ^ (counterE j + 2)) * t := by
    have hsub : Finset.range k ⊆ Finset.range N := Finset.range_mono (le_max_right (Nat.ceil t) k)
    rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      have hle : t ≤ (2 : ℝ) ^ counterM j :=
        ht.trans (pow_le_pow_right₀ (by norm_num) (counterM_strictMono.monotone hj))
      rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]), Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact max_le (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ counterM j by positivity]) ht0
  rw [counterS_eq_two_add_sum]; linarith

private theorem counterPhi_not_integrableOn_Ioi_one :
    ¬ IntegrableOn (fun t ↦ (counterPhi t)⁻¹) (Set.Ioi 1) volume := by
  intro hint
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ counterM k) ((2 : ℝ) ^ counterM (k + 1))
  have hI_sub : ∀ k : ℕ, I k ⊆ Set.Ioi 1 := fun k x hx ↦ by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ counterM k := one_le_pow₀ (by norm_num)
    exact h1.trans_lt hx.1
  have hI_disj : PairwiseDisjoint (Set.univ : Set ℕ) I := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun x hi hj ↦ by
      rcases lt_or_gt_of_ne hij with h | h
      · have hle : counterM (i + 1) ≤ counterM j := counterM_strictMono.monotone (by omega)
        have hpow : (2 : ℝ) ^ counterM (i + 1) ≤ (2 : ℝ) ^ counterM j :=
          pow_le_pow_right₀ (by norm_num) hle
        linarith [hi.2, hj.1]
      · have hle : counterM (j + 1) ≤ counterM i := counterM_strictMono.monotone (by omega)
        have hpow : (2 : ℝ) ^ counterM (j + 1) ≤ (2 : ℝ) ^ counterM i :=
          pow_le_pow_right₀ (by norm_num) hle
        linarith [hj.2, hi.1]
  have hpiece : ∀ k : ℕ, 1 ≤ ∫ t in I k, (counterPhi t)⁻¹ := fun k ↦ by
    have hI_int : IntegrableOn (fun t ↦ (counterPhi t)⁻¹) (I k) volume :=
      hint.mono_set (hI_sub k)
    have ha : (0 : ℝ) < (2 : ℝ) ^ counterM k := by positivity
    have hab : (2 : ℝ) ^ counterM k ≤ (2 : ℝ) ^ counterM (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (counterM_strictMono (Nat.lt_succ_self k)).le
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume
        ((2 : ℝ) ^ counterM k) ((2 : ℝ) ^ counterM (k + 1)) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.inv₀ continuousOn_id fun t ht ↦ ?_)
      rw [Set.uIcc_of_le hab] at ht; linarith [ht.1]
    have hlog_int : IntegrableOn (fun t : ℝ ↦ ((counterS (k + 1) : ℝ) * t)⁻¹) (I k) volume := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab] at hint_inv
      have hint_mul := hint_inv.const_mul ((counterS (k + 1) : ℝ)⁻¹)
      change IntegrableOn (fun t ↦ (counterS (k + 1) : ℝ)⁻¹ * t⁻¹) (I k) volume at hint_mul
      simpa [mul_inv, mul_comm] using hint_mul
    have hmono : ∫ t in I k, ((counterS (k + 1) : ℝ) * t)⁻¹ ≤ ∫ t in I k, (counterPhi t)⁻¹ := by
      refine setIntegral_mono_on hlog_int hI_int measurableSet_Ioc fun t ht ↦ ?_
      have ht0 : 0 < t := lt_trans (by positivity) ht.1
      have hphi_pos : 0 < counterPhi t := by
        have h1t : (1 : ℝ) < t := (one_le_pow₀ (by norm_num)).trans_lt ht.1
        have hnot : ¬ t ≤ 1 := not_le.mpr h1t
        dsimp only [counterPhi, counterPhi0]; simp only [hnot, ↓reduceIte]
        have hsum0 : 0 ≤ ∑ j ∈ Finset.range (Nat.ceil t),
            (2 : ℝ) ^ (counterE j + 2) * max (t - (2 : ℝ) ^ counterM j) 0 :=
          Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _)
        linarith
      exact inv_anti₀ hphi_pos (counterPhi_le_counterS_mul ht0.le ht.2)
    have heval : ∫ t in I k, ((counterS (k + 1) : ℝ) * t)⁻¹ = 2 * Real.log 2 := by
      have hderiv : ∀ t ∈ Set.uIcc ((2 : ℝ) ^ counterM k) ((2 : ℝ) ^ counterM (k + 1)),
          HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
        rw [Set.uIcc_of_le hab] at ht; exact Real.hasDerivAt_log (by linarith [ht.1])
      have hrew : (fun t : ℝ ↦ ((counterS (k + 1) : ℝ) * t)⁻¹) =
          fun t : ℝ ↦ (counterS (k + 1) : ℝ)⁻¹ * t⁻¹ := by ext t; rw [mul_inv]
      have hdiv_pow : (2 : ℝ) ^ counterM (k + 1) / (2 : ℝ) ^ counterM k =
          (2 : ℝ) ^ (2 * counterS (k + 1)) := by
        rw [counterM_succ, pow_add, mul_div_cancel_left₀ _ ha.ne']
      rw [hrew, integral_const_mul, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv,
        ← Real.log_div (by positivity) ha.ne', hdiv_pow, Real.log_pow]
      push_cast; field_simp [(by have := counterS_ge_two (k + 1); positivity :
        (counterS (k + 1) : ℝ) ≠ 0)]
    have hlog2 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact hlog2.trans (heval ▸ hmono)
  obtain ⟨N, hN⟩ := exists_nat_gt (∫ t in Set.Ioi (1 : ℝ), (counterPhi t)⁻¹)
  have hunion_sub : (⋃ k ∈ Finset.range N, I k) ⊆ Set.Ioi 1 :=
    Set.iUnion₂_subset fun k _ ↦ hI_sub k
  have hsum_le : (N : ℝ) ≤ ∫ t in Set.Ioi (1 : ℝ), (counterPhi t)⁻¹ := by
    calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫ t in I k, (counterPhi t)⁻¹ :=
          Finset.sum_le_sum fun k _ ↦ hpiece k
      _ = ∫ t in ⋃ k ∈ Finset.range N, I k, (counterPhi t)⁻¹ := by
          rw [integral_biUnion_finset (Finset.range N) (fun _ _ ↦ measurableSet_Ioc)
            (fun i _ j _ hij ↦ hI_disj trivial trivial hij) (fun k _ ↦ hint.mono_set (hI_sub k))]
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), (counterPhi t)⁻¹ :=
          setIntegral_mono_set hint (Eventually.of_forall fun t ↦
            inv_nonneg.mpr (counterPhi_nonneg_all t))
            (Eventually.of_forall fun _ hx ↦ hunion_sub hx)
  linarith

private theorem counterPhi_norm_ratio_le (k : ℕ) :
    luxemburgNormUnit counterPhi (trigDirichletPoly (counterE k)) ≤
      2 * luxemburgNormUnit counterPhi (walshDirichletPoly (counterE k)) := by
  let n : ℕ := counterE k
  let M : ℕ := counterM k
  let S : ℕ := counterS k
  let lam : ℝ := (2 : ℝ) ^ n / (2 : ℝ) ^ M
  have hn_even : n = 2 * (S + M + k + 2) := rfl
  have hn_ge1 : 1 ≤ n := by dsimp only [n, counterE]; omega
  have hlam_pos : 0 < lam := by positivity
  have hDT_abs : ∀ x : ℝ, |trigDirichletPoly n x| ≤ (2 : ℝ) ^ n := fun x ↦ by
    rw [trigDirichletPoly_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun _ _ ↦ Real.abs_cos_le_one _).trans_eq ?_
    simp [Nat.card_Icc]
  have hDT_cont : Continuous (trigDirichletPoly n) :=
    continuous_finset_sum' _ _ fun _ _ ↦
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hDT_L2 : ∫ x in Set.Ioo (0 : ℝ) 1, (trigDirichletPoly n x) ^ 2 ≤ (2 : ℝ) ^ (n - 1) := by
    have hnorm := luxemburgNormUnit_rpow_two_trigDirichletPoly hn_ge1
    have hpow_eq : ((2 : ℝ) ^ (((n : ℝ) - 1) / 2)) ^ (2 : ℝ) = (2 : ℝ) ^ (n - 1) := by
      have hsub : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn_ge1, Nat.cast_one]
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ two_ne_zero, hsub, Real.rpow_natCast]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let A : ℝ := (2 : ℝ) ^ (((n : ℝ) - 1) / 2)
    let δ : ℝ := min 1 (ε / (2 * A + 1))
    have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
    have hδ_lt : (A + δ) ^ 2 ≤ (2 : ℝ) ^ (n - 1) + ε := by
      have hA2 : A ^ 2 = (2 : ℝ) ^ (n - 1) := by simpa [Real.rpow_two] using hpow_eq
      have hδ1 : δ ≤ 1 := min_le_left _ _
      have hδ_sq : δ ^ 2 ≤ δ := by nlinarith
      have hmul : δ * (2 * A + 1) ≤ ε := (le_div_iff₀ (by positivity : 0 < 2 * A + 1)).mp
        (min_le_right _ _)
      calc (A + δ) ^ 2 = A ^ 2 + 2 * A * δ + δ ^ 2 := by ring
        _ = (2 : ℝ) ^ (n - 1) + 2 * A * δ + δ ^ 2 := by rw [hA2]
        _ ≤ (2 : ℝ) ^ (n - 1) + 2 * A * δ + δ := by linarith [hδ_sq]
        _ = (2 : ℝ) ^ (n - 1) + δ * (2 * A + 1) := by ring
        _ ≤ (2 : ℝ) ^ (n - 1) + ε := by linarith [hmul]
    have hbdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |trigDirichletPoly n x| ≤ C :=
      ⟨(2 : ℝ) ^ n, Eventually.of_forall hDT_abs⟩
    obtain ⟨μ, hμ0, hμ_lt, hint_μ, hμ_int⟩ :=
      exists_lt_integral_le_one_of_luxemburgNormUnit_lt
        (isPaperYoungFunction_rpow (by norm_num : (1 : ℝ) < 2))
        (hDT_cont.continuousOn.aestronglyMeasurable measurableSet_Ioo) hbdd
        (c := A + δ) (by rw [hnorm]; dsimp only [A]; linarith)
    have hle_μ2 : ∫ x in Set.Ioo (0 : ℝ) 1, (trigDirichletPoly n x) ^ 2 ≤ μ ^ 2 := by
      have hrew : (fun x ↦ (trigDirichletPoly n x) ^ 2) =
          fun x ↦ μ ^ 2 * (|trigDirichletPoly n x| / μ) ^ (2 : ℝ) := by
        ext x; rw [Real.rpow_two, div_pow, sq_abs]; field_simp [hμ0.ne']
      rw [hrew, integral_const_mul]
      exact mul_le_of_le_one_right (sq_nonneg _) hμ_int
    exact hle_μ2.trans ((pow_le_pow_left₀ hμ0.le hμ_lt.le 2).trans hδ_lt)
  have hDT_L1 : ∫ x in Set.Ioo (0 : ℝ) 1, |trigDirichletPoly n x| ≤
      (2 : ℝ) ^ (S + M + k + 2) := by
    let c : ℝ := (2 : ℝ) ^ (S + M + k + 2)
    have hc2 : c ^ 2 = (2 : ℝ) ^ n := by
      dsimp only [c]; rw [← pow_mul, mul_comm, ← hn_even]
    have hint1 : IntegrableOn (fun x ↦ |trigDirichletPoly n x|) (Set.Ioo 0 1) volume :=
      hDT_cont.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hDT2_int : IntegrableOn (fun x ↦ (trigDirichletPoly n x) ^ 2) (Set.Ioo 0 1) volume :=
      (hDT_cont.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint2 : IntegrableOn (fun x ↦ (2 : ℝ) ^ n + (trigDirichletPoly n x) ^ 2)
        (Set.Ioo 0 1) volume :=
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)).add hDT2_int
    have hpt : ∀ x : ℝ,
        2 * c * |trigDirichletPoly n x| ≤ (2 : ℝ) ^ n + (trigDirichletPoly n x) ^ 2 := fun x ↦ by
      nlinarith [sq_nonneg (c - |trigDirichletPoly n x|), hc2, sq_abs (trigDirichletPoly n x)]
    have hmono := setIntegral_mono_on (hint1.const_mul (2 * c)) hint2 measurableSet_Ioo
      fun x _ ↦ hpt x
    rw [integral_const_mul, integral_add (f := fun _ ↦ (2 : ℝ) ^ n)
        (g := fun x ↦ (trigDirichletPoly n x) ^ 2)
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)) hDT2_int,
      setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one,
      smul_eq_mul, one_mul] at hmono
    have h2pow : (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
    have hc_pos : (0 : ℝ) < c := by positivity
    nlinarith [hDT_L2, hc2]
  have hDT_norm : luxemburgNormUnit counterPhi (trigDirichletPoly n) ≤ lam := by
    have hint_phi : IntegrableOn (fun x ↦ counterPhi (|trigDirichletPoly n x| / lam))
        (Set.Ioo 0 1) volume :=
      Integrable.of_bound (μ := volume.restrict (Set.Ioo 0 1))
        (aemeasurable_comp_nonneg_of_continuousOn isPaperYoungFunction_counterPhi.continuousOn
          ((hDT_cont.abs.div_const lam).continuousOn.aestronglyMeasurable measurableSet_Ioo)
          (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hlam_pos.le))
        (counterPhi ((2 : ℝ) ^ M)) (Eventually.of_forall fun x ↦ by
          have hq : |trigDirichletPoly n x| / lam ≤ (2 : ℝ) ^ M := by
            rw [div_le_iff₀ hlam_pos]; refine (hDT_abs x).trans_eq ?_
            dsimp only [lam]; field_simp
          rw [Real.norm_eq_abs, abs_of_nonneg (counterPhi_nonneg_all _)]
          exact isPaperYoungFunction_counterPhi.monotoneOn (div_nonneg (abs_nonneg _) hlam_pos.le)
            (Set.mem_Ici.mpr (by positivity)) hq)
    refine luxemburgNormUnit_le_of_integral_le_one isPaperYoungFunction_counterPhi hlam_pos
      hint_phi ?_
    have hbound : ∫ x in Set.Ioo (0 : ℝ) 1, counterPhi (|trigDirichletPoly n x| / lam) ≤
        ((S : ℝ) / lam) * ∫ x in Set.Ioo (0 : ℝ) 1, |trigDirichletPoly n x| := by
      rw [← integral_const_mul]
      refine setIntegral_mono_on hint_phi
        ((hDT_cont.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul _)
        measurableSet_Ioo fun x _ ↦ ?_
      have hq : |trigDirichletPoly n x| / lam ≤ (2 : ℝ) ^ M := by
        rw [div_le_iff₀ hlam_pos]; refine (hDT_abs x).trans_eq ?_
        dsimp only [lam]; field_simp
      exact (counterPhi_le_counterS_mul (div_nonneg (abs_nonneg _) hlam_pos.le) hq).trans_eq
        (by ring)
    have hprod_le : (S : ℝ) * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ (S + M + k + 2) := by
      have hnat : S * 2 ^ M ≤ 2 ^ (S + M + k + 2) := by
        calc S * 2 ^ M ≤ 2 ^ S * 2 ^ M :=
              Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
          _ = 2 ^ (S + M) := (pow_add 2 S M).symm
          _ ≤ 2 ^ (S + M + k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast hnat
    have hcalc : ((S : ℝ) / lam) * (2 : ℝ) ^ (S + M + k + 2) =
        ((S : ℝ) * (2 : ℝ) ^ M * (2 : ℝ) ^ (S + M + k + 2)) / (2 : ℝ) ^ n := by
      dsimp only [lam]; field_simp
    calc ∫ x in Set.Ioo (0 : ℝ) 1, counterPhi (|trigDirichletPoly n x| / lam)
        ≤ ((S : ℝ) / lam) * (2 : ℝ) ^ (S + M + k + 2) :=
          hbound.trans (mul_le_mul_of_nonneg_left hDT_L1
            (div_nonneg (Nat.cast_nonneg _) hlam_pos.le))
      _ = ((S : ℝ) * (2 : ℝ) ^ M * (2 : ℝ) ^ (S + M + k + 2)) / (2 : ℝ) ^ n := hcalc
      _ ≤ ((2 : ℝ) ^ (S + M + k + 2) * (2 : ℝ) ^ (S + M + k + 2)) / (2 : ℝ) ^ n := by gcongr
      _ = 1 := by
          rw [← pow_add, show (S + M + k + 2) + (S + M + k + 2) = n by omega,
            div_self (by positivity)]
  have hDW_norm : lam / 2 ≤ luxemburgNormUnit counterPhi (walshDirichletPoly n) := by
    by_contra hlt; push Not at hlt
    have hDW_meas : AEStronglyMeasurable (walshDirichletPoly n) (volume.restrict (Set.Ioo 0 1)) :=
      (Finset.measurable_sum _ fun j _ ↦ MeasureTheory.measurable_walshFun j).aestronglyMeasurable
    have hDW_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (Set.Ioo 0 1), |walshDirichletPoly n x| ≤ C :=
      ⟨(2 : ℝ) ^ n, Eventually.of_forall fun x ↦ by
        rw [walshDirichletPoly_def]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun j _ ↦ (MeasureTheory.abs_walshFun j x).le).trans_eq ?_
        simp [Nat.card_Icc]⟩
    obtain ⟨μ, hμ0, hμ_lt, hint_μ, hμ_int⟩ :=
      exists_lt_integral_le_one_of_luxemburgNormUnit_lt isPaperYoungFunction_counterPhi
        hDW_meas hDW_bdd hlt
    let J : Set ℝ := Set.Ioo 0 ((2 : ℝ)⁻¹ ^ (n + 1))
    have hJ_sub : J ⊆ Set.Ioo 0 1 := fun x hx ↦
      ⟨hx.1, hx.2.trans_le (pow_le_one₀ (by positivity) (by norm_num))⟩
    have hDW_on_J : ∀ x ∈ J, walshDirichletPoly n x = (2 : ℝ) ^ n := fun x hx ↦ by
      have hx' : x ∈ Set.Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ n) :=
        ⟨hx.1, hx.2.trans_le (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))⟩
      have hprod := prod_one_add_rademacherFun_eq_two_pow_of_mem_Ioo hx'
      have hrad1 : MeasureTheory.rademacherFun (n + 1) x = 1 := by
        have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * x := mul_nonneg (by positivity) hx.1.le
        have h1 : (2 : ℝ) ^ (n + 1) * x < 1 := by
          calc (2 : ℝ) ^ (n + 1) * x < (2 : ℝ) ^ (n + 1) * (2 : ℝ)⁻¹ ^ (n + 1) :=
                mul_lt_mul_of_pos_left hx.2 (by positivity)
            _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        have hfl : ⌊(2 : ℝ) ^ (n + 1) * x⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨by simpa using h0, by simpa using h1⟩
        rw [MeasureTheory.rademacherFun_def, hfl]; norm_num
      rw [walshDirichletPoly_eq_prod_sub_one_add, hprod, hrad1]; ring
    have hphi_at : (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ M ≤ counterPhi (2 * (2 : ℝ) ^ M) := by
      have hk_ceil : k < Nat.ceil (2 * (2 : ℝ) ^ M) := by
        have hk_lt : (k : ℝ) < 2 * (2 : ℝ) ^ M := by
          have := lt_two_pow_counterM k
          have h1 : (k : ℝ) < (2 : ℝ) ^ M := by exact_mod_cast this
          linarith [show (0 : ℝ) < (2 : ℝ) ^ M by positivity]
        exact Nat.lt_ceil.mpr hk_lt
      have hterm := Finset.single_le_sum (f := fun j ↦ (2 : ℝ) ^ (counterE j + 2) *
          max (2 * (2 : ℝ) ^ M - (2 : ℝ) ^ counterM j) 0)
        (fun _ _ ↦ mul_nonneg (by positivity) (le_max_right _ _))
        (Finset.mem_range.mpr hk_ceil)
      have h0_nn : 0 ≤ counterPhi0 (2 * (2 : ℝ) ^ M) := by
        dsimp only [counterPhi0]; split_ifs <;> linarith [sq_nonneg (2 * (2 : ℝ) ^ M)]
      dsimp only [counterPhi]
      have hmax_eq : max (2 * (2 : ℝ) ^ M - (2 : ℝ) ^ counterM k) 0 = (2 : ℝ) ^ M := by
        change max (2 * (2 : ℝ) ^ M - (2 : ℝ) ^ M) 0 = (2 : ℝ) ^ M
        rw [show 2 * (2 : ℝ) ^ M - (2 : ℝ) ^ M = (2 : ℝ) ^ M by ring,
          max_eq_left (by positivity)]
      rw [hmax_eq] at hterm; change (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ M ≤ _
      linarith
    have hsub : ∫ _ in J, (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ M ≤
        ∫ x in J, counterPhi (|walshDirichletPoly n x| / μ) := by
      refine setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
        (hint_μ.mono_set hJ_sub) measurableSet_Ioo fun x hx ↦ ?_
      have hle_arg : 2 * (2 : ℝ) ^ M ≤ |walshDirichletPoly n x| / μ := by
        rw [hDW_on_J x hx, abs_of_pos (by positivity), le_div_iff₀ hμ0]
        calc 2 * (2 : ℝ) ^ M * μ ≤ 2 * (2 : ℝ) ^ M * (lam / 2) :=
              mul_le_mul_of_nonneg_left hμ_lt.le (by positivity)
          _ = (2 : ℝ) ^ n := by dsimp only [lam]; field_simp
      exact hphi_at.trans (isPaperYoungFunction_counterPhi.monotoneOn
        (Set.mem_Ici.mpr (by positivity)) (div_nonneg (abs_nonneg _) hμ0.le) hle_arg)
    have hsub2 : ∫ x in J, counterPhi (|walshDirichletPoly n x| / μ) ≤
        ∫ x in Set.Ioo (0 : ℝ) 1, counterPhi (|walshDirichletPoly n x| / μ) :=
      setIntegral_mono_set hint_μ (Eventually.of_forall fun x ↦ counterPhi_nonneg_all _)
        (Eventually.of_forall fun _ hx ↦ hJ_sub hx)
    have hconst : ∫ _ in J, (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ M = 2 * (2 : ℝ) ^ M := by
      have hpow2 : (2 : ℝ) ^ (n + 2) = (2 : ℝ) ^ (n + 1) * 2 := by
        rw [show n + 2 = (n + 1) + 1 by rfl, pow_succ]
      rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left (by positivity),
        smul_eq_mul, inv_pow, hpow2]
      field_simp
    have h2M : 2 ≤ 2 * (2 : ℝ) ^ M := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ M := one_le_pow₀ (by norm_num)
      linarith
    linarith [hconst ▸ hsub.trans hsub2]
  linarith

/-- **Refutation of the full limit `‖D_{2^n}^T‖_Φ / ‖D_{2^n}^W‖_Φ → ∞` around
Eq. (3.7) of `main.tex`**: even for an `IsPaperYoungFunction Φ` with `0 < Φ 1` and
divergent tail integral `\int_1^\infty dt / \Phi(t) = \infty`, the ratio can remain bounded
by `2` along arbitrarily large `n`. -/
theorem counterexample_dirichlet_tendsto_atTop :
    ∃ Φ : ℝ → ℝ, IsPaperYoungFunction Φ ∧ 0 < Φ 1 ∧
      ¬ IntegrableOn (fun t ↦ (Φ t)⁻¹) (Set.Ioi 1) volume ∧
      (∀ N : ℕ, ∃ n ≥ N,
        luxemburgNormUnit Φ (trigDirichletPoly n) ≤
          2 * luxemburgNormUnit Φ (walshDirichletPoly n)) ∧
      ¬ Filter.Tendsto (fun n ↦
        luxemburgNormUnit Φ (trigDirichletPoly n) /
          luxemburgNormUnit Φ (walshDirichletPoly n)) Filter.atTop Filter.atTop := by
  refine ⟨counterPhi, isPaperYoungFunction_counterPhi, ?_, counterPhi_not_integrableOn_Ioi_one,
    fun N ↦ ⟨counterE N, by dsimp only [counterE]; omega, counterPhi_norm_ratio_le N⟩, ?_⟩
  · have h1 : counterPhi 1 = 1 := by
      rw [counterPhi_eq_sum_range zero_le_one (N := 1) (by norm_num)]
      simp [counterPhi0, counterM_zero]
    linarith
  · intro htend
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually_gt_atTop 2)
    have hEN : N ≤ counterE N := by dsimp only [counterE]; omega
    have hgt := hN (counterE N) hEN
    have hle : luxemburgNormUnit counterPhi (trigDirichletPoly (counterE N)) /
        luxemburgNormUnit counterPhi (walshDirichletPoly (counterE N)) ≤ 2 := by
      by_cases h0 : luxemburgNormUnit counterPhi (walshDirichletPoly (counterE N)) = 0
      · simp [h0]
      · exact (div_le_iff₀ (lt_of_le_of_ne (luxemburgNormUnit_nonneg _ _) (Ne.symm h0))).mpr
          (counterPhi_norm_ratio_le N)
    linarith

end DirichletTendstoCounterexample

end Papers.arxiv_2212_05431

end
