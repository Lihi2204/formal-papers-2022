module

/- Source paper attribution (adapted work):
Paweł J. Szabłowski, "Polynomial identities that involve binomial coefficients, double and rising
factorials and their probabilistic interpretations and proofs", arXiv:2206.02201 (2022-06-05),
https://arxiv.org/abs/2206.02201. Copyright © 2022 Paweł J. Szabłowski.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. See README.md. -/

public import Papers.arxiv_2206_02201.BivariateGammaMoments

import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Conditional Gamma Moments, Cross-Moments, and Forward Proofs of Theorem 1(iii)–(v)

Forward probabilistic derivations from Section 3.1 Case 2 and Section 3.2 of Paweł J. Szabłowski,
*Polynomial identities that involve binomial coefficients, double and rising factorials and their
probabilistic interpretations and proofs* (`arXiv:2206.02201`), in Lean with standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_02201

open Filter MeasureTheory Polynomial ProbabilityTheory Set

open scoped ENNReal Nat NNReal Topology

private lemma cast_fact_ne_zero (k : ℕ) : (k.factorial : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

private lemma cast_choose_mul {a b : ℕ} (h : b ≤ a) :
    (a.choose b : ℝ) * (b.factorial : ℝ) * ((a - b).factorial : ℝ) = (a.factorial : ℝ) := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private lemma ascPoch_ne {β : ℝ} (hβ : 0 < β) (k : ℕ) : (ascPochhammer ℝ k).eval β ≠ 0 :=
  (ascPochhammer_eval_pos_of_pos hβ k).ne'

private lemma neg_one_sq_mul (m s : ℕ) : (-1 : ℝ) ^ (m + s) * (-1 : ℝ) ^ m = (-1 : ℝ) ^ s := by
  rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_one_sub_eq {n m : ℕ} (hmn : m ≤ n) :
    (-1 : ℝ) ^ (n - m) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ m := by
  have h1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ m * (-1 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [h1, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### 1. Conditional Gamma moments and conditional expectations -/

/-- Conditional Gamma moment `η_j(y | β, ρ) = E[X ^ j | Y = y]` (lines 849–854). -/
def gammaCondMoment (β ρ y : ℝ) (j : ℕ) : ℝ :=
  (j.factorial : ℝ) * ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k *
    ((ascPochhammer ℝ j).eval β / (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
    ρ ^ k * (genLaguerre β k).eval y

/-- Definitional expansion of `gammaCondMoment`. -/
theorem gammaCondMoment_def (β ρ y : ℝ) (j : ℕ) :
    gammaCondMoment β ρ y j =
      (j.factorial : ℝ) * ∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k *
        ((ascPochhammer ℝ j).eval β / (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
        ρ ^ k * (genLaguerre β k).eval y := by
  rfl

/-- **Binomial-Pochhammer expansion of `η_j(y | β, ρ)` (line 860).** -/
theorem gammaCondMoment_eq_sum {β : ℝ} (hβ : 0 < β) (ρ y : ℝ) (j : ℕ) :
    gammaCondMoment β ρ y j =
      ∑ m ∈ Finset.range (j + 1),
        (j.choose m : ℝ) * ((ascPochhammer ℝ j).eval β / (ascPochhammer ℝ m).eval β) *
          (ρ * y) ^ m * (1 - ρ) ^ (j - m) := by
  rw [gammaCondMoment_def]
  have heval : (∑ k ∈ Finset.range (j + 1), (-1 : ℝ) ^ k * ((ascPochhammer ℝ j).eval β /
      (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) * ρ ^ k * (genLaguerre β k).eval y) =
      ∑ k ∈ Finset.range (j + 1), ∑ m ∈ Finset.range (k + 1), (-1 : ℝ) ^ k *
        ((ascPochhammer ℝ j).eval β / (((j - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) *
        ρ ^ k * ((-1 : ℝ) ^ m * ((ascPochhammer ℝ k).eval β /
          (((k - m).factorial : ℝ) * (ascPochhammer ℝ m).eval β * (m.factorial : ℝ))) *
          y ^ m) := Finset.sum_congr rfl fun k _ ↦ by
    rw [genLaguerre_eval_eq_sum_ascPochhammer β k y fun m _ ↦ ascPoch_ne hβ m, Finset.mul_sum]
  rw [heval, Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [sum_range_sum_range_swap_real]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hinner : (∑ s ∈ Finset.range (j - m + 1), (j.factorial : ℝ) * ((-1 : ℝ) ^ (m + s) *
        ((ascPochhammer ℝ j).eval β /
          (((j - (m + s)).factorial : ℝ) * (ascPochhammer ℝ (m + s)).eval β)) * ρ ^ (m + s) *
        ((-1 : ℝ) ^ m * ((ascPochhammer ℝ (m + s)).eval β / (((m + s - m).factorial : ℝ) *
          (ascPochhammer ℝ m).eval β * (m.factorial : ℝ))) * y ^ m))) =
      (j.choose m : ℝ) * ((ascPochhammer ℝ j).eval β / (ascPochhammer ℝ m).eval β) * (ρ * y) ^ m *
        ∑ s ∈ Finset.range (j - m + 1), ((j - m).choose s : ℝ) * (-ρ) ^ s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsjm : s ≤ j - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have h1 := ascPoch_ne hβ (m + s); have h2 := ascPoch_ne hβ m
    have h3 := cast_fact_ne_zero j; have h4 := cast_fact_ne_zero m
    have h5 := cast_fact_ne_zero s; have h6 := cast_fact_ne_zero (j - m)
    have h7 := cast_fact_ne_zero (j - m - s)
    rw [show j - (m + s) = (j - m) - s by omega, Nat.add_sub_cancel_left, pow_add ρ m s, mul_pow,
      show (-ρ : ℝ) = (-1 : ℝ) * ρ by ring, mul_pow]
    field_simp; rw [← cast_choose_mul hmj, ← cast_choose_mul hsjm, ← neg_one_sq_mul m s]; ring
  rw [hinner]; congr 1
  rw [sub_eq_add_neg, add_comm 1 (-ρ), add_pow (-ρ) 1 (j - m)]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [one_pow, mul_one, mul_comm]

/-- **Generalized Laguerre representation of `η_j(y | β, ρ)` (line 861).** -/
theorem gammaCondMoment_eq {β : ℝ} (hβ : 0 < β) {ρ : ℝ} (hρ : ρ ≠ 1) (y : ℝ) (j : ℕ) :
    gammaCondMoment β ρ y j =
      (j.factorial : ℝ) * (1 - ρ) ^ j * (genLaguerre β j).eval (-(ρ * y / (1 - ρ))) := by
  have h1ρ : 1 - ρ ≠ 0 := sub_ne_zero.mpr hρ.symm
  rw [gammaCondMoment_eq_sum hβ ρ y j,
    genLaguerre_eval_eq_sum_ascPochhammer β j _ fun m _ ↦ ascPoch_ne hβ m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have h1 := ascPoch_ne hβ m; have h2 := cast_fact_ne_zero j
  have h3 := cast_fact_ne_zero m; have h4 := cast_fact_ne_zero (j - m)
  rw [show -(ρ * y / (1 - ρ)) = (-1 : ℝ) * (ρ * y) * (1 - ρ)⁻¹ by ring, mul_pow, mul_pow,
    inv_pow, show (1 - ρ) ^ j = (1 - ρ) ^ m * (1 - ρ) ^ (j - m) by
      rw [← pow_add, Nat.add_sub_of_le hmj]]
  field_simp; rw [← cast_choose_mul hmj, show -(ρ * y) = (-1 : ℝ) * (ρ * y) by ring, mul_pow]
  simp only [mul_assoc, mul_pow]
  rw [← mul_assoc ((-1 : ℝ) ^ m), ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  ring

private lemma gammaCondMoment_nonneg {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hy : 0 ≤ y) (j : ℕ) : 0 ≤ gammaCondMoment β ρ y j := by
  rw [gammaCondMoment_eq_sum hβ ρ y j]
  refine Finset.sum_nonneg fun m _ ↦ ?_
  have h1 := ascPochhammer_eval_pos_of_pos hβ m; have h2 := ascPochhammer_eval_pos_of_pos hβ j
  have h3 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le; positivity

private lemma setLIntegral_Ioi_gammaPDFReal_mul_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (d : ℕ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gammaPDFReal a r x * x ^ d) =
      ENNReal.ofReal ((ascPochhammer ℝ d).eval a / r ^ d) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici, setLIntegral_eq_of_support_subset fun x hx ↦ by
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_Ici] at hx ⊢
    by_contra hxn; rw [gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ (hxn h).elim, zero_mul] at hx
    exact lt_irrefl 0 hx]
  exact lintegral_gammaPDFReal_mul_pow ha hr d

private lemma hasSum_poisson_mul_choose_factorial {lam : ℝ} (s : ℕ) :
    HasSum (fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) *
        ((s.factorial : ℝ) * (k.choose s : ℝ))) (lam ^ s) := by
  have hinj : Function.Injective (fun r : ℕ ↦ s + r) := fun a b hab ↦ by dsimp at hab; omega
  rw [← hinj.hasSum_iff]
  · have hsum : HasSum (fun r : ℕ ↦ Real.exp (-lam) * lam ^ s * (lam ^ r / (r.factorial : ℝ)))
        (Real.exp (-lam) * lam ^ s * Real.exp lam) := by
      simpa only [Real.exp_eq_exp_ℝ] using
        (NormedSpace.expSeries_div_hasSum_exp lam).mul_left (Real.exp (-lam) * lam ^ s)
    rw [show Real.exp (-lam) * lam ^ s * Real.exp lam = lam ^ s by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]] at hsum
    refine hsum.congr_fun fun r ↦ ?_
    have hch : (((s + r).choose s : ℝ) * (s.factorial : ℝ) * (r.factorial : ℝ)) =
        ((s + r).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right s r)
      rw [Nat.add_sub_cancel_left] at h; exact_mod_cast h
    have h1 : ((s + r).choose s : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right s r)).ne'
    have h2 := cast_fact_ne_zero r; have h3 := cast_fact_ne_zero (s + r)
    dsimp only [Function.comp_apply]; rw [pow_add, ← hch]; field_simp
  · intro k hk
    have hlt : k < s := by by_contra hle; exact hk ⟨k - s, Nat.add_sub_of_le (not_lt.mp hle)⟩
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero, mul_zero]

private lemma lintegral_Ioi_pow_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) (j : ℕ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ j * bivariateGammaCondPDF β ρ y x) =
      ENNReal.ofReal (gammaCondMoment β ρ y j) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1; set lam : ℝ := ρ * y / (1 - ρ)
  have hlam : 0 ≤ lam := by positivity
  have hpt : EqOn (fun x : ℝ ↦ ENNReal.ofReal (x ^ j * bivariateGammaCondPDF β ρ y x))
      (fun x : ℝ ↦ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
        ENNReal.ofReal (gammaPDFReal (β + k) (1 / (1 - ρ)) x * x ^ j)) (Ioi (0 : ℝ)) := by
    intro x hx; dsimp only
    have hs : HasSum (fun k : ℕ ↦ (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
        (gammaPDFReal (β + k) (1 / (1 - ρ)) x * x ^ j)) (x ^ j * bivariateGammaCondPDF β ρ y x) :=
      ((hasSum_bivariateGammaCondPDF hβ hρ0 hρ1 hy hx).mul_left (x ^ j)).congr_fun fun k ↦ by
        dsimp only [lam]; ring
    have hnn : ∀ k : ℕ, 0 ≤ (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
        (gammaPDFReal (β + k) (1 / (1 - ρ)) x * x ^ j) := fun k ↦ mul_nonneg (by positivity)
      (mul_nonneg (gammaPDFReal_nonneg (by positivity) (by positivity) x) (pow_nonneg hx.le j))
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hs.summable]
    exact tsum_congr fun k ↦ ENNReal.ofReal_mul (by positivity)
  have hm : ∀ k : ℕ, Measurable (fun x : ℝ ↦
      ENNReal.ofReal (gammaPDFReal (β + k) (1 / (1 - ρ)) x * x ^ j)) := fun k ↦
    ENNReal.measurable_ofReal.comp
      ((ProbabilityTheory.measurable_gammaPDFReal _ _).mul (measurable_id.pow_const j))
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_tsum
      (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun (k : ℕ) (x : ℝ) ↦
        ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ)) *
        ENNReal.ofReal (gammaPDFReal (β + k) (1 / (1 - ρ)) x * x ^ j))
      fun (k : ℕ) ↦ (measurable_const.mul (hm k)).aemeasurable]
  have hterm : ∀ k : ℕ, (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam) * lam ^ k /
        (k.factorial : ℝ)) * ENNReal.ofReal (gammaPDFReal (β + k) (1 / (1 - ρ)) x * x ^ j)) =
      ENNReal.ofReal (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) *
        ((ascPochhammer ℝ j).eval (β + k) * (1 - ρ) ^ j)) := fun k ↦ by
    rw [lintegral_const_mul _ (hm k),
      setLIntegral_Ioi_gammaPDFReal_mul_pow (by positivity) (by positivity) j,
      ← ENNReal.ofReal_mul (by positivity), one_div, inv_pow, div_inv_eq_mul]
  simp_rw [hterm]
  have hs_k : HasSum (fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) *
      ((ascPochhammer ℝ j).eval (β + k) * (1 - ρ) ^ j)) (gammaCondMoment β ρ y j) := by
    rw [show (fun k : ℕ ↦ Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) *
          ((ascPochhammer ℝ j).eval (β + k) * (1 - ρ) ^ j)) = fun k : ℕ ↦
        ∑ s ∈ Finset.range (j + 1), ((j.choose s : ℝ) * (ascPochhammer ℝ (j - s)).eval (β + s) *
          (1 - ρ) ^ j) * (Real.exp (-lam) * lam ^ k / (k.factorial : ℝ) *
          ((s.factorial : ℝ) * (k.choose s : ℝ))) from funext fun k ↦ by
      rw [ascPochhammer_eval_add_natCast, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring]
    have hsum_s := hasSum_sum (s := Finset.range (j + 1)) fun s _ ↦
      (hasSum_poisson_mul_choose_factorial (lam := lam) s).mul_left
        ((j.choose s : ℝ) * (ascPochhammer ℝ (j - s)).eval (β + s) * (1 - ρ) ^ j)
    rwa [show (∑ s ∈ Finset.range (j + 1), ((j.choose s : ℝ) *
          (ascPochhammer ℝ (j - s)).eval (β + s) * (1 - ρ) ^ j) * lam ^ s) =
        gammaCondMoment β ρ y j by
      rw [gammaCondMoment_eq_sum hβ ρ y j]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpoch : (ascPochhammer ℝ (j - s)).eval (β + s) =
          (ascPochhammer ℝ j).eval β / (ascPochhammer ℝ s).eval β := by
        rw [eq_div_iff (ascPoch_ne hβ s), mul_comm, ← ascPochhammer_eval_add_right,
          Nat.add_sub_of_le hsj]
      have hpow : (1 - ρ) ^ j * lam ^ s = (ρ * y) ^ s * (1 - ρ) ^ (j - s) := by
        dsimp only [lam]; conv_lhs => rw [← Nat.add_sub_of_le hsj, pow_add, div_pow]
        field_simp [h1ρ.ne']
      rw [hpoch, mul_assoc, hpow]; ring] at hsum_s
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
    have hP := ascPochhammer_eval_pos_of_pos (by positivity : 0 < β + k) j; positivity)
    hs_k.summable, hs_k.tsum_eq]

private lemma ae_nonneg_pow_mul_condPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (j : ℕ) : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ x ^ j * bivariateGammaCondPDF β ρ y x :=
  ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
    mul_nonneg (pow_nonneg hx.le j) (bivariateGammaCondPDF_nonneg hβ hρ0 hρ1 y x)

private lemma meas_pow_mul_condPDF (β ρ y : ℝ) (j : ℕ) :
    Measurable (fun x : ℝ ↦ x ^ j * bivariateGammaCondPDF β ρ y x) :=
  (measurable_id.pow_const j).mul
    (((measurable_bivariateGammaPDF β ρ).comp (measurable_id.prodMk measurable_const)).div_const _)

/-- **Integrability of `x ↦ x ^ j * bivariateGammaCondPDF β ρ y x` on `(0, ∞)`.** -/
theorem integrableOn_Ioi_pow_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) (j : ℕ) :
    IntegrableOn (fun x ↦ x ^ j * bivariateGammaCondPDF β ρ y x) (Set.Ioi 0) := by
  refine ⟨(meas_pow_mul_condPDF β ρ y j).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_nonneg_pow_mul_condPDF hβ hρ0 hρ1 j),
    lintegral_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy j]
  exact ENNReal.ofReal_lt_top

/-- **Conditional raw moments `E[X ^ j | Y = y] = η_j(y | β, ρ)` (lines 849–862).** -/
theorem setIntegral_Ioi_pow_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) (j : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ j * bivariateGammaCondPDF β ρ y x) =
      gammaCondMoment β ρ y j := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_nonneg_pow_mul_condPDF hβ hρ0 hρ1 j)
      (meas_pow_mul_condPDF β ρ y j).aestronglyMeasurable,
    lintegral_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy j,
    ENNReal.toReal_ofReal (gammaCondMoment_nonneg hβ hρ0 hρ1 hy.le j)]

private lemma integrableOn_Ioi_genLaguerre_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hy : 0 < y) (n : ℕ) :
    IntegrableOn (fun x ↦ (genLaguerre β n).eval x * bivariateGammaCondPDF β ρ y x)
      (Set.Ioi 0) := by
  rw [show (fun x : ℝ ↦ (genLaguerre β n).eval x * bivariateGammaCondPDF β ρ y x) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
        (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β * (k.factorial : ℝ)))) *
        (x ^ k * bivariateGammaCondPDF β ρ y x) from funext fun x ↦ by
    rw [genLaguerre_eval_eq_sum_ascPochhammer β n x fun k _ ↦ ascPoch_ne hβ k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring]
  exact integrable_finsetSum _ fun k _ ↦
    (integrableOn_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy k).const_mul _

/-- **Conditional generalized Laguerre expectation `E[Lₙ(X | β) | Y = y] = ρⁿ Lₙ(y | β)`.** -/
theorem setIntegral_Ioi_genLaguerre_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hy : 0 < y) (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), (genLaguerre β n).eval x * bivariateGammaCondPDF β ρ y x) =
      ρ ^ n * (genLaguerre β n).eval y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let c : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
      (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β))
    have hint : (∫ x in Set.Ioi (0 : ℝ), x ^ n * bivariateGammaCondPDF β ρ y x) =
        (n.factorial : ℝ) * ∑ k ∈ Finset.range (n + 1), c k * (∫ x in Set.Ioi (0 : ℝ),
          (genLaguerre β k).eval x * bivariateGammaCondPDF β ρ y x) := by
      rw [show (fun x : ℝ ↦ x ^ n * bivariateGammaCondPDF β ρ y x) = fun x : ℝ ↦
          ∑ k ∈ Finset.range (n + 1), ((n.factorial : ℝ) * c k) * ((genLaguerre β k).eval x *
            bivariateGammaCondPDF β ρ y x) from funext fun x ↦ by
          rw [pow_eq_sum_genLaguerre x n fun k _ ↦ ascPoch_ne hβ k, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [c]; ring,
        integral_finsetSum _ fun k _ ↦
          (integrableOn_Ioi_genLaguerre_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy k).const_mul _,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring
    rw [setIntegral_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy n, gammaCondMoment_def]
      at hint
    have hsum := mul_left_cancel₀ (cast_fact_ne_zero n) hint
    have hlhs : (∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
          (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) * ρ ^ k *
          (genLaguerre β k).eval y) = (∑ k ∈ Finset.range n, c k * (ρ ^ k *
          (genLaguerre β k).eval y)) + c n * (ρ ^ n * (genLaguerre β n).eval y) := by
      rw [Finset.sum_range_succ]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by dsimp only [c]; ring)
        (by dsimp only [c]; ring)
    have hrhs : (∑ k ∈ Finset.range (n + 1), c k * (∫ x in Set.Ioi (0 : ℝ),
          (genLaguerre β k).eval x * bivariateGammaCondPDF β ρ y x)) =
        (∑ k ∈ Finset.range n, c k * (ρ ^ k * (genLaguerre β k).eval y)) +
          c n * (∫ x in Set.Ioi (0 : ℝ),
            (genLaguerre β n).eval x * bivariateGammaCondPDF β ρ y x) := by
      rw [Finset.sum_range_succ]
      exact congrArg (· + _) (Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)])
    rw [hlhs, hrhs] at hsum
    have hcn : c n = (-1 : ℝ) ^ n := by
      dsimp only [c]; rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
        div_self (ascPoch_ne hβ n), mul_one]
    exact (mul_left_cancel₀ (by rw [hcn]; exact pow_ne_zero n (by norm_num))
      (add_left_cancel hsum)).symm

/-- **Conditional orthonormal Laguerre expectation `E[lₙ(X | β) | Y = y] = ρⁿ lₙ(y | β)`
(line 847).** -/
theorem setIntegral_Ioi_normGenLaguerre_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hy : 0 < y) (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), normGenLaguerre β n x * bivariateGammaCondPDF β ρ y x) =
      ρ ^ n * normGenLaguerre β n y := by
  simp_rw [normGenLaguerre_def, mul_assoc]
  rw [integral_const_mul, setIntegral_Ioi_genLaguerre_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy n]
  ring

/-- Conditional difference moment `E[(X - Y)^n | Y = y]` (line 866). -/
def gammaCondDiffMoment (β ρ y : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * gammaCondMoment β ρ y j * y ^ (n - j)

/-- Definitional expansion of `gammaCondDiffMoment`. -/
theorem gammaCondDiffMoment_def (β ρ y : ℝ) (n : ℕ) :
    gammaCondDiffMoment β ρ y n =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * gammaCondMoment β ρ y j * y ^ (n - j) := by
  rfl

/-- **Simplified double-sum form of `E[(X - Y)^n | Y = y]` (lines 881–882).** -/
theorem gammaCondDiffMoment_eq {β : ℝ} (hβ : 0 < β) (ρ y : ℝ) (n : ℕ) :
    gammaCondDiffMoment β ρ y n =
      ∑ s ∈ Finset.range (n + 1), (n.choose s : ℝ) * y ^ (n - s) * (1 - ρ) ^ s *
        ∑ m ∈ Finset.range (n - s + 1), (-1 : ℝ) ^ (n - m - s) * ((n - s).choose m : ℝ) *
          ρ ^ m * (ascPochhammer ℝ s).eval (β + m) := by
  rw [gammaCondDiffMoment_def]; simp_rw [gammaCondMoment_eq_sum hβ ρ y, Finset.mul_sum,
    Finset.sum_mul]
  rw [sum_range_sum_range_swap_real, sum_range_sum_range_sub_comm]
  refine Finset.sum_congr rfl fun s hs ↦ Finset.sum_congr rfl fun m hm ↦ ?_
  have hsn : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hmsn : m ≤ n - s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpoch : (ascPochhammer ℝ (m + s)).eval β / (ascPochhammer ℝ m).eval β =
      (ascPochhammer ℝ s).eval (β + m) := by
    rw [ascPochhammer_eval_add_right, mul_div_cancel_left₀ _ (ascPoch_ne hβ m)]
  have hch : (n.choose (m + s) : ℝ) * ((m + s).choose m : ℝ) =
      (n.choose s : ℝ) * ((n - s).choose m : ℝ) := by
    have hnat : n.choose (m + s) * (m + s).choose m = n.choose s * (n - s).choose m := by
      rw [Nat.choose_symm_add]
      have h2 := Nat.choose_mul (n := n) (k := m + s) (s := s) (by omega)
      rwa [Nat.add_sub_cancel_right] at h2
    exact_mod_cast hnat
  have hypow : y ^ m * y ^ (n - m - s) = y ^ (n - s) := by
    rw [← pow_add, show m + (n - m - s) = n - s by omega]
  rw [show n - (m + s) = n - m - s by omega, Nat.add_sub_cancel_left, hpoch, mul_pow, ← hypow,
    show (-1 : ℝ) ^ (n - m - s) * (n.choose (m + s) : ℝ) * (((m + s).choose m : ℝ) *
      (ascPochhammer ℝ s).eval (β + m) * (ρ ^ m * y ^ m) * (1 - ρ) ^ s) * y ^ (n - m - s) =
      ((n.choose (m + s) : ℝ) * ((m + s).choose m : ℝ)) * (y ^ m * y ^ (n - m - s)) *
      (1 - ρ) ^ s * ((-1 : ℝ) ^ (n - m - s) * ρ ^ m * (ascPochhammer ℝ s).eval (β + m)) by ring,
    hch]; ring

/-- **Conditional difference moment `E[(X - Y)^n | Y = y]` via `bivariateGammaCondPDF`
(line 866).** -/
theorem setIntegral_Ioi_sub_pow_mul_bivariateGammaCondPDF {β ρ y : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hy : 0 < y) (n : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), (x - y) ^ n * bivariateGammaCondPDF β ρ y x) =
      gammaCondDiffMoment β ρ y n := by
  rw [show (fun x : ℝ ↦ (x - y) ^ n * bivariateGammaCondPDF β ρ y x) = fun x : ℝ ↦
      ∑ j ∈ Finset.range (n + 1), ((-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * y ^ (n - j)) *
        (x ^ j * bivariateGammaCondPDF β ρ y x) from funext fun x ↦ by
    rw [sub_eq_add_neg, add_pow x (-y) n, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show (-y : ℝ) = (-1 : ℝ) * y by ring, mul_pow]; ring,
    integral_finsetSum _ fun j _ ↦
      (integrableOn_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy j).const_mul _,
    gammaCondDiffMoment_def]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul, setIntegral_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy j]; ring

/-! ### 2. Bivariate Gamma cross-moments `\label{ExpH}` -/

/-- **Integrability of mixed monomials `p.1 ^ m * p.2 ^ k` under `bivariateGammaMeasure β ρ`.** -/
theorem integrable_pow_mul_pow_bivariateGammaMeasure {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (m k : ℕ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ m * p.2 ^ k) (bivariateGammaMeasure β ρ) := by
  have hexp := (integrable_exp_mul_add_bivariateGammaMeasure hβ hρ0 hρ1 (t := 1 / 4)
    (by norm_num)).const_mul (((m + k).factorial : ℝ) * (4 : ℝ) ^ (m + k))
  refine hexp.mono' ((measurable_fst.pow_const m).mul
    (measurable_snd.pow_const k)).aestronglyMeasurable ?_
  filter_upwards [ae_pos_bivariateGammaMeasure β ρ] with p hp
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.1.le m) (pow_nonneg hp.2.le k))]
  have hmul : p.1 ^ m * p.2 ^ k ≤ (p.1 + p.2) ^ (m + k) := by
    rw [pow_add]; exact mul_le_mul (pow_le_pow_left₀ hp.1.le (by linarith [hp.2]) m)
      (pow_le_pow_left₀ hp.2.le (by linarith [hp.1]) k) (pow_nonneg hp.2.le k)
      (pow_nonneg (by linarith [hp.1, hp.2]) m)
  have hexp_le := Real.pow_div_factorial_le_exp ((1 / 4 : ℝ) * (p.1 + p.2))
    (by linarith [hp.1, hp.2]) (m + k)
  rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (m + k)))] at hexp_le
  calc p.1 ^ m * p.2 ^ k ≤ (p.1 + p.2) ^ (m + k) := hmul
    _ = (4 : ℝ) ^ (m + k) * ((1 / 4 : ℝ) ^ (m + k) * (p.1 + p.2) ^ (m + k)) := by
        rw [← mul_pow, ← mul_pow, show (4 : ℝ) * (1 / 4 * (p.1 + p.2)) = p.1 + p.2 by ring]
    _ ≤ ((m + k).factorial : ℝ) * (4 : ℝ) ^ (m + k) * Real.exp ((1 / 4 : ℝ) * (p.1 + p.2)) := by
        have h := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ (m + k))
        linarith

private lemma ae_pos_gammaMeasure_one {β : ℝ} : ∀ᵐ y ∂(gammaMeasure β 1), 0 < y := by
  have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (gammaPDFReal β 1 x)) :=
    ENNReal.measurable_ofReal.comp (ProbabilityTheory.measurable_gammaPDFReal β 1)
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal, ae_withDensity_iff hmeas]
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy0 hy_pos
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [gammaPDFReal, not_le.mpr h] at hy_pos
  · exact (hy0 rfl).elim
  · exact h

private lemma integral_bivariateGammaMeasure_eq_integral_gammaMeasure_one {β ρ : ℝ} (hβ : 0 < β)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {F : ℝ × ℝ → ℝ}
    (hF_int : Integrable F (bivariateGammaMeasure β ρ)) :
    ∫ p, F p ∂(bivariateGammaMeasure β ρ) =
      ∫ y, (∫ x in Ioi (0 : ℝ), F (x, y) * bivariateGammaCondPDF β ρ y x) ∂(gammaMeasure β 1) := by
  have hmeas_pdf : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bivariateGammaPDF β ρ p.1 p.2)) :=
    ENNReal.measurable_ofReal.comp (measurable_bivariateGammaPDF β ρ)
  have hF_int' : Integrable (fun p : ℝ × ℝ ↦ bivariateGammaPDF β ρ p.1 p.2 * F p) := by
    rw [bivariateGammaMeasure_def, integrable_withDensity_iff hmeas_pdf
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hF_int
    simp only [ENNReal.toReal_ofReal (bivariateGammaPDF_nonneg hβ hρ0 hρ1 _ _)] at hF_int
    simpa only [mul_comm (F _)] using hF_int
  rw [integral_bivariateGammaMeasure_eq hβ hρ0 hρ1, Measure.volume_eq_prod,
    integral_prod_symm _ hF_int', TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    TauCeti.Probability.integral_withDensity_ofReal
      (ProbabilityTheory.measurable_gammaPDFReal β 1).aemeasurable
      (Filter.Eventually.of_forall (gammaPDFReal_nonneg hβ zero_lt_one))]
  refine integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with y hy0
  rcases lt_trichotomy y 0 with hyneg | rfl | hypos
  · simp [bivariateGammaPDF_of_not_pos β ρ (fun h ↦ not_lt_of_gt hyneg h.2),
      show gammaPDFReal β 1 y = 0 by simp [gammaPDFReal, not_le.mpr hyneg]]
  · exact (hy0 rfl).elim
  · rw [smul_eq_mul, ← integral_const_mul, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      fun x hx ↦ by rw [bivariateGammaPDF_of_not_pos β ρ (fun h ↦ hx (mem_Ioi.mpr h.1)), zero_mul]]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    have hgf_ne : gammaPDFReal β 1 y ≠ 0 := by
      rw [gammaPDFReal_one_of_pos β hypos]; have hG := Real.Gamma_pos_of_pos hβ; positivity
    rw [bivariateGammaCondPDF_def]; field_simp

private lemma gammaCondMoment_eq_sum_gammaMomentLaguerre {β : ℝ} (hβ : 0 < β) (ρ y : ℝ)
    (m : ℕ) :
    gammaCondMoment β ρ y m =
      ∑ j ∈ Finset.range (m + 1), ρ ^ j * gammaMomentLaguerre β m j * normGenLaguerre β j y := by
  rw [gammaCondMoment_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hPj_pos := ascPochhammer_eval_pos_of_pos hβ j
  set sq := Real.sqrt ((j.factorial : ℝ) / (ascPochhammer ℝ j).eval β)
  have hsq : sq * sq = (j.factorial : ℝ) / (ascPochhammer ℝ j).eval β :=
    Real.mul_self_sqrt (by positivity)
  have h1 := hPj_pos.ne'; have h2 := cast_fact_ne_zero (m - j)
  rw [gammaMomentLaguerre_eq hβ m j, normGenLaguerre_def]; symm
  calc ρ ^ j * ((-1 : ℝ) ^ j * (m.choose j : ℝ) * (ascPochhammer ℝ m).eval β * sq) *
        (sq * (genLaguerre β j).eval y)
      = ρ ^ j * (-1 : ℝ) ^ j * (m.choose j : ℝ) * (ascPochhammer ℝ m).eval β * (sq * sq) *
          (genLaguerre β j).eval y := by ring
    _ = _ := by rw [hsq, ← cast_choose_mul hjm]; field_simp

/-- **Bivariate Gamma cross-moments `\label{ExpH}` (lines 526, 538–539).** -/
theorem integral_pow_mul_pow_bivariateGammaMeasure {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (m k : ℕ) :
    ∫ p, p.1 ^ m * p.2 ^ k ∂(bivariateGammaMeasure β ρ) =
      ∑ j ∈ Finset.range (min m k + 1),
        ρ ^ j * gammaMomentLaguerre β m j * gammaMomentLaguerre β k j := by
  rw [integral_bivariateGammaMeasure_eq_integral_gammaMeasure_one hβ hρ0 hρ1
      (integrable_pow_mul_pow_bivariateGammaMeasure hβ hρ0 hρ1 m k)]
  have hae : (fun y : ℝ ↦ ∫ x in Ioi (0 : ℝ), (x ^ m * y ^ k) * bivariateGammaCondPDF β ρ y x) =ᵐ[
        gammaMeasure β 1] fun y : ℝ ↦ ∑ j ∈ Finset.range (m + 1),
        (ρ ^ j * gammaMomentLaguerre β m j) * (y ^ k * normGenLaguerre β j y) := by
    filter_upwards [ae_pos_gammaMeasure_one] with y hy
    rw [show (fun x : ℝ ↦ (x ^ m * y ^ k) * bivariateGammaCondPDF β ρ y x) =
        fun x : ℝ ↦ y ^ k * (x ^ m * bivariateGammaCondPDF β ρ y x) from funext fun x ↦ by ring,
      integral_const_mul, setIntegral_Ioi_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy m,
      gammaCondMoment_eq_sum_gammaMomentLaguerre hβ ρ y m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [integral_congr_ae hae, integral_finsetSum _ fun j _ ↦ by
      have hint_p := integrable_poly_eval_gammaMeasure_one hβ
        ((X : ℝ[X]) ^ k * (Real.sqrt ((j.factorial : ℝ) / (ascPochhammer ℝ j).eval β) •
          genLaguerre β j))
      refine (hint_p.const_mul (ρ ^ j * gammaMomentLaguerre β m j)).congr ?_
      filter_upwards with y
      simp only [eval_mul, eval_pow, eval_X, eval_smul, smul_eq_mul, normGenLaguerre_def]]
  rw [Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, ← gammaMomentLaguerre_def]]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
  rw [Finset.mem_range] at hj hnot
  rw [gammaMomentLaguerre_eq_zero_of_lt hβ (by omega : k < j), mul_zero]

/-! ### 3. Forward probabilistic derivations of rising-factorial identities -/

/-- **Direct series expansion of the Laguerre–Gamma cross-moment `H_{j, n}` (lines 798–803).** -/
theorem integral_pow_mul_genLaguerre_eq_sum {β : ℝ} (hβ : 0 < β) (j n : ℕ) :
    gammaMomentLaguerre β j n =
      Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / (k.factorial : ℝ) *
          ((ascPochhammer ℝ n).eval β * (ascPochhammer ℝ (k + j)).eval β /
            (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)) := by
  rw [gammaMomentLaguerre_def]
  have hrewrite : (fun x : ℝ ↦ x ^ j * normGenLaguerre β n x) = fun x : ℝ ↦
      Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * ((ascPochhammer ℝ n).eval β /
          (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β * (k.factorial : ℝ))) *
          x ^ (k + j) := funext fun x ↦ by
    rw [normGenLaguerre_def, genLaguerre_eval_eq_sum_ascPochhammer β n x fun k _ ↦ ascPoch_ne hβ k,
      ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_add]; ring
  rw [hrewrite, integral_const_mul, integral_finsetSum (Finset.range (n + 1)) fun k _ ↦
      (TauCeti.Probability.integrable_pow_gammaMeasure hβ zero_lt_one (k + j)).const_mul _]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_const_mul, integral_pow_gammaMeasure_one hβ (k + j)]; ring)

/-- **Alternating binomial–Pochhammer sum identity (`\label{Ex1}`, lines 794–807) proved via
Laguerre–Gamma cross-moments.** -/
theorem theorem1_iii_of_gamma {β : ℝ} (hβ : 0 < β) (j n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        ((ascPochhammer ℝ (k + j)).eval β / (ascPochhammer ℝ k).eval β) =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * (j.choose n : ℝ) *
        ((ascPochhammer ℝ j).eval β / (ascPochhammer ℝ n).eval β) := by
  have heq := (integral_pow_mul_genLaguerre_eq_sum hβ j n).symm.trans
    (gammaMomentLaguerre_eq hβ j n)
  have hPn_pos := ascPochhammer_eval_pos_of_pos hβ n
  have hsqrt_ne : Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (-1 : ℝ) ^ n * (j.choose n : ℝ) * (ascPochhammer ℝ j).eval β *
      Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) =
      Real.sqrt ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β) *
        ((-1 : ℝ) ^ n * (j.choose n : ℝ) * (ascPochhammer ℝ j).eval β) by ring] at heq
  have hmul := congrArg ((n.factorial : ℝ) / (ascPochhammer ℝ n).eval β * ·)
    (mul_left_cancel₀ hsqrt_ne heq)
  rw [Finset.mul_sum] at hmul
  rw [show (∑ k ∈ Finset.range (n + 1), (n.factorial : ℝ) / (ascPochhammer ℝ n).eval β *
        ((-1 : ℝ) ^ k / (k.factorial : ℝ) * ((ascPochhammer ℝ n).eval β *
          (ascPochhammer ℝ (k + j)).eval β /
          (((n - k).factorial : ℝ) * (ascPochhammer ℝ k).eval β)))) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) *
        ((ascPochhammer ℝ (k + j)).eval β / (ascPochhammer ℝ k).eval β) from
    Finset.sum_congr rfl fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 := ascPoch_ne hβ n; have h2 := ascPoch_ne hβ k
      have h3 := cast_fact_ne_zero k; have h4 := cast_fact_ne_zero (n - k)
      rw [← cast_choose_mul hkn]; field_simp] at hmul
  rw [hmul]; ring

private lemma cross_moment_sum_rewrite {β : ℝ} (hβ : 0 < β) (ρ : ℝ) (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) *
        ∑ k ∈ Finset.range (min m (n - m) + 1),
          ρ ^ k * gammaMomentLaguerre β m k * gammaMomentLaguerre β (n - m) k) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) *
        (ascPochhammer ℝ m).eval β * (ascPochhammer ℝ (n - m)).eval β *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((n - m).choose k : ℝ) *
          (ρ ^ k * (k.factorial : ℝ) / (ascPochhammer ℝ k).eval β) := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hinner_ext : (∑ k ∈ Finset.range (min m (n - m) + 1),
        ρ ^ k * gammaMomentLaguerre β m k * gammaMomentLaguerre β (n - m) k) =
      ∑ k ∈ Finset.range (m + 1),
        ρ ^ k * gammaMomentLaguerre β m k * gammaMomentLaguerre β (n - m) k := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
    rw [Finset.mem_range] at hk hnot
    rw [gammaMomentLaguerre_eq_zero_of_lt hβ (by omega : n - m < k)]; ring
  have hinner_val : (∑ k ∈ Finset.range (m + 1),
        ρ ^ k * gammaMomentLaguerre β m k * gammaMomentLaguerre β (n - m) k) =
      (ascPochhammer ℝ m).eval β * (ascPochhammer ℝ (n - m)).eval β *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((n - m).choose k : ℝ) *
          (ρ ^ k * (k.factorial : ℝ) / (ascPochhammer ℝ k).eval β) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hPk_pos := ascPochhammer_eval_pos_of_pos hβ k
    set sq := Real.sqrt ((k.factorial : ℝ) / (ascPochhammer ℝ k).eval β)
    have hsq : sq * sq = (k.factorial : ℝ) / (ascPochhammer ℝ k).eval β :=
      Real.mul_self_sqrt (by positivity)
    have hksign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by simp [← pow_add, ← two_mul, pow_mul]
    rw [gammaMomentLaguerre_eq hβ m k, gammaMomentLaguerre_eq hβ (n - m) k]
    calc ρ ^ k * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * (ascPochhammer ℝ m).eval β * sq) *
          ((-1 : ℝ) ^ k * ((n - m).choose k : ℝ) * (ascPochhammer ℝ (n - m)).eval β * sq)
        = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (sq * sq) * (ascPochhammer ℝ m).eval β *
            (ascPochhammer ℝ (n - m)).eval β * ((m.choose k : ℝ) * ((n - m).choose k : ℝ) *
            ρ ^ k) := by ring
      _ = _ := by rw [hksign, hsq]; ring
  rw [hinner_ext, hinner_val]; ring

/-- **Alternating binomial–Laguerre cross-moment identity (`\label{Ex2}`, lines 809–843)
proved by equating bivariate Gamma difference moments and Lancaster cross-moments.** -/
theorem theorem1_iv_of_gamma {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) *
        (ascPochhammer ℝ m).eval β * (ascPochhammer ℝ (n - m)).eval β *
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((n - m).choose k : ℝ) *
          (ρ ^ k * (k.factorial : ℝ) / (ascPochhammer ℝ k).eval β) =
      if Odd n then 0 else (n.factorial : ℝ) / ((n / 2).factorial : ℝ) *
        (ascPochhammer ℝ (n / 2)).eval β * (1 - ρ) ^ (n / 2) := by
  rw [← cross_moment_sum_rewrite hβ ρ n, ← gammaDiffMoment_def]
  have h1 : (∫ p, (p.2 - p.1) ^ n ∂(bivariateGammaMeasure β ρ)) =
      (-1 : ℝ) ^ n * ∫ p, (p.1 - p.2) ^ n ∂(bivariateGammaMeasure β ρ) := by
    rw [show (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ n) = fun p : ℝ × ℝ ↦ (-1 : ℝ) ^ n * (p.1 - p.2) ^ n
      from funext fun p ↦ by rw [show p.2 - p.1 = (-1 : ℝ) * (p.1 - p.2) by ring, mul_pow],
      integral_const_mul]
  have h2 : (∫ p, (p.2 - p.1) ^ n ∂(bivariateGammaMeasure β ρ)) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) *
        ∑ k ∈ Finset.range (min m (n - m) + 1),
          ρ ^ k * gammaMomentLaguerre β m k * gammaMomentLaguerre β (n - m) k := by
    rw [show (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ n) = fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ m * (n.choose m : ℝ)) * (p.1 ^ m * p.2 ^ (n - m)) from funext fun p ↦ by
      rw [sub_eq_add_neg, add_comm p.2 (-p.1), add_pow (-p.1) p.2 n]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show (-p.1 : ℝ) = (-1 : ℝ) * p.1 by ring, mul_pow]; ring,
      integral_finsetSum _ fun m _ ↦
        (integrable_pow_mul_pow_bivariateGammaMeasure hβ hρ0 hρ1 m (n - m)).const_mul _]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [integral_const_mul, integral_pow_mul_pow_bivariateGammaMeasure hβ hρ0 hρ1 m (n - m)]
  rw [← h2, h1, integral_sub_pow_bivariateGammaMeasure hβ hρ0 hρ1 n, gammaDiffMoment_def]
  split_ifs with hodd
  · ring
  · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow, one_mul]

private def gammaDiffPoly (β : ℝ) (n : ℕ) : ℝ[X] :=
  if Odd n then 0 else
    C ((n.factorial : ℝ) / ((n / 2).factorial : ℝ) * (ascPochhammer ℝ (n / 2)).eval β) *
      (1 - X) ^ (n / 2)

private lemma gammaDiffPoly_eval (β r : ℝ) (n : ℕ) :
    (gammaDiffPoly β n).eval r = gammaDiffMoment β r n := by
  dsimp only [gammaDiffPoly]; rw [gammaDiffMoment_def]; split_ifs <;> simp

private lemma eval_eq_of_Ioo_eq (P Q : ℝ[X]) (h : ∀ r ∈ Set.Ioo (0 : ℝ) 1, P.eval r = Q.eval r)
    (r : ℝ) : P.eval r = Q.eval r := by
  rw [Polynomial.eq_of_infinite_eval_eq P Q ((Set.Ioo_infinite zero_lt_one).mono fun x hx ↦ h x hx)]

/-- **Lancaster cross-moment evaluation of `\label{EXYG}` for all `ρ : ℝ` (lines 812–840).** -/
theorem gamma_cross_moment_sum_eq_diff_moment {β : ℝ} (hβ : 0 < β) (ρ : ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
        ∑ j ∈ Finset.range (min m (n - m) + 1),
          ρ ^ j * gammaMomentLaguerre β m j * gammaMomentLaguerre β (n - m) j =
      gammaDiffMoment β ρ n := by
  let P : ℝ[X] := ∑ m ∈ Finset.range (n + 1), C ((-1 : ℝ) ^ (n - m) * (n.choose m : ℝ)) *
    ∑ j ∈ Finset.range (min m (n - m) + 1),
      C (gammaMomentLaguerre β m j * gammaMomentLaguerre β (n - m) j) * X ^ j
  have hP : ∀ r : ℝ, P.eval r = ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
      ∑ j ∈ Finset.range (min m (n - m) + 1),
        r ^ j * gammaMomentLaguerre β m j * gammaMomentLaguerre β (n - m) j := fun r ↦ by
    simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [← hP ρ, ← gammaDiffPoly_eval β ρ n]
  refine eval_eq_of_Ioo_eq P (gammaDiffPoly β n) (fun r hr ↦ ?_) ρ
  rw [hP r, gammaDiffPoly_eval]
  have hsign : (∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
        ∑ j ∈ Finset.range (min m (n - m) + 1),
          r ^ j * gammaMomentLaguerre β m j * gammaMomentLaguerre β (n - m) j) =
      (-1 : ℝ) ^ n * ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ m * (n.choose m : ℝ) *
        ∑ j ∈ Finset.range (min m (n - m) + 1),
          r ^ j * gammaMomentLaguerre β m j * gammaMomentLaguerre β (n - m) j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [neg_one_sub_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; ring
  rw [hsign, cross_moment_sum_rewrite hβ r n, theorem1_iv_of_gamma hβ hr.1.le hr.2 n,
    gammaDiffMoment_def]
  split_ifs with hodd
  · ring
  · rw [(Nat.not_odd_iff_even.mp hodd).neg_one_pow, one_mul]

private lemma integral_gammaCondDiffMoment_eq_lhs {β : ℝ} (hβ : 0 < β) (ρ : ℝ) (n : ℕ) :
    ∫ y, gammaCondDiffMoment β ρ y n ∂(gammaMeasure β 1) =
      ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (1 - ρ) ^ j * ρ ^ (m - j) *
          (ascPochhammer ℝ (n - j)).eval β *
          (ascPochhammer ℝ j).eval (β + ((m - j : ℕ) : ℝ)) := by
  rw [show (fun y : ℝ ↦ gammaCondDiffMoment β ρ y n) = fun y : ℝ ↦
      ∑ s ∈ Finset.range (n + 1), ((n.choose s : ℝ) * (1 - ρ) ^ s *
        ∑ m ∈ Finset.range (n - s + 1), (-1 : ℝ) ^ (n - m - s) * ((n - s).choose m : ℝ) *
          ρ ^ m * (ascPochhammer ℝ s).eval (β + m)) * y ^ (n - s) from funext fun y ↦ by
      rw [gammaCondDiffMoment_eq hβ ρ y n]; exact Finset.sum_congr rfl fun s _ ↦ by ring,
    integral_finsetSum (Finset.range (n + 1)) fun s _ ↦
      (TauCeti.Probability.integrable_pow_gammaMeasure hβ zero_lt_one (n - s)).const_mul _]
  simp_rw [integral_const_mul, integral_pow_gammaMeasure_one hβ, Finset.mul_sum, Finset.sum_mul]
  rw [sum_range_sum_range_swap_sub]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hch_r : (n.choose s : ℝ) * ((n - s).choose (t - s) : ℝ) =
      (n.choose t : ℝ) * (t.choose s : ℝ) := by exact_mod_cast (Nat.choose_mul hst).symm
  rw [show n - (t - s) - s = n - t by omega]
  calc (n.choose s : ℝ) * (1 - ρ) ^ s * ((-1 : ℝ) ^ (n - t) * ((n - s).choose (t - s) : ℝ) *
          ρ ^ (t - s) * (ascPochhammer ℝ s).eval (β + ((t - s : ℕ) : ℝ))) *
          (ascPochhammer ℝ (n - s)).eval β
      = ((n.choose s : ℝ) * ((n - s).choose (t - s) : ℝ)) * (-1 : ℝ) ^ (n - t) * (1 - ρ) ^ s *
          ρ ^ (t - s) * (ascPochhammer ℝ (n - s)).eval β *
          (ascPochhammer ℝ s).eval (β + ((t - s : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hch_r]; ring

/-- **Double alternating binomial–Pochhammer identity (`\label{Ex3}`, lines 845–904) proved by
integrating conditional bivariate Gamma difference moments.** -/
theorem theorem1_v_of_gamma {β ρ : ℝ} (hβ : 0 < β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
        ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (1 - ρ) ^ j * ρ ^ (m - j) *
          (ascPochhammer ℝ (n - j)).eval β *
          (ascPochhammer ℝ j).eval (β + ((m - j : ℕ) : ℝ)) =
      if Odd n then 0 else (n.factorial : ℝ) / ((n / 2).factorial : ℝ) *
        (ascPochhammer ℝ (n / 2)).eval β * (1 - ρ) ^ (n / 2) := by
  have hint_sub : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ n) (bivariateGammaMeasure β ρ) := by
    rw [show (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ n) = fun p : ℝ × ℝ ↦ ∑ m ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ (n - m) * (n.choose m : ℝ)) * (p.1 ^ m * p.2 ^ (n - m)) from funext fun p ↦ by
      rw [sub_eq_add_neg, add_pow p.1 (-p.2) n]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show (-p.2 : ℝ) = (-1 : ℝ) * p.2 by ring, mul_pow]; ring]
    exact integrable_finsetSum _ fun m _ ↦
      (integrable_pow_mul_pow_bivariateGammaMeasure hβ hρ0 hρ1 m (n - m)).const_mul _
  have hfub := integral_bivariateGammaMeasure_eq_integral_gammaMeasure_one hβ hρ0 hρ1 hint_sub
  have hae : (fun y : ℝ ↦ ∫ x in Ioi (0 : ℝ), (x - y) ^ n * bivariateGammaCondPDF β ρ y x) =ᵐ[
        gammaMeasure β 1] fun y : ℝ ↦ gammaCondDiffMoment β ρ y n := by
    filter_upwards [ae_pos_gammaMeasure_one] with y hy
    exact setIntegral_Ioi_sub_pow_mul_bivariateGammaCondPDF hβ hρ0 hρ1 hy n
  rw [integral_sub_pow_bivariateGammaMeasure hβ hρ0 hρ1 n, integral_congr_ae hae,
    integral_gammaCondDiffMoment_eq_lhs hβ ρ n] at hfub
  rw [← hfub, gammaDiffMoment_def]

/-- **Section 3.2 second proof of `\label{EXYG}` via conditional moments (lines 885–904).** -/
theorem integral_gammaCondDiffMoment_gammaMeasure_one {β : ℝ} (hβ : 0 < β) (ρ : ℝ) (n : ℕ) :
    ∫ y, gammaCondDiffMoment β ρ y n ∂(gammaMeasure β 1) = gammaDiffMoment β ρ n := by
  let P : ℝ[X] := ∑ m ∈ Finset.range (n + 1), C ((-1 : ℝ) ^ (n - m) * (n.choose m : ℝ)) *
    ∑ j ∈ Finset.range (m + 1), C ((m.choose j : ℝ) * (ascPochhammer ℝ (n - j)).eval β *
      (ascPochhammer ℝ j).eval (β + ((m - j : ℕ) : ℝ))) * (1 - X) ^ j * X ^ (m - j)
  have hP : ∀ r : ℝ, P.eval r = ∑ m ∈ Finset.range (n + 1), (-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (1 - r) ^ j * r ^ (m - j) *
        (ascPochhammer ℝ (n - j)).eval β * (ascPochhammer ℝ j).eval (β + ((m - j : ℕ) : ℝ)) := by
    intro r; simp only [P, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    exact Finset.sum_congr rfl fun m _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  rw [integral_gammaCondDiffMoment_eq_lhs hβ ρ n, ← hP ρ, ← gammaDiffPoly_eval β ρ n]
  refine eval_eq_of_Ioo_eq P (gammaDiffPoly β n) (fun r hr ↦ ?_) ρ
  rw [hP r, gammaDiffPoly_eval, gammaDiffMoment_def]
  exact theorem1_v_of_gamma hβ hr.1.le hr.2 n

end Papers.arxiv_2206_02201
