module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v1),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09112.TrapezoidDefs

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Papers.arxiv_2212_09112.DualLemma
import Papers.arxiv_2212_09112.MainLemma

/-!
# Trapezoidal Selberg Integral Recurrence, Top-Row Identities, and Necessary Convergence

Formalizes the Remark following Theorem 2, Eq.,
Lemma `\label{l:H}` on the auxiliary integrals $H_n^{m, k}$, and the necessity of
`\label{eq:nec}` from Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral
and its extensions* (`arXiv:2212.09112v1`).

## Main declarations

- `trapezoid_topRow_combine_eq`, `neretinTrapezoidIntegrand_topRow_combine`: Remark after Theorem 2.
- `aux_topRow_cancel_eq`, `aux_topRow_cancel_eq_sub`, `neretinAuxIntegrand_two_rows`,
  `neretinAuxIntegrand_splitTop_eq`: Eq. and top-row splitting.
- `lintegral_norm_neretinAuxIntegrand_step`, `integrable_neretinAuxIntegrand_step_iff`,
  `integrable_neretinAuxIntegrand_of_aux_one`, `integrable_neretinTrapezoidIntegrand_of_aux_one`,
  `neretinAuxIntegral_step`, `neretinAuxIntegral_pred_self`, `neretinAuxGammaProd_ne_zero`,
  `neretinAuxIntegral_one_eq_trapezoid`: Lemma `\label{l:H}` recurrence and integrability transfer.
- `isNeretinTrapezoidNecConv_of_integrable`,
  `not_integrable_neretinTrapezoidIntegrand_nonpos_sigma_witness`,
  `not_integrable_neretinTrapezoidIntegrand_sum_ge_one_witness`: necessity of `\label{eq:nec}`.

## Source correspondence

- Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v1`: Theorem 2, Remark
  following Theorem 2, Eq., Eq., and Lemma `\label{l:H}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal Real

/-! ### Private helpers -/

private lemma prod_erase_swap {m : ℕ} {R : Type*} [CommMonoid R] (f : Fin m → Fin m → R) :
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, f β α) =
      ∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, f α β := by
  rw [Finset.prod_sigma' Finset.univ (fun α ↦ Finset.univ.erase α) (fun α β ↦ f β α),
    Finset.prod_sigma' Finset.univ (fun α ↦ Finset.univ.erase α) f]
  exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩)
    (fun _ hp ↦ by simpa [Finset.mem_sigma, ne_comm] using hp)
    (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
    (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma, ne_comm] using hq, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_univ_erase_eq_prod_Ioi {m : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin m → Fin m → R) :
    (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f j i := by
  have huniv : ∀ i : Fin m, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin m, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hswap : (∏ i : Fin m, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ j : Fin m, ∏ i ∈ Finset.Ioi j, f i j := by
    rw [Finset.prod_sigma' Finset.univ Finset.Iio f,
      Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j ↦ f j i)]
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [show (∏ i : Fin m, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin m, ∏ j ∈ Finset.Iio i, f i j) * ∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j by
    simp_rw [huniv, Finset.prod_union (hdisj _), Finset.prod_mul_distrib], hswap, mul_comm]

private lemma prod_fin_split_head {a b : ℕ} {R : Type*} [CommMonoid R] (h : b + 1 = a)
    (f : Fin a → R) :
    (∏ j : Fin a, f j) =
      f ⟨0, by omega⟩ * ∏ j' : Fin b, f ⟨j'.1 + 1, by have := j'.isLt; omega⟩ := by
  rw [← Equiv.prod_comp (finCongr h), Fin.prod_univ_succ]; rfl

private lemma prod_fin_split_last {a b : ℕ} {R : Type*} [CommMonoid R] (h : b + 1 = a)
    (f : Fin a → R) :
    (∏ j : Fin a, f j) =
      (∏ j' : Fin b, f ⟨j'.1, by have := j'.isLt; omega⟩) * f ⟨b, by omega⟩ := by
  rw [← Equiv.prod_comp (finCongr h), Fin.prod_univ_castSucc]; rfl

private lemma prod_erase_finCongr {a b : ℕ} {R : Type*} [CommMonoid R] (h : a = b)
    (α : Fin a) (f : Fin b → R) :
    (∏ β ∈ Finset.univ.erase α, f (finCongr h β)) =
      ∏ β ∈ Finset.univ.erase (finCongr h α), f β :=
  Finset.prod_bij (fun β _ ↦ finCongr h β)
    (fun _ hβ ↦ Finset.mem_erase.mpr
      ⟨(finCongr h).injective.ne (Finset.ne_of_mem_erase hβ), Finset.mem_univ _⟩)
    (fun _ _ _ _ heq ↦ (finCongr h).injective heq)
    (fun γ hγ ↦ ⟨(finCongr h).symm γ, Finset.mem_erase.mpr
      ⟨(finCongr h).symm.injective.ne (by simpa using Finset.ne_of_mem_erase hγ),
        Finset.mem_univ _⟩, (finCongr h).apply_symm_apply γ⟩) (fun _ _ ↦ rfl)

private lemma prod_Ioi_finCongr {a b : ℕ} {R : Type*} [CommMonoid R] (h : a = b)
    (p : Fin a) (f : Fin b → R) :
    (∏ q ∈ Finset.Ioi p, f (finCongr h q)) = ∏ q ∈ Finset.Ioi (finCongr h p), f q :=
  Finset.prod_bij (fun q _ ↦ finCongr h q)
    (fun _ hq ↦ by rw [Finset.mem_Ioi] at hq ⊢; exact Fin.lt_def.mpr (Fin.lt_def.mp hq))
    (fun _ _ _ _ heq ↦ (finCongr h).injective heq)
    (fun r hr ↦ ⟨(finCongr h).symm r, by
      rw [Finset.mem_Ioi] at hr ⊢; exact Fin.lt_def.mpr (Fin.lt_def.mp hr),
      (finCongr h).apply_symm_apply r⟩) (fun _ _ ↦ rfl)

private lemma fin_row_congr {m d : ℕ} (Z : (j : Fin d) → Fin (m + j.1) → ℂ)
    {a b : Fin d} (hab : a = b) (q : Fin (m + a.1)) :
    Z a q = Z b (Fin.cast (by rw [hab]) q) := by subst hab; rfl

private lemma fieldPow_sub_comm_unit (a b : ℂ) :
    fieldPow (b - a) FieldExponent.unit = fieldPow (a - b) FieldExponent.unit := by
  rw [← neg_sub a b, fieldPow_neg_left, FieldExponent.unit_diff, zpow_zero, one_mul]

private lemma fieldPow_sub_comm_half (a b : ℂ) :
    fieldPow (b - a) FieldExponent.half = fieldPow (a - b) FieldExponent.half := by
  rw [← neg_sub a b, fieldPow_neg_left, FieldExponent.half_diff, zpow_zero, one_mul]

private lemma ae_trapezoid_row_generic (m n : ℕ) (j : Fin (n + 1 - m)) :
    ∀ᵐ Z : NeretinTrapezoidSpace m n,
      Function.Injective (Z j) ∧ (∀ α : Fin (m + j.1), Z j α ≠ 0) ∧
        (∀ α : Fin (m + j.1), Z j α ≠ 1) := by
  have hqmp : QuasiMeasurePreserving (Function.eval j)
      (volume : Measure (NeretinTrapezoidSpace m n)) (volume : Measure (Fin (m + j.1) → ℂ)) := by
    rw [volume_pi]
    exact Measure.quasiMeasurePreserving_eval
      (fun i : Fin (n + 1 - m) ↦ (volume : Measure (Fin (m + i.1) → ℂ))) j
  exact hqmp.ae (ae_injective_ne_zero_ne_one (m + j.1))

private lemma ofComplex_floor_nsmul_eq (k : ℕ) (α : FieldExponent) :
    k • FieldExponent.ofComplex α.floor = FieldExponent.ofComplex (((k • α).floor : ℝ) : ℂ) := by
  ext <;> simp [FieldExponent.floor_nsmul]

private lemma gammaC_dual_step_real_pos {k : ℕ} {ν : FieldExponent}
    (hν : IsNeretinDualLemmaConv k ν) :
    let c : ℂ := (k.factorial : ℂ) * (π : ℂ) ^ k *
      (gammaC (FieldExponent.ofComplex ν.floor) ^ (k + 1) /
        gammaC ((k + 1) • FieldExponent.ofComplex ν.floor))
    0 < c.re ∧ c.im = 0 ∧
      c.re = (k.factorial : ℝ) * π ^ k *
        (gammaC (FieldExponent.ofComplex (ν.floor : ℂ)) ^ (k + 1) /
          gammaC (FieldExponent.ofComplex (((k + 1) • ν).floor : ℂ))).re := by
  intro c
  have hν0 : 0 < ν.floor := hν.1
  have hνk1 : ((k + 1) • ν).floor < 1 := hν.2
  have hνk0 : 0 < ((k + 1) • ν).floor := by rw [FieldExponent.floor_nsmul]; positivity
  have hν1 : ν.floor < 1 := by
    rw [FieldExponent.floor_nsmul, Nat.cast_succ] at hνk1
    linarith [le_mul_of_one_le_left hν0.le (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      (1 : ℝ) ≤ (k : ℝ) + 1)]
  obtain ⟨ha_re, ha_im⟩ := gammaC_ofComplex_real_pos hν0 hν1
  obtain ⟨hb_re, hb_im⟩ := gammaC_ofComplex_real_pos hνk0 hνk1
  let a : ℝ := (gammaC (FieldExponent.ofComplex (ν.floor : ℂ))).re
  let b : ℝ := (gammaC (FieldExponent.ofComplex (((k + 1) • ν).floor : ℂ))).re
  have hratio : gammaC (FieldExponent.ofComplex (ν.floor : ℂ)) ^ (k + 1) /
      gammaC (FieldExponent.ofComplex (((k + 1) • ν).floor : ℂ)) = ((a ^ (k + 1) / b : ℝ) : ℂ) := by
    rw [show gammaC (FieldExponent.ofComplex (ν.floor : ℂ)) = (a : ℂ) from Complex.ext rfl ha_im,
      show gammaC (FieldExponent.ofComplex (((k + 1) • ν).floor : ℂ)) = (b : ℂ) from
        Complex.ext rfl hb_im, ← ofReal_pow, ← ofReal_div]
  have hc_eq : c = (((k.factorial : ℝ) * π ^ k * (a ^ (k + 1) / b) : ℝ) : ℂ) := by
    dsimp only [c]; rw [ofComplex_floor_nsmul_eq, hratio]; push_cast; rfl
  rw [hc_eq, hratio, ofReal_re, ofReal_im]
  exact ⟨mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (pow_pos Real.pi_pos k))
    (div_pos (pow_pos ha_re (k + 1)) hb_re), rfl, rfl⟩

/-! ### 1. Remark after Theorem 2 (`main.tex` lines 617–619) -/

/-- Algebraic combination identity for the Remark following Theorem 2 (`main.tex` lines 617–619):
for an injective top row `z : Fin m → ℂ`, uniting the top-row product
`∏ α, ∏ β ≠ α, fieldPow (z β - z α) (ν - half)` with the `j = m` denominator
`∏ α, ∏ β ≠ α, fieldPow (z α - z β) (θ₀ α - unit)` yields
`∏ α, ∏ β ≠ α, fieldPow (z α - z β) (ν + half - θ₀ α)`. -/
theorem trapezoid_topRow_combine_eq {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (ν : FieldExponent) (θ₀ : Fin m → FieldExponent) :
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (ν - FieldExponent.half)) /
        (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z α - z β) (θ₀ α - FieldExponent.unit)) =
      ∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
        fieldPow (z α - z β) (ν + FieldExponent.half - θ₀ α) := by
  have hden : (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
      fieldPow (z α - z β) (θ₀ α - FieldExponent.unit)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun β hβ ↦
      fieldPow_ne_zero (sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hβ).symm)) _
  rw [prod_erase_swap (fun α β ↦ fieldPow (z α - z β) (ν - FieldExponent.half)),
    div_eq_iff hden, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by
      rw [← fieldPow_add]; congr 1; rw [← FieldExponent.half_add_half]; abel

/-- Full integrand form of the Remark after Theorem 2 (`main.tex` lines 617–619): when
`1 ≤ m < n` and the top row `Z ⟨0, _⟩` is injective, uniting the `ν - half` top-row factor of
`neretinTrapezoidIntegrand` with the `j = m` (`j = 0`) denominator replaces both by
`∏ α, ∏ β ≠ α, fieldPow (Z 0 α - Z 0 β) (ν + half - θ 0 α)`. -/
theorem neretinTrapezoidIntegrand_topRow_combine {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    {Z : NeretinTrapezoidSpace m n} (hz : Function.Injective (Z ⟨0, by omega⟩)) :
    neretinTrapezoidIntegrand m n σ τ ν θ Z =
      (∏ j : Fin (n - m), ∏ α : Fin (m + j.1),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
            σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
        fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
            τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)) *
      (∏ p : Fin (m + (n - m)),
        fieldPow (Z ⟨n - m, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - m, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
      (∏ α : Fin (m + 0), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨0, by omega⟩ α - Z ⟨0, by omega⟩ β)
          (ν + FieldExponent.half - θ ⟨0, by omega⟩ α)) *
      ((∏ α : Fin (m + 0), ∏ p : Fin (m + 1),
          fieldPow (Z ⟨0, by omega⟩ α - Z ⟨1, by omega⟩ p)
            (θ ⟨0, by omega⟩ α - FieldExponent.unit)) *
        ∏ j' : Fin (n - (m + 1)),
          (∏ α : Fin (m + (j'.1 + 1)), ∏ p : Fin (m + (j'.1 + 2)),
            fieldPow (Z ⟨j'.1 + 1, by have hj := j'.isLt; omega⟩ α -
              Z ⟨j'.1 + 2, by have hj := j'.isLt; omega⟩ p)
              (θ ⟨j'.1 + 1, by have hj := j'.isLt; omega⟩ α - FieldExponent.unit)) /
          (∏ α : Fin (m + (j'.1 + 1)), ∏ β ∈ Finset.univ.erase α,
            fieldPow (Z ⟨j'.1 + 1, by have hj := j'.isLt; omega⟩ α -
              Z ⟨j'.1 + 1, by have hj := j'.isLt; omega⟩ β)
              (θ ⟨j'.1 + 1, by have hj := j'.isLt; omega⟩ α - FieldExponent.unit))) *
      (∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n - m, by omega⟩ p - Z ⟨n - m, by omega⟩ q) FieldExponent.unit) := by
  rw [neretinTrapezoidIntegrand_def hm hmn.le,
    prod_fin_split_head (show n - (m + 1) + 1 = n - m by omega) (fun j ↦
      (∏ α : Fin (m + j.1), ∏ p : Fin (m + (j.1 + 1)),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
      (∏ α : Fin (m + j.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit))),
    ← trapezoid_topRow_combine_eq hz ν (θ ⟨0, by omega⟩)]; ring

/-! ### 2. Eq. and top-row splitting (`main.tex` lines 1150–1165) -/

/-- Top-row cancellation identity underlying Eq.: for injective
`z : Fin k → ℂ`, dividing `∏ α, ∏ β ≠ α, fieldPow (z β - z α) (ν - half)` by
`∏ α, ∏ β ≠ α, fieldPow (z α - z β) (ν - unit)` yields
`∏ α, ∏ β ∈ Ioi α, fieldPow (z β - z α) unit`. -/
theorem aux_topRow_cancel_eq {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z)
    (ν : FieldExponent) :
    (∏ α : Fin k, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (ν - FieldExponent.half)) /
        (∏ α : Fin k, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z α - z β) (ν - FieldExponent.unit)) =
      ∏ α : Fin k, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit := by
  rw [trapezoid_topRow_combine_eq hz ν (fun _ ↦ ν)]
  simp_rw [show ν + FieldExponent.half - ν = FieldExponent.half by abel]
  rw [prod_univ_erase_eq_prod_Ioi (fun α β ↦ fieldPow (z α - z β) FieldExponent.half),
    show (∏ α : Fin k, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) FieldExponent.half) =
      ∏ α : Fin k, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.half from
      Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ fieldPow_sub_comm_half _ _,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [← fieldPow_add, FieldExponent.half_add_half]

/-- Symmetric `z α - z β` form of `aux_topRow_cancel_eq`, matching Eq. (`\label{eq:two-rows}`,
`main.tex` line 1155) verbatim. -/
theorem aux_topRow_cancel_eq_sub {k : ℕ} {z : Fin k → ℂ} (hz : Function.Injective z)
    (ν : FieldExponent) :
    (∏ α : Fin k, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (ν - FieldExponent.half)) /
        (∏ α : Fin k, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z α - z β) (ν - FieldExponent.unit)) =
      ∏ α : Fin k, ∏ β ∈ Finset.Ioi α, fieldPow (z α - z β) FieldExponent.unit := by
  rw [aux_topRow_cancel_eq hz ν]
  exact Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun β _ ↦
    fieldPow_sub_comm_unit (z α) (z β)

/-- Eq. (`\label{eq:two-rows}`, `main.tex` lines 1150–1165): for `1 ≤ k < m ≤ n` and injective top
row `Z ⟨0, _⟩`, cancelling the `j = k` (`r = 0`) denominator against the `ν - half` top-row
product rewrites the first two rows of `neretinAuxIntegrand m n k σ τ ν θ Z`. -/
theorem neretinAuxIntegrand_two_rows {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    {Z : NeretinTrapezoidSpace k n} (hz : Function.Injective (Z ⟨0, by omega⟩)) :
    neretinAuxIntegrand m n k σ τ ν θ Z =
      ((∏ α : Fin (k + 0), ∏ p : Fin (k + 1),
          fieldPow (Z ⟨0, by omega⟩ α - Z ⟨1, by omega⟩ p) (ν - FieldExponent.unit)) *
        (∏ α : Fin (k + 0), ∏ β ∈ Finset.Ioi α,
          fieldPow (Z ⟨0, by omega⟩ α - Z ⟨0, by omega⟩ β) FieldExponent.unit) *
        ∏ r' : Fin (m - (k + 1)),
          (∏ α : Fin (k + (r'.1 + 1)), ∏ p : Fin (k + (r'.1 + 2)),
            fieldPow (Z ⟨r'.1 + 1, by have hr := r'.isLt; omega⟩ α -
              Z ⟨r'.1 + 2, by have hr := r'.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
          (∏ α : Fin (k + (r'.1 + 1)), ∏ β ∈ Finset.univ.erase α,
            fieldPow (Z ⟨r'.1 + 1, by have hr := r'.isLt; omega⟩ α -
              Z ⟨r'.1 + 1, by have hr := r'.isLt; omega⟩ β) (ν - FieldExponent.unit))) *
      (∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
        fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
          (σ ⟨s.1, by have hs := s.isLt; omega⟩ -
            σ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) *
        fieldPow (1 - Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α))
          (τ ⟨s.1, by have hs := s.isLt; omega⟩ -
            τ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α)) *
      (∏ p : Fin (k + (n - k)),
        fieldPow (Z ⟨n - k, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - k, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
      (∏ s : Fin (n - m),
        (∏ α : Fin (m + s.1), ∏ p : Fin (k + (m - k + s.1 + 1)),
          fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
            Z ⟨m - k + s.1 + 1, by have hs := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) /
        (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
            Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
              (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) β))
            (θ s α - FieldExponent.unit))) *
      (∏ p : Fin (k + (n - k)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n - k, by omega⟩ p - Z ⟨n - k, by omega⟩ q) FieldExponent.unit) := by
  rw [neretinAuxIntegrand_def hk hkm.le hmn,
    prod_fin_split_head (show m - (k + 1) + 1 = m - k by omega) (fun r ↦
      (∏ α : Fin (k + r.1), ∏ p : Fin (k + (r.1 + 1)),
        fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
          Z ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
      (∏ α : Fin (k + r.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨r.1, by have hr := r.isLt; omega⟩ α -
          Z ⟨r.1, by have hr := r.isLt; omega⟩ β) (ν - FieldExponent.unit))),
    ← aux_topRow_cancel_eq_sub hz ν]
  ring

private noncomputable def auxSplitTail {m n k : ℕ} (hkm : k < m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z' : NeretinTrapezoidSpace (k + 1) n) : ℂ :=
  (∏ r : Fin (m - (k + 1)),
    (∏ α : Fin (k + 1 + r.1), ∏ p : Fin (k + 1 + (r.1 + 1)),
      fieldPow (Z' ⟨r.1, by have hr := r.isLt; omega⟩ α -
        Z' ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
    (∏ α : Fin (k + 1 + r.1), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z' ⟨r.1, by have hr := r.isLt; omega⟩ α -
        Z' ⟨r.1, by have hr := r.isLt; omega⟩ β) (ν - FieldExponent.unit))) *
  (∏ s : Fin (n - m), ∏ α : Fin (m + s.1),
    fieldPow (Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
      (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) α))
      (σ ⟨s.1, by have hs := s.isLt; omega⟩ -
        σ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α) *
    fieldPow (1 - Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
      (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) α))
      (τ ⟨s.1, by have hs := s.isLt; omega⟩ -
        τ ⟨s.1 + 1, by have hs := s.isLt; omega⟩ - θ s α)) *
  (∏ p : Fin (k + 1 + (n - (k + 1))),
    fieldPow (Z' ⟨n - (k + 1), by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
      fieldPow (1 - Z' ⟨n - (k + 1), by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) *
  (∏ s : Fin (n - m),
    (∏ α : Fin (m + s.1), ∏ p : Fin (k + 1 + (m - (k + 1) + s.1 + 1)),
      fieldPow (Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) α) -
        Z' ⟨m - (k + 1) + s.1 + 1, by have hs := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) /
    (∏ α : Fin (m + s.1), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) α) -
        Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
          (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) β))
        (θ s α - FieldExponent.unit))) *
  (∏ p : Fin (k + 1 + (n - (k + 1))), ∏ q ∈ Finset.Ioi p,
    fieldPow (Z' ⟨n - (k + 1), by omega⟩ p - Z' ⟨n - (k + 1), by omega⟩ q) FieldExponent.unit)

private lemma mul_auxSplitTail_eq_succ {m n k : ℕ} (hkm : k < m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    (Z' : NeretinTrapezoidSpace (k + 1) n) :
    (∏ p : Fin (k + 1), ∏ q ∈ Finset.univ.erase p,
        fieldPow (Z' ⟨0, by omega⟩ p - Z' ⟨0, by omega⟩ q) (ν - FieldExponent.half)) *
      auxSplitTail hkm hmn σ τ ν θ Z' =
      neretinAuxIntegrand m n (k + 1) σ τ ν θ Z' := by
  rw [neretinAuxIntegrand_def (by omega) hkm hmn, auxSplitTail,
    prod_erase_swap (fun p q ↦
      fieldPow (Z' ⟨0, by omega⟩ p - Z' ⟨0, by omega⟩ q) (ν - FieldExponent.half))]
  ring

private lemma neretinAuxIntegrand_splitTop_eq_mul_tail {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hmn : m ≤ n) (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    {z : Fin k → ℂ} (hz : Function.Injective z) (Z' : NeretinTrapezoidSpace (k + 1) n) :
    neretinAuxIntegrand m n k σ τ ν θ
        ((neretinTrapezoidSplitTopEquiv (lt_of_lt_of_le hkm hmn)).symm (z, Z')) =
      neretinDualLemmaIntegrand (Z' ⟨0, by omega⟩) ν z * auxSplitTail hkm hmn σ τ ν θ Z' := by
  let Z := (neretinTrapezoidSplitTopEquiv (lt_of_lt_of_le hkm hmn)).symm (z, Z')
  have hZ0 : Z ⟨0, by omega⟩ = z := funext fun _ ↦ by simp [Z]
  have hZsucc : ∀ (t : ℕ) (ht : t + 1 < n + 1 - k) (α : Fin (k + (t + 1))),
      Z ⟨t + 1, ht⟩ α =
        Z' ⟨t, by omega⟩ (Fin.cast (show k + (t + 1) = k + 1 + t by omega) α) :=
    fun _ _ _ ↦ by simp [Z]
  have hrow_s : ∀ (s : Fin (n - m)) (α : Fin (m + s.1)),
      Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
        (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) =
      Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
        (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) α) := fun s α ↦ by
    rw [fin_row_congr Z (show (⟨m - k + s.1, _⟩ : Fin (n + 1 - k)) =
      ⟨(m - (k + 1) + s.1) + 1, by have hs := s.isLt; omega⟩ from Fin.ext (by dsimp; omega)) _,
      hZsucc (m - (k + 1) + s.1) (by have hs := s.isLt; omega)]
    exact congrArg (Z' _) (Fin.ext rfl)
  have hrow_bot : ∀ p : Fin (k + (n - k)),
      Z ⟨n - k, by omega⟩ p = Z' ⟨n - (k + 1), by omega⟩
        (Fin.cast (show k + (n - k) = k + 1 + (n - (k + 1)) by omega) p) := fun p ↦ by
    rw [fin_row_congr Z (show (⟨n - k, _⟩ : Fin (n + 1 - k)) =
      ⟨(n - (k + 1)) + 1, by omega⟩ from Fin.ext (by dsimp; omega)) p,
      hZsucc (n - (k + 1)) (by omega)]
    exact congrArg (Z' _) (Fin.ext rfl)
  change neretinAuxIntegrand m n k σ τ ν θ Z = _
  rw [neretinAuxIntegrand_two_rows hk hkm hmn σ τ ν θ (hZ0 ▸ hz), neretinDualLemmaIntegrand_def,
    auxSplitTail]
  have hA1 : (∏ α : Fin (k + 0), ∏ p : Fin (k + 1),
        fieldPow (Z ⟨0, by omega⟩ α - Z ⟨1, by omega⟩ p) (ν - FieldExponent.unit)) =
      ∏ α : Fin k, ∏ p : Fin (k + 1),
        fieldPow (z α - Z' ⟨0, by omega⟩ p) (ν - FieldExponent.unit) :=
    Finset.prod_congr rfl fun α _ ↦ Finset.prod_congr rfl fun p _ ↦ by
      rw [hZ0, hZsucc 0 (by omega) p]; rfl
  have hA2 : (∏ α : Fin (k + 0), ∏ β ∈ Finset.Ioi α,
        fieldPow (Z ⟨0, by omega⟩ α - Z ⟨0, by omega⟩ β) FieldExponent.unit) =
      ∏ α : Fin k, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit :=
    Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
      rw [hZ0, fieldPow_sub_comm_unit]
  have hB1 : (∏ r' : Fin (m - (k + 1)),
        (∏ α : Fin (k + (r'.1 + 1)), ∏ p : Fin (k + (r'.1 + 2)),
          fieldPow (Z ⟨r'.1 + 1, by have hr := r'.isLt; omega⟩ α -
            Z ⟨r'.1 + 2, by have hr := r'.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
        (∏ α : Fin (k + (r'.1 + 1)), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z ⟨r'.1 + 1, by have hr := r'.isLt; omega⟩ α -
            Z ⟨r'.1 + 1, by have hr := r'.isLt; omega⟩ β) (ν - FieldExponent.unit))) =
      ∏ r : Fin (m - (k + 1)),
        (∏ α : Fin (k + 1 + r.1), ∏ p : Fin (k + 1 + (r.1 + 1)),
          fieldPow (Z' ⟨r.1, by have hr := r.isLt; omega⟩ α -
            Z' ⟨r.1 + 1, by have hr := r.isLt; omega⟩ p) (ν - FieldExponent.unit)) /
        (∏ α : Fin (k + 1 + r.1), ∏ β ∈ Finset.univ.erase α,
          fieldPow (Z' ⟨r.1, by have hr := r.isLt; omega⟩ α -
            Z' ⟨r.1, by have hr := r.isLt; omega⟩ β) (ν - FieldExponent.unit)) := by
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have heα : k + (r.1 + 1) = k + 1 + r.1 := by omega
    have hep : k + (r.1 + 2) = k + 1 + (r.1 + 1) := by omega
    congr 1
    · rw [← Equiv.prod_comp (finCongr heα)]
      exact Finset.prod_congr rfl fun α _ ↦ by
        rw [← Equiv.prod_comp (finCongr hep)]
        exact Finset.prod_congr rfl fun p _ ↦ by
          rw [hZsucc r.1 (by have hr := r.isLt; omega) α,
            hZsucc (r.1 + 1) (by have hr := r.isLt; omega) p]; rfl
    · rw [← Equiv.prod_comp (finCongr heα)]
      exact Finset.prod_congr rfl fun α _ ↦ by
        rw [← prod_erase_finCongr heα α]
        exact Finset.prod_congr rfl fun β _ ↦ by
          rw [hZsucc r.1 (by have hr := r.isLt; omega) α,
            hZsucc r.1 (by have hr := r.isLt; omega) β]; rfl
  have hB3 : (∏ p : Fin (k + (n - k)),
        fieldPow (Z ⟨n - k, by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨n - k, by omega⟩ p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit)) =
      ∏ p : Fin (k + 1 + (n - (k + 1))),
        fieldPow (Z' ⟨n - (k + 1), by omega⟩ p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z' ⟨n - (k + 1), by omega⟩ p)
            (τ ⟨n - m, by omega⟩ - FieldExponent.unit) := by
    rw [← Equiv.prod_comp (finCongr (show k + (n - k) = k + 1 + (n - (k + 1)) by omega))]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hrow_bot p]; rfl
  have hB4 : ∀ s : Fin (n - m), ∀ α : Fin (m + s.1),
      (∏ p : Fin (k + (m - k + s.1 + 1)),
        fieldPow (Z ⟨m - k + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = k + (m - k + s.1) by omega) α) -
          Z ⟨m - k + s.1 + 1, by have hs := s.isLt; omega⟩ p) (θ s α - FieldExponent.unit)) =
      ∏ p : Fin (k + 1 + (m - (k + 1) + s.1 + 1)),
        fieldPow (Z' ⟨m - (k + 1) + s.1, by have hs := s.isLt; omega⟩
            (Fin.cast (show m + s.1 = k + 1 + (m - (k + 1) + s.1) by omega) α) -
          Z' ⟨m - (k + 1) + s.1 + 1, by have hs := s.isLt; omega⟩ p)
          (θ s α - FieldExponent.unit) := fun s α ↦ by
    rw [hrow_s s α, ← Equiv.prod_comp
      (finCongr (show k + (m - k + s.1 + 1) = k + 1 + (m - (k + 1) + s.1 + 1) by omega))]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [fin_row_congr Z (show (⟨m - k + s.1 + 1, _⟩ : Fin (n + 1 - k)) =
        ⟨(m - (k + 1) + s.1 + 1) + 1, by have hs := s.isLt; omega⟩ from Fin.ext (by dsimp; omega)),
        hZsucc (m - (k + 1) + s.1 + 1) (by have hs := s.isLt; omega)]; rfl
  have hB5 : (∏ p : Fin (k + (n - k)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨n - k, by omega⟩ p - Z ⟨n - k, by omega⟩ q) FieldExponent.unit) =
      ∏ p : Fin (k + 1 + (n - (k + 1))), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z' ⟨n - (k + 1), by omega⟩ p - Z' ⟨n - (k + 1), by omega⟩ q)
          FieldExponent.unit := by
    have heb : k + (n - k) = k + 1 + (n - (k + 1)) := by omega
    rw [← Equiv.prod_comp (finCongr heb)]
    exact Finset.prod_congr rfl fun p _ ↦ by
      rw [← prod_Ioi_finCongr heb p]
      exact Finset.prod_congr rfl fun q _ ↦ by rw [hrow_bot p, hrow_bot q]; rfl
  simp_rw [hA1, hA2, hB1, hB3, hB4, hrow_s, hB5]; ring

/-- Factored top-row splitting identity (`main.tex` lines 1207–1235): under
`neretinTrapezoidSplitTopEquiv` (`Z ↦ (z, Z')`) with injective `z` and `Z' ⟨0, _⟩`,
`neretinAuxIntegrand m n k` factors into `neretinDualLemmaIntegrand (Z' ⟨0, _⟩) ν z` times
`neretinAuxIntegrand m n (k + 1)` divided by the `Z' ⟨0, _⟩` off-diagonal product. -/
theorem neretinAuxIntegrand_splitTop_eq {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    (σ τ : Fin (n + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent)
    {z : Fin k → ℂ} (hz : Function.Injective z)
    {Z' : NeretinTrapezoidSpace (k + 1) n} (hu : Function.Injective (Z' ⟨0, by omega⟩)) :
    neretinAuxIntegrand m n k σ τ ν θ
        ((neretinTrapezoidSplitTopEquiv (lt_of_lt_of_le hkm hmn)).symm (z, Z')) =
      neretinDualLemmaIntegrand (Z' ⟨0, by omega⟩) ν z *
        (neretinAuxIntegrand m n (k + 1) σ τ ν θ Z' /
          ∏ p : Fin (k + 1), ∏ q ∈ Finset.univ.erase p,
            fieldPow (Z' ⟨0, by omega⟩ p - Z' ⟨0, by omega⟩ q) (ν - FieldExponent.half)) := by
  have hP_ne : (∏ p : Fin (k + 1), ∏ q ∈ Finset.univ.erase p,
      fieldPow (Z' ⟨0, by omega⟩ p - Z' ⟨0, by omega⟩ q) (ν - FieldExponent.half)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hq ↦
      fieldPow_ne_zero (sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hq).symm)) _
  rw [neretinAuxIntegrand_splitTop_eq_mul_tail hk hkm hmn σ τ ν θ hz Z',
    ← mul_auxSplitTail_eq_succ hkm hmn σ τ ν θ Z', mul_div_cancel_left₀ _ hP_ne]

/-! ### 3. Lemma `\label{l:H}` (`main.tex` lines 1197–1235) -/

/-- Exact `ENNReal` Lebesgue norm recurrence for `neretinAuxIntegrand`: for
`1 ≤ k < m ≤ n` and `IsNeretinDualLemmaConv k ν`, the `L¹`-norm of `H_n^{m, k}` equals the
positive finite Gamma prefactor times the `L¹`-norm of `H_n^{m, k + 1}`. -/
theorem lintegral_norm_neretinAuxIntegrand_step {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hmn : m ≤ n) (σ τ : Fin (n + 1 - m) → FieldExponent) {ν : FieldExponent}
    (hν : IsNeretinDualLemmaConv k ν)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    ∫⁻ Z : NeretinTrapezoidSpace k n, ‖neretinAuxIntegrand m n k σ τ ν θ Z‖ₑ =
      ‖(k.factorial : ℂ) * (π : ℂ) ^ k *
          (gammaC (FieldExponent.ofComplex ν.floor) ^ (k + 1) /
            gammaC ((k + 1) • FieldExponent.ofComplex ν.floor))‖ₑ *
        ∫⁻ Z' : NeretinTrapezoidSpace (k + 1) n,
          ‖neretinAuxIntegrand m n (k + 1) σ τ ν θ Z'‖ₑ := by
  let hkn : k < n := lt_of_lt_of_le hkm hmn
  let e := neretinTrapezoidSplitTopEquiv hkn
  have he := volume_preserving_neretinTrapezoidSplitTopEquiv hkn
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding
      (fun Z ↦ ‖neretinAuxIntegrand m n k σ τ ν θ Z‖ₑ),
    Measure.volume_eq_prod, lintegral_prod_symm
      (fun p : (Fin k → ℂ) × NeretinTrapezoidSpace (k + 1) n ↦
        ‖neretinAuxIntegrand m n k σ τ ν θ (e.symm p)‖ₑ)
      (((measurable_neretinAuxIntegrand m n k σ τ ν θ).comp e.symm.measurable).eNorm).aemeasurable]
  let c : ℂ := (k.factorial : ℂ) * (π : ℂ) ^ k *
    (gammaC (FieldExponent.ofComplex ν.floor) ^ (k + 1) /
      gammaC ((k + 1) • FieldExponent.ofComplex ν.floor))
  obtain ⟨hc_pos, hc_im, hc_eq⟩ := gammaC_dual_step_real_pos hν
  have hc_enorm : ‖c‖ₑ = ENNReal.ofReal ((k.factorial : ℝ) * π ^ k *
      (gammaC (FieldExponent.ofComplex (ν.floor : ℂ)) ^ (k + 1) /
        gammaC (FieldExponent.ofComplex (((k + 1) • ν).floor : ℂ))).re) := by
    rw [← ofReal_norm, show ‖c‖ = c.re by
      have hreal : c = (c.re : ℂ) := Complex.ext rfl hc_im
      conv_lhs => rw [hreal]
      rw [norm_real, Real.norm_of_nonneg hc_pos.le], hc_eq]
  have hcongr : (fun Z' : NeretinTrapezoidSpace (k + 1) n ↦
        ∫⁻ z : Fin k → ℂ, ‖neretinAuxIntegrand m n k σ τ ν θ (e.symm (z, Z'))‖ₑ) =ᵐ[volume]
      fun Z' : NeretinTrapezoidSpace (k + 1) n ↦
        ‖c‖ₑ * ‖neretinAuxIntegrand m n (k + 1) σ τ ν θ Z'‖ₑ := by
    filter_upwards [(ae_trapezoid_row_generic (k + 1) n ⟨0, by omega⟩).mono fun _ h ↦ h.1] with
      Z' hu
    have hz_eq : (fun z : Fin k → ℂ ↦
          ‖neretinAuxIntegrand m n k σ τ ν θ (e.symm (z, Z'))‖ₑ) =ᵐ[volume]
        fun z : Fin k → ℂ ↦ ‖neretinDualLemmaIntegrand (Z' ⟨0, by omega⟩) ν z‖ₑ *
          ‖auxSplitTail hkm hmn σ τ ν θ Z'‖ₑ :=
      ((ae_injective_ne_zero_ne_one k).mono fun _ h ↦ h.1).mono fun _ hz ↦ by
        dsimp only
        rw [neretinAuxIntegrand_splitTop_eq_mul_tail hk hkm hmn σ τ ν θ hz Z', eNorm_mul]
    rw [lintegral_congr_ae hz_eq,
      lintegral_mul_const _ (measurable_neretinDualLemmaIntegrand _ _).eNorm,
      lintegral_norm_neretinDualLemmaIntegrand_eq_enorm hu hν, ← hc_enorm, mul_assoc,
      ← eNorm_mul, mul_auxSplitTail_eq_succ hkm hmn σ τ ν θ Z']
  rw [lintegral_congr_ae hcongr,
    lintegral_const_mul _ (measurable_neretinAuxIntegrand m n (k + 1) σ τ ν θ).eNorm]

/-- Equivalence of Lebesgue integrability between step `k` and step `k + 1` for
`neretinAuxIntegrand` when `1 ≤ k < m ≤ n` and `IsNeretinDualLemmaConv k ν`. -/
theorem integrable_neretinAuxIntegrand_step_iff {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m)
    (hmn : m ≤ n) (σ τ : Fin (n + 1 - m) → FieldExponent) {ν : FieldExponent}
    (hν : IsNeretinDualLemmaConv k ν)
    (θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent) :
    Integrable (neretinAuxIntegrand m n k σ τ ν θ) volume ↔
      Integrable (neretinAuxIntegrand m n (k + 1) σ τ ν θ) volume := by
  let c : ℂ := (k.factorial : ℂ) * (π : ℂ) ^ k *
    (gammaC (FieldExponent.ofComplex ν.floor) ^ (k + 1) /
      gammaC ((k + 1) • FieldExponent.ofComplex ν.floor))
  obtain ⟨hc_pos, _, _⟩ := gammaC_dual_step_real_pos hν
  have hc0 : ‖c‖ₑ ≠ 0 := eNorm_ne_zero.mpr fun h0 ↦ by
    change 0 < c.re at hc_pos; rw [h0, zero_re] at hc_pos; exact lt_irrefl 0 hc_pos
  simp only [Integrable, (measurable_neretinAuxIntegrand m n k σ τ ν θ).aestronglyMeasurable,
    (measurable_neretinAuxIntegrand m n (k + 1) σ τ ν θ).aestronglyMeasurable, true_and,
    HasFiniteIntegral, lintegral_norm_neretinAuxIntegrand_step hk hkm hmn σ τ hν θ]
  exact ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦
      (lt_top_iff_ne_top.mp h) (by rw [htop, ENNReal.mul_top hc0]),
    fun h ↦ ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr eNorm_lt_top.ne) h⟩

/-- Integrability of `neretinAuxIntegrand m n 1` transfers to every intermediate step
`1 ≤ k ≤ m` under `0 < ν.floor` and `(m • ν).floor < 1`. -/
theorem integrable_neretinAuxIntegrand_of_aux_one {m n k : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (hmn : m ≤ n) {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hν0 : 0 < ν.floor) (hνm : (m • ν).floor < 1)
    (hint : Integrable (neretinAuxIntegrand m n 1 σ τ ν θ) volume) :
    Integrable (neretinAuxIntegrand m n k σ τ ν θ) volume := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using hint
  | succ d ih =>
    have hconv : IsNeretinDualLemmaConv (1 + d) ν := ⟨hν0, by
      rw [FieldExponent.floor_nsmul] at hνm ⊢
      linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hkm : ((1 + d + 1 : ℕ) : ℝ) ≤ m)
        hν0.le]⟩
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega]
    exact (integrable_neretinAuxIntegrand_step_iff (by omega) (by omega) hmn σ τ hconv θ).mp
      (ih (by omega) (by omega))

/-- Integrability of `neretinAuxIntegrand m n 1` implies integrability of
`neretinTrapezoidIntegrand m n` under `1 ≤ m ≤ n`, `0 < ν.floor`, and `(m • ν).floor < 1`. -/
theorem integrable_neretinTrapezoidIntegrand_of_aux_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hν0 : 0 < ν.floor) (hνm : (m • ν).floor < 1)
    (hint : Integrable (neretinAuxIntegrand m n 1 σ τ ν θ) volume) :
    Integrable (neretinTrapezoidIntegrand m n σ τ ν θ) volume := by
  rw [← funext (neretinAuxIntegrand_self m n σ τ ν θ)]
  exact integrable_neretinAuxIntegrand_of_aux_one hm le_rfl hmn hν0 hνm hint

/-- First recurrence identity of Lemma `\label{l:H}` (`main.tex` line 1200): for `1 ≤ k < m ≤ n`,
`IsNeretinDualLemmaConv k ν`, and integrable `neretinAuxIntegrand m n k`,
`H_n^{m, k} = H_n^{m, k + 1} * (π ^ k * k! * (Γ^ℂ(ν) ^ (k + 1) / Γ^ℂ((k + 1) • ν)))`. -/
theorem neretinAuxIntegral_step {m n k : ℕ} (hk : 1 ≤ k) (hkm : k < m) (hmn : m ≤ n)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hν : IsNeretinDualLemmaConv k ν)
    (hint : Integrable (neretinAuxIntegrand m n k σ τ ν θ) volume) :
    neretinAuxIntegral m n k σ τ ν θ =
      neretinAuxIntegral m n (k + 1) σ τ ν θ *
        ((π : ℂ) ^ k * (k.factorial : ℂ) * (gammaC ν ^ (k + 1) / gammaC ((k + 1) • ν))) := by
  let hkn : k < n := lt_of_lt_of_le hkm hmn
  let e := neretinTrapezoidSplitTopEquiv hkn
  have he := volume_preserving_neretinTrapezoidSplitTopEquiv hkn
  have hint_prod : Integrable (fun p : (Fin k → ℂ) × NeretinTrapezoidSpace (k + 1) n ↦
      neretinAuxIntegrand m n k σ τ ν θ (e.symm p))
      ((volume : Measure (Fin k → ℂ)).prod (volume : Measure (NeretinTrapezoidSpace (k + 1) n))) :=
    by rw [← Measure.volume_eq_prod]
       exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  rw [neretinAuxIntegral_def,
    ← he.symm.integral_comp e.symm.measurableEmbedding (neretinAuxIntegrand m n k σ τ ν θ),
    Measure.volume_eq_prod, integral_prod_symm _ hint_prod]
  have hcongr : (fun Z' : NeretinTrapezoidSpace (k + 1) n ↦
        ∫ z : Fin k → ℂ, neretinAuxIntegrand m n k σ τ ν θ (e.symm (z, Z'))) =ᵐ[volume]
      fun Z' : NeretinTrapezoidSpace (k + 1) n ↦
        neretinAuxIntegrand m n (k + 1) σ τ ν θ Z' *
          ((π : ℂ) ^ k * (k.factorial : ℂ) * (gammaC ν ^ (k + 1) / gammaC ((k + 1) • ν))) := by
    filter_upwards [(ae_trapezoid_row_generic (k + 1) n ⟨0, by omega⟩).mono fun _ h ↦ h.1] with
      Z' hu
    have hz_eq : (fun z : Fin k → ℂ ↦ neretinAuxIntegrand m n k σ τ ν θ (e.symm (z, Z'))) =ᵐ[volume]
        fun z : Fin k → ℂ ↦ neretinDualLemmaIntegrand (Z' ⟨0, by omega⟩) ν z *
          auxSplitTail hkm hmn σ τ ν θ Z' :=
      ((ae_injective_ne_zero_ne_one k).mono fun _ h ↦ h.1).mono fun _ hz ↦
        neretinAuxIntegrand_splitTop_eq_mul_tail hk hkm hmn σ τ ν θ hz Z'
    rw [integral_congr_ae hz_eq, integral_mul_const, ← neretinDualLemmaIntegral_def,
      neretinDualLemmaIntegral_eq hu hν, neretinDualLemmaRHS_def,
      mul_assoc ((k.factorial : ℂ) * (π : ℂ) ^ k * _),
      mul_auxSplitTail_eq_succ hkm hmn σ τ ν θ Z']; ring
  rw [integral_congr_ae hcongr, integral_mul_const, ← neretinAuxIntegral_def]

/-- Second recurrence identity of Lemma `\label{l:H}` (`main.tex` line 1202): at `k = m - 1`
(`2 ≤ m ≤ n`), `H_n^{m, m - 1} = J_n^m * (π ^ (m - 1) * (m - 1)! * (Γ^ℂ(ν) ^ m / Γ^ℂ(m • ν)))`. -/
theorem neretinAuxIntegral_pred_self {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hν : IsNeretinDualLemmaConv (m - 1) ν)
    (hint : Integrable (neretinAuxIntegrand m n (m - 1) σ τ ν θ) volume) :
    neretinAuxIntegral m n (m - 1) σ τ ν θ =
      neretinTrapezoidIntegral m n σ τ ν θ *
        ((π : ℂ) ^ (m - 1) * ((m - 1).factorial : ℂ) * (gammaC ν ^ m / gammaC (m • ν))) := by
  rw [neretinAuxIntegral_step (by omega) (by omega) hmn hν hint,
    show m - 1 + 1 = m by omega, neretinAuxIntegral_self]

/-- Nonvanishing of the telescopic product of Gamma factors in Lemma `\label{l:H}` whenever
`0 < ν.floor` and `(m • ν).floor < 1`. -/
theorem neretinAuxGammaProd_ne_zero {m : ℕ} {ν : FieldExponent}
    (hν0 : 0 < ν.floor) (hνm : (m • ν).floor < 1) :
    (∏ k ∈ Finset.Ico 1 m,
      ((π : ℂ) ^ k * (k.factorial : ℂ) * (gammaC ν ^ (k + 1) / gammaC ((k + 1) • ν)))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  rw [Finset.mem_Ico] at hk
  have hνk1 : ((k + 1) • ν).floor < 1 := by
    rw [FieldExponent.floor_nsmul] at hνm ⊢
    linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hk.2 : ((k + 1 : ℕ) : ℝ) ≤ m) hν0.le]
  have hν1 : ν.floor < 1 := by
    rw [FieldExponent.floor_nsmul, Nat.cast_succ] at hνk1
    linarith [le_mul_of_one_le_left hν0.le (by linarith [Nat.cast_nonneg (α := ℝ) k] :
      (1 : ℝ) ≤ (k : ℝ) + 1)]
  have hνk0 : 0 < ((k + 1) • ν).floor := by rw [FieldExponent.floor_nsmul]; positivity
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero k (ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    (div_ne_zero (pow_ne_zero (k + 1) (gammaC_ne_zero_of_floor_mem_Ioo hν0 hν1))
      (gammaC_ne_zero_of_floor_mem_Ioo hνk0 hνk1))

/-- Iterated Lemma `\label{l:H}` relating `H_n^{m, 1}` (`neretinAuxIntegral m n 1`) to the
trapezoidal integral `J_n^m` (`neretinTrapezoidIntegral m n`). -/
theorem neretinAuxIntegral_one_eq_trapezoid {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hν0 : 0 < ν.floor) (hνm : (m • ν).floor < 1)
    (hint : Integrable (neretinAuxIntegrand m n 1 σ τ ν θ) volume) :
    neretinAuxIntegral m n 1 σ τ ν θ =
      neretinTrapezoidIntegral m n σ τ ν θ *
        ∏ k ∈ Finset.Ico 1 m,
          ((π : ℂ) ^ k * (k.factorial : ℂ) * (gammaC ν ^ (k + 1) / gammaC ((k + 1) • ν))) := by
  have hgen : ∀ d k : ℕ, 1 ≤ k → k ≤ m → m - k = d →
      neretinAuxIntegral m n k σ τ ν θ =
        neretinTrapezoidIntegral m n σ τ ν θ *
          ∏ j ∈ Finset.Ico k m,
            ((π : ℂ) ^ j * (j.factorial : ℂ) * (gammaC ν ^ (j + 1) / gammaC ((j + 1) • ν))) := by
    intro d; induction d with
    | zero =>
      intro k _ hkm hsub; obtain rfl : k = m := by omega
      rw [neretinAuxIntegral_self, Finset.Ico_self, Finset.prod_empty, mul_one]
    | succ d ih =>
      intro k hk hkm hsub; have hlt : k < m := by omega
      have hconv : IsNeretinDualLemmaConv k ν := ⟨hν0, by
        rw [FieldExponent.floor_nsmul] at hνm ⊢
        linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hlt : ((k + 1 : ℕ) : ℝ) ≤ m)
          hν0.le]⟩
      rw [neretinAuxIntegral_step hk hlt hmn hconv
          (integrable_neretinAuxIntegrand_of_aux_one hk hkm hmn hν0 hνm hint),
        ih (k + 1) (by omega) hlt (by omega), Finset.prod_eq_prod_Ico_succ_bot hlt]; ring
  exact hgen (m - 1) 1 le_rfl hm rfl

/-! ### 4. Necessity of `\label{eq:nec}` (`main.tex` line 614) and divergence witnesses -/

private lemma floor_sum_finset {ι : Type*} (s : Finset ι) (α : ι → FieldExponent) :
    (∑ j ∈ s, α j).floor = ∑ j ∈ s, (α j).floor := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, FieldExponent.floor_add, ih]

private lemma min_rpow_le {a b x e : ℝ} (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b) :
    min (a ^ e) (b ^ e) ≤ x ^ e := by
  rcases le_or_gt 0 e with he | he
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow ha.le hax he)
  · exact (min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hax) hxb he.le)

private lemma min_rpow_pos {a b e : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < min (a ^ e) (b ^ e) :=
  lt_min (Real.rpow_pos_of_pos ha e) (Real.rpow_pos_of_pos hb e)

private lemma norm_fieldPow_sub_comm (a b : ℂ) (e : FieldExponent) :
    ‖fieldPow (a - b) e‖ = ‖fieldPow (b - a) e‖ := by
  rw [← neg_sub b a, fieldPow_neg_left, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

private lemma not_integrableOn_ball_norm_rpow {δ p : ℝ} (hδ : 0 < δ) (hp : p ≤ -2) :
    ¬ IntegrableOn (fun w : ℂ ↦ ‖w‖ ^ p) (Metric.ball (0 : ℂ) δ) volume := by
  intro hint
  have hfin : ∫⁻ w in Metric.ball (0 : ℂ) δ, ENNReal.ofReal (‖w‖ ^ p) < ⊤ := by
    have hf := hint.hasFiniteIntegral; rw [hasFiniteIntegral_iff_norm] at hf
    exact lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun w _ ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) p)])) hf
  let S : Set ℂ := Metric.ball (0 : ℂ) δ
  have hprod_meas : MeasurableSet (Ioo 0 δ ×ˢ Ioo (-π) π) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 •
        S.indicator (fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ p)) (Complex.polarCoord.symm q))
      (fun q : ℝ × ℝ ↦ (Ioo 0 δ ×ˢ Ioo (-π) π).indicator
        (fun x : ℝ × ℝ ↦ ENNReal.ofReal (x.1 ^ (p + 1))) q) Complex.polarCoord.target := by
    intro q hq; have hq0 : 0 < q.1 := hq.1
    have hmem : Complex.polarCoord.symm q ∈ S ↔ q.1 ∈ Ioo 0 δ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hq0, mem_Ioo]
      exact ⟨fun h ↦ ⟨hq0, h⟩, fun h ↦ h.2⟩
    simp only [smul_eq_mul]
    by_cases hqR : q ∈ Ioo 0 δ ×ˢ Ioo (-π) π
    · rw [indicator_of_mem (hmem.mpr hqR.1), indicator_of_mem hqR, Complex.norm_polarCoord_symm,
        abs_of_pos hq0, ← ENNReal.ofReal_mul hq0.le, mul_comm q.1, Real.rpow_add_one hq0.ne']
    · rw [indicator_of_notMem fun hs ↦ hqR ⟨hmem.mp hs, hq.2⟩, indicator_of_notMem hqR, mul_zero]
  have hpol : ∫⁻ w in S, ENNReal.ofReal (‖w‖ ^ p) =
      ∫⁻ q in Ioo 0 δ ×ˢ Ioo (-π) π, ENNReal.ofReal (q.1 ^ (p + 1)) * 1 := by
    rw [← lintegral_indicator measurableSet_ball,
      ← Complex.lintegral_comp_polarCoord_symm (S.indicator fun w : ℂ ↦ ENNReal.ofReal (‖w‖ ^ p)),
      show _root_.polarCoord.target = Complex.polarCoord.target from rfl,
      setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hcongr,
      ← lintegral_indicator Complex.polarCoord.open_target.measurableSet, Set.indicator_indicator,
      Set.inter_eq_right.mpr (show Ioo 0 δ ×ˢ Ioo (-π) π ⊆ Complex.polarCoord.target from
        fun _ hq ↦ ⟨hq.1.1, hq.2⟩), lintegral_indicator hprod_meas]
    exact setLIntegral_congr_fun hprod_meas fun _ _ ↦ (mul_one _).symm
  have hrad_meas : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ (p + 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hfac : ∫⁻ w in S, ENNReal.ofReal (‖w‖ ^ p) =
      (∫⁻ r in Ioo 0 δ, ENNReal.ofReal (r ^ (p + 1))) * volume (Ioo (-π) π) := by
    rw [hpol, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
      lintegral_prod_mul hrad_meas.aemeasurable aemeasurable_const, setLIntegral_const, one_mul]
  have hrad_lt : ∫⁻ r in Ioo 0 δ, ENNReal.ofReal (r ^ (p + 1)) < ⊤ := by
    by_contra htop
    have hV_pos : volume (Ioo (-π) π) ≠ 0 := by
      rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith [Real.pi_pos])).ne'
    rw [hfac, top_le_iff.mp (not_lt.mp htop), ENNReal.top_mul hV_pos] at hfin; exact hfin.false
  have hIoo_int : IntegrableOn (fun r : ℝ ↦ r ^ (p + 1)) (Ioo 0 δ) volume := by
    refine ⟨(measurable_id.pow_const (p + 1)).aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    exact lt_of_le_of_lt (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)])) hrad_lt
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hδ] at hIoo_int; linarith

private lemma dotsenkoFateev_sigma_floor_pos {m : ℕ} (hm : 1 ≤ m) {σ τ ν : FieldExponent}
    (hint : Integrable (dotsenkoFateevIntegrand m σ τ ν) volume) : 0 < σ.floor := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℂ) 0
  have hint_p : Integrable (fun p : ℂ × (Fin k → ℂ) ↦
      dotsenkoFateevIntegrand (k + 1) σ τ ν (e.symm p))
      ((volume : Measure ℂ).prod (volume : Measure (Fin k → ℂ))) := by
    rw [← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
  let v : Fin k → ℂ := fun i ↦ ((2 + (i.1 : ℝ) : ℝ) : ℂ)
  let B : Set (Fin k → ℂ) := Set.pi Set.univ fun i : Fin k ↦ Metric.ball (v i) (1 / 8)
  have hB_pos : volume B ≠ 0 := ((isOpen_set_pi Set.finite_univ fun _ _ ↦
    Metric.isOpen_ball).measure_pos volume ⟨v, fun _ _ ↦ Metric.mem_ball_self (by norm_num)⟩).ne'
  obtain ⟨z', hz'B, hz'_int⟩ : ∃ z' ∈ B,
      Integrable (fun z₀ : ℂ ↦ dotsenkoFateevIntegrand (k + 1) σ τ ν (e.symm (z₀, z'))) volume :=
    by by_contra hnone; push Not at hnone
       exact hB_pos (measure_mono_null (fun z' hz' ↦ hnone z' hz') (ae_iff.mp hint_p.prod_left_ae))
  have hz'_bounds : ∀ i : Fin k, 15 / 8 < ‖z' i‖ ∧ ‖z' i‖ < (k : ℝ) + 17 / 8 ∧
      7 / 8 < ‖1 - z' i‖ := fun i ↦ by
    have hb : ‖z' i - v i‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'B i trivial
    have hv : ‖v i‖ = 2 + (i.1 : ℝ) := by
      dsimp only [v]; rw [norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 := norm_sub_norm_le (v i) (z' i); rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le (z' i) (v i)
    have h3 := norm_sub_norm_le (z' i) (1 : ℂ); rw [norm_sub_rev, norm_one] at h3
    have hi_le : (i.1 : ℝ) ≤ k := by exact_mod_cast i.isLt.le
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.1], by linarith,
      by linarith [Nat.cast_nonneg (α := ℝ) i.1]⟩
  have hz'_inj : ∀ i j : Fin k, i < j → z' i ≠ z' j := fun i j hij heq ↦ by
    have hbi : ‖z' i - v i‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'B i trivial
    have hbj : ‖z' j - v j‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz'B j trivial
    have hv_diff : (1 : ℝ) ≤ ‖v j - v i‖ := by
      have hcast : ((i.1 : ℝ) + 1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
      rw [show v j - v i = (((j.1 : ℝ) - (i.1 : ℝ) : ℝ) : ℂ) by dsimp only [v]; push_cast; ring,
        norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have htri := norm_sub_le (v j - z' j) (v i - z' i)
    rw [norm_sub_rev (v j) (z' j), norm_sub_rev (v i) (z' i),
      show (v j - z' j) - (v i - z' i) = v j - v i by rw [heq]; ring] at htri; linarith
  have hC_ne : dotsenkoFateevIntegrand k σ τ ν z' ≠ 0 := by
    rw [dotsenkoFateevIntegrand_def]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero
      (fieldPow_ne_zero (norm_ne_zero_iff.mp (by linarith [(hz'_bounds i).1])) _)
      (fieldPow_ne_zero (norm_ne_zero_iff.mp (by linarith [(hz'_bounds i).2.2])) _))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦
        fieldPow_ne_zero (sub_ne_zero.mpr (hz'_inj i j (Finset.mem_Ioi.mp hj))) _)
  let g : ℂ → ℂ := fun z₀ ↦ fieldPow z₀ (σ - FieldExponent.unit) *
    fieldPow (1 - z₀) (τ - FieldExponent.unit) * ∏ i : Fin k, fieldPow (z₀ - z' i) ((2 : ℕ) • ν)
  have hsplit : (fun z₀ : ℂ ↦ dotsenkoFateevIntegrand (k + 1) σ τ ν (e.symm (z₀, z'))) =
      fun z₀ : ℂ ↦ dotsenkoFateevIntegrand k σ τ ν z' * g z₀ := funext fun z₀ ↦ by
    have he0 : e.symm (z₀, z') 0 = z₀ := by simp [e]
    have hes : ∀ i : Fin k, e.symm (z₀, z') i.succ = z' i := fun i ↦ by simp [e]
    rw [dotsenkoFateevIntegrand_def, dotsenkoFateevIntegrand_def, Fin.prod_univ_succ]
    simp_rw [he0, hes]
    rw [show (∏ p : Fin (k + 1), ∏ q ∈ Finset.Ioi p,
          fieldPow (e.symm (z₀, z') p - e.symm (z₀, z') q) ((2 : ℕ) • ν)) =
        (∏ i : Fin k, fieldPow (z₀ - z' i) ((2 : ℕ) • ν)) *
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, fieldPow (z' i - z' j) ((2 : ℕ) • ν) by
      rw [Fin.prod_univ_succ, Fin.Ioi_zero_eq_map, Finset.prod_map]
      simp only [Fin.coe_succEmb, he0, hes, Fin.prod_Ioi_succ]]; dsimp only [g]; ring
  rw [hsplit, integrable_const_mul_iff hC_ne.isUnit] at hz'_int
  let c₁ : ℝ := min ((7 / 8 : ℝ) ^ (2 * τ.floor - 2)) ((9 / 8 : ℝ) ^ (2 * τ.floor - 2))
  let c₂ : ℝ := min ((7 / 4 : ℝ) ^ (4 * ν.floor)) (((k : ℝ) + 3) ^ (4 * ν.floor))
  let c₀ : ℝ := c₁ * c₂ ^ k
  have hc₀_pos : 0 < c₀ := mul_pos (min_rpow_pos (by positivity) (by positivity))
    (pow_pos (min_rpow_pos (by positivity) (by positivity)) k)
  have hlower : ∀ z₀ ∈ Metric.ball (0 : ℂ) (1 / 8), z₀ ≠ 0 →
      c₀ * ‖z₀‖ ^ (2 * σ.floor - 2) ≤ ‖g z₀‖ := by
    intro z₀ hz₀ hz₀0
    have hz₀_lt : ‖z₀‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
    have hc₁_le : c₁ ≤ ‖1 - z₀‖ ^ (2 * τ.floor - 2) := min_rpow_le (by positivity)
      (by have h := norm_sub_norm_le (1 : ℂ) z₀; rw [norm_one] at h; linarith)
      (by have h := norm_sub_le (1 : ℂ) z₀; rw [norm_one] at h; linarith)
    have hzi_le : ∀ i : Fin k, 7 / 4 ≤ ‖z₀ - z' i‖ ∧ c₂ ≤ ‖z₀ - z' i‖ ^ (4 * ν.floor) := fun i ↦ by
      have hlow : 7 / 4 ≤ ‖z₀ - z' i‖ := by
        have h := norm_sub_norm_le (z' i) z₀; rw [norm_sub_rev] at h; linarith [(hz'_bounds i).1]
      exact ⟨hlow, min_rpow_le (by positivity) hlow
        (by linarith [norm_sub_le z₀ (z' i), (hz'_bounds i).2.1])⟩
    have hc₂_le : c₂ ^ k ≤ ∏ i : Fin k, ‖z₀ - z' i‖ ^ (4 * ν.floor) := by
      rw [show c₂ ^ k = ∏ _ : Fin k, c₂ by simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ (min_rpow_pos (by positivity) (by positivity)).le)
        fun i _ ↦ (hzi_le i).2
    have hg_norm : ‖g z₀‖ = ‖z₀‖ ^ (2 * σ.floor - 2) * ‖1 - z₀‖ ^ (2 * τ.floor - 2) *
        ∏ i : Fin k, ‖z₀ - z' i‖ ^ (4 * ν.floor) := by
      have h10 : ‖1 - z₀‖ ≠ 0 := by
        have h := norm_sub_norm_le (1 : ℂ) z₀; rw [norm_one] at h; linarith
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_prod, norm_fieldPow hz₀0,
        norm_fieldPow (norm_ne_zero_iff.mp h10),
        FieldExponent.floor_sub, FieldExponent.floor_sub, FieldExponent.floor_unit]
      congr 1
      · congr 1 <;> ring_nf
      · exact Finset.prod_congr rfl fun i _ ↦ by
          rw [norm_fieldPow (norm_ne_zero_iff.mp (by linarith [(hzi_le i).1])),
            FieldExponent.floor_nsmul]; ring_nf
    rw [hg_norm, show c₀ * ‖z₀‖ ^ (2 * σ.floor - 2) = ‖z₀‖ ^ (2 * σ.floor - 2) * c₁ * c₂ ^ k by
      dsimp only [c₀]; ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc₁_le (Real.rpow_nonneg (norm_nonneg z₀) _))
      hc₂_le (pow_nonneg (min_rpow_pos (by positivity) (by positivity)).le k)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg z₀) _) (Real.rpow_nonneg (norm_nonneg _) _))
  by_contra hσ_le
  have hint_gB : Integrable g (volume.restrict (Metric.ball (0 : ℂ) (1 / 8))) :=
    hz'_int.integrableOn
  have hint_c : Integrable (fun w : ℂ ↦ c₀ * ‖w‖ ^ (2 * σ.floor - 2))
      (volume.restrict (Metric.ball (0 : ℂ) (1 / 8))) := by
    refine hint_gB.mono
      (measurable_const.mul (continuous_norm.measurable.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ)))] with w hw hw0
    rw [Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (Real.rpow_nonneg (norm_nonneg w) _))]
    exact hlower w hw hw0
  exact not_integrableOn_ball_norm_rpow (δ := 1 / 8) (p := 2 * σ.floor - 2)
    (by positivity) (by linarith)
    ((hint_c.const_mul c₀⁻¹).congr (Eventually.of_forall fun w ↦ by
      dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc₀_pos.ne', one_mul]))

private lemma dotsenkoFateev_floor_pos_of_integrable {m : ℕ} (hm : 1 ≤ m)
    {σ τ ν : FieldExponent} (hint : Integrable (dotsenkoFateevIntegrand m σ τ ν) volume) :
    0 < σ.floor ∧ 0 < τ.floor := by
  refine ⟨dotsenkoFateev_sigma_floor_pos hm hint, ?_⟩
  let oneVec : Fin m → ℂ := fun _ ↦ 1
  let rev := (MeasurableEquiv.neg (Fin m → ℂ)).trans (MeasurableEquiv.addLeft oneVec)
  have hcomp : Integrable (fun z : Fin m → ℂ ↦ dotsenkoFateevIntegrand m σ τ ν (rev z)) volume :=
    (((measurePreserving_add_left volume oneVec).comp
      (Measure.measurePreserving_neg volume)).integrable_comp_emb rev.measurableEmbedding).mpr hint
  refine dotsenkoFateev_sigma_floor_pos hm
    (hcomp.mono (measurable_dotsenkoFateevIntegrand m τ σ ν).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ le_of_eq ?_))
  have hrev : ∀ i : Fin m, rev z i = 1 - z i := fun i ↦ by change (1 : ℂ) + -(z i) = 1 - z i; ring
  rw [dotsenkoFateevIntegrand_def, dotsenkoFateevIntegrand_def, norm_mul, norm_mul,
    norm_prod, norm_prod, norm_prod, norm_prod]
  congr 1
  · exact Finset.prod_congr rfl fun j _ ↦ by
      rw [hrev j, show (1 : ℂ) - (1 - z j) = z j by ring, norm_mul, norm_mul, mul_comm]
  · exact Finset.prod_congr rfl fun i _ ↦ by
      rw [norm_prod, norm_prod]; exact Finset.prod_congr rfl fun j _ ↦ by
        rw [hrev i, hrev j, show (1 - z i) - (1 - z j) = z j - z i by ring, norm_fieldPow_sub_comm]

private noncomputable def trapezoidSplitBotEquiv {m n : ℕ} (hmn : m ≤ n) :
    NeretinTrapezoidSpace m (n + 1) ≃ᵐ (Fin (n + 1) → ℂ) × NeretinTrapezoidSpace m n :=
  let f : Fin (n - m + 2) ≃ Fin ((n + 1) + 1 - m) := finCongr (by omega)
  let g : Fin (n + 1 - m) ≃ Fin (n - m + 1) := finCongr (by omega)
  let fb : Fin (n + 1) ≃ Fin (m + (f (Fin.last (n - m + 1))).1) := finCongr (by dsimp [f]; omega)
  let fr : ∀ i : Fin (n - m + 1),
      Fin (m + i.1) ≃ Fin (m + (f ((Fin.last (n - m + 1)).succAbove i)).1) :=
    fun _ ↦ finCongr (by simp [f])
  ((MeasurableEquiv.piCongrLeft (fun j : Fin ((n + 1) + 1 - m) ↦ Fin (m + j.1) → ℂ) f).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun i : Fin (n - m + 2) ↦ Fin (m + (f i).1) → ℂ)
        (Fin.last (n - m + 1))).trans
      (((MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) fb).symm).prodCongr
        ((MeasurableEquiv.piCongrRight fun i ↦
            (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (fr i)).symm).trans
          (MeasurableEquiv.piCongrLeft (fun i : Fin (n - m + 1) ↦ Fin (m + i.1) → ℂ) g).symm)))

private lemma volume_preserving_trapezoidSplitBotEquiv {m n : ℕ} (hmn : m ≤ n) :
    MeasurePreserving (trapezoidSplitBotEquiv hmn) volume volume := by
  let f : Fin (n - m + 2) ≃ Fin ((n + 1) + 1 - m) := finCongr (by omega)
  let g : Fin (n + 1 - m) ≃ Fin (n - m + 1) := finCongr (by omega)
  let fb : Fin (n + 1) ≃ Fin (m + (f (Fin.last (n - m + 1))).1) := finCongr (by dsimp [f]; omega)
  let fr : ∀ i : Fin (n - m + 1),
      Fin (m + i.1) ≃ Fin (m + (f ((Fin.last (n - m + 1)).succAbove i)).1) :=
    fun _ ↦ finCongr (by simp [f])
  let eRow := fun i : Fin (n - m + 1) ↦ (MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (fr i)).symm
  have hRow : MeasurePreserving (MeasurableEquiv.piCongrRight eRow) volume volume :=
    ⟨(MeasurableEquiv.piCongrRight eRow).measurable, (volume_preserving_pi (f := fun i ↦ ⇑(eRow i))
      fun i ↦ (volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) (fr i)).symm).map_eq⟩
  rw [trapezoidSplitBotEquiv, Measure.volume_eq_prod]
  exact (((volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) fb).symm).prod
      (((volume_measurePreserving_piCongrLeft
          (fun i : Fin (n - m + 1) ↦ Fin (m + i.1) → ℂ) g).symm).comp hRow)).comp
    ((volume_preserving_piFinSuccAbove (fun i : Fin (n - m + 2) ↦ Fin (m + (f i).1) → ℂ)
        (Fin.last (n - m + 1))).comp
      (volume_measurePreserving_piCongrLeft
        (fun j : Fin ((n + 1) + 1 - m) ↦ Fin (m + j.1) → ℂ) f).symm)

private lemma ae_trapezoid_adj_ne (m n : ℕ) :
    ∀ᵐ Z : NeretinTrapezoidSpace m n,
      ∀ (j : Fin (n - m)) (α : Fin (m + j.1)) (p : Fin (m + (j.1 + 1))),
        Z ⟨j.1, by have hj := j.isLt; omega⟩ α ≠
          Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p := by
  rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro α; rw [ae_all_iff]; intro p
  let j₀ : Fin (n + 1 - m) := ⟨j.1, by have hj := j.isLt; omega⟩
  let j₁ : Fin (n + 1 - m) := ⟨j.1 + 1, by have hj := j.isLt; omega⟩
  have hjne : j₀ ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; omega
  let L : NeretinTrapezoidSpace m n →ₗ[ℝ] ℂ :=
    { toFun := fun Z ↦ Z j₀ α - Z j₁ p
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, RingHom.id_apply, smul_sub] }
  have hker_ne : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    let v0 : NeretinTrapezoidSpace m n := Pi.single j₀ (Pi.single α (1 : ℂ))
    have hmem : L v0 = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    exact one_ne_zero ((by simp [L, v0, hjne.symm] : L v0 = 1) ▸ hmem)
  refine ae_iff.mpr ?_
  rw [show {Z : NeretinTrapezoidSpace m n | ¬ (Z j₀ α ≠ Z j₁ p)} =
      (LinearMap.ker L : Set (NeretinTrapezoidSpace m n)) by
    ext Z; simp [L, LinearMap.mem_ker, sub_eq_zero]]
  exact Measure.addHaar_submodule volume L.ker hker_ne

private noncomputable def botPeelUpperFactor {m n : ℕ} (hmn : m ≤ n)
    (σ τ : Fin ((n + 1) + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin ((n + 1) - m)) → Fin (m + j.1) → FieldExponent)
    (Z' : NeretinTrapezoidSpace m n) : ℂ :=
  (∏ j : Fin (n - m), ∏ α : Fin (m + j.1),
    fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α)
      (σ ⟨j.1, by have hj := j.isLt; omega⟩ - σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ -
        θ ⟨j.1, by have hj := j.isLt; omega⟩ α) *
    fieldPow (1 - Z' ⟨j.1, by have hj := j.isLt; omega⟩ α)
      (τ ⟨j.1, by have hj := j.isLt; omega⟩ - τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ -
        θ ⟨j.1, by have hj := j.isLt; omega⟩ α)) *
  (∏ α : Fin (m + (n - m)),
    fieldPow (Z' ⟨n - m, by omega⟩ α)
      (σ ⟨n - m, by omega⟩ - σ ⟨n + 1 - m, by omega⟩ - θ ⟨n - m, by omega⟩ α) *
    fieldPow (1 - Z' ⟨n - m, by omega⟩ α)
      (τ ⟨n - m, by omega⟩ - τ ⟨n + 1 - m, by omega⟩ - θ ⟨n - m, by omega⟩ α)) *
  (∏ α : Fin (m + 0), ∏ β ∈ Finset.univ.erase α,
    fieldPow (Z' ⟨0, by omega⟩ β - Z' ⟨0, by omega⟩ α) (ν - FieldExponent.half)) *
  (∏ j : Fin (n - m),
    (∏ α : Fin (m + j.1), ∏ p : Fin (m + (j.1 + 1)),
      fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α -
        Z' ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p)
        (θ ⟨j.1, by have hj := j.isLt; omega⟩ α - FieldExponent.unit)) /
    (∏ α : Fin (m + j.1), ∏ β ∈ Finset.univ.erase α,
      fieldPow (Z' ⟨j.1, by have hj := j.isLt; omega⟩ α -
        Z' ⟨j.1, by have hj := j.isLt; omega⟩ β)
        (θ ⟨j.1, by have hj := j.isLt; omega⟩ α - FieldExponent.unit))) /
  (∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
    fieldPow (Z' ⟨n - m, by omega⟩ α - Z' ⟨n - m, by omega⟩ β)
      (θ ⟨n - m, by omega⟩ α - FieldExponent.unit))

private lemma norm_trapezoid_splitBot {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin ((n + 1) + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin ((n + 1) - m)) → Fin (m + j.1) → FieldExponent)
    (u : Fin (n + 1) → ℂ) (Z' : NeretinTrapezoidSpace m n) :
    ‖neretinTrapezoidIntegrand m (n + 1) σ τ ν θ ((trapezoidSplitBotEquiv hmn).symm (u, Z'))‖ =
      ‖botPeelUpperFactor hmn σ τ ν θ Z'‖ *
        ‖neretinMainLemmaIntegrand
          (fun α : Fin n ↦ Z' ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α))
          (σ ⟨n + 1 - m, by omega⟩) (τ ⟨n + 1 - m, by omega⟩)
          (fun α : Fin n ↦ θ ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α)) u‖ :=
  by
  let Z := (trapezoidSplitBotEquiv hmn).symm (u, Z')
  have hsymm := (trapezoidSplitBotEquiv hmn).apply_symm_apply (u, Z')
  have hZ_up : ∀ (t : ℕ) (ht : t < n + 1 - m) (α : Fin (m + t)),
      Z ⟨t, by omega⟩ α = Z' ⟨t, ht⟩ α := fun t ht α ↦ by
    have h2 : (trapezoidSplitBotEquiv hmn Z).2 ⟨t, ht⟩ α = Z' ⟨t, ht⟩ α :=
      congrFun (congrFun (congrArg Prod.snd hsymm) ⟨t, ht⟩) α
    have hsucc : ((Fin.last (n - m + 1)).succAbove ⟨t, by omega⟩).1 = t :=
      congrArg Fin.val (Fin.succAbove_of_castSucc_lt _ ⟨t, by omega⟩ (Fin.castSucc_lt_last _))
    rw [← h2]; exact (fin_row_congr Z (a := ⟨t, by omega⟩)
      (b := ⟨((Fin.last (n - m + 1)).succAbove ⟨t, by omega⟩).1,
        by have := ((Fin.last (n - m + 1)).succAbove ⟨t, by omega⟩).isLt; omega⟩)
      (Fin.ext hsucc.symm) α).trans rfl
  have hZ_bot : ∀ p : Fin (m + ((n + 1) - m)),
      Z ⟨(n + 1) - m, by omega⟩ p =
        u (Fin.cast (show m + ((n + 1) - m) = n + 1 by omega) p) := fun p ↦ by
    have h1 : (trapezoidSplitBotEquiv hmn Z).1
        (Fin.cast (show m + ((n + 1) - m) = n + 1 by omega) p) =
      u (Fin.cast (show m + ((n + 1) - m) = n + 1 by omega) p) :=
      congrFun (congrArg Prod.fst hsymm) _
    rw [← h1]; exact (fin_row_congr Z (a := ⟨(n + 1) - m, by omega⟩) (b := ⟨n - m + 1, by omega⟩)
      (Fin.ext (by dsimp; omega)) p).trans rfl
  have hZ_bot' : ∀ p : Fin (m + (n - m + 1)),
      Z ⟨n - m + 1, by omega⟩ p =
        u (Fin.cast (show m + (n - m + 1) = n + 1 by omega) p) := fun p ↦ by
    rw [fin_row_congr Z (show (⟨n - m + 1, by omega⟩ : Fin ((n + 1) + 1 - m)) =
      ⟨(n + 1) - m, by omega⟩ from Fin.ext (by dsimp; omega)) p, hZ_bot]; rfl
  change ‖neretinTrapezoidIntegrand m (n + 1) σ τ ν θ Z‖ = _
  rw [neretinTrapezoidIntegrand_def hm (by omega), botPeelUpperFactor,
    neretinMainLemmaIntegrand_def,
    prod_fin_split_last (show (n - m) + 1 = (n + 1) - m by omega) (fun j ↦
      ∏ α : Fin (m + j.1),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (σ ⟨j.1, by have hj := j.isLt; omega⟩ -
            σ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α) *
        fieldPow (1 - Z ⟨j.1, by have hj := j.isLt; omega⟩ α)
          (τ ⟨j.1, by have hj := j.isLt; omega⟩ -
            τ ⟨j.1 + 1, by have hj := j.isLt; omega⟩ - θ j α)),
    prod_fin_split_last (show (n - m) + 1 = (n + 1) - m by omega) (fun j ↦
      (∏ α : Fin (m + j.1), ∏ p : Fin (m + (j.1 + 1)),
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) (θ j α - FieldExponent.unit)) /
      (∏ α : Fin (m + j.1), ∏ β ∈ Finset.univ.erase α,
        fieldPow (Z ⟨j.1, by have hj := j.isLt; omega⟩ α -
          Z ⟨j.1, by have hj := j.isLt; omega⟩ β) (θ j α - FieldExponent.unit)))]
  have hs1 : (⟨n - m + 1, by omega⟩ : Fin ((n + 1) + 1 - m)) = ⟨n + 1 - m, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h2 : (∏ p : Fin (m + ((n + 1) - m)),
        fieldPow (Z ⟨(n + 1) - m, by omega⟩ p) (σ ⟨(n + 1) - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - Z ⟨(n + 1) - m, by omega⟩ p)
            (τ ⟨(n + 1) - m, by omega⟩ - FieldExponent.unit)) =
      ∏ p : Fin (n + 1),
        fieldPow (u p) (σ ⟨n + 1 - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - u p) (τ ⟨n + 1 - m, by omega⟩ - FieldExponent.unit) := by
    rw [← Equiv.prod_comp (finCongr (show m + ((n + 1) - m) = n + 1 by omega))]
    exact Finset.prod_congr rfl fun p _ ↦ by rw [hZ_bot p]; rfl
  have h5 : (∏ p : Fin (m + ((n + 1) - m)), ∏ q ∈ Finset.Ioi p,
        fieldPow (Z ⟨(n + 1) - m, by omega⟩ p - Z ⟨(n + 1) - m, by omega⟩ q) FieldExponent.unit) =
      ∏ p : Fin (n + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit := by
    have heb : m + ((n + 1) - m) = n + 1 := by omega
    rw [← Equiv.prod_comp (finCongr heb)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← prod_Ioi_finCongr heb p]
    exact Finset.prod_congr rfl fun q _ ↦ by rw [hZ_bot p, hZ_bot q]; rfl
  have hnum_norm : ‖∏ α : Fin (m + (n - m)), ∏ p : Fin (m + (n - m + 1)),
        fieldPow (Z' ⟨n - m, by omega⟩ α -
            u (Fin.cast (show m + (n - m + 1) = n + 1 by omega) p))
          (θ ⟨n - m, by omega⟩ α - FieldExponent.unit)‖ =
      ‖∏ α : Fin n, ∏ p : Fin (n + 1),
        fieldPow (u p - Z' ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α))
          (θ ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α) -
            FieldExponent.unit)‖ := by
    rw [norm_prod, norm_prod, ← Equiv.prod_comp (finCongr (show m + (n - m) = n by omega))]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [norm_prod, norm_prod, ← Equiv.prod_comp (finCongr (show m + (n - m + 1) = n + 1 by omega))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hcα : Fin.cast (show n = m + (n - m) by omega)
        (finCongr (show m + (n - m) = n by omega) α) = α := Fin.ext rfl
    rw [hcα, norm_fieldPow_sub_comm]; rfl
  have hZ_up' : ∀ (j : Fin (n - m)) (α : Fin (m + j.1)),
      Z ⟨j.1, by have hj := j.isLt; omega⟩ α = Z' ⟨j.1, by have hj := j.isLt; omega⟩ α :=
    fun j α ↦ hZ_up j.1 (by have hj := j.isLt; omega) α
  have hZ_up1 : ∀ (j : Fin (n - m)) (p : Fin (m + (j.1 + 1))),
      Z ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p = Z' ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p :=
    fun j p ↦ hZ_up (j.1 + 1) (by have hj := j.isLt; omega) p
  have hZ_up0 : ∀ α : Fin (m + 0), Z ⟨0, by omega⟩ α = Z' ⟨0, by omega⟩ α :=
    fun α ↦ hZ_up 0 (by omega) α
  have hZ_up_last : ∀ α : Fin (m + (n - m)), Z ⟨n - m, by omega⟩ α = Z' ⟨n - m, by omega⟩ α :=
    fun α ↦ hZ_up (n - m) (by omega) α
  simp_rw [h2, h5, hZ_bot', hZ_up', hZ_up1, hZ_up0, hZ_up_last, hs1]
  simp only [norm_mul, norm_div]
  rw [hnum_norm]; ring

private lemma botPeelUpperFactor_mul_mainRHS {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (σ τ : Fin ((n + 1) + 1 - m) → FieldExponent) (ν : FieldExponent)
    (θ : (j : Fin ((n + 1) - m)) → Fin (m + j.1) → FieldExponent)
    {Z' : NeretinTrapezoidSpace m n}
    (hw_inj : Function.Injective (Z' ⟨n - m, by omega⟩)) :
    ‖botPeelUpperFactor hmn σ τ ν θ Z'‖ *
        ‖(∏ α : Fin n,
            fieldPow (Z' ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α))
              (σ ⟨n + 1 - m, by omega⟩ +
                θ ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α) -
                FieldExponent.unit) *
            fieldPow (1 - Z' ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α))
              (τ ⟨n + 1 - m, by omega⟩ +
                θ ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α) -
                FieldExponent.unit)) *
          (∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
            fieldPow (Z' ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) β) -
              Z' ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α))
              (θ ⟨n - m, by omega⟩ (Fin.cast (show n = m + (n - m) by omega) α) -
                FieldExponent.half))‖ =
      ‖neretinTrapezoidIntegrand m n
        (fun j ↦ σ ⟨j.1, by have hj := j.isLt; omega⟩)
        (fun j ↦ τ ⟨j.1, by have hj := j.isLt; omega⟩) ν
        (fun j α ↦ θ ⟨j.1, by have hj := j.isLt; omega⟩ α) Z'‖ := by
  let w : Fin (m + (n - m)) → ℂ := Z' ⟨n - m, by omega⟩
  have heα : m + (n - m) = n := by omega
  have hcα : ∀ α : Fin (m + (n - m)), Fin.cast heα.symm (finCongr heα α) = α := fun _ ↦ Fin.ext rfl
  have hp_comb :
      (∏ α : Fin (m + (n - m)),
        fieldPow (w α) (σ ⟨n - m, by omega⟩ - σ ⟨n + 1 - m, by omega⟩ - θ ⟨n - m, by omega⟩ α) *
        fieldPow (1 - w α)
          (τ ⟨n - m, by omega⟩ - τ ⟨n + 1 - m, by omega⟩ - θ ⟨n - m, by omega⟩ α)) *
      (∏ α : Fin n,
        fieldPow (w (Fin.cast heα.symm α))
          (σ ⟨n + 1 - m, by omega⟩ + θ ⟨n - m, by omega⟩ (Fin.cast heα.symm α) -
            FieldExponent.unit) *
        fieldPow (1 - w (Fin.cast heα.symm α))
          (τ ⟨n + 1 - m, by omega⟩ + θ ⟨n - m, by omega⟩ (Fin.cast heα.symm α) -
            FieldExponent.unit)) =
      ∏ p : Fin (m + (n - m)),
        fieldPow (w p) (σ ⟨n - m, by omega⟩ - FieldExponent.unit) *
          fieldPow (1 - w p) (τ ⟨n - m, by omega⟩ - FieldExponent.unit) := by
    rw [← Equiv.prod_comp (finCongr heα) (fun α : Fin n ↦
      fieldPow (w (Fin.cast heα.symm α))
        (σ ⟨n + 1 - m, by omega⟩ + θ ⟨n - m, by omega⟩ (Fin.cast heα.symm α) - FieldExponent.unit) *
      fieldPow (1 - w (Fin.cast heα.symm α))
        (τ ⟨n + 1 - m, by omega⟩ + θ ⟨n - m, by omega⟩ (Fin.cast heα.symm α) - FieldExponent.unit)),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [hcα α, show ∀ (w₁ w₂ : ℂ) (a₁ a₂ b₁ b₂ : FieldExponent),
        (fieldPow w₁ a₁ * fieldPow w₂ b₁) * (fieldPow w₁ a₂ * fieldPow w₂ b₂) =
          fieldPow w₁ (a₁ + a₂) * fieldPow w₂ (b₁ + b₂) from fun _ _ _ _ _ _ ↦ by
      rw [fieldPow_add, fieldPow_add]; ring]
    congr 2 <;> abel
  have hvand :
      ‖∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
          fieldPow (w (Fin.cast heα.symm β) - w (Fin.cast heα.symm α))
            (θ ⟨n - m, by omega⟩ (Fin.cast heα.symm α) - FieldExponent.half)‖ /
        ‖∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
          fieldPow (w α - w β) (θ ⟨n - m, by omega⟩ α - FieldExponent.unit)‖ =
      ‖∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p, fieldPow (w p - w q) FieldExponent.unit‖ := by
    have hreindex :
        (∏ α : Fin n, ∏ β ∈ Finset.univ.erase α,
          fieldPow (w (Fin.cast heα.symm β) - w (Fin.cast heα.symm α))
            (θ ⟨n - m, by omega⟩ (Fin.cast heα.symm α) - FieldExponent.half)) =
        ∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
          fieldPow (w β - w α) (θ ⟨n - m, by omega⟩ α - FieldExponent.half) := by
      rw [← Equiv.prod_comp (finCongr heα)]
      refine Finset.prod_congr rfl fun α _ ↦ ?_
      rw [← prod_erase_finCongr heα α]
      exact Finset.prod_congr rfl fun β _ ↦ by rw [hcα α, hcα β]
    have hden_flip :
        ‖∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
            fieldPow (w α - w β) (θ ⟨n - m, by omega⟩ α - FieldExponent.unit)‖ =
          ‖∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
            fieldPow (w β - w α) (θ ⟨n - m, by omega⟩ α - FieldExponent.unit)‖ := by
      simp_rw [norm_prod, norm_fieldPow_sub_comm]
    have hden_ne : (∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
        fieldPow (w β - w α) (θ ⟨n - m, by omega⟩ α - FieldExponent.unit)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hβ ↦
        fieldPow_ne_zero (sub_ne_zero.mpr (hw_inj.ne (Finset.ne_of_mem_erase hβ))) _
    have hquot :
        (∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
          fieldPow (w β - w α) (θ ⟨n - m, by omega⟩ α - FieldExponent.half)) /
        (∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
          fieldPow (w β - w α) (θ ⟨n - m, by omega⟩ α - FieldExponent.unit)) =
        ∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p, fieldPow (w p - w q) FieldExponent.unit := by
      rw [div_eq_iff hden_ne, show (∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p,
            fieldPow (w p - w q) FieldExponent.unit) =
          ∏ α : Fin (m + (n - m)), ∏ β ∈ Finset.univ.erase α,
            fieldPow (w β - w α) FieldExponent.half by
        symm
        rw [prod_univ_erase_eq_prod_Ioi (m := m + (n - m))
            (fun α β ↦ fieldPow (w β - w α) FieldExponent.half),
          show (∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p,
              fieldPow (w q - w p) FieldExponent.half) =
            ∏ p : Fin (m + (n - m)), ∏ q ∈ Finset.Ioi p,
              fieldPow (w p - w q) FieldExponent.half from
            Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦
              fieldPow_sub_comm_half _ _,
          ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by rw [← fieldPow_add, FieldExponent.half_add_half],
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ ↦ by
          rw [← fieldPow_add]; congr 1; rw [← FieldExponent.half_add_half]; abel
    rw [hreindex, hden_flip, ← norm_div, hquot]
  rw [neretinTrapezoidIntegrand_def hm hmn, botPeelUpperFactor]
  change ‖_‖ * ‖(∏ α : Fin n, fieldPow (w _) _ * fieldPow (1 - w _) _) * _‖ = _
  rw [← hp_comb]; simp only [norm_mul, norm_div]; rw [← hvand]; ring

/-- Necessity of `\label{eq:nec}` (`main.tex` line 614): for `1 ≤ m ≤ n`, Lebesgue integrability
of `neretinTrapezoidIntegrand m n σ τ ν θ` implies `IsNeretinTrapezoidNecConv m n σ τ θ`. -/
theorem isNeretinTrapezoidNecConv_of_integrable {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {σ τ : Fin (n + 1 - m) → FieldExponent} {ν : FieldExponent}
    {θ : (j : Fin (n - m)) → Fin (m + j.1) → FieldExponent}
    (hint : Integrable (neretinTrapezoidIntegrand m n σ τ ν θ) volume) :
    IsNeretinTrapezoidNecConv m n σ τ θ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero =>
    have hsign_ne : ((-1 : ℂ) ^ (ν.diff * (m * (m - 1) / 2 : ℕ))) ≠ 0 :=
      zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hint' : Integrable (fun Z : NeretinTrapezoidSpace m m ↦
        dotsenkoFateevIntegrand m (σ ⟨0, by omega⟩) (τ ⟨0, by omega⟩) ν
          (neretinTrapezoidSelfEquiv m Z)) volume := by
      have h : Integrable (neretinTrapezoidIntegrand m m σ τ ν θ) volume := hint
      rwa [funext (neretinTrapezoidIntegrand_self hm σ τ ν θ),
        integrable_const_mul_iff hsign_ne.isUnit] at h
    obtain ⟨hσ0, hτ0⟩ := dotsenkoFateev_floor_pos_of_integrable hm
      (((volume_preserving_neretinTrapezoidSelfEquiv m).integrable_comp_emb
        (neretinTrapezoidSelfEquiv m).measurableEmbedding).mp hint')
    refine ⟨hm, le_rfl, fun j ↦ ?_, fun j ↦ ?_,
      fun j _ ↦ False.elim (by have := j.isLt; omega),
      fun j ↦ False.elim (by have := j.isLt; omega)⟩
    · have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega); rwa [hj]
    · have hj : j = ⟨0, by omega⟩ := Fin.ext (by have := j.isLt; omega); rwa [hj]
  | succ d ih =>
    let n' : ℕ := m + d
    have hmn' : m ≤ n' := Nat.le_add_right m d
    change Integrable (neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ) volume at hint
    change IsNeretinTrapezoidNecConv m (n' + 1) σ τ θ
    let e := trapezoidSplitBotEquiv hmn'
    have he := volume_preserving_trapezoidSplitBotEquiv hmn'
    let σ_last := σ ⟨n' + 1 - m, by omega⟩
    let τ_last := τ ⟨n' + 1 - m, by omega⟩
    let θ_last : Fin n' → FieldExponent :=
      fun α ↦ θ ⟨n' - m, by omega⟩ (Fin.cast (show n' = m + (n' - m) by omega) α)
    let wOf : NeretinTrapezoidSpace m n' → (Fin n' → ℂ) :=
      fun Z' α ↦ Z' ⟨n' - m, by omega⟩ (Fin.cast (show n' = m + (n' - m) by omega) α)
    have hint_prod : Integrable (fun q : (Fin (n' + 1) → ℂ) × NeretinTrapezoidSpace m n' ↦
        neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ (e.symm q))
        ((volume : Measure (Fin (n' + 1) → ℂ)).prod
          (volume : Measure (NeretinTrapezoidSpace m n'))) := by
      rw [← Measure.volume_eq_prod]
      exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hint
    have hfin_tot : ∫⁻ Z : NeretinTrapezoidSpace m (n' + 1),
        ‖neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ Z‖ₑ < ⊤ := hint.hasFiniteIntegral
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding
        (fun Z ↦ ‖neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ Z‖ₑ),
      Measure.volume_eq_prod, lintegral_prod_symm
        (fun q : (Fin (n' + 1) → ℂ) × NeretinTrapezoidSpace m n' ↦
          ‖neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ (e.symm q)‖ₑ)
        (((measurable_neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ).comp
          e.symm.measurable).eNorm).aemeasurable] at hfin_tot
    have hslice_eq : ∀ Z' : NeretinTrapezoidSpace m n',
        (∫⁻ u : Fin (n' + 1) → ℂ,
          ‖neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ (e.symm (u, Z'))‖ₑ) =
        ‖botPeelUpperFactor hmn' σ τ ν θ Z'‖ₑ *
          ∫⁻ u : Fin (n' + 1) → ℂ,
            ‖neretinMainLemmaIntegrand (wOf Z') σ_last τ_last θ_last u‖ₑ := fun Z' ↦ by
      have hpt : (fun u : Fin (n' + 1) → ℂ ↦
            ‖neretinTrapezoidIntegrand m (n' + 1) σ τ ν θ (e.symm (u, Z'))‖ₑ) =
          fun u ↦ ‖botPeelUpperFactor hmn' σ τ ν θ Z'‖ₑ *
            ‖neretinMainLemmaIntegrand (wOf Z') σ_last τ_last θ_last u‖ₑ := funext fun u ↦ by
        simp only [← ofReal_norm]
        rw [norm_trapezoid_splitBot hm hmn' σ τ ν θ u Z', ENNReal.ofReal_mul (norm_nonneg _)]
      rw [hpt, lintegral_const_mul _ (measurable_neretinMainLemmaIntegrand _ _ _ _).eNorm]
    simp_rw [hslice_eq] at hfin_tot
    have hae_fin : ∀ᵐ Z' : NeretinTrapezoidSpace m n',
        ‖botPeelUpperFactor hmn' σ τ ν θ Z'‖ₑ *
          ∫⁻ u : Fin (n' + 1) → ℂ,
            ‖neretinMainLemmaIntegrand (wOf Z') σ_last τ_last θ_last u‖ₑ < ⊤ :=
      hint_prod.prod_left_ae.mono fun Z' hZ' ↦ hslice_eq Z' ▸ hZ'.hasFiniteIntegral
    have hae_gen : ∀ᵐ Z' : NeretinTrapezoidSpace m n',
        (∀ j : Fin (n' + 1 - m), Function.Injective (Z' j) ∧
          (∀ α : Fin (m + j.1), Z' j α ≠ 0) ∧ (∀ α : Fin (m + j.1), Z' j α ≠ 1)) ∧
        (∀ (j : Fin (n' - m)) (α : Fin (m + j.1)) (p : Fin (m + (j.1 + 1))),
          Z' ⟨j.1, by have hj := j.isLt; omega⟩ α ≠
            Z' ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p) :=
      (ae_all_iff.mpr (ae_trapezoid_row_generic m n')).and (ae_trapezoid_adj_ne m n')
    have hupper_ne : ∀ Z' : NeretinTrapezoidSpace m n',
        ((∀ j : Fin (n' + 1 - m), Function.Injective (Z' j) ∧
          (∀ α : Fin (m + j.1), Z' j α ≠ 0) ∧ (∀ α : Fin (m + j.1), Z' j α ≠ 1)) ∧
        (∀ (j : Fin (n' - m)) (α : Fin (m + j.1)) (p : Fin (m + (j.1 + 1))),
          Z' ⟨j.1, by have hj := j.isLt; omega⟩ α ≠
            Z' ⟨j.1 + 1, by have hj := j.isLt; omega⟩ p)) →
        botPeelUpperFactor hmn' σ τ ν θ Z' ≠ 0 := by
      rintro Z' ⟨hrows, hadj⟩; unfold botPeelUpperFactor
      refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun α _ ↦
          mul_ne_zero (fieldPow_ne_zero ((hrows ⟨j.1, by have hj := j.isLt; omega⟩).2.1 α) _)
            (fieldPow_ne_zero
              (sub_ne_zero.mpr ((hrows ⟨j.1, by have hj := j.isLt; omega⟩).2.2 α).symm) _)
      · exact Finset.prod_ne_zero_iff.mpr fun α _ ↦
          mul_ne_zero (fieldPow_ne_zero ((hrows ⟨n' - m, by omega⟩).2.1 α) _)
            (fieldPow_ne_zero (sub_ne_zero.mpr ((hrows ⟨n' - m, by omega⟩).2.2 α).symm) _)
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hβ ↦
          fieldPow_ne_zero (sub_ne_zero.mpr
            ((hrows ⟨0, by omega⟩).1.ne (Finset.ne_of_mem_erase hβ))) _
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ div_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun p _ ↦
            fieldPow_ne_zero (sub_ne_zero.mpr (hadj j α p)) _)
          (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hβ ↦
            fieldPow_ne_zero (sub_ne_zero.mpr ((hrows ⟨j.1, by have hj := j.isLt; omega⟩).1.ne
              (Finset.ne_of_mem_erase hβ).symm)) _)
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hβ ↦
          fieldPow_ne_zero (sub_ne_zero.mpr
            ((hrows ⟨n' - m, by omega⟩).1.ne (Finset.ne_of_mem_erase hβ).symm)) _
    have : (ae (volume : Measure (NeretinTrapezoidSpace m n'))).NeBot := ae_neBot.mpr fun h0 ↦
      (isOpen_univ.measure_pos (volume : Measure (NeretinTrapezoidSpace m n'))
        ⟨(0 : NeretinTrapezoidSpace m n'), mem_univ _⟩).ne' (by simp [h0])
    obtain ⟨Z'₀, hfin₀, hgen₀⟩ := (hae_fin.and hae_gen).exists
    have hc₀_ne : ‖botPeelUpperFactor hmn' σ τ ν θ Z'₀‖ₑ ≠ 0 :=
      eNorm_ne_zero.mpr (hupper_ne Z'₀ hgen₀)
    have hint_main₀ : Integrable (neretinMainLemmaIntegrand (wOf Z'₀) σ_last τ_last θ_last)
        volume := by
      refine ⟨(measurable_neretinMainLemmaIntegrand _ _ _ _).aestronglyMeasurable, ?_⟩
      change ∫⁻ u, ‖neretinMainLemmaIntegrand (wOf Z'₀) σ_last τ_last θ_last u‖ₑ < ⊤
      exact lt_top_iff_ne_top.mpr fun htop ↦
        (lt_top_iff_ne_top.mp hfin₀) (by rw [htop, ENNReal.mul_top hc₀_ne])
    have hconv_last : IsNeretinMainLemmaConv σ_last τ_last θ_last :=
      ((integrable_neretinMainLemmaIntegrand_iff (wOf Z'₀) σ_last τ_last θ_last).mp hint_main₀).1
    have hw_gen : ∀ Z' : NeretinTrapezoidSpace m n',
        (Function.Injective (Z' ⟨n' - m, by omega⟩) ∧
          (∀ α : Fin (m + (n' - m)), Z' ⟨n' - m, by omega⟩ α ≠ 0) ∧
          (∀ α : Fin (m + (n' - m)), Z' ⟨n' - m, by omega⟩ α ≠ 1)) →
        Function.Injective (wOf Z') ∧ (∀ α : Fin n', wOf Z' α ≠ 0) ∧
          (∀ α : Fin n', wOf Z' α ≠ 1) := by
      rintro Z' ⟨hinj, h0, h1⟩
      exact ⟨fun _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val (hinj hab)),
        fun _ ↦ h0 _, fun _ ↦ h1 _⟩
    let K : ℝ := ((n' + 1).factorial : ℝ) * π ^ (n' + 1) *
      ((gammaC (FieldExponent.ofComplex σ_last.floor) *
          gammaC (FieldExponent.ofComplex τ_last.floor) *
          ∏ α : Fin n', gammaC (FieldExponent.ofComplex (θ_last α).floor)) /
        gammaC (FieldExponent.ofComplex
          ((σ_last + τ_last + ∑ α : Fin n', θ_last α).floor : ℂ))).re
    obtain ⟨hw₀_inj, hw₀_0, hw₀_1⟩ := hw_gen Z'₀ (hgen₀.1 ⟨n' - m, by omega⟩)
    have hK_ne : ENNReal.ofReal K ≠ 0 := by
      obtain ⟨hσl, hτl, hθl, hsuml⟩ := id hconv_last
      have hsum_fl : σ_last.floor + τ_last.floor + ∑ α : Fin n', (θ_last α).floor < 1 := by
        rwa [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum_finset] at hsuml
      have hrhs_ne : ‖neretinMainLemmaRHS (wOf Z'₀) (FieldExponent.ofComplex σ_last.floor)
          (FieldExponent.ofComplex τ_last.floor)
          (fun α ↦ FieldExponent.ofComplex (θ_last α).floor)‖ₑ ≠ 0 :=
        eNorm_ne_zero.mpr fun h0 ↦ (neretinMainLemmaRHS_ofComplex_real_pos
          hw₀_inj hw₀_0 hw₀_1 hσl hτl hθl hsum_fl).1.ne' (by rw [h0, zero_re])
      rw [← lintegral_norm_neretinMainLemmaIntegrand_eq_rhs hw₀_inj hw₀_0 hw₀_1 hconv_last,
        lintegral_norm_neretinMainLemmaIntegrand_eq hw₀_inj hw₀_0 hw₀_1 hconv_last] at hrhs_ne
      exact left_ne_zero_of_mul hrhs_ne
    let σ_init : Fin (n' + 1 - m) → FieldExponent :=
      fun j ↦ σ ⟨j.1, by have hj := j.isLt; omega⟩
    let τ_init : Fin (n' + 1 - m) → FieldExponent :=
      fun j ↦ τ ⟨j.1, by have hj := j.isLt; omega⟩
    let θ_init : (j : Fin (n' - m)) → Fin (m + j.1) → FieldExponent :=
      fun j α ↦ θ ⟨j.1, by have hj := j.isLt; omega⟩ α
    have hae_eval :
        (fun Z' : NeretinTrapezoidSpace m n' ↦
          ‖botPeelUpperFactor hmn' σ τ ν θ Z'‖ₑ *
            ∫⁻ u : Fin (n' + 1) → ℂ,
              ‖neretinMainLemmaIntegrand (wOf Z') σ_last τ_last θ_last u‖ₑ) =ᵐ[volume]
        fun Z' : NeretinTrapezoidSpace m n' ↦
          ENNReal.ofReal K * ‖neretinTrapezoidIntegrand m n' σ_init τ_init ν θ_init Z'‖ₑ := by
      filter_upwards [hae_gen] with Z' hgen
      obtain ⟨hw_inj, hw_0, hw_1⟩ := hw_gen Z' (hgen.1 ⟨n' - m, by omega⟩)
      rw [lintegral_norm_neretinMainLemmaIntegrand_eq hw_inj hw_0 hw_1 hconv_last,
        ← mul_assoc, mul_comm ‖botPeelUpperFactor hmn' σ τ ν θ Z'‖ₑ (ENNReal.ofReal K), mul_assoc]
      congr 1; simp only [← ofReal_norm]
      rw [← ENNReal.ofReal_mul (norm_nonneg _),
        botPeelUpperFactor_mul_mainRHS hm hmn' σ τ ν θ (hgen.1 ⟨n' - m, by omega⟩).1]
    rw [lintegral_congr_ae hae_eval, lintegral_const_mul _
      (measurable_neretinTrapezoidIntegrand m n' σ_init τ_init ν θ_init).eNorm] at hfin_tot
    have hint_init : Integrable (neretinTrapezoidIntegrand m n' σ_init τ_init ν θ_init) volume := by
      refine ⟨(measurable_neretinTrapezoidIntegrand m n' σ_init τ_init ν θ_init
          ).aestronglyMeasurable, ?_⟩
      change ∫⁻ Z', ‖neretinTrapezoidIntegrand m n' σ_init τ_init ν θ_init Z'‖ₑ < ⊤
      exact lt_top_iff_ne_top.mpr fun htop ↦
        (lt_top_iff_ne_top.mp hfin_tot) (by rw [htop, ENNReal.mul_top hK_ne])
    obtain ⟨_, _, hσ_in, hτ_in, hθ_in, hsum_in⟩ := ih hint_init
    obtain ⟨hσ_l, hτ_l, hθ_l, hsum_l⟩ := hconv_last
    refine ⟨hm, by omega, fun j ↦ ?_, fun j ↦ ?_, fun ⟨jv, hjv⟩ α ↦ ?_, fun ⟨jv, hjv⟩ ↦ ?_⟩
    · by_cases hj : j.1 < n' + 1 - m
      · exact hσ_in ⟨j.1, hj⟩
      · rwa [show j = ⟨n' + 1 - m, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega)]
    · by_cases hj : j.1 < n' + 1 - m
      · exact hτ_in ⟨j.1, hj⟩
      · rwa [show j = ⟨n' + 1 - m, by omega⟩ from Fin.ext (by have := j.isLt; dsimp; omega)]
    · by_cases hj : jv < n' - m
      · exact hθ_in ⟨jv, hj⟩ α
      · obtain rfl : jv = n' - m := by omega
        simpa [θ_last] using hθ_l (Fin.cast (show m + (n' - m) = n' by omega) α)
    · by_cases hj : jv < n' - m
      · exact hsum_in ⟨jv, hj⟩
      · obtain rfl : jv = n' - m := by omega
        have hsum_eq : (∑ α : Fin (m + (n' - m)), θ ⟨n' - m, hjv⟩ α) = ∑ α : Fin n', θ_last α := by
          rw [← Equiv.sum_comp (finCongr (show m + (n' - m) = n' by omega))]
          exact Finset.sum_congr rfl fun α _ ↦ by
            dsimp [θ_last]
            rw [show Fin.cast (show n' = m + (n' - m) by omega)
              (finCongr (show m + (n' - m) = n' by omega) α) = α from Fin.ext rfl]
        rw [show (⟨(n' - m) + 1, by omega⟩ : Fin ((n' + 1) + 1 - m)) =
          ⟨n' + 1 - m, by omega⟩ from Fin.ext (by dsimp; omega), hsum_eq]; exact hsum_l

/-- Sharpness witness for `\label{eq:nec}`: when `(σ 0).floor = 0` (`σ = ![0, ⟨5 / 8, 1⟩]`),
`neretinTrapezoidIntegrand 2 3` fails to be Lebesgue integrable even though all remaining
sufficient conditions hold with nonzero spin. -/
theorem not_integrable_neretinTrapezoidIntegrand_nonpos_sigma_witness :
    ¬ Integrable (neretinTrapezoidIntegrand 2 3 ![0, ⟨5 / 8, 1⟩] (fun _ ↦ ⟨5 / 8, 1⟩)
        ⟨5 / 8, 1⟩ (fun _ _ ↦ ⟨5 / 8, 1⟩)) volume := fun hint ↦ by
  have h0 := (isNeretinTrapezoidNecConv_of_integrable (by norm_num) (by norm_num) hint).2.2.1 0
  simp only [Matrix.cons_val_zero, FieldExponent.floor_zero] at h0; exact lt_irrefl 0 h0

/-- Sharpness witness for `\label{eq:nec}`: when the row-sum condition reaches the boundary `1`
(`(σ 1 + τ 1 + ∑ α, θ 0 α).floor = 1`), `neretinTrapezoidIntegrand 2 3` fails to be Lebesgue
integrable even though all individual exponent floors are strictly positive with nonzero spin. -/
theorem not_integrable_neretinTrapezoidIntegrand_sum_ge_one_witness :
    ¬ Integrable (neretinTrapezoidIntegrand 2 3 (fun _ ↦ ⟨3 / 4, 1⟩) (fun _ ↦ ⟨3 / 4, 1⟩)
        ⟨5 / 8, 1⟩ (fun _ _ ↦ ⟨3 / 4, 1⟩)) volume := fun hint ↦ by
  have hsum := (isNeretinTrapezoidNecConv_of_integrable (by norm_num) (by norm_num) hint).2.2.2.2.2
    0
  have hfl : (⟨3 / 4, 1⟩ : FieldExponent).floor = 1 / 4 := by
    rw [FieldExponent.floor_eq_fst_sub]; norm_num
  rw [FieldExponent.floor_add, FieldExponent.floor_add, floor_sum_finset, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hfl] at hsum; norm_num at hsum

end Papers.arxiv_2212_09112
