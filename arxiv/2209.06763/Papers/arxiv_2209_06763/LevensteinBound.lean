module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Welch Bounds and
   p-adic Zauner Conjecture", arXiv:2209.06763, https://arxiv.org/abs/2209.06763, DOI:
   https://doi.org/10.1134/S207004662403004X. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06763.BukhCoxBound

import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity

/-!
# Levenstein Bound

Formalization of the Levenstein bound (Theorem 3.6(iii) of K. Mahesh Krishna, *"p-adic Welch
Bounds and p-adic Zauner Conjecture"*, `arXiv:2209.06763`) over `ℝ` or `ℂ`: whenever
`n > gerzonBound d 𝕜`, any `n` unit vectors `τ₁, …, τₙ ∈ 𝕜^d` satisfy
`max_{j ≠ k} ‖⟪τ_j, τ_k⟫‖ ≥ √((n(m + 1) - d(md + 1)) / ((n - d)(md + 1)))`, where
`m = dim_ℝ(𝕜) / 2`.

## Main declarations

- `Papers.«arxiv-2209.06763».levenstein_bound`: Levenstein bound for `n > gerzonBound d 𝕜`.

## Source correspondence

- `P-ADIC_WELCH.tex`:
  - Theorem 3.6(iii) (`\label{LEVENSTEINBOUND}`): `Papers.«arxiv-2209.06763».levenstein_bound`.
-/

@[expose] public section

namespace Papers.arxiv_2209_06763

section LevensteinBound

private lemma complex_ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm]
  apply Complex.ext <;> simp [Complex.normSq_apply]
  ring

private lemma real_gegenbauer_four_eval_aux {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    (Polynomial.sphericalGegenbauerPoly ℝ d 4).eval t =
      (((d : ℝ) + 4) * ((d : ℝ) + 2) * t ^ 4 - 6 * ((d : ℝ) + 2) * t ^ 2 + 3) /
        (((d : ℝ) + 1) * ((d : ℝ) - 1)) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdp1 : (d : ℝ) + 1 ≠ 0 := by linarith
  have hp2 : (Polynomial.sphericalGegenbauerPoly ℝ d 2).eval t =
      ((d : ℝ) * t ^ 2 - 1) / ((d : ℝ) - 1) := by
    rw [Polynomial.sphericalGegenbauerPoly_two]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, div_eq_mul_inv]
  have hp3 : (Polynomial.sphericalGegenbauerPoly ℝ d 3).eval t =
      (((d : ℝ) + 2) * t ^ 3 - 3 * t) / ((d : ℝ) - 1) := by
    rw [Polynomial.sphericalGegenbauerPoly_add_two ℝ d 1]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.sphericalGegenbauerPoly_one, hp2, Nat.cast_one]
    rw [show (1 : ℝ) + (d : ℝ) - 1 = (d : ℝ) by ring]
    field_simp [hd1, hd0]
    ring
  rw [Polynomial.sphericalGegenbauerPoly_add_two ℝ d 2]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    hp3, hp2, Nat.cast_ofNat]
  rw [show (2 : ℝ) + (d : ℝ) - 1 = (d : ℝ) + 1 by ring]
  field_simp [hd1, hdp1]
  ring

private lemma real_gegenbauer_four_ineq {n d : ℕ} (hd : 2 ≤ d)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      (((d : ℝ) + 4) * ((d : ℝ) + 2) * (inner ℝ (τ j) (τ k)) ^ 4 -
        6 * ((d : ℝ) + 2) * (inner ℝ (τ j) (τ k)) ^ 2 + 3) := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hP4 := InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg
    (E := EuclideanSpace ℝ (Fin d)) hdim 4 Finset.univ (fun _ ↦ (1 : ℝ)) τ (fun j _ ↦ hτ j)
  simp only [finrank_euclideanSpace_fin, one_mul] at hP4
  have hden : (0 : ℝ) < ((d : ℝ) + 1) * ((d : ℝ) - 1) := by nlinarith
  have hmul := mul_nonneg hP4 hden.le
  rw [Finset.sum_mul] at hmul
  refine hmul.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_gegenbauer_four_eval_aux hd, div_mul_cancel₀ _ hden.ne']

private lemma real_sum_sq_ge {n d : ℕ} (hd : 2 ≤ d)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    (n : ℝ) ^ 2 / (d : ℝ) ≤ ∑ j : Fin n, ∑ k : Fin n, (inner ℝ (τ j) (τ k)) ^ 2 := by
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hP2 := InnerProductSpace.sum_sphericalGegenbauerPoly_nonneg
    (E := EuclideanSpace ℝ (Fin d)) hdim 2 Finset.univ (fun _ ↦ (1 : ℝ)) τ (fun j _ ↦ hτ j)
  simp only [finrank_euclideanSpace_fin, one_mul, Polynomial.sphericalGegenbauerPoly_two,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at hP2
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hmul := mul_nonneg hP2 hd1.le
  rw [Finset.sum_mul] at hmul
  have hsum : ∑ j : Fin n, ∑ k : Fin n, ((d : ℝ) * (inner ℝ (τ j) (τ k)) ^ 2 - 1) =
      (d : ℝ) * (∑ j : Fin n, ∑ k : Fin n, (inner ℝ (τ j) (τ k)) ^ 2) - (n : ℝ) ^ 2 := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    ring
  have hrewrite : (∑ j : Fin n, (∑ k : Fin n, ((d : ℝ) * (inner ℝ (τ j) (τ k)) ^ 2 - 1) *
      ((d : ℝ) - 1)⁻¹) * ((d : ℝ) - 1)) =
      ∑ j : Fin n, ∑ k : Fin n, ((d : ℝ) * (inner ℝ (τ j) (τ k)) ^ 2 - 1) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ inv_mul_cancel_right₀ hd1.ne' _
  rw [hrewrite, hsum] at hmul
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < d)]
  linarith

private lemma levenstein_real {n d : ℕ} (hdn : gerzonBound d ℝ < n)
    {τ : Fin n → EuclideanSpace ℝ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    Real.sqrt (((n : ℝ) * (1 / 2 + 1) - (d : ℝ) * (1 / 2 * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * (1 / 2 * (d : ℝ) + 1))) ≤
      maxOffDiag (fun j k ↦ ‖inner ℝ (τ j) (τ k)‖) := by
  have hd_pos : 0 < d := pos_dim_of_gerzon_lt hdn hτ
  have hd_le_n : d < n := lt_of_le_of_lt (dim_le_gerzonBound d) hdn
  let c : ℝ := maxOffDiag (fun j k ↦ ‖inner ℝ (τ j) (τ k)‖)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with h1 | hd2
  · subst h1
    rw [gerzonBound_real] at hdn
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hnorm0 : ∀ j : Fin n, ‖τ j 0‖ = 1 := fun j ↦ by
      have hn := hτ j
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at hn
      exact hn
    have hinner1 : ‖inner ℝ (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩)‖ = 1 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Fin.sum_univ_one, norm_mul, hnorm0 ⟨0, by omega⟩, hnorm0 ⟨1, by omega⟩, mul_one]
    have hc_ge : 1 ≤ c := hinner1.symm.trans_le
      (le_maxOffDiag (fun j k ↦ ‖inner ℝ (τ j) (τ k)‖) h01)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hid : ((n : ℝ) * (1 / 2 + 1) - (1 : ℕ) * (1 / 2 * (1 : ℕ) + 1)) /
        (((n : ℝ) - (1 : ℕ)) * (1 / 2 * (1 : ℕ) + 1)) = 1 := by
      push_cast
      field_simp [hn1]
    rw [hid, Real.sqrt_one]
    exact hc_ge
  · have hn_gt : 1 < n := by omega
    have hc_nn : 0 ≤ c := by
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact (norm_nonneg _).trans (le_maxOffDiag (fun a b ↦ ‖inner ℝ (τ a) (τ b)‖) h01)
    refine Real.sqrt_le_iff.mpr ⟨hc_nn, ?_⟩
    let M : ℝ := c ^ 2
    have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < n := by exact_mod_cast hd_le_n
      linarith
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hid_target : ((n : ℝ) * (1 / 2 + 1) - (d : ℝ) * (1 / 2 * (d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * (1 / 2 * (d : ℝ) + 1)) =
        (3 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 2)) / (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 2)) := by
      have h1 : (n : ℝ) - d ≠ 0 := hnd_pos.ne'
      have h2 : (d : ℝ) + 2 ≠ 0 := by linarith
      have h3 : 1 / 2 * (d : ℝ) + 1 ≠ 0 := by linarith
      field_simp [h1, h2, h3]
      ring
    rw [hid_target]
    by_cases hM : 6 / ((d : ℝ) + 4) ≤ M
    · have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hlt3 : (3 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 2)) /
          (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 2)) ≤ 3 / ((d : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith [hd_sq]
      have h3_6 : 3 / ((d : ℝ) + 2) ≤ 6 / ((d : ℝ) + 4) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact hlt3.trans (h3_6.trans hM)
    · push Not at hM
      let u : Fin n → Fin n → ℝ := fun j k ↦ (inner ℝ (τ j) (τ k)) ^ 2
      have hu_diag : ∀ j : Fin n, u j j = 1 := fun j ↦ by
        simp [u, hτ j]
      have hu_off : ∀ j k : Fin n, j ≠ k → u j k ≤ M := fun j k hjk ↦ by
        have hle := le_maxOffDiag (fun a b ↦ ‖inner ℝ (τ a) (τ b)‖) hjk
        dsimp [u, M]
        rw [← sq_abs (inner ℝ (τ j) (τ k)), ← Real.norm_eq_abs]
        exact sq_le_sq' (by linarith [norm_nonneg (inner ℝ (τ j) (τ k))]) hle
      have hu_sum_le : ∑ j : Fin n, ∑ k : Fin n, u j k ^ 2 ≤
          (n : ℝ) * (1 - M) + M * ∑ j : Fin n, ∑ k : Fin n, u j k := by
        have hpt : ∀ j k : Fin n, u j k ^ 2 ≤ (if j = k then 1 - M else 0) + M * u j k :=
          fun j k ↦ by
            by_cases hjk : j = k
            · subst hjk; simp [hu_diag j]
            · simp only [hjk, ↓reduceIte, zero_add]
              nlinarith [sq_nonneg (inner ℝ (τ j) (τ k)), hu_off j k hjk]
        calc ∑ j : Fin n, ∑ k : Fin n, u j k ^ 2
            ≤ ∑ j : Fin n, ∑ k : Fin n, ((if j = k then 1 - M else 0) + M * u j k) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpt j k
          _ = (n : ℝ) * (1 - M) + M * ∑ j : Fin n, ∑ k : Fin n, u j k := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hG := real_gegenbauer_four_ineq hd2 hτ
      have hG' : 0 ≤ ((d : ℝ) + 4) * ((d : ℝ) + 2) * (∑ j : Fin n, ∑ k : Fin n, u j k ^ 2) -
          6 * ((d : ℝ) + 2) * (∑ j : Fin n, ∑ k : Fin n, u j k) + 3 * (n : ℝ) ^ 2 := by
        have hrew : (∑ j : Fin n, ∑ k : Fin n,
            (((d : ℝ) + 4) * ((d : ℝ) + 2) * (inner ℝ (τ j) (τ k)) ^ 4 -
              6 * ((d : ℝ) + 2) * (inner ℝ (τ j) (τ k)) ^ 2 + 3)) =
            ((d : ℝ) + 4) * ((d : ℝ) + 2) * (∑ j : Fin n, ∑ k : Fin n, u j k ^ 2) -
              6 * ((d : ℝ) + 2) * (∑ j : Fin n, ∑ k : Fin n, u j k) + 3 * (n : ℝ) ^ 2 := by
          have hpow4 : ∀ j k : Fin n, (inner ℝ (τ j) (τ k)) ^ 4 = u j k ^ 2 := fun j k ↦ by
            dsimp [u]; ring
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hpow4]
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        linarith
      have hstep1 : 0 ≤ ((d : ℝ) + 2) * (((d : ℝ) + 4) * M - 6) *
            (∑ j : Fin n, ∑ k : Fin n, u j k) +
          ((d : ℝ) + 4) * ((d : ℝ) + 2) * (n : ℝ) * (1 - M) + 3 * (n : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hu_sum_le
          (show 0 ≤ ((d : ℝ) + 4) * ((d : ℝ) + 2) by positivity)
        linarith
      have hcoeff_np : ((d : ℝ) + 2) * (((d : ℝ) + 4) * M - 6) ≤ 0 := by
        have hlt6 : ((d : ℝ) + 4) * M < 6 := (lt_div_iff₀' (by linarith)).mp hM
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hS2 := real_sum_sq_ge hd2 hτ
      have hstep2 : 0 ≤ ((d : ℝ) + 2) * (((d : ℝ) + 4) * M - 6) * ((n : ℝ) ^ 2 / (d : ℝ)) +
          ((d : ℝ) + 4) * ((d : ℝ) + 2) * (n : ℝ) * (1 - M) + 3 * (n : ℝ) ^ 2 := by
        have hm := mul_le_mul_of_nonpos_left hS2 hcoeff_np
        linarith
      have hfac : ((d : ℝ) + 2) * (((d : ℝ) + 4) * M - 6) * ((n : ℝ) ^ 2 / (d : ℝ)) +
            ((d : ℝ) + 4) * ((d : ℝ) + 2) * (n : ℝ) * (1 - M) + 3 * (n : ℝ) ^ 2 =
          ((n : ℝ) * ((d : ℝ) + 4) / (d : ℝ)) *
            (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 2) * M -
              (3 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 2))) := by
        field_simp [show (d : ℝ) ≠ 0 by linarith]
        ring
      rw [hfac] at hstep2
      have hfac_pos : 0 < (n : ℝ) * ((d : ℝ) + 4) / (d : ℝ) := by positivity
      have hmain : 0 ≤ ((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 2) * M -
          (3 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 2)) :=
        nonneg_of_mul_nonneg_right hstep2 hfac_pos
      rw [div_le_iff₀ (by positivity)]
      linarith

private lemma complex_fourth_order_pos {n d : ℕ} (hd : 2 ≤ d)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    0 ≤ ∑ j : Fin n, ∑ k : Fin n,
      (‖inner ℂ (τ j) (τ k)‖ ^ 4 - 4 / ((d : ℝ) + 2) * ‖inner ℂ (τ j) (τ k)‖ ^ 2 +
        2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) := by
  classical
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  let α : ℂ := 1 / ((d : ℂ) + 2)
  let β : ℂ := 1 / (((d : ℂ) + 1) * ((d : ℂ) + 2))
  let δ : Fin d → Fin d → ℂ := fun a b ↦ if a = b then 1 else 0
  have hδL : ∀ (a : Fin d) (f : Fin d → ℂ), ∑ b : Fin d, δ a b * f b = f a := fun a f ↦ by
    simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hδR : ∀ (b : Fin d) (f : Fin d → ℂ), ∑ a : Fin d, δ a b * f a = f b := fun b f ↦ by
    simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let Z : EuclideanSpace ℂ (Fin d) → Fin d → Fin d → Fin d → Fin d → ℂ :=
    fun x a b c e ↦
      x a * star (x b) * x c * star (x e) -
      α * (δ a b * (x c * star (x e)) + δ a e * (x c * star (x b)) +
           δ c b * (x a * star (x e)) + δ c e * (x a * star (x b))) +
      β * (δ a b * δ c e + δ a e * δ c b)
  have hZ_swap_13 : ∀ x a b c e, Z x a b c e = Z x c b a e := fun x a b c e ↦ by
    dsimp [Z]; ring
  have hZ_swap_24 : ∀ x a b c e, Z x a b c e = Z x a e c b := fun x a b c e ↦ by
    dsimp [Z]; ring
  have hunit_dot : ∀ x : EuclideanSpace ℂ (Fin d), ‖x‖ = 1 →
      ∑ a : Fin d, x a * star (x a) = 1 := fun x hx ↦ by
    have hre : ((∑ a : Fin d, x a * star (x a)) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun a _ ↦ (complex_ofReal_norm_sq (x a)).symm
    rw [hre, hx, one_pow, Complex.ofReal_one]
  have hZ_trace12 : ∀ (x : EuclideanSpace ℂ (Fin d)), ‖x‖ = 1 →
      ∀ c e : Fin d, ∑ a : Fin d, Z x a a c e = 0 := fun x hx c e ↦ by
    have hdot := hunit_dot x hx
    have h1 : ∑ a : Fin d, x a * star (x a) * x c * star (x e) = x c * star (x e) := by
      have hrew : ∀ a : Fin d, x a * star (x a) * x c * star (x e) =
          (x a * star (x a)) * (x c * star (x e)) := fun a ↦ by ring
      simp_rw [hrew, ← Finset.sum_mul, hdot, one_mul]
    have h2 : ∑ a : Fin d, (δ a a * (x c * star (x e)) + δ a e * (x c * star (x a)) +
        δ c a * (x a * star (x e)) + δ c e * (x a * star (x a))) =
        ((d : ℂ) + 2) * (x c * star (x e)) + δ c e := by
      simp_rw [Finset.sum_add_distrib]
      have s1 : ∑ a : Fin d, δ a a * (x c * star (x e)) = (d : ℂ) * (x c * star (x e)) := by
        simp [δ]
      have s2 : ∑ a : Fin d, δ a e * (x c * star (x a)) = x c * star (x e) := by
        simpa using hδR e (fun a ↦ x c * star (x a))
      have s3 : ∑ a : Fin d, δ c a * (x a * star (x e)) = x c * star (x e) :=
        hδL c (fun a ↦ x a * star (x e))
      have s4 : ∑ a : Fin d, δ c e * (x a * star (x a)) = δ c e := by
        rw [← Finset.mul_sum, hdot, mul_one]
      rw [s1, s2, s3, s4]; ring
    have h3 : ∑ a : Fin d, (δ a a * δ c e + δ a e * δ c a) = ((d : ℂ) + 1) * δ c e := by
      simp_rw [Finset.sum_add_distrib]
      have t1 : ∑ a : Fin d, δ a a * δ c e = (d : ℂ) * δ c e := by simp [δ]
      have t2 : ∑ a : Fin d, δ a e * δ c a = δ c e := by
        simpa using hδR e (fun a ↦ δ c a)
      rw [t1, t2]; ring
    simp only [Z, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2, h3]
    have hd2 : (d : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : d + 2 ≠ 0)
    have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
    dsimp [α, β]
    field_simp [hd2, hd1]
    ring
  have hZ_inner : ∀ (x y : EuclideanSpace ℂ (Fin d)), ‖x‖ = 1 → ‖y‖ = 1 →
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d, star (Z x a b c e) * Z y a b c e =
        ((‖inner ℂ x y‖ ^ 4 - 4 / ((d : ℝ) + 2) * ‖inner ℂ x y‖ ^ 2 +
          2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) : ℝ) : ℂ) := fun x y hx hy ↦ by
    have hZ_trace14 : ∀ b c : Fin d, ∑ a : Fin d, star (Z x a b c a) = 0 := fun b c ↦ by
      rw [← star_sum]
      have : ∑ a : Fin d, Z x a b c a = 0 := by
        simp_rw [hZ_swap_24 x _ b c _, hZ_trace12 x hx]
      rw [this, star_zero]
    have hZ_trace32 : ∀ a e : Fin d, ∑ c : Fin d, star (Z x a c c e) = 0 := fun a e ↦ by
      rw [← star_sum]
      have : ∑ c : Fin d, Z x a c c e = 0 := by
        simp_rw [hZ_swap_13 x a _ _ e, hZ_trace12 x hx]
      rw [this, star_zero]
    have hZ_trace34 : ∀ a b : Fin d, ∑ c : Fin d, star (Z x a b c c) = 0 := fun a b ↦ by
      rw [← star_sum]
      have : ∑ c : Fin d, Z x a b c c = 0 := by
        have hrew : ∀ c : Fin d, Z x a b c c = Z x c c a b := fun c ↦ by
          rw [hZ_swap_13 x a b c c, hZ_swap_24 x c b a c]
        simp_rw [hrew, hZ_trace12 x hx]
      rw [this, star_zero]
    have hZ_trace12_star : ∀ c e : Fin d, ∑ a : Fin d, star (Z x a a c e) = 0 := fun c e ↦ by
      rw [← star_sum, hZ_trace12 x hx, star_zero]
    have hdrop1 : ∀ M : Fin d → Fin d → ℂ,
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z x a b c e) * (δ a b * M c e) = 0 := fun M ↦ by
      have hfac : ∀ a b : Fin d, (∑ c : Fin d, ∑ e : Fin d,
          star (Z x a b c e) * (δ a b * M c e)) =
          δ a b * ∑ c : Fin d, ∑ e : Fin d, star (Z x a b c e) * M c e := fun a b ↦ by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
      simp_rw [hfac, hδL]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp_rw [← Finset.sum_mul, hZ_trace12_star, zero_mul]
    have hdrop2 : ∀ M : Fin d → Fin d → ℂ,
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z x a b c e) * (δ a e * M c b) = 0 := fun M ↦ by
      have hin : ∀ a b c : Fin d, (∑ e : Fin d,
          star (Z x a b c e) * (δ a e * M c b)) = star (Z x a b c a) * M c b := fun a b c ↦ by
        simp_rw [show ∀ e : Fin d, star (Z x a b c e) * (δ a e * M c b) =
          δ a e * (star (Z x a b c e) * M c b) from fun e ↦ by ring, hδL]
      simp_rw [hin]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp_rw [← Finset.sum_mul, hZ_trace14, zero_mul]
    have hdrop3 : ∀ M : Fin d → Fin d → ℂ,
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z x a b c e) * (δ c b * M a e) = 0 := fun M ↦ by
      have hfac : ∀ a b c : Fin d, (∑ e : Fin d,
          star (Z x a b c e) * (δ c b * M a e)) =
          δ c b * ∑ e : Fin d, star (Z x a b c e) * M a e := fun a b c ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ ↦ by ring
      simp_rw [hfac, hδR]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      simp_rw [← Finset.sum_mul, hZ_trace32, zero_mul]
    have hdrop4 : ∀ M : Fin d → Fin d → ℂ,
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z x a b c e) * (δ c e * M a b) = 0 := fun M ↦ by
      have hin : ∀ a b c : Fin d, (∑ e : Fin d,
          star (Z x a b c e) * (δ c e * M a b)) = star (Z x a b c c) * M a b := fun a b c ↦ by
        simp_rw [show ∀ e : Fin d, star (Z x a b c e) * (δ c e * M a b) =
          δ c e * (star (Z x a b c e) * M a b) from fun e ↦ by ring, hδL]
      simp_rw [hin]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp_rw [← Finset.sum_mul, hZ_trace34, zero_mul]
    have hsplit_Z : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        star (Z x a b c e) * Z y a b c e =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z x a b c e) * (y a * star (y b) * y c * star (y e)) := by
      have hZ_eq : ∀ a b c e : Fin d,
          star (Z x a b c e) * Z y a b c e =
          star (Z x a b c e) * (y a * star (y b) * y c * star (y e)) -
          α * (star (Z x a b c e) * (δ a b * (y c * star (y e)))) -
          α * (star (Z x a b c e) * (δ a e * (y c * star (y b)))) -
          α * (star (Z x a b c e) * (δ c b * (y a * star (y e)))) -
          α * (star (Z x a b c e) * (δ c e * (y a * star (y b)))) +
          β * (star (Z x a b c e) * (δ a b * δ c e)) +
          β * (star (Z x a b c e) * (δ a e * δ c b)) := fun a b c e ↦ by
        dsimp [Z]; ring
      simp_rw [hZ_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hdrop1 (fun c e ↦ y c * star (y e)), hdrop2 (fun c b ↦ y c * star (y b)),
        hdrop3 (fun a e ↦ y a * star (y e)), hdrop4 (fun a b ↦ y a * star (y b)),
        hdrop1 (fun c e ↦ δ c e), hdrop2 (fun c b ↦ δ c b)]
      ring
    rw [hsplit_Z]
    let u : ℂ := ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ)
    have hu_eq : u = (∑ a : Fin d, star (x a) * y a) * (∑ b : Fin d, x b * star (y b)) := by
      have hid : ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) = inner ℂ x y * star (inner ℂ x y) :=
        complex_ofReal_norm_sq _
      have hin : inner ℂ x y = ∑ a : Fin d, star (x a) * y a := by
        simp only [PiLp.inner_apply, RCLike.inner_apply]
        exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
      rw [show u = ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) from rfl, hid, hin, star_sum]
      congr 1
      exact Finset.sum_congr rfl fun b _ ↦ by rw [star_mul, star_star, mul_comm]
    have hdot_y : ∑ a : Fin d, y a * star (y a) = 1 := hunit_dot y hy
    have hstar_a : starRingEnd ℂ α = α := by
      dsimp [α]
      simp only [map_div₀, map_add, map_natCast, map_ofNat, map_one]
    have hstar_b : starRingEnd ℂ β = β := by
      dsimp [β]
      simp only [map_div₀, map_mul, map_add, map_natCast, map_ofNat, map_one]
    have hstar_d : ∀ i j : Fin d, starRingEnd ℂ (δ i j) = δ i j := fun i j ↦ by
      by_cases hij : i = j <;> simp [δ, hij]
    have hexp_star : ∀ a b c e : Fin d,
        star (Z x a b c e) * (y a * star (y b) * y c * star (y e)) =
        (star (x a) * y a) * (x b * star (y b)) * (star (x c) * y c) * (x e * star (y e)) -
        α * ((δ a b * (y a * star (y b))) * (star (x c) * y c) * (x e * star (y e))) -
        α * ((δ a e * (y a * star (y e))) * (star (x c) * y c) * (x b * star (y b))) -
        α * ((δ c b * (y c * star (y b))) * (star (x a) * y a) * (x e * star (y e))) -
        α * ((δ c e * (y c * star (y e))) * (star (x a) * y a) * (x b * star (y b))) +
        β * ((δ a b * (y a * star (y b))) * (δ c e * (y c * star (y e)))) +
        β * ((δ a e * (y a * star (y e))) * (δ c b * (y c * star (y b)))) := fun a b c e ↦ by
      dsimp [Z]
      simp only [map_add, map_sub, map_mul, Complex.conj_conj, hstar_a, hstar_b, hstar_d]
      change ((starRingEnd ℂ) (x a) * x b * (starRingEnd ℂ) (x c) * x e -
          α * (δ a b * ((starRingEnd ℂ) (x c) * x e) + δ a e * ((starRingEnd ℂ) (x c) * x b) +
            δ c b * ((starRingEnd ℂ) (x a) * x e) + δ c e * ((starRingEnd ℂ) (x a) * x b)) +
          β * (δ a b * δ c e + δ a e * δ c b)) *
        (y a * (starRingEnd ℂ) (y b) * y c * (starRingEnd ℂ) (y e)) = _
      ring
    have hT0 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (star (x a) * y a) * (x b * star (y b)) * (star (x c) * y c) * (x e * star (y e)) =
        u ^ 2 := by
      have h4 : ∀ a b c : Fin d,
          (∑ e : Fin d, (star (x a) * y a) * (x b * star (y b)) * (star (x c) * y c) *
            (x e * star (y e))) =
          (star (x a) * y a) * (x b * star (y b)) * (star (x c) * y c) *
            (∑ e : Fin d, x e * star (y e)) := fun a b c ↦ (Finset.mul_sum _ _ _).symm
      have h3 : ∀ a b : Fin d,
          (∑ c : Fin d, (star (x a) * y a) * (x b * star (y b)) * (star (x c) * y c)) =
          (star (x a) * y a) * (x b * star (y b)) * (∑ c : Fin d, star (x c) * y c) :=
        fun a b ↦ (Finset.mul_sum _ _ _).symm
      have h2 : ∀ a : Fin d,
          (∑ b : Fin d, (star (x a) * y a) * (x b * star (y b))) =
          (star (x a) * y a) * (∑ b : Fin d, x b * star (y b)) :=
        fun a ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [h4, ← Finset.sum_mul, h3, ← Finset.sum_mul, h2, ← Finset.sum_mul]
      rw [hu_eq]; ring
    have hT1 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * (y a * star (y b))) * (star (x c) * y c) * (x e * star (y e)) = u := by
      have hin : ∀ a b c : Fin d, (∑ e : Fin d,
          (δ a b * (y a * star (y b))) * (star (x c) * y c) * (x e * star (y e))) =
          (δ a b * (y a * star (y b))) * (star (x c) * y c) *
            (∑ e : Fin d, x e * star (y e)) :=
        fun a b c ↦ (Finset.mul_sum _ _ _).symm
      have h1 : ∀ a b : Fin d, (∑ c : Fin d,
          (δ a b * (y a * star (y b))) * (star (x c) * y c) *
            (∑ e : Fin d, x e * star (y e))) =
          δ a b * ((y a * star (y b)) *
            ((∑ c : Fin d, star (x c) * y c) * (∑ e : Fin d, x e * star (y e)))) := fun a b ↦ by
        simp_rw [show ∀ c : Fin d,
          (δ a b * (y a * star (y b))) * (star (x c) * y c) * (∑ e : Fin d, x e * star (y e)) =
          (δ a b * ((y a * star (y b)) * (∑ e : Fin d, x e * star (y e)))) * (star (x c) * y c)
          from fun c ↦ by ring, ← Finset.mul_sum]
        ring
      simp_rw [hin, h1, hδL, ← Finset.sum_mul, hdot_y, one_mul, ← hu_eq]
    have hT2 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a e * (y a * star (y e))) * (star (x c) * y c) * (x b * star (y b)) = u := by
      have hin : ∀ a b c : Fin d, (∑ e : Fin d,
          (δ a e * (y a * star (y e))) * (star (x c) * y c) * (x b * star (y b))) =
          (y a * star (y a)) * (star (x c) * y c) * (x b * star (y b)) := fun a b c ↦ by
        simp_rw [show ∀ e : Fin d,
          (δ a e * (y a * star (y e))) * (star (x c) * y c) * (x b * star (y b)) =
          δ a e * ((y a * star (y e)) * (star (x c) * y c) * (x b * star (y b))) from
          fun e ↦ by ring, hδL]
      have h3 : ∀ a b : Fin d, (∑ c : Fin d,
          (y a * star (y a)) * (star (x c) * y c) * (x b * star (y b))) =
          (y a * star (y a)) * (x b * star (y b)) * (∑ c : Fin d, star (x c) * y c) :=
        fun a b ↦ by
          simp_rw [show ∀ c : Fin d,
            (y a * star (y a)) * (star (x c) * y c) * (x b * star (y b)) =
            ((y a * star (y a)) * (x b * star (y b))) * (star (x c) * y c) from
            fun c ↦ by ring, ← Finset.mul_sum]
      have h2 : ∀ a : Fin d, (∑ b : Fin d, (y a * star (y a)) * (x b * star (y b))) =
          (y a * star (y a)) * (∑ b : Fin d, x b * star (y b)) :=
        fun a ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hin, h3, ← Finset.sum_mul, h2, ← Finset.sum_mul, hdot_y, one_mul, hu_eq, mul_comm]
    have hT3 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ c b * (y c * star (y b))) * (star (x a) * y a) * (x e * star (y e)) = u := by
      have hin : ∀ a b c : Fin d, (∑ e : Fin d,
          (δ c b * (y c * star (y b))) * (star (x a) * y a) * (x e * star (y e))) =
          δ c b * ((y c * star (y b)) * (star (x a) * y a) * (∑ e : Fin d, x e * star (y e))) :=
        fun a b c ↦ by rw [← Finset.mul_sum]; ring
      have h2 : ∀ a : Fin d, (∑ b : Fin d,
          (y b * star (y b)) * (star (x a) * y a) * (∑ e : Fin d, x e * star (y e))) =
          ((star (x a) * y a) * (∑ e : Fin d, x e * star (y e))) *
            (∑ b : Fin d, y b * star (y b)) := fun a ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hin, hδR, h2, hdot_y, mul_one, ← Finset.sum_mul, ← hu_eq]
    have hT4 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ c e * (y c * star (y e))) * (star (x a) * y a) * (x b * star (y b)) = u := by
      have hin : ∀ a b c : Fin d, (∑ e : Fin d,
          (δ c e * (y c * star (y e))) * (star (x a) * y a) * (x b * star (y b))) =
          (y c * star (y c)) * ((star (x a) * y a) * (x b * star (y b))) := fun a b c ↦ by
        simp_rw [show ∀ e : Fin d,
          (δ c e * (y c * star (y e))) * (star (x a) * y a) * (x b * star (y b)) =
          δ c e * ((y c * star (y e)) * ((star (x a) * y a) * (x b * star (y b)))) from
          fun e ↦ by ring, hδL]
      have h3 : ∀ a b : Fin d, (∑ c : Fin d,
          (y c * star (y c)) * ((star (x a) * y a) * (x b * star (y b)))) =
          (star (x a) * y a) * (x b * star (y b)) := fun a b ↦ by
        rw [← Finset.sum_mul, hdot_y, one_mul]
      have h2 : ∀ a : Fin d, (∑ b : Fin d, (star (x a) * y a) * (x b * star (y b))) =
          (star (x a) * y a) * (∑ b : Fin d, x b * star (y b)) :=
        fun a ↦ (Finset.mul_sum _ _ _).symm
      simp_rw [hin, h3, h2, ← Finset.sum_mul, ← hu_eq]
    have hB1 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a b * (y a * star (y b))) * (δ c e * (y c * star (y e))) = 1 := by
      have hin1 : ∀ a b c : Fin d, (∑ e : Fin d,
          (δ a b * (y a * star (y b))) * (δ c e * (y c * star (y e)))) =
          δ a b * ((y a * star (y b)) * (y c * star (y c))) := fun a b c ↦ by
        simp_rw [show ∀ e : Fin d,
          (δ a b * (y a * star (y b))) * (δ c e * (y c * star (y e))) =
          δ c e * ((δ a b * (y a * star (y b))) * (y c * star (y e))) from
          fun e ↦ by ring, hδL]
        ring
      have h2 : ∀ a b : Fin d, (∑ c : Fin d, δ a b * ((y a * star (y b)) * (y c * star (y c)))) =
          δ a b * (y a * star (y b)) := fun a b ↦ by
        simp_rw [← Finset.mul_sum, hdot_y, mul_one]
      simp_rw [hin1, h2, hδL, hdot_y]
    have hB2 : ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        (δ a e * (y a * star (y e))) * (δ c b * (y c * star (y b))) = 1 := by
      have hin1 : ∀ a b c : Fin d, (∑ e : Fin d,
          (δ a e * (y a * star (y e))) * (δ c b * (y c * star (y b)))) =
          δ c b * ((y a * star (y a)) * (y c * star (y b))) := fun a b c ↦ by
        simp_rw [show ∀ e : Fin d,
          (δ a e * (y a * star (y e))) * (δ c b * (y c * star (y b))) =
          δ a e * ((y a * star (y e)) * (δ c b * (y c * star (y b)))) from
          fun e ↦ by ring, hδL]
        ring
      have h2 : ∀ a b : Fin d, (∑ c : Fin d, δ c b * ((y a * star (y a)) * (y c * star (y b)))) =
          (y a * star (y a)) * (y b * star (y b)) := fun a b ↦ hδR b _
      simp_rw [hin1, h2, ← Finset.mul_sum, hdot_y, mul_one, hdot_y]
    simp_rw [hexp_star, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum (a := α), ← Finset.mul_sum (a := β), hT0, hT1, hT2, hT3, hT4, hB1, hB2]
    dsimp [u, α, β]
    push_cast
    ring
  have hsum_nn : ((∑ j : Fin n, ∑ k : Fin n,
      (‖inner ℂ (τ j) (τ k)‖ ^ 4 - 4 / ((d : ℝ) + 2) * ‖inner ℂ (τ j) (τ k)‖ ^ 2 +
        2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) : ℝ) : ℂ) =
      ((∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        ‖∑ j : Fin n, Z (τ j) a b c e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    have hL : (∑ j : Fin n, ((∑ k : Fin n,
        (‖inner ℂ (τ j) (τ k)‖ ^ 4 - 4 / ((d : ℝ) + 2) * ‖inner ℂ (τ j) (τ k)‖ ^ 2 +
          2 / (((d : ℝ) + 1) * ((d : ℝ) + 2))) : ℝ) : ℂ)) =
        ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z (τ j) a b c e) * Z (τ k) a b c e := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (hZ_inner (τ j) (τ k) (hτ j) (hτ k)).symm
    have hR : ((∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        ‖∑ j : Fin n, Z (τ j) a b c e‖ ^ 2 : ℝ) : ℂ) =
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          ∑ j : Fin n, ∑ k : Fin n, star (Z (τ j) a b c e) * Z (τ k) a b c e := by
      simp_rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      have hid : ((‖∑ j : Fin n, Z (τ j) a b c e‖ ^ 2 : ℝ) : ℂ) =
          star (∑ j : Fin n, Z (τ j) a b c e) * (∑ j : Fin n, Z (τ j) a b c e) := by
        rw [complex_ofReal_norm_sq, mul_comm]
      rw [hid, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hL, hR]
    have swap_jk_a : ∀ j : Fin n, (∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        ∑ e : Fin d, star (Z (τ j) a b c e) * Z (τ k) a b c e) =
        ∑ a : Fin d, ∑ k : Fin n, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
          star (Z (τ j) a b c e) * Z (τ k) a b c e := fun _ ↦ Finset.sum_comm
    simp_rw [swap_jk_a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have swap_jk_b : ∀ j : Fin n, (∑ k : Fin n, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
        star (Z (τ j) a b c e) * Z (τ k) a b c e) =
        ∑ b : Fin d, ∑ k : Fin n, ∑ c : Fin d, ∑ e : Fin d,
          star (Z (τ j) a b c e) * Z (τ k) a b c e := fun _ ↦ Finset.sum_comm
    simp_rw [swap_jk_b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have swap_jk_c : ∀ j : Fin n, (∑ k : Fin n, ∑ c : Fin d, ∑ e : Fin d,
        star (Z (τ j) a b c e) * Z (τ k) a b c e) =
        ∑ c : Fin d, ∑ k : Fin n, ∑ e : Fin d,
          star (Z (τ j) a b c e) * Z (τ k) a b c e := fun _ ↦ Finset.sum_comm
    simp_rw [swap_jk_c]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have swap_jk_e : ∀ j : Fin n, (∑ k : Fin n, ∑ e : Fin d,
        star (Z (τ j) a b c e) * Z (τ k) a b c e) =
        ∑ e : Fin d, ∑ k : Fin n,
          star (Z (τ j) a b c e) * Z (τ k) a b c e := fun _ ↦ Finset.sum_comm
    simp_rw [swap_jk_e]
    rw [Finset.sum_comm]
  have hreal := Complex.ofReal_inj.mp hsum_nn
  rw [hreal]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
    Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun e _ ↦ sq_nonneg _

private lemma levenstein_complex {n d : ℕ} (hdn : gerzonBound d ℂ < n)
    {τ : Fin n → EuclideanSpace ℂ (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    Real.sqrt (((n : ℝ) * (1 + 1) - (d : ℝ) * (1 * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * (1 * (d : ℝ) + 1))) ≤
      maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) := by
  have hd_pos : 0 < d := pos_dim_of_gerzon_lt hdn hτ
  have hd_le_n : d < n := lt_of_le_of_lt (dim_le_gerzonBound d) hdn
  let c : ℝ := maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with h1 | hd2
  · subst h1
    rw [gerzonBound_complex] at hdn
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hnorm0 : ∀ j : Fin n, ‖τ j 0‖ = 1 := fun j ↦ by
      have hn := hτ j
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at hn
      exact hn
    have hinner1 : ‖inner ℂ (τ ⟨0, by omega⟩) (τ ⟨1, by omega⟩)‖ = 1 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_one, norm_mul,
        Complex.norm_conj, hnorm0 ⟨0, by omega⟩, hnorm0 ⟨1, by omega⟩, mul_one]
    have hc_ge : 1 ≤ c := hinner1.symm.trans_le
      (le_maxOffDiag (fun j k ↦ ‖inner ℂ (τ j) (τ k)‖) h01)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
      linarith
    have hid : ((n : ℝ) * (1 + 1) - (1 : ℕ) * (1 * (1 : ℕ) + 1)) /
        (((n : ℝ) - (1 : ℕ)) * (1 * (1 : ℕ) + 1)) = 1 := by
      push_cast
      field_simp [hn1]
    rw [hid, Real.sqrt_one]
    exact hc_ge
  · have hn_gt : 1 < n := by omega
    have hc_nn : 0 ≤ c := by
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      exact (norm_nonneg _).trans (le_maxOffDiag (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) h01)
    refine Real.sqrt_le_iff.mpr ⟨hc_nn, ?_⟩
    let M : ℝ := c ^ 2
    have hnd_pos : (0 : ℝ) < (n : ℝ) - (d : ℝ) := by
      have : (d : ℝ) < n := by exact_mod_cast hd_le_n
      linarith
    have hd_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hid_target : ((n : ℝ) * (1 + 1) - (d : ℝ) * (1 * (d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * (1 * (d : ℝ) + 1)) =
        (2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1)) / (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1)) := by
      ring
    rw [hid_target]
    by_cases hM : 4 / ((d : ℝ) + 2) ≤ M
    · have hd_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
      have hlt2 : (2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1)) /
          (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1)) ≤ 2 / ((d : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith)]
        nlinarith [hd_sq]
      have h2_4 : 2 / ((d : ℝ) + 1) ≤ 4 / ((d : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      exact hlt2.trans (h2_4.trans hM)
    · push Not at hM
      let u : Fin n → Fin n → ℝ := fun j k ↦ ‖inner ℂ (τ j) (τ k)‖ ^ 2
      have hu_diag : ∀ j : Fin n, u j j = 1 := fun j ↦ by
        simp [u, inner_self_eq_norm_sq_to_K, hτ j]
      have hu_off : ∀ j k : Fin n, j ≠ k → u j k ≤ M := fun j k hjk ↦ by
        have hle := le_maxOffDiag (fun a b ↦ ‖inner ℂ (τ a) (τ b)‖) hjk
        exact sq_le_sq' (by linarith [norm_nonneg (inner ℂ (τ j) (τ k))]) hle
      have hu_sum_le : ∑ j : Fin n, ∑ k : Fin n, u j k ^ 2 ≤
          (n : ℝ) * (1 - M) + M * ∑ j : Fin n, ∑ k : Fin n, u j k := by
        have hpt : ∀ j k : Fin n, u j k ^ 2 ≤ (if j = k then 1 - M else 0) + M * u j k :=
          fun j k ↦ by
            by_cases hjk : j = k
            · subst hjk; simp [hu_diag j]
            · simp only [hjk, ↓reduceIte, zero_add]
              nlinarith [sq_nonneg ‖inner ℂ (τ j) (τ k)‖, hu_off j k hjk]
        calc ∑ j : Fin n, ∑ k : Fin n, u j k ^ 2
            ≤ ∑ j : Fin n, ∑ k : Fin n, ((if j = k then 1 - M else 0) + M * u j k) :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hpt j k
          _ = (n : ℝ) * (1 - M) + M * ∑ j : Fin n, ∑ k : Fin n, u j k := by
              simp [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      have hG := complex_fourth_order_pos hd2 hτ
      have hG' : 0 ≤ (∑ j : Fin n, ∑ k : Fin n, u j k ^ 2) -
          4 / ((d : ℝ) + 2) * (∑ j : Fin n, ∑ k : Fin n, u j k) +
          2 * (n : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        have hpow4 : ∀ j k : Fin n, ‖inner ℂ (τ j) (τ k)‖ ^ 4 = u j k ^ 2 := fun j k ↦ by
          dsimp [u]; ring
        simp_rw [hpow4, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hG
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hG
        rw [show (n : ℝ) * ((n : ℝ) * (2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)))) =
          2 * (n : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) by ring] at hG
        linarith
      have hstep1 : 0 ≤ (M - 4 / ((d : ℝ) + 2)) * (∑ j : Fin n, ∑ k : Fin n, u j k) +
          (n : ℝ) * (1 - M) + 2 * (n : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        linarith
      have hcoeff_np : M - 4 / ((d : ℝ) + 2) ≤ 0 := by linarith
      have hS2 := sum_norm_inner_sq_ge hd_le_n hτ
      have hstep2 : 0 ≤ (M - 4 / ((d : ℝ) + 2)) * ((n : ℝ) ^ 2 / (d : ℝ)) +
          (n : ℝ) * (1 - M) + 2 * (n : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
        have hm := mul_le_mul_of_nonpos_left hS2 hcoeff_np
        linarith
      have hfac : (M - 4 / ((d : ℝ) + 2)) * ((n : ℝ) ^ 2 / (d : ℝ)) +
            (n : ℝ) * (1 - M) + 2 * (n : ℝ) ^ 2 / (((d : ℝ) + 1) * ((d : ℝ) + 2)) =
          ((n : ℝ) / ((d : ℝ) * ((d : ℝ) + 1))) *
            (((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1) * M -
              (2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1))) := by
        have hd0 : (d : ℝ) ≠ 0 := by linarith
        have hd1 : (d : ℝ) + 1 ≠ 0 := by linarith
        have hd2' : (d : ℝ) + 2 ≠ 0 := by linarith
        field_simp [hd0, hd1, hd2']
        ring
      rw [hfac] at hstep2
      have hfac_pos : 0 < (n : ℝ) / ((d : ℝ) * ((d : ℝ) + 1)) := by positivity
      have hmain : 0 ≤ ((n : ℝ) - (d : ℝ)) * ((d : ℝ) + 1) * M -
          (2 * (n : ℝ) - (d : ℝ) * ((d : ℝ) + 1)) :=
        nonneg_of_mul_nonneg_right hstep2 hfac_pos
      rw [div_le_iff₀ (by positivity)]
      linarith

/-- **Levenstein bound**: for `n > 𝓩(d, 𝕜)` and unit vectors `τ₁, …, τₙ ∈ 𝕜^d`
(`𝕜 = ℝ` or `ℂ`), `max_{j ≠ k} ‖⟪τ_j, τ_k⟫‖ ≥ √((n(m + 1) - d(md + 1)) / ((n - d)(md + 1)))`,
where `m = dim_ℝ(𝕜) / 2`. -/
theorem levenstein_bound {𝕜 : Type*} [RCLike 𝕜] {n d : ℕ} (hdn : gerzonBound d 𝕜 < n)
    {τ : Fin n → EuclideanSpace 𝕜 (Fin d)} (hτ : ∀ j, ‖τ j‖ = 1) :
    let m : ℝ := gerzonMultiplier 𝕜
    Real.sqrt (((n : ℝ) * (m + 1) - (d : ℝ) * (m * (d : ℝ) + 1)) /
        (((n : ℝ) - (d : ℝ)) * (m * (d : ℝ) + 1))) ≤
      maxOffDiag (fun j k ↦ ‖inner 𝕜 (τ j) (τ k)‖) := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with h0 | h1
  · obtain ⟨hZ, hm⟩ := gerzon_eq_real_of_I_eq_zero h0 d
    obtain ⟨τ', hτ', hinner⟩ := exists_real_isometric_family h0 τ
    dsimp only
    rw [hm, gerzonMultiplier_real]
    have h := levenstein_real (hZ ▸ hdn) (fun j ↦ (hτ' j).trans (hτ j))
    exact h.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))
  · have hne : (RCLike.I : 𝕜) ≠ 0 := fun h ↦ by simp [h] at h1
    obtain ⟨hZ, hm⟩ := gerzon_eq_complex_of_I_ne_zero hne d
    obtain ⟨τ', hτ', hinner⟩ := exists_complex_isometric_family hne τ
    dsimp only
    rw [hm, gerzonMultiplier_complex]
    have h := levenstein_complex (hZ ▸ hdn) (fun j ↦ (hτ' j).trans (hτ j))
    exact h.trans_eq (congrArg maxOffDiag (funext fun j ↦ funext fun k ↦ hinner j k))

end LevensteinBound

end Papers.arxiv_2209_06763
