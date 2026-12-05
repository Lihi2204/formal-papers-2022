module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Guille-Escuret, Adam Ibrahim,
   Baptiste Goujaud, and Ioannis Mitliagkas, "Gradient Descent Is Optimal Under Lower Restricted
   Secant Inequality And Upper Error Bound", arXiv:2203.00342, https://arxiv.org/abs/2203.00342.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00342.Perturbation

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Necessary and Sufficient Interpolation Conditions for $\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$

This module formalizes the fixed-minimizer interpolation theorem, the necessary and sufficient
first-order gradient interpolation conditions, and the sufficient
value-and-gradient interpolation conditions from Section 4 and Appendix B
of Guille-Escuret, Ibrahim, Goujaud, and Mitliagkas (arXiv:2203.00342).

## Main declarations

- `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_with_globalMinSet`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_eq_iff_hilbert`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_eq_iff`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_eq_iff_hilbertProjection`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq_hilbertProjection`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_singleton_min`.

## Source correspondence

- `sections/interpolation.tex`:
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_eq_iff`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_eq_iff_hilbertProjection`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq_hilbertProjection`,
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_singleton_min`.
- `sections/proof_interpolation.tex`:
  `Papers.arxiv_2203_00342.exists_mem_lowerRSI_inter_upperEB_with_globalMinSet`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_00342

/-! ### Fixed-Minimizer Interpolation Theorem -/

section FixedMinimizerPrelim

private lemma exists_pos_forall_ne_two_mul_le {E ι : Type*} [NormedAddCommGroup E] [Finite ι]
    {x : ι → E} (hinj : Function.Injective x) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ i j : ι, i ≠ j → 2 * ε₀ ≤ ‖x i - x j‖ := by
  classical
  cases nonempty_fintype ι
  let S : Finset (ι × ι) := Finset.univ.filter fun p : ι × ι ↦ p.1 ≠ p.2
  by_cases hS : S.Nonempty
  · refine ⟨(S.inf' hS fun p ↦ ‖x p.1 - x p.2‖) / 2,
      half_pos ((Finset.lt_inf'_iff hS).mpr fun p hp ↦
        norm_sub_pos_iff.mpr (hinj.ne (Finset.mem_filter.mp hp).2)), fun i j hij ↦ ?_⟩
    have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩
    linarith [Finset.inf'_le (fun p : ι × ι ↦ ‖x p.1 - x p.2‖) hmem]
  · refine ⟨1, one_pos, fun i j hij ↦ ?_⟩
    exact False.elim (hS ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩⟩)

private lemma eq_smul_of_norm_le_and_inner_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {v w : E} (hnorm : ‖v‖ ≤ μ * ‖w‖)
    (hinner : μ * ‖w‖ ^ 2 ≤ inner ℝ v w) : v = μ • w := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero, mul_zero] at hnorm; rw [norm_le_zero_iff.mp hnorm, smul_zero]
  · have hμ_nonneg : 0 ≤ μ :=
      nonneg_of_mul_nonneg_left ((norm_nonneg v).trans hnorm) (norm_pos_iff.mpr hw)
    have hsq_le : ‖v‖ ^ 2 ≤ μ ^ 2 * ‖w‖ ^ 2 := by
      linarith [pow_le_pow_left₀ (norm_nonneg v) hnorm 2,
        show (μ * ‖w‖) ^ 2 = μ ^ 2 * ‖w‖ ^ 2 by ring]
    have hmul_in : μ ^ 2 * ‖w‖ ^ 2 ≤ μ * inner ℝ v w := by
      simpa only [← mul_assoc, ← sq] using mul_le_mul_of_nonneg_left hinner hμ_nonneg
    have hdiff : ‖v - μ • w‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ_nonneg,
        mul_pow]; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by by_contra hne; linarith [sq_pos_of_ne_zero hne]))

private lemma mul_le_half_of_le_div {a b c : ℝ} (hb : 0 < b) (h : a ≤ c / (2 * b)) :
    a * b ≤ c / 2 := by
  simpa only [show c / (2 * b) * b = c / 2 by field_simp [hb.ne']] using
    mul_le_mul_of_nonneg_right h hb.le

end FixedMinimizerPrelim

section FixedMinimizerInterpolation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma base_quad_interp {ι : Type*} {Xstar : Set E} (hne : Xstar.Nonempty)
    (hcl : IsClosed Xstar) (hconv : Convex ℝ Xstar) {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    {x g : ι → E} (hg_eq : ∀ i : ι, g i =
      ((μ + L) / 2) • (x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i))) :
    ∃ f ∈ lowerRSI μ ∩ upperEB L, globalMinSet f = Xstar ∧ (∀ i : ι, gradient f (x i) = g i) ∧
      ∀ i : ι, f (x i) = (μ + L) / 4 *
        ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖ ^ 2 := by
  let p : E → E := GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv
  let f : E → ℝ := fun z ↦ (μ + L) / 4 * ‖z - p z‖ ^ 2
  have hf_grad : ∀ z : E, gradient f z = ((μ + L) / 2) • (z - p z) := fun z ↦ by
    simpa only [show 2 * ((μ + L) / 4) = (μ + L) / 2 by ring] using
      gradient_const_mul_norm_sub_hilbertProjection_sq hne hcl.isComplete hconv ((μ + L) / 4) z
  have hf_const : ∀ z ∈ Xstar, f z = 0 := fun z hz ↦ by
    dsimp only [f, p]
    rw [GameTheory.hilbertProjection_eq_self hne hcl.isComplete hconv hz, sub_self, norm_zero]; ring
  have hRSI : ∀ z : E, μ * ‖z - p z‖ ^ 2 ≤ inner ℝ (gradient f z) (z - p z) := fun z ↦ by
    rw [hf_grad z, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖z - p z‖]
  have hEB : ∀ z : E, ‖gradient f z‖ ≤ L * ‖z - p z‖ := fun z ↦ by
    rw [hf_grad z, norm_smul, Real.norm_of_nonneg (by linarith)]; nlinarith [norm_nonneg (z - p z)]
  obtain ⟨hmin, hmem⟩ := mem_lowerRSI_inter_upperEB_of_set hne hcl hconv
    (differentiable_const_mul_norm_sub_hilbertProjection_sq hne hcl.isComplete hconv ((μ + L) / 4))
    hf_const hμ (lt_of_lt_of_le hμ hμL) hRSI hEB
  exact ⟨f, hmem, hmin, fun i ↦ by rw [hf_grad (x i), hg_eq i], fun _ ↦ rfl⟩

private lemma singleBumpGrad_annulus_rsi_eb {Xstar : Set E} (hne : Xstar.Nonempty)
    (hcl : IsClosed Xstar) (hconv : Convex ℝ Xstar) {μ L ε₁ Dmax C₀ ε β : ℝ} (hμ : 0 < μ)
    (hμ_lt_L : μ < L) (hε₁_pos : 0 < ε₁) (hDmax_pos : 0 < Dmax) (hε_pos : 0 < ε)
    (hε_lt_ε₁ : ε < ε₁) (hβ_pos : 0 < β) (hβ_lt_half : β < 1 / 2)
    (hC₀ : C₀ = (Real.pi ^ 2 / 4 - Real.pi ^ 4 / 48) * ((L - μ) / 2) * ε₁)
    (hε_C₁ : ε * (μ + 3 * L) ≤ C₀ / 2)
    (hβ_C₂ : β * (Real.pi ^ 2 / 2 * ((3 * L + μ) / 2) * Dmax) ≤ C₀ / 2)
    (hε_M₀ : ε * (μ * (2 * Dmax + ε₁) + 2 * L * Dmax + (μ + L) * (Dmax + ε₁)) ≤ C₀ * ε₁ / 2)
    (hβ_M₁ : β * (Real.pi ^ 2 / 2 * ((3 * L + μ) / 2) * Dmax * (Dmax + ε₁)) ≤ C₀ * ε₁ / 2)
    {xi gi z : E}
    (h2ε₁ : 2 * ε₁ ≤ ‖xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi‖)
    (hdi_le : ‖xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi‖ ≤ Dmax)
    (heb_i : ‖gi‖ ≤ L * ‖xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi‖)
    (hrsi_i :
      μ * ‖xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi‖ ^ 2 ≤
        inner ℝ gi (xi - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi))
    (hu_pos : 0 < ‖z - xi‖) (hu_lt : ‖z - xi‖ < ε) :
    let pz := GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv z
    let pxi := GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv xi
    let gradz := ((μ + L) / 2) • (z - pz) +
      singleBumpGrad ε β xi (gi - ((μ + L) / 2) • (xi - pxi)) z
    μ * ‖z - pz‖ ^ 2 ≤ inner ℝ gradz (z - pz) ∧ ‖gradz‖ ≤ L * ‖z - pz‖ := by
  intro pz pxi gradz
  set u : ℝ := ‖z - xi‖; set dz : ℝ := ‖z - pz‖; set di : ℝ := ‖xi - pxi‖
  set lam : ℝ := interpBump ε β u; set s : ℝ := (u / ε) ^ β
  let vi : E := gi - ((μ + L) / 2) • (xi - pxi)
  let r : E := (interpBumpDerivCoeff ε β u * inner ℝ vi (z - xi)) • (z - xi)
  have hL_pos : 0 < L := hμ.trans hμ_lt_L
  have hgrad_split : gradz = ((1 - lam) * ((μ + L) / 2)) • (z - pz) + lam • gi +
      (lam * ((μ + L) / 2)) • ((z - pz) - (xi - pxi)) + r := by
    dsimp only [gradz, lam, u, vi, r]; rw [singleBumpGrad_def]; module
  have habs_d := abs_norm_sub_hilbertProjection_sub_le hne hcl.isComplete hconv z xi
  have hdz_ge : ε₁ ≤ dz := by linarith [(abs_le.mp habs_d).1]
  have hdi_le_dz_u : di ≤ dz + u := by linarith [(abs_le.mp habs_d).1]
  have hdz_le_di_u : dz ≤ di + u := by linarith [(abs_le.mp habs_d).2]
  have hdz_le_top : dz ≤ Dmax + ε₁ := by linarith
  have hres_le := norm_sub_hilbertProjection_sub_le_two_mul_norm hne hcl.isComplete hconv z xi
  have hlam_nonneg : 0 ≤ lam := interpBump_nonneg ε β u
  have hlam_le_one : lam ≤ 1 := interpBump_le_one ε β u
  have h1_lam_nonneg : 0 ≤ 1 - lam := sub_nonneg.mpr hlam_le_one
  have h1_lam_ge := mul_rpow_sq_le_one_sub_interpBump hε_pos hβ_pos hu_pos.le hu_lt
  have hu_le_s2 : u ≤ ε * s ^ 2 := by
    have ht_le := self_le_rpow_sq_of_lt_half hβ_pos hβ_lt_half (div_pos hu_pos hε_pos).le
      ((div_le_one hε_pos).mpr hu_lt.le)
    exact (show u = ε * (u / ε) by field_simp [hε_pos.ne']).trans_le
      (mul_le_mul_of_nonneg_left ht_le hε_pos.le)
  have hvi_le : ‖vi‖ ≤ (3 * L + μ) / 2 * Dmax := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith [heb_i, mul_le_mul_of_nonneg_left hdi_le (by positivity : 0 ≤ (3 * L + μ) / 2)]
  set C₂ : ℝ := Real.pi ^ 2 / 2 * ((3 * L + μ) / 2) * Dmax
  have hr_le : ‖r‖ ≤ β * C₂ * s ^ 2 := by
    calc ‖r‖ ≤ β * (Real.pi ^ 2 / 2) * ‖vi‖ * s ^ 2 :=
          norm_radial_remainder_le hε_pos hβ_pos hu_pos hu_lt
      _ ≤ β * (Real.pi ^ 2 / 2) * ((3 * L + μ) / 2 * Dmax) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvi_le (by positivity))
            (sq_nonneg s)
      _ = β * C₂ * s ^ 2 := by ring
  have hC₀_term : C₀ * s ^ 2 ≤ (1 - lam) * ((L - μ) / 2) * dz := by
    calc C₀ * s ^ 2
        = ((Real.pi ^ 2 / 4 - Real.pi ^ 4 / 48) * s ^ 2) * ((L - μ) / 2) * ε₁ := by rw [hC₀]; ring
      _ ≤ (1 - lam) * ((L - μ) / 2) * ε₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1_lam_ge (by linarith))
            hε₁_pos.le
      _ ≤ (1 - lam) * ((L - μ) / 2) * dz := mul_le_mul_of_nonneg_left hdz_ge (by positivity)
  have heb_z : ‖gradz‖ ≤ L * dz := by
    have hn1 : ‖((1 - lam) * ((μ + L) / 2)) • (z - pz)‖ = (1 - lam) * ((μ + L) / 2) * dz := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg h1_lam_nonneg (by positivity))]
    have hn2 : ‖lam • gi‖ = lam * ‖gi‖ := by rw [norm_smul, Real.norm_of_nonneg hlam_nonneg]
    have hn3 : ‖(lam * ((μ + L) / 2)) • ((z - pz) - (xi - pxi))‖ =
        lam * ((μ + L) / 2) * ‖(z - pz) - (xi - pxi)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hlam_nonneg (by positivity))]
    have htri : ‖gradz‖ ≤ (1 - lam) * ((μ + L) / 2) * dz + lam * ‖gi‖ +
        lam * ((μ + L) / 2) * ‖(z - pz) - (xi - pxi)‖ + ‖r‖ := by
      rw [hgrad_split]
      linarith [norm_add_le (((1 - lam) * ((μ + L) / 2)) • (z - pz) + lam • gi +
          (lam * ((μ + L) / 2)) • ((z - pz) - (xi - pxi))) r,
        norm_add_le (((1 - lam) * ((μ + L) / 2)) • (z - pz) + lam • gi)
          ((lam * ((μ + L) / 2)) • ((z - pz) - (xi - pxi))),
        norm_add_le (((1 - lam) * ((μ + L) / 2)) • (z - pz)) (lam • gi)]
    have hgi_le : lam * ‖gi‖ ≤ lam * (L * (dz + u)) :=
      mul_le_mul_of_nonneg_left (heb_i.trans (mul_le_mul_of_nonneg_left hdi_le_dz_u hL_pos.le))
        hlam_nonneg
    have hres_term : lam * ((μ + L) / 2) * ‖(z - pz) - (xi - pxi)‖ ≤ lam * (μ + L) * u := by
      linarith [mul_le_mul_of_nonneg_left hres_le
        (mul_nonneg hlam_nonneg (by positivity : 0 ≤ (μ + L) / 2))]
    have hlam_u : (μ + 2 * L) * lam * u ≤ (μ + 3 * L) * u := by
      calc (μ + 2 * L) * lam * u
          = (μ + 2 * L) * (lam * u) := by ring
        _ ≤ (μ + 2 * L) * u :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hu_pos.le hlam_le_one) (by positivity)
        _ ≤ (μ + 3 * L) * u := mul_le_mul_of_nonneg_right (by linarith) hu_pos.le
    have hC₁_u : (μ + 3 * L) * u ≤ ε * (μ + 3 * L) * s ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hu_le_s2 (by positivity : 0 ≤ μ + 3 * L)]
    linarith [mul_le_mul_of_nonneg_right hε_C₁ (sq_nonneg s),
      mul_le_mul_of_nonneg_right hβ_C₂ (sq_nonneg s)]
  have hrsi_z : μ * dz ^ 2 ≤ inner ℝ gradz (z - pz) := by
    have hin_exp : inner ℝ gradz (z - pz) =
        (1 - lam) * ((μ + L) / 2) * dz ^ 2 + lam * inner ℝ gi (xi - pxi) +
          lam * inner ℝ gi ((z - pz) - (xi - pxi)) +
          lam * ((μ + L) / 2) * inner ℝ ((z - pz) - (xi - pxi)) (z - pz) +
          inner ℝ r (z - pz) := by
      rw [hgrad_split, inner_add_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      conv_lhs =>
        enter [1, 1, 2, 2]
        rw [show z - pz = (xi - pxi) + ((z - pz) - (xi - pxi)) by abel, inner_add_right]
      dsimp only [dz]; ring
    have hC₀_sq : C₀ * ε₁ * s ^ 2 ≤ (1 - lam) * ((L - μ) / 2) * dz ^ 2 := by
      calc C₀ * ε₁ * s ^ 2 = (C₀ * s ^ 2) * ε₁ := by ring
        _ ≤ ((1 - lam) * ((L - μ) / 2) * dz) * dz :=
            mul_le_mul hC₀_term hdz_ge hε₁_pos.le (by positivity)
        _ = (1 - lam) * ((L - μ) / 2) * dz ^ 2 := by ring
    have hdiff_sq : -(2 * Dmax + ε₁) * u ≤ di ^ 2 - dz ^ 2 := by
      have hdz_sq : dz ^ 2 ≤ (di + u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdz_le_di_u 2
      have hu2 : u ^ 2 ≤ ε₁ * u := by
        simpa only [sq] using mul_le_mul_of_nonneg_right (hu_lt.le.trans hε_lt_ε₁.le) hu_pos.le
      linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * di ≤ 2 * Dmax) hu_pos.le]
    have hterm1 : -(μ * (2 * Dmax + ε₁)) * u ≤ lam * μ * (di ^ 2 - dz ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hdiff_sq (mul_nonneg hlam_nonneg hμ.le),
        mul_le_of_le_one_left (by positivity : 0 ≤ μ * (2 * Dmax + ε₁) * u) hlam_le_one]
    have hterm2 : -(2 * L * Dmax) * u ≤ lam * inner ℝ gi ((z - pz) - (xi - pxi)) := by
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm gi ((z - pz) - (xi - pxi)))
      have hprod : ‖gi‖ * ‖(z - pz) - (xi - pxi)‖ ≤ (L * Dmax) * (2 * u) :=
        mul_le_mul (heb_i.trans (mul_le_mul_of_nonneg_left hdi_le hL_pos.le)) hres_le
          (norm_nonneg _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (by linarith : -(2 * L * Dmax * u) ≤
        inner ℝ gi ((z - pz) - (xi - pxi))) hlam_nonneg,
        mul_le_of_le_one_left (by positivity : 0 ≤ 2 * L * Dmax * u) hlam_le_one]
    have hterm3 : -((μ + L) * (Dmax + ε₁)) * u ≤
        lam * ((μ + L) / 2) * inner ℝ ((z - pz) - (xi - pxi)) (z - pz) := by
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm ((z - pz) - (xi - pxi)) (z - pz))
      have hprod : ‖(z - pz) - (xi - pxi)‖ * dz ≤ (2 * u) * (Dmax + ε₁) :=
        mul_le_mul hres_le hdz_le_top (norm_nonneg _) (by positivity)
      linarith [mul_le_mul_of_nonneg_left (by linarith : -(2 * (Dmax + ε₁) * u) ≤
        inner ℝ ((z - pz) - (xi - pxi)) (z - pz))
        (mul_nonneg hlam_nonneg (by positivity : 0 ≤ (μ + L) / 2)),
        mul_le_of_le_one_left (by positivity : 0 ≤ (μ + L) * (Dmax + ε₁) * u) hlam_le_one]
    have hterm4 : -(β * (C₂ * (Dmax + ε₁)) * s ^ 2) ≤ inner ℝ r (z - pz) := by
      linarith [neg_le_of_abs_le (abs_real_inner_le_norm r (z - pz)),
        mul_le_mul hr_le hdz_le_top (norm_nonneg _) (by positivity)]
    set M₀ : ℝ := μ * (2 * Dmax + ε₁) + 2 * L * Dmax + (μ + L) * (Dmax + ε₁)
    have hM₀_u : M₀ * u ≤ ε * M₀ * s ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hu_le_s2 (by positivity : 0 ≤ M₀)]
    linarith [mul_le_mul_of_nonneg_left hrsi_i hlam_nonneg,
      mul_le_mul_of_nonneg_right hε_M₀ (sq_nonneg s),
      mul_le_mul_of_nonneg_right hβ_M₁ (sq_nonneg s),
      show (1 - lam) * ((μ + L) / 2) * dz ^ 2 + lam * (μ * di ^ 2) =
        μ * dz ^ 2 + (1 - lam) * ((L - μ) / 2) * dz ^ 2 + lam * μ * (di ^ 2 - dz ^ 2) by ring,
      show -(μ * (2 * Dmax + ε₁)) * u + -(2 * L * Dmax) * u + -((μ + L) * (Dmax + ε₁)) * u =
        -(M₀ * u) by dsimp only [M₀]; ring]
  exact ⟨hrsi_z, heb_z⟩

/-- Fixed-minimizer interpolation theorem on a real Hilbert space: given a nonempty closed convex
set `Xstar`, parameters `0 < μ ≤ L`, and pairwise distinct points `x : ι → E` (`[Finite ι]`) whose
target gradients `g : ι → E` satisfy the pointwise `EB^+(L)` and `RSI^-(μ)` inequalities relative
to `p(x_i) = hilbertProjection Xstar hne hcl.isComplete hconv (x_i)`, there exists an interpolant
`f ∈ lowerRSI μ ∩ upperEB L` with `globalMinSet f = Xstar`, `gradient f (x i) = g i`, and
`f (x i) = (μ + L) / 4 * ‖x i - p(x_i)‖ ^ 2` for every `i : ι`. -/
theorem exists_mem_lowerRSI_inter_upperEB_with_globalMinSet {ι : Type*} [Finite ι]
    {Xstar : Set E} (hne : Xstar.Nonempty) (hcl : IsClosed Xstar) (hconv : Convex ℝ Xstar)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {x g : ι → E} (hinj : Function.Injective x)
    (hEB : ∀ i : ι,
      ‖g i‖ ≤ L * ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖)
    (hRSI : ∀ i : ι,
      μ * ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖ ^ 2 ≤
        inner ℝ (g i)
          (x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i))) :
    ∃ f ∈ lowerRSI μ ∩ upperEB L,
      globalMinSet f = Xstar ∧
        (∀ i : ι, gradient f (x i) = g i) ∧
        ∀ i : ι, f (x i) =
          (μ + L) / 4 *
            ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖ ^ 2 := by
  classical
  cases nonempty_fintype ι
  let p : E → E := GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv
  rcases eq_or_lt_of_le hμL with rfl | hμ_lt_L
  · refine base_quad_interp hne hcl hconv hμ le_rfl fun i ↦ ?_
    simpa only [show (μ + μ) / 2 = μ by ring] using eq_smul_of_norm_le_and_inner_ge (hEB i) (hRSI i)
  let I : Finset ι := Finset.univ.filter fun i ↦ x i ≠ p (x i)
  have hv_zero_of_eq : ∀ i : ι, x i = p (x i) →
      g i - ((μ + L) / 2) • (x i - p (x i)) = 0 := fun i hxi ↦ by
    have hsub0 : x i - p (x i) = 0 := sub_eq_zero.mpr hxi
    have hb : ‖g i‖ ≤ L * ‖x i - p (x i)‖ := hEB i
    rw [hsub0, norm_zero, mul_zero] at hb
    rw [norm_le_zero_iff.mp hb, hsub0, smul_zero, sub_self]
  by_cases hI : I.Nonempty
  · obtain ⟨ε₀, hε₀_pos, hsep₀⟩ := exists_pos_forall_ne_two_mul_le hinj
    have ⟨i₀, hi₀_I⟩ := hI
    let ε₁ : ℝ := (I.inf' hI fun i ↦ ‖x i - p (x i)‖) / 2
    have hε₁_pos : 0 < ε₁ := half_pos ((Finset.lt_inf'_iff hI).mpr fun i hi ↦
      norm_sub_pos_iff.mpr (Finset.mem_filter.mp hi).2)
    have h2ε₁_of_ne : ∀ i : ι, x i ≠ p (x i) → 2 * ε₁ ≤ ‖x i - p (x i)‖ := fun i hxi ↦ by
      have hi_I : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      have hle := Finset.inf'_le (fun j : ι ↦ ‖x j - p (x j)‖) hi_I
      dsimp only [ε₁]; linarith
    let Dmax : ℝ := Finset.univ.sup' ⟨i₀, Finset.mem_univ i₀⟩ fun i ↦ ‖x i - p (x i)‖
    have hDmax_ge : ∀ i : ι, ‖x i - p (x i)‖ ≤ Dmax :=
      fun i ↦ Finset.le_sup' (fun j : ι ↦ ‖x j - p (x j)‖) (Finset.mem_univ i)
    have hDmax_pos : 0 < Dmax :=
      (norm_sub_pos_iff.mpr (Finset.mem_filter.mp hi₀_I).2).trans_le (hDmax_ge i₀)
    have hL_pos : 0 < L := hμ.trans hμ_lt_L
    have hpi_pos : 0 < Real.pi := Real.pi_gt_three.trans' (by norm_num)
    let C₀ : ℝ := (Real.pi ^ 2 / 4 - Real.pi ^ 4 / 48) * ((L - μ) / 2) * ε₁
    have hC₀_pos : 0 < C₀ :=
      mul_pos (mul_pos pi_sq_div_four_sub_pi_pow_four_div_pos (by linarith)) hε₁_pos
    let C₁ : ℝ := μ + 3 * L
    let C₂ : ℝ := Real.pi ^ 2 / 2 * ((3 * L + μ) / 2) * Dmax
    let M₀ : ℝ := μ * (2 * Dmax + ε₁) + 2 * L * Dmax + (μ + L) * (Dmax + ε₁)
    let M₁ : ℝ := C₂ * (Dmax + ε₁)
    let ε : ℝ := min (min ε₀ ε₁) (min (C₀ / (2 * C₁)) (C₀ * ε₁ / (2 * M₀))) / 2
    have hε_pos : 0 < ε := by positivity
    have hε_lt_min : ε < min (min ε₀ ε₁) (min (C₀ / (2 * C₁)) (C₀ * ε₁ / (2 * M₀))) :=
      half_lt_self (by positivity)
    have hε_lt_ε₀ : ε < ε₀ := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε_lt_ε₁ : ε < ε₁ := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε_C₁ : ε * C₁ ≤ C₀ / 2 := mul_le_half_of_le_div (by positivity)
      (hε_lt_min.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε_M₀ : ε * M₀ ≤ C₀ * ε₁ / 2 := mul_le_half_of_le_div (by positivity)
      (hε_lt_min.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    let β : ℝ := min (1 / 2) (min (C₀ / (2 * C₂)) (C₀ * ε₁ / (2 * M₁))) / 2
    have hβ_pos : 0 < β := by positivity
    have hβ_lt_min : β < min (1 / 2) (min (C₀ / (2 * C₂)) (C₀ * ε₁ / (2 * M₁))) :=
      half_lt_self (by positivity)
    have hβ_lt_half : β < 1 / 2 := hβ_lt_min.trans_le (min_le_left _ _)
    have hβ_C₂ : β * C₂ ≤ C₀ / 2 := mul_le_half_of_le_div (by positivity)
      (hβ_lt_min.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hβ_M₁ : β * M₁ ≤ C₀ * ε₁ / 2 := mul_le_half_of_le_div (by positivity)
      (hβ_lt_min.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hsep : ∀ i j : ι, i ≠ j → 2 * ε ≤ ‖x i - x j‖ :=
      fun i j hij ↦ by linarith [hsep₀ i j hij]
    let f : E → ℝ := interpFun Xstar hne hcl.isComplete hconv μ L x g ε β
    have hf_diff : Differentiable ℝ f :=
      differentiable_interpFun hne hcl.isComplete hconv μ L x g hε_pos hβ_pos
    have hf_const : ∀ z ∈ Xstar, f z = 0 := fun z hz ↦ by
      have hpz : p z = z := GameTheory.hilbertProjection_eq_self hne hcl.isComplete hconv hz
      dsimp only [f]; rw [interpFun_def]
      have hquad0 : (μ + L) / 4 * ‖z - p z‖ ^ 2 = 0 := by rw [hpz, sub_self, norm_zero]; ring
      have hsum0 : (∑ i : ι, interpBump ε β ‖z - x i‖ *
          inner ℝ (g i - ((μ + L) / 2) • (x i - p (x i))) (z - x i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases hxi : x i = p (x i)
          · rw [hv_zero_of_eq i hxi, inner_zero_left, mul_zero]
          · have h2ε₁ := h2ε₁_of_ne i hxi
            have hdist : ‖x i - p (x i)‖ ≤ ‖z - x i‖ := by
              rw [norm_sub_rev z (x i)]
              exact (isOrthogonalProjOn_hilbertProjection hne hcl.isComplete hconv
                (x i)).norm_sub_le hz
            rw [interpBump_of_ge (by linarith), zero_mul]
      rw [hquad0, hsum0, add_zero]
    have hquad_bounds : ∀ z : E, gradient f z = ((μ + L) / 2) • (z - p z) →
        μ * ‖z - p z‖ ^ 2 ≤ inner ℝ (gradient f z) (z - p z) ∧
          ‖gradient f z‖ ≤ L * ‖z - p z‖ := fun z hgz ↦ by
      rw [hgz]; refine ⟨?_, ?_⟩
      · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖z - p z‖]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; nlinarith [norm_nonneg (z - p z)]
    have hbounds : ∀ z : E,
        μ * ‖z - p z‖ ^ 2 ≤ inner ℝ (gradient f z) (z - p z) ∧
          ‖gradient f z‖ ≤ L * ‖z - p z‖ := fun z ↦ by
      by_cases hex : ∃ i : ι, ‖z - x i‖ < ε
      · obtain ⟨i, hi_lt⟩ := hex
        by_cases hxi : x i = p (x i)
        · refine hquad_bounds z ?_
          rw [gradient_interpFun_of_lt hne hcl.isComplete hconv hε_pos hβ_pos hsep hi_lt]
          change ((μ + L) / 2) • (z - p z) +
            singleBumpGrad ε β (x i) (g i - ((μ + L) / 2) • (x i - p (x i))) z =
            ((μ + L) / 2) • (z - p z)
          rw [hv_zero_of_eq i hxi, singleBumpGrad_zero, add_zero]
        · rcases eq_or_lt_of_le (norm_nonneg (z - x i)) with hu0 | hu_pos
          · rw [sub_eq_zero.mp (norm_eq_zero.mp hu0.symm),
              gradient_interpFun_apply_center hne hcl.isComplete hconv hε_pos hβ_pos hsep i]
            exact ⟨hRSI i, hEB i⟩
          · rw [gradient_interpFun_of_lt hne hcl.isComplete hconv hε_pos hβ_pos hsep hi_lt]
            exact singleBumpGrad_annulus_rsi_eb hne hcl hconv hμ hμ_lt_L hε₁_pos hDmax_pos
              hε_pos hε_lt_ε₁ hβ_pos hβ_lt_half rfl hε_C₁ hβ_C₂ hε_M₀ hβ_M₁
              (h2ε₁_of_ne i hxi) (hDmax_ge i) (hEB i) (hRSI i) hu_pos hi_lt
      · push Not at hex
        exact hquad_bounds z
          (gradient_interpFun_of_forall_ge hne hcl.isComplete hconv hε_pos hβ_pos hex)
    obtain ⟨hmin, hmem⟩ := mem_lowerRSI_inter_upperEB_of_set hne hcl hconv hf_diff hf_const hμ
      hL_pos (fun z ↦ (hbounds z).1) (fun z ↦ (hbounds z).2)
    exact ⟨f, hmem, hmin,
      fun i ↦ gradient_interpFun_apply_center hne hcl.isComplete hconv hε_pos hβ_pos hsep i,
      fun i ↦ interpFun_apply_center hne hcl.isComplete hconv hε_pos hsep i⟩
  · refine base_quad_interp hne hcl hconv hμ hμL fun i ↦ ?_
    have hxi : x i = p (x i) := by
      by_contra hne_i; exact hI ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩⟩
    exact sub_eq_zero.mp (hv_zero_of_eq i hxi)

end FixedMinimizerInterpolation

/-! ### Necessary and Sufficient Gradient Interpolation and Value-Gradient Corollaries -/

section InterpolationTheorems

private lemma zero_of_lt_of_eb_rsi {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ L : ℝ} (hlt : L < μ) {x p g : E} (heb : ‖g‖ ≤ L * ‖x - p‖)
    (hrsi : μ * ‖x - p‖ ^ 2 ≤ inner ℝ g (x - p)) : x - p = 0 ∧ g = 0 := by
  have hxp0 : ‖x - p‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖x - p‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have hchain : μ * ‖x - p‖ ^ 2 ≤ L * ‖x - p‖ ^ 2 := by
      calc μ * ‖x - p‖ ^ 2 ≤ inner ℝ g (x - p) := hrsi
        _ ≤ ‖g‖ * ‖x - p‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖x - p‖) * ‖x - p‖ := mul_le_mul_of_nonneg_right heb hpos.le
        _ = L * ‖x - p‖ ^ 2 := by ring
    linarith [le_of_mul_le_mul_right hchain (sq_pos_of_pos hpos)]
  rw [hxp0, mul_zero] at heb
  exact ⟨norm_eq_zero.mp hxp0, norm_le_zero_iff.mp heb⟩

private lemma eq_hilbertProjection_closure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {Xstar : Set E} (hne : (closure Xstar).Nonempty)
    (hconv : Convex ℝ Xstar) {x p : E} (hp : IsOrthogonalProjOn Xstar x p) :
    p = GameTheory.hilbertProjection (closure Xstar) hne isClosed_closure.isComplete
      hconv.closure x :=
  (isOrthogonalProjOn_iff_eq_hilbertProjection hne isClosed_closure.isComplete hconv.closure).mp
    hp.closure

/-- General Hilbert-space characterization of gradient interpolability in
`lowerRSI μ ∩ upperEB L` for any `μ, L > 0` and finite family of pairwise distinct points
`x : ι → E`: an interpolant exists if and only if there exists a convex subset `Xstar : Set E`
such that each `x i` admits an orthogonal projection `xStar_i` onto `Xstar` satisfying the
pointwise `EB^+(L)` and `RSI^-(μ)` inequalities. -/
theorem exists_mem_lowerRSI_inter_upperEB_grad_eq_iff_hilbert
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Finite ι] {x g : ι → E} (hinj : Function.Injective x) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) :
    (∃ f ∈ lowerRSI μ ∩ upperEB L, ∀ i : ι, gradient f (x i) = g i) ↔
      ∃ Xstar : Set E, Convex ℝ Xstar ∧
        ∀ i : ι, ∃ xStar_i : E, IsOrthogonalProjOn Xstar (x i) xStar_i ∧
          ‖g i‖ ≤ L * ‖x i - xStar_i‖ ∧
          μ * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hgrad⟩
    let hmc := mem_convexMinClass_of_mem_lowerRSI hf.1
    refine ⟨globalMinSet f, convex_globalMinSet_of_mem_convexMinClass hmc, fun i ↦
      ⟨projGlobalMin hmc (x i), isOrthogonalProjOn_projGlobalMin hmc (x i), ?_, ?_⟩⟩
    · rw [← hgrad i]; exact norm_gradient_le_mul_norm_sub_projGlobalMin_of_mem_upperEB hf.2 (x i)
    · rw [← hgrad i]; exact mul_norm_sub_projGlobalMin_sq_le_inner_of_mem_lowerRSI hf.1 (x i)
  · rintro ⟨Xstar, hconv, hcond⟩
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      obtain ⟨p₀, hp₀, _, _⟩ := hcond i₀
      have hne_cl : (closure Xstar).Nonempty := ⟨p₀, subset_closure hp₀.mem⟩
      let q := GameTheory.hilbertProjection (closure Xstar) hne_cl isClosed_closure.isComplete
        hconv.closure
      have hproj_eq : ∀ i : ι, ‖g i‖ ≤ L * ‖x i - q (x i)‖ ∧
          μ * ‖x i - q (x i)‖ ^ 2 ≤ inner ℝ (g i) (x i - q (x i)) := fun i ↦ by
        obtain ⟨pi, hpi, heb_i, hrsi_i⟩ := hcond i
        rw [eq_hilbertProjection_closure hne_cl hconv hpi] at heb_i hrsi_i
        exact ⟨heb_i, hrsi_i⟩
      rcases le_or_gt μ L with hμL | hlt
      · obtain ⟨f, hf, _, hgrad, _⟩ :=
          exists_mem_lowerRSI_inter_upperEB_with_globalMinSet hne_cl isClosed_closure
            hconv.closure hμ hμL hinj (fun i ↦ (hproj_eq i).1) (fun i ↦ (hproj_eq i).2)
        exact ⟨f, hf, hgrad⟩
      · refine ⟨fun _ ↦ 0, const_mem_lowerRSI_inter_upperEB hμ hL 0, fun i ↦ ?_⟩
        rw [gradient_fun_const, (zero_of_lt_of_eb_rsi hlt (hproj_eq i).1 (hproj_eq i).2).2]
    · rw [not_nonempty_iff] at hι
      exact ⟨fun _ ↦ 0, const_mem_lowerRSI_inter_upperEB hμ hL 0, fun i ↦ hι.elim i⟩

/-- Necessary and sufficient gradient interpolation conditions in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ on `EuclideanSpace ℝ (Fin d)`: for any separate points
`x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)`, vectors `g`, and `μ, L > 0`, there exists
`f ∈ lowerRSI μ ∩ upperEB L` with `gradient f (x i) = g i` for all `i` if and only if there exists
a convex subset `Xstar` of `EuclideanSpace ℝ (Fin d)` on which each `x i` admits an orthogonal
projection `xStar_i` satisfying `‖g i‖ ≤ L * ‖x i - xStar_i‖` and
`μ * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i)`. -/
theorem exists_mem_lowerRSI_inter_upperEB_grad_eq_iff {d n : ℕ}
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective x)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    (∃ f ∈ lowerRSI μ ∩ upperEB L, ∀ i, gradient f (x i) = g i) ↔
      ∃ Xstar : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ Xstar ∧
        ∀ i, ∃ xStar_i, IsOrthogonalProjOn Xstar (x i) xStar_i ∧
          ‖g i‖ ≤ L * ‖x i - xStar_i‖ ∧
          μ * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) :=
  exists_mem_lowerRSI_inter_upperEB_grad_eq_iff_hilbert hinj hμ hL

/-- Closed-convex Hilbert-projection formulation of gradient interpolability in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ on `EuclideanSpace ℝ (Fin d)`: interpolability of
`(x i, g i)_{i ≤ n}` for separate `x i` and `μ, L > 0` is equivalent to the existence of a
nonempty closed convex subset `Xstar` satisfying the pointwise `EB^+(L)` and `RSI^-(μ)` bounds
with respect to `GameTheory.hilbertProjection Xstar`. -/
theorem exists_mem_lowerRSI_inter_upperEB_grad_eq_iff_hilbertProjection {d n : ℕ}
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} (hinj : Function.Injective x)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    (∃ f ∈ lowerRSI μ ∩ upperEB L, ∀ i, gradient f (x i) = g i) ↔
      ∃ (Xstar : Set (EuclideanSpace ℝ (Fin d))) (hne : Xstar.Nonempty) (hcl : IsClosed Xstar)
        (hconv : Convex ℝ Xstar),
        ∀ i,
          let xStar_i := GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)
          ‖g i‖ ≤ L * ‖x i - xStar_i‖ ∧
            μ * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) := by
  rw [exists_mem_lowerRSI_inter_upperEB_grad_eq_iff hinj hμ hL]
  refine ⟨fun ⟨Xstar, hconv, hcond⟩ ↦ ?_, fun ⟨Xstar, hne, hcl, hconv, hcond⟩ ↦
    ⟨Xstar, hconv, fun i ↦ ⟨GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i),
      isOrthogonalProjOn_hilbertProjection hne hcl.isComplete hconv (x i),
      (hcond i).1, (hcond i).2⟩⟩⟩
  obtain ⟨p₀, hp₀, _, _⟩ := hcond 0
  have hne_cl : (closure Xstar).Nonempty := ⟨p₀, subset_closure hp₀.mem⟩
  refine ⟨closure Xstar, hne_cl, isClosed_closure, hconv.closure, fun i ↦ ?_⟩
  obtain ⟨pi, hpi, heb_i, hrsi_i⟩ := hcond i
  rw [eq_hilbertProjection_closure hne_cl hconv hpi] at heb_i hrsi_i
  exact ⟨heb_i, hrsi_i⟩

/-- Sufficient value-and-gradient interpolation conditions in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ on `EuclideanSpace ℝ (Fin d)`: for separate points
`x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` and `μ, L > 0`, if there exists a convex set `Xstar`
whose orthogonal projections `xStar_i` satisfy `‖g i‖ ≤ L * ‖x i - xStar_i‖`,
`μ * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i)`, and
`fVal i = (μ + L) / 4 * ‖x i - xStar_i‖ ^ 2`, then there exists `f ∈ lowerRSI μ ∩ upperEB L`
satisfying `gradient f (x i) = g i` and `f (x i) = fVal i` for all `i`. -/
theorem exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq {d n : ℕ}
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {fVal : Fin (n + 1) → ℝ}
    (hinj : Function.Injective x) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hcond : ∃ Xstar : Set (EuclideanSpace ℝ (Fin d)), Convex ℝ Xstar ∧
      ∀ i, ∃ xStar_i, IsOrthogonalProjOn Xstar (x i) xStar_i ∧
        ‖g i‖ ≤ L * ‖x i - xStar_i‖ ∧
        μ * ‖x i - xStar_i‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar_i) ∧
        fVal i = (μ + L) / 4 * ‖x i - xStar_i‖ ^ 2) :
    ∃ f ∈ lowerRSI μ ∩ upperEB L, ∀ i, gradient f (x i) = g i ∧ f (x i) = fVal i := by
  obtain ⟨Xstar, hconv, hall⟩ := hcond
  obtain ⟨p₀, hp₀, _, _, _⟩ := hall 0
  have hne_cl : (closure Xstar).Nonempty := ⟨p₀, subset_closure hp₀.mem⟩
  let q := GameTheory.hilbertProjection (closure Xstar) hne_cl isClosed_closure.isComplete
    hconv.closure
  have hproj_eq : ∀ i, ‖g i‖ ≤ L * ‖x i - q (x i)‖ ∧
      μ * ‖x i - q (x i)‖ ^ 2 ≤ inner ℝ (g i) (x i - q (x i)) ∧
      fVal i = (μ + L) / 4 * ‖x i - q (x i)‖ ^ 2 := fun i ↦ by
    obtain ⟨pi, hpi, heb_i, hrsi_i, hf_i⟩ := hall i
    rw [eq_hilbertProjection_closure hne_cl hconv hpi] at heb_i hrsi_i hf_i
    exact ⟨heb_i, hrsi_i, hf_i⟩
  rcases le_or_gt μ L with hμL | hlt
  · obtain ⟨f, hf, _, hgrad, hval⟩ :=
      exists_mem_lowerRSI_inter_upperEB_with_globalMinSet hne_cl isClosed_closure hconv.closure
        hμ hμL hinj (fun i ↦ (hproj_eq i).1) (fun i ↦ (hproj_eq i).2.1)
    exact ⟨f, hf, fun i ↦ ⟨hgrad i, (hval i).trans (hproj_eq i).2.2.symm⟩⟩
  · refine ⟨fun _ ↦ 0, const_mem_lowerRSI_inter_upperEB hμ hL 0, fun i ↦ ?_⟩
    obtain ⟨hxp0, hg0⟩ := zero_of_lt_of_eb_rsi hlt (hproj_eq i).1 (hproj_eq i).2.1
    exact ⟨by rw [gradient_fun_const, hg0], by rw [(hproj_eq i).2.2, hxp0, norm_zero]; ring⟩

/-- Closed-convex Hilbert-projection formulation of sufficient value-and-gradient interpolation in
$\mathrm{RSI}^-(\mu) \cap \mathrm{EB}^+(L)$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq_hilbertProjection {d n : ℕ}
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {fVal : Fin (n + 1) → ℝ}
    (hinj : Function.Injective x) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (Xstar : Set (EuclideanSpace ℝ (Fin d))) (hne : Xstar.Nonempty) (hcl : IsClosed Xstar)
    (hconv : Convex ℝ Xstar)
    (hEB : ∀ i,
      ‖g i‖ ≤ L * ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖)
    (hRSI : ∀ i,
      μ * ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖ ^ 2 ≤
        inner ℝ (g i) (x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)))
    (hfVal : ∀ i,
      fVal i = (μ + L) / 4 *
        ‖x i - GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i)‖ ^ 2) :
    ∃ f ∈ lowerRSI μ ∩ upperEB L, ∀ i, gradient f (x i) = g i ∧ f (x i) = fVal i :=
  exists_mem_lowerRSI_inter_upperEB_grad_and_val_eq hinj hμ hL ⟨Xstar, hconv, fun i ↦
    ⟨GameTheory.hilbertProjection Xstar hne hcl.isComplete hconv (x i),
      isOrthogonalProjOn_hilbertProjection hne hcl.isComplete hconv (x i),
      hEB i, hRSI i, hfVal i⟩⟩

/-- Singleton-minimizer value-and-gradient interpolation on `EuclideanSpace ℝ (Fin d)`: for
`0 < μ ≤ L`, any candidate minimizer `xStar`, and separate points
`x : Fin (n + 1) → EuclideanSpace ℝ (Fin d)` satisfying `‖g i‖ ≤ L * ‖x i - xStar‖`,
`μ * ‖x i - xStar‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar)`, and
`fVal i = (μ + L) / 4 * ‖x i - xStar‖ ^ 2` for all `i`, there exists `f ∈ lowerRSI μ ∩ upperEB L`
uniquely globally minimized at `xStar` (`globalMinSet f = {xStar}`) such that `f (x i) = fVal i`
and `gradient f (x i) = g i` for every `i`. -/
theorem exists_mem_lowerRSI_inter_upperEB_singleton_min {d n : ℕ} {μ L : ℝ} (hμ : 0 < μ)
    (hμL : μ ≤ L) (xStar : EuclideanSpace ℝ (Fin d))
    {x g : Fin (n + 1) → EuclideanSpace ℝ (Fin d)} {fVal : Fin (n + 1) → ℝ}
    (hinj : Function.Injective x)
    (hEB : ∀ i, ‖g i‖ ≤ L * ‖x i - xStar‖)
    (hRSI : ∀ i, μ * ‖x i - xStar‖ ^ 2 ≤ inner ℝ (g i) (x i - xStar))
    (hfVal : ∀ i, fVal i = (μ + L) / 4 * ‖x i - xStar‖ ^ 2) :
    ∃ f ∈ lowerRSI μ ∩ upperEB L,
      globalMinSet f = {xStar} ∧ ∀ i, f (x i) = fVal i ∧ gradient f (x i) = g i := by
  obtain ⟨f, hf, hmin, hgrad, hval⟩ :=
    exists_mem_lowerRSI_inter_upperEB_with_globalMinSet (Set.singleton_nonempty xStar)
      isClosed_singleton (convex_singleton xStar) hμ hμL hinj
      (fun i ↦ by simpa only [hilbertProjection_singleton] using hEB i)
      (fun i ↦ by simpa only [hilbertProjection_singleton] using hRSI i)
  refine ⟨f, hf, hmin, fun i ↦ ⟨?_, hgrad i⟩⟩
  rw [hval i, hilbertProjection_singleton, hfVal i]

end InterpolationTheorems

end Papers.arxiv_2203_00342
