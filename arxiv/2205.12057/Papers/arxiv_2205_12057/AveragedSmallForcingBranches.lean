module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "Asymptotically Stable
   Non-Falling Solutions of the Kapitza-Whitney Pendulum", arXiv:2205.12057 (v2),
   https://arxiv.org/abs/2205.12057. Original paper copyright (c) 2022 Ivan Polekhin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12057.AveragedSmallForcing
public import Papers.arxiv_2205_12057.EquationsOfMotion
public import PaperLib.Analysis.ODE.PeriodicStability.LyapunovSystem
public import PaperLib.Analysis.ODE.PeriodicStability.NonautStability

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Proposition 2 Periodic Branches for the Averaged System (`arXiv:2205.12057v2`)

Formalization of Proposition 2 of Section 3.1 of Ivan Polekhin's preprint
(`main.tex`, lines 215--232) on the averaged Kapitza--Whitney
pendulum equation `\eqref{eq3}` around both the downward equilibrium `(0, 0)` and the upward
non-falling equilibrium `(π, 0)`, covering both nonresonant (`2λ ∉ ℤ`) and half-integer resonant
(`2λ ∈ ℤ`) frequencies and correcting the sign `-μ x` in the harmonic-oscillator normal form.

## Main declarations

* `Papers.arxiv_2205_12057.proposition_two_downward_branch` and
  `Papers.arxiv_2205_12057.proposition_two_downward`: **Proposition 2** around `(0, 0)` under
  `√(1 + a ^ 2 / 2) ∉ ℤ`.
* `Papers.arxiv_2205_12057.proposition_two_upward_nonfalling_branch`,
  `Papers.arxiv_2205_12057.proposition_two_upward_nonfalling`, and
  `Papers.arxiv_2205_12057.proposition_two_upward_nonfalling_monodromy`: upward non-falling
  companion around `(π, 0)` for `2 < a ^ 2` and `√(a ^ 2 / 2 - 1) ∉ ℤ`, with strict Schur--Cohn
  monodromy for lifting to `\eqref{eq2}`.

## Source correspondence

* `main.tex`: Section 3.1, Proposition 2 (lines 215--232).

## Formalization Notes

* Section 3.1 (line 223): the proof of Proposition 2 prints `-μ y` instead of `-μ x` in `x'` and
  invokes Theorem 1 without separately addressing the half-integer resonance `2λ ∈ ℤ`.
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped Matrix.Norms.Operator NNReal

namespace Papers.arxiv_2205_12057

section PropositionTwo

private lemma abs_one_sub_cos_le (u : ℝ) : |1 - Real.cos u| ≤ u ^ 2 / 2 := by
  have heq : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have h := Real.cos_two_mul (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h
    linear_combination -h - 2 * Real.sin_sq_add_cos_sq (u / 2)
  rw [heq, abs_of_nonneg (by positivity)]
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith


private lemma cos_sin_two_pi_mul_half_int {lam : ℝ} (hlam : ∀ n : ℤ, lam ≠ (n : ℝ))
    (hres : ∃ m : ℤ, 2 * lam = (m : ℝ)) :
    Real.cos (2 * Real.pi * lam) = -1 ∧ Real.sin (2 * Real.pi * lam) = 0 := by
  obtain ⟨m, hm⟩ := hres
  have hm_odd : ∃ k : ℤ, m = 2 * k + 1 := by
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exfalso; apply hlam k
      have h2 : 2 * lam = 2 * (k : ℝ) := by
        have hm_eq : m = 2 * k := by omega
        exact_mod_cast hm.trans (by exact_mod_cast hm_eq)
      linarith
    · exact ⟨k, hk⟩
  obtain ⟨k, rfl⟩ := hm_odd
  have harg : 2 * Real.pi * lam = Real.pi + (k : ℝ) * (2 * Real.pi) := by
    have h2 : (2 : ℝ) * lam = 2 * (k : ℝ) + 1 := by exact_mod_cast hm
    calc 2 * Real.pi * lam = Real.pi * (2 * lam) := by ring
      _ = Real.pi * (2 * (k : ℝ) + 1) := by rw [h2]
      _ = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
  rw [harg, (Real.cos_periodic.int_mul k Real.pi), (Real.sin_periodic.int_mul k Real.pi),
    Real.cos_pi, Real.sin_pi]
  exact ⟨rfl, rfl⟩

private lemma dysonSeriesLeft_dampedOscillator_near {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam : ∀ n : ℤ, lam ≠ (n : ℝ)) (hres : ∃ m : ℤ, 2 * lam = (m : ℝ)) :
    ∃ C_c ≥ 0, ∀ μ ∈ Ioo 0 lam,
      let A_c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-(lam ^ 2), -μ]]
      ‖TauCeti.dysonSeriesLeft (fun _ ↦ A_c) (2 * Real.pi) -
          (-Real.exp (-Real.pi * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ C_c * μ ^ 2 := by
  obtain ⟨hcos_lam, hsin_lam⟩ := cos_sin_two_pi_mul_half_int hlam hres
  let J_bd : ℝ := max (lam / 2 + 1) (lam ^ 2 + lam / 2) / (lam / 2)
  let C_c : ℝ := (Real.pi / (2 * lam)) * (1 + J_bd)
  have hJ_bd_nn : 0 ≤ J_bd := by positivity
  refine ⟨C_c, by positivity, fun μ hμ ↦ ?_⟩
  intro A_c
  let α : ℝ := μ / 2
  have hom_sq_pos : lam ^ 2 / 4 < lam ^ 2 - μ ^ 2 / 4 := by nlinarith [hμ.1, hμ.2]
  let om : ℝ := Real.sqrt (lam ^ 2 - μ ^ 2 / 4)
  have hom_gt : lam / 2 < om := by
    have hsqrt : Real.sqrt (lam ^ 2 / 4) = lam / 2 := by
      rw [show lam ^ 2 / 4 = (lam / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    exact hsqrt ▸ Real.sqrt_lt_sqrt (by positivity) hom_sq_pos
  have hom_pos : 0 < om := lt_trans (half_pos hlam_pos) hom_gt
  have hom_le : om ≤ lam := by
    have h2 := Real.sqrt_le_sqrt (by nlinarith [hμ.1] : lam ^ 2 - μ ^ 2 / 4 ≤ lam ^ 2)
    rwa [Real.sqrt_sq hlam_pos.le] at h2
  have hom_sq : om ^ 2 = lam ^ 2 - α ^ 2 := by
    rw [show om ^ 2 = lam ^ 2 - μ ^ 2 / 4 from Real.sq_sqrt (by nlinarith [hμ.1, hμ.2])]
    dsimp only [α]; ring
  let J_mat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![α / om, 1 / om], ![-(lam ^ 2 / om), -(α / om)]]
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦
    (Real.exp (-α * t) * Real.cos (om * t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (Real.exp (-α * t) * Real.sin (om * t)) • J_mat
  have hΦ_0 : Φ 0 = 1 := by simp [Φ]
  have hΦ_deriv : ∀ t : ℝ, HasDerivAt Φ (A_c * Φ t) t := fun t ↦ by
    have hexp : HasDerivAt (fun s ↦ Real.exp (-α * s)) (-α * Real.exp (-α * t)) t :=
      (((hasDerivAt_id' t).const_mul (-α)).exp).congr_deriv (by ring)
    have hcos : HasDerivAt (fun s ↦ Real.cos (om * s)) (-om * Real.sin (om * t)) t :=
      ((Real.hasDerivAt_cos (om * t)).comp (h := fun s ↦ om * s) t
        ((hasDerivAt_id' t).const_mul om)).congr_deriv (by ring)
    have hsin : HasDerivAt (fun s ↦ Real.sin (om * s)) (om * Real.cos (om * t)) t :=
      ((Real.hasDerivAt_sin (om * t)).comp (h := fun s ↦ om * s) t
        ((hasDerivAt_id' t).const_mul om)).congr_deriv (by ring)
    refine (((hexp.mul hcos).smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add
      ((hexp.mul hsin).smul_const J_mat)).congr_deriv ?_
    ext i j
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
      simp only [Φ, A_c, J_mat, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul]
    · field_simp [hom_pos.ne']; linear_combination -Real.sin (t * om) * hom_sq
    · field_simp [hom_pos.ne']; ring
    · field_simp [hom_pos.ne']; ring
    · dsimp only [α] at hom_sq ⊢
      field_simp [hom_pos.ne']
      have hom4 : 4 * om ^ 2 = 4 * lam ^ 2 - μ ^ 2 := by
        have h5 : (μ / 2) ^ 2 = μ ^ 2 / 4 := by ring
        linarith [hom_sq]
      linear_combination -Real.sin (t * om) * hom4
  have hM_eq : TauCeti.dysonSeriesLeft (fun _ ↦ A_c) (2 * Real.pi) = Φ (2 * Real.pi) := by
    have heq := TauCeti.eq_dysonSeriesLeft_mul continuous_const hΦ_deriv (2 * Real.pi)
    rw [hΦ_0, mul_one] at heq; exact heq.symm
  rw [hM_eq]
  let e : ℝ := Real.exp (-Real.pi * μ)
  have he_nn : 0 ≤ e := (Real.exp_pos _).le
  have he_le1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, hμ.1])
  have hα_mul : -α * (2 * Real.pi) = -Real.pi * μ := by dsimp only [α]; ring
  have hdiff_eq : Φ (2 * Real.pi) - (-e) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (e * (Real.cos (2 * Real.pi * om) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (e * Real.sin (2 * Real.pi * om)) • J_mat := by
    simp only [Φ, hα_mul, mul_comm om (2 * Real.pi)]
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e]; ring
  have hlam_sub_om : |lam - om| ≤ μ ^ 2 / (4 * lam) := by
    have hprod : (lam - om) * (lam + om) = μ ^ 2 / 4 := by
      have hsub : om ^ 2 = lam ^ 2 - μ ^ 2 / 4 := Real.sq_sqrt (by nlinarith [hμ.1, hμ.2])
      linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hom_le), eq_div_of_mul_eq (by linarith) hprod]
    exact (div_le_div_of_nonneg_left (by positivity) hlam_pos (by linarith)).trans_eq (by ring)
  have harg_dist : |2 * Real.pi * om - 2 * Real.pi * lam| = 2 * Real.pi * |lam - om| := by
    rw [show 2 * Real.pi * om - 2 * Real.pi * lam = -(2 * Real.pi * (lam - om)) by ring,
      abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
  have hcos_bd : |Real.cos (2 * Real.pi * om) + 1| ≤ (Real.pi / (2 * lam)) * μ ^ 2 := by
    have h := Real.lipschitzWith_cos.dist_le_mul (2 * Real.pi * om) (2 * Real.pi * lam)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hcos_lam, sub_neg_eq_add, harg_dist] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hlam_sub_om Real.two_pi_pos.le).trans_eq (by ring))
  have hsin_bd : |Real.sin (2 * Real.pi * om)| ≤ (Real.pi / (2 * lam)) * μ ^ 2 := by
    have h := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * om) (2 * Real.pi * lam)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, hsin_lam, sub_zero, harg_dist] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hlam_sub_om Real.two_pi_pos.le).trans_eq (by ring))
  have h1_norm : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast Finset.sup_le fun i _ ↦ by
      fin_cases i <;> simp [Fin.sum_univ_two, Matrix.one_apply]
  have hJ_norm : ‖J_mat‖ ≤ J_bd := by
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk J_bd hJ_bd_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    have hα_le : α ≤ lam / 2 := by dsimp only [α]; linarith [hμ.2]
    have hα_nn : 0 ≤ α := by dsimp only [α]; linarith [hμ.1]
    have hJ00 : J_mat 0 0 = α / om := rfl
    have hJ01 : J_mat 0 1 = 1 / om := rfl
    have hJ10 : J_mat 1 0 = -(lam ^ 2 / om) := rfl
    have hJ11 : J_mat 1 1 = -(α / om) := rfl
    rw [← NNReal.coe_le_coe]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.sum_univ_two, hJ00, hJ01, hJ10, hJ11, NNReal.coe_add, NNReal.coe_mk,
        coe_nnNorm, Real.norm_eq_abs]
    · rw [abs_of_nonneg (div_nonneg hα_nn hom_pos.le),
        abs_of_nonneg (div_nonneg zero_le_one hom_pos.le), ← add_div]
      exact div_le_div₀ (by positivity)
        (by linarith [le_max_left (lam / 2 + 1) (lam ^ 2 + lam / 2)]) (half_pos hlam_pos) hom_gt.le
    · rw [abs_neg, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg lam) hom_pos.le),
        abs_of_nonneg (div_nonneg hα_nn hom_pos.le), ← add_div]
      exact div_le_div₀ (by positivity)
        (by linarith [le_max_right (lam / 2 + 1) (lam ^ 2 + lam / 2)]) (half_pos hlam_pos) hom_gt.le
  rw [hdiff_eq]
  have hm1 : |e * (Real.cos (2 * Real.pi * om) + 1)| ≤ (Real.pi / (2 * lam)) * μ ^ 2 := by
    rw [abs_mul, abs_of_nonneg he_nn]
    exact (mul_le_mul he_le1 hcos_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hm2 : |e * Real.sin (2 * Real.pi * om)| ≤ (Real.pi / (2 * lam)) * μ ^ 2 := by
    rw [abs_mul, abs_of_nonneg he_nn]
    exact (mul_le_mul he_le1 hsin_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ‖(e * (Real.cos (2 * Real.pi * om) + 1)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (e * Real.sin (2 * Real.pi * om)) • J_mat‖
      ≤ |e * (Real.cos (2 * Real.pi * om) + 1)| * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ +
          |e * Real.sin (2 * Real.pi * om)| * ‖J_mat‖ :=
        (norm_add_le _ _).trans (by simp only [norm_smul, Real.norm_eq_abs]; rfl)
    _ ≤ ((Real.pi / (2 * lam)) * μ ^ 2) * 1 + ((Real.pi / (2 * lam)) * μ ^ 2) * J_bd :=
        add_le_add (mul_le_mul hm1 h1_norm (norm_nonneg _) (by positivity))
          (mul_le_mul hm2 hJ_norm (norm_nonneg _) (by positivity))
    _ = C_c * μ ^ 2 := by dsimp only [C_c]; ring

private lemma schurCohn_of_near_neg_exp_id {M : Matrix (Fin 2) (Fin 2) ℝ} {μ C_R : ℝ}
    (hμ : 0 < μ) (hC_R : 0 ≤ C_R) (hμ_pi : μ ≤ 1 / Real.pi)
    (hμ_bd1 : (2 * Real.pi * C_R + 2 * C_R ^ 2 * (1 / Real.pi)) * μ < Real.pi ^ 2 / 4)
    (hμ_bd2 : (4 * C_R + 2 * C_R ^ 2 * (1 / Real.pi) ^ 2) * μ ^ 2 < 1)
    (hdet_eq : M.det = Real.exp (-2 * Real.pi * μ))
    (hnorm_R : ‖M - (-Real.exp (-Real.pi * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ C_R * μ ^ 2) :
    |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
  let e : ℝ := Real.exp (-Real.pi * μ)
  let R : Matrix (Fin 2) (Fin 2) ℝ := M - (-e) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt_one : e < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hdet_Ioo : M.det ∈ Ioo 0 1 := by
    rw [hdet_eq]; exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])⟩
  have hR_ij : ∀ i j : Fin 2, |R i j| ≤ C_R * μ ^ 2 := fun i j ↦
    (by simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_linfty_opNorm R i j :
      |R i j| ≤ ‖R‖).trans hnorm_R
  have hR_tr : |R 0 0 + R 1 1| ≤ 2 * C_R * μ ^ 2 := by
    linarith [abs_add_le (R 0 0) (R 1 1), hR_ij 0 0, hR_ij 1 1]
  have hR_det : |R.det| ≤ 2 * C_R ^ 2 * μ ^ 4 := by
    rw [Matrix.det_fin_two]
    have hm : ∀ i j k l : Fin 2, |R i j * R k l| ≤ C_R ^ 2 * μ ^ 4 := fun i j k l ↦ by
      rw [abs_mul]; exact (mul_le_mul (hR_ij i j) (hR_ij k l) (abs_nonneg _)
        (mul_nonneg hC_R (sq_nonneg μ))).trans_eq (by ring)
    exact (abs_sub _ _).trans (by linarith [hm 0 0 1 1, hm 0 1 1 0])
  have h1me_hi : 1 - e ≤ Real.pi * μ := by linarith [Real.add_one_le_exp (-Real.pi * μ)]
  have h1me_lo : (Real.pi / 2) * μ ≤ 1 - e := by
    have hx_pos : 0 < Real.pi * μ + 1 := by positivity
    have hinv : e ≤ (Real.pi * μ + 1)⁻¹ := by
      rw [show e = (Real.exp (Real.pi * μ))⁻¹ by dsimp only [e]; rw [← Real.exp_neg]; ring_nf]
      exact (inv_le_inv₀ (Real.exp_pos _) hx_pos).mpr (Real.add_one_le_exp (Real.pi * μ))
    have hpiμ_le : Real.pi * μ ≤ 1 := by rwa [← le_div_iff₀' Real.pi_pos]
    have hdiv : (Real.pi / 2) * μ ≤ 1 - (Real.pi * μ + 1)⁻¹ := by
      rw [show 1 - (Real.pi * μ + 1)⁻¹ = Real.pi * μ / (Real.pi * μ + 1) by
        field_simp [hx_pos.ne']; ring, le_div_iff₀ hx_pos]
      nlinarith [Real.pi_pos]
    linarith
  have hdet_one_add : 0 < (1 + M).det := by
    have hM_eq : 1 + M = (1 - e) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + R := by
      ext i j
      simp only [R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hdet_exp : (1 + M).det = (1 - e) ^ 2 + (1 - e) * (R 0 0 + R 1 1) + R.det := by
      rw [hM_eq, Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero, zero_add]; ring
    have hsq_lo : (Real.pi ^ 2 / 4) * μ ^ 2 ≤ (1 - e) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) h1me_lo 2; linarith
    have hm_tr : |(1 - e) * (R 0 0 + R 1 1)| ≤ 2 * Real.pi * C_R * μ ^ 3 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul h1me_hi hR_tr (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hm_det : |R.det| ≤ 2 * C_R ^ 2 * (1 / Real.pi) * μ ^ 3 := hR_det.trans
      ((by rw [show 2 * C_R ^ 2 * μ ^ 4 = 2 * C_R ^ 2 * (μ * μ ^ 3) by ring]; gcongr :
        2 * C_R ^ 2 * μ ^ 4 ≤ 2 * C_R ^ 2 * ((1 / Real.pi) * μ ^ 3)).trans_eq (by ring))
    have hdiff_neg : (2 * Real.pi * C_R + 2 * C_R ^ 2 * (1 / Real.pi)) * μ ^ 3 <
        (Real.pi ^ 2 / 4) * μ ^ 2 :=
      (mul_lt_mul_of_pos_right hμ_bd1 (sq_pos_of_pos hμ)).trans_eq' (by ring)
    linarith [(abs_le.mp hm_tr).1, (abs_le.mp hm_det).1]
  have hdet_one_sub : 0 < (1 - M).det := by
    have hM_eq : 1 - M = (1 + e) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - R := by
      ext i j; simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hdet_exp : (1 - M).det = (1 + e) ^ 2 - (1 + e) * (R 0 0 + R 1 1) + R.det := by
      rw [hM_eq, Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_zero]; ring
    have hsq_lo : 1 ≤ (1 + e) ^ 2 := by nlinarith
    have hm_tr : |(1 + e) * (R 0 0 + R 1 1)| ≤ 4 * C_R * μ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith)]
      exact (mul_le_mul (by linarith : 1 + e ≤ 2) hR_tr (abs_nonneg _) zero_le_two).trans_eq
        (by ring)
    have hm_det : |R.det| ≤ 2 * C_R ^ 2 * (1 / Real.pi) ^ 2 * μ ^ 2 := hR_det.trans (by
      have hμ2 : μ ^ 2 ≤ (1 / Real.pi) ^ 2 := pow_le_pow_left₀ hμ.le hμ_pi 2
      exact (by rw [show 2 * C_R ^ 2 * μ ^ 4 = 2 * C_R ^ 2 * (μ ^ 2 * μ ^ 2) by ring]; gcongr :
        2 * C_R ^ 2 * μ ^ 4 ≤ 2 * C_R ^ 2 * ((1 / Real.pi) ^ 2 * μ ^ 2)).trans_eq (by ring))
    linarith [(abs_le.mp hm_tr).2, (abs_le.mp hm_det).1]
  rw [Matrix.det_one_add_fin_two] at hdet_one_add
  rw [Matrix.det_one_sub_fin_two] at hdet_one_sub
  exact ⟨abs_lt.mpr ⟨by linarith [hdet_Ioo.1], hdet_Ioo.2⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma proposition_two_resonant_stab {a φ₀ lam C_w M_f : ℝ}
    (hsin : Real.sin φ₀ = 0) (hlam_pos : 0 < lam)
    (hlam_sq : lam ^ 2 = Real.cos φ₀ + a ^ 2 / 2) (hlam : ∀ n : ℤ, lam ≠ (n : ℝ))
    (hres : ∃ m : ℤ, 2 * lam = (m : ℝ)) {f : ℝ → ℝ} (hf_an : AnalyticOnNhd ℝ f univ)
    (hf_per : Function.Periodic f (2 * Real.pi)) (hC_w : 0 ≤ C_w) (hM_f : 0 ≤ M_f)
    (hM_f_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), |f t| ≤ M_f) :
    ∃ δ_res > 0, ∀ {μ : ℝ} {x_μ : ℝ → ℝ × ℝ}, μ ∈ Ioo 0 δ_res →
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ (fun s ↦ μ * f s)) x_μ →
      (∀ t : ℝ, ‖x_μ t - (φ₀, (0 : ℝ))‖ ≤ C_w * μ) →
      (let M := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
          let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ μ * f r) s z) (x_μ s)
            (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
        |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
        (averagedField a μ (fun s ↦ μ * f s)) x_μ t₀ := by
  let s₀ : ℝ := Real.cos φ₀
  have hcos2 : Real.cos (2 * φ₀) = 1 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq φ₀, hsin]
  have hsin2 : Real.sin (2 * φ₀) = 0 := by rw [Real.sin_two_mul, hsin]; ring
  obtain ⟨C_c, _, hM_c_bd⟩ := dysonSeriesLeft_dampedOscillator_near hlam_pos hlam hres
  let C_A : ℝ := (1 / 2 + a ^ 2) * C_w ^ 2 + M_f * C_w
  have hC_A_nn : 0 ≤ C_A := by positivity
  let K_c : ℝ := max 1 (lam ^ 2 + 1)
  let K_a : ℝ := K_c + C_A
  have hK_c_nn : 0 ≤ K_c := by positivity
  have hK_a_nn : 0 ≤ K_a := by positivity
  let C_D : ℝ := (2 * Real.pi) * Real.exp ((K_a + K_c) * (2 * Real.pi)) * C_A
  let C_R : ℝ := C_D + C_c
  have hC_R_nn : 0 ≤ C_R := by positivity
  let η₁ : ℝ := (Real.pi ^ 2 / 4) / (2 * Real.pi * C_R + 2 * C_R ^ 2 * (1 / Real.pi) + 1)
  let η₂ : ℝ := Real.sqrt (1 / (4 * C_R + 2 * C_R ^ 2 * (1 / Real.pi) ^ 2 + 1))
  let δ_res : ℝ := min 1 (min lam (min (1 / Real.pi) (min η₁ η₂)))
  refine ⟨δ_res, lt_min zero_lt_one (lt_min hlam_pos (lt_min (div_pos zero_lt_one Real.pi_pos)
    (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))), ?_⟩
  intro μ x_μ hμ hx_sol hbd
  have hμ_pos : 0 < μ := hμ.1
  obtain ⟨hμ_lt1, hμ_t1⟩ := lt_min_iff.mp hμ.2
  obtain ⟨hμ_lt_lam, hμ_t2⟩ := lt_min_iff.mp hμ_t1
  obtain ⟨hμ_lt_pi, hμ_t3⟩ := lt_min_iff.mp hμ_t2
  obtain ⟨hμ_lt_η1, hμ_lt_η2⟩ := lt_min_iff.mp hμ_t3
  have hμ_le_pi : μ ≤ 1 / Real.pi := hμ_lt_pi.le
  let A_mu : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
    let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
    let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ μ * f r) s z) (x_μ s)
      (if j = 0 then (1, 0) else (0, 1))
    if i = 0 then vec.1 else vec.2
  let A_c : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-(lam ^ 2), -μ]]
  have hA_mu_eq : ∀ t : ℝ, A_mu t = let s : ℝ := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
      Matrix.of ![![0, 1], ![-Real.cos (x_μ s).1 - (a ^ 2 / 2) * Real.cos (2 * (x_μ s).1) -
        (μ * f s) * Real.sin (x_μ s).1, -μ]] := fun t ↦ by
    ext i j; dsimp only [A_mu]; simp only [Matrix.of_apply]
    rw [show (fun z ↦ averagedField a μ (fun r ↦ μ * f r) _ z) =
        averagedField a μ (fun r ↦ μ * f r) _ from rfl,
      (hasFDerivAt_averagedField a μ (fun r ↦ μ * f r) _ _).fderiv]
    fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]
  have hA_mu_cont : Continuous A_mu := by
    rw [funext hA_mu_eq]; refine continuous_matrix fun i j ↦ ?_
    have hs_cont : Continuous (fun t : ℝ ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ)) :=
      continuous_subtype_val.comp (continuous_projIcc (h := Real.two_pi_pos.le))
    have hx_cont := continuous_fst.comp (hx_sol.continuous.comp hs_cont)
    have hf_cont' := hf_an.continuous.comp hs_cont
    fin_cases i <;> fin_cases j <;> first | exact continuous_const |
      exact (((Real.continuous_cos.comp hx_cont).neg).sub
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx_cont)))).sub
        ((continuous_const.mul hf_cont').mul (Real.continuous_sin.comp hx_cont))
  have hA_diff_bd : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖A_mu t - A_c‖ ≤ C_A * μ ^ 2 := fun t ht ↦ by
    have hs_eq : (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem Real.two_pi_pos.le ht)
    let u : ℝ := (x_μ t).1 - φ₀
    have hu_abs : |u| ≤ C_w * μ :=
      (le_max_left _ _ : |(x_μ t).1 - φ₀| ≤ ‖x_μ t - (φ₀, (0 : ℝ))‖).trans (hbd t)
    have h10_eq : (A_mu t - A_c) 1 0 = s₀ * (1 - Real.cos u) +
        (a ^ 2 / 2) * (1 - Real.cos (2 * u)) - μ * f t * (s₀ * Real.sin u) := by
      have hx1 : (x_μ t).1 = φ₀ + u := by dsimp only [u]; ring
      have hcos_s : Real.cos (φ₀ + u) = s₀ * Real.cos u := by
        rw [Real.cos_add, hsin, zero_mul, sub_zero]
      have hsin_s : Real.sin (φ₀ + u) = s₀ * Real.sin u := by
        rw [Real.sin_add, hsin, zero_mul, zero_add, mul_comm]
      have hcos2_s : Real.cos (2 * (φ₀ + u)) = Real.cos (2 * u) := by
        rw [show 2 * (φ₀ + u) = 2 * φ₀ + 2 * u by ring, Real.cos_add, hcos2, hsin2]; ring
      rw [Matrix.sub_apply, hA_mu_eq t]; dsimp only []; rw [hs_eq, hx1, hcos_s, hsin_s, hcos2_s]
      simp only [A_c, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hlam_sq
    have hs0_abs : |s₀| ≤ 1 := Real.abs_cos_le_one φ₀
    have hu2_bd : u ^ 2 ≤ C_w ^ 2 * μ ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hu_abs 2; rw [sq_abs] at hsq
      exact hsq.trans_eq (by ring)
    have h10_abs : |(A_mu t - A_c) 1 0| ≤ C_A * μ ^ 2 := by
      rw [h10_eq]
      have ht1 : |s₀ * (1 - Real.cos u)| ≤ (1 / 2) * C_w ^ 2 * μ ^ 2 := by
        rw [abs_mul]; exact (mul_le_mul hs0_abs (abs_one_sub_cos_le u) (abs_nonneg _)
          zero_le_one).trans (by nlinarith)
      have ht2 : |(a ^ 2 / 2) * (1 - Real.cos (2 * u))| ≤ a ^ 2 * C_w ^ 2 * μ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have h2u : |1 - Real.cos (2 * u)| ≤ 2 * u ^ 2 :=
          (abs_one_sub_cos_le (2 * u)).trans_eq (by ring)
        calc (a ^ 2 / 2) * |1 - Real.cos (2 * u)| ≤ (a ^ 2 / 2) * (2 * u ^ 2) := by gcongr
          _ ≤ (a ^ 2 / 2) * (2 * (C_w ^ 2 * μ ^ 2)) := by gcongr
          _ = a ^ 2 * C_w ^ 2 * μ ^ 2 := by ring
      have ht3 : |μ * f t * (s₀ * Real.sin u)| ≤ M_f * C_w * μ ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hμ_pos]
        have hfsu : |s₀| * |Real.sin u| ≤ C_w * μ :=
          (mul_le_mul hs0_abs (Real.abs_sin_le_abs.trans hu_abs) (abs_nonneg _)
            zero_le_one).trans_eq (one_mul _)
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (hM_f_bd t ht) hμ_pos.le) hfsu
          (mul_nonneg (abs_nonneg s₀) (abs_nonneg _))
          (mul_nonneg hμ_pos.le hM_f)).trans_eq (by ring)
      exact ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add ht1 ht2)) ht3)).trans_eq (by dsimp only [C_A]; ring)
    have hrow0 : ∀ j : Fin 2, (A_mu t - A_c) 0 j = 0 := fun j ↦ by
      fin_cases j <;> simp [hA_mu_eq t, A_c]
    have h11 : (A_mu t - A_c) 1 1 = 0 := by simp [hA_mu_eq t, A_c]
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk (C_A * μ ^ 2) (by positivity), NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [Fin.sum_univ_two, hrow0, nnNorm_zero, add_zero, NNReal.coe_zero, NNReal.coe_mk]
      positivity
    · simp only [Fin.sum_univ_two, h11, nnNorm_zero, add_zero, NNReal.coe_mk, coe_nnNorm,
        Real.norm_eq_abs]; exact h10_abs
  have hAc_norm : ‖A_c‖ ≤ K_c := by
    rw [Matrix.linfty_opNorm_def, ← NNReal.coe_mk K_c hK_c_nn, NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    have hA00 : A_c 0 0 = 0 := rfl; have hA01 : A_c 0 1 = 1 := rfl
    have hA10 : A_c 1 0 = -(lam ^ 2) := rfl; have hA11 : A_c 1 1 = -μ := rfl
    rw [← NNReal.coe_le_coe]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp only [Fin.sum_univ_two, hA00, hA01, hA10, hA11, NNReal.coe_add, NNReal.coe_mk,
        coe_nnNorm, Real.norm_eq_abs]
    · norm_num; exact le_max_left _ _
    · rw [abs_neg, abs_neg, abs_of_nonneg (sq_nonneg lam), abs_of_pos hμ_pos]
      exact (by linarith : lam ^ 2 + μ ≤ lam ^ 2 + 1).trans (le_max_right _ _)
  have hAmu_norm : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ‖A_mu t‖ ≤ K_a := fun t ht ↦ by
    have h1 := (hA_diff_bd t ht).trans (mul_le_of_le_one_right hC_A_nn (by nlinarith))
    exact (by simpa using norm_add_le (A_mu t - A_c) A_c : ‖A_mu t‖ ≤ ‖A_mu t - A_c‖ + ‖A_c‖).trans
      (by linarith)
  let M : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.dysonSeriesLeft A_mu (2 * Real.pi)
  have hM_sub : ‖M - (-Real.exp (-Real.pi * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤
      C_R * μ ^ 2 := by
    have h1 := ODE.dysonSeriesLeft_sub_le Real.two_pi_pos.le hK_a_nn hK_c_nn
      (mul_nonneg hC_A_nn (sq_nonneg μ)) hA_mu_cont continuous_const hAmu_norm
      (fun _ _ ↦ hAc_norm) hA_diff_bd
    have htri := norm_add_le (M - TauCeti.dysonSeriesLeft (fun _ ↦ A_c) (2 * Real.pi))
      (TauCeti.dysonSeriesLeft (fun _ ↦ A_c) (2 * Real.pi) -
        (-Real.exp (-Real.pi * μ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    simp only [sub_add_sub_cancel] at htri
    exact htri.trans ((add_le_add h1 (hM_c_bd μ ⟨hμ_pos, hμ_lt_lam⟩)).trans_eq
      (by dsimp only [C_R, C_D]; ring))
  have hM_det : M.det = Real.exp (-2 * Real.pi * μ) := by
    rw [TauCeti.det_dysonSeriesLeft_matrix hA_mu_cont (2 * Real.pi)]
    have htr_congr : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi), (A_mu t).trace = -μ := fun t _ ↦ by
      rw [hA_mu_eq t, Matrix.trace_fin_two]; simp
    rw [intervalIntegral.integral_congr htr_congr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]; ring_nf
  have hbd1 : (2 * Real.pi * C_R + 2 * C_R ^ 2 * (1 / Real.pi)) * μ < Real.pi ^ 2 / 4 := by
    have hden : 0 < 2 * Real.pi * C_R + 2 * C_R ^ 2 * (1 / Real.pi) + 1 := by positivity
    have hlt := mul_lt_mul_of_pos_left hμ_lt_η1 hden; rw [mul_div_cancel₀ _ hden.ne'] at hlt
    exact (mul_le_mul_of_nonneg_right (by linarith) hμ_pos.le).trans_lt hlt
  have hbd2 : (4 * C_R + 2 * C_R ^ 2 * (1 / Real.pi) ^ 2) * μ ^ 2 < 1 := by
    have hden : 0 < 4 * C_R + 2 * C_R ^ 2 * (1 / Real.pi) ^ 2 + 1 := by positivity
    have hsq : μ ^ 2 < 1 / (4 * C_R + 2 * C_R ^ 2 * (1 / Real.pi) ^ 2 + 1) := by
      have h := pow_lt_pow_left₀ hμ_lt_η2 hμ_pos.le (by norm_num : 2 ≠ 0)
      rwa [show η₂ ^ 2 = 1 / (4 * C_R + 2 * C_R ^ 2 * (1 / Real.pi) ^ 2 + 1) from
        Real.sq_sqrt (by positivity)] at h
    have hlt := mul_lt_mul_of_pos_left hsq hden; rw [mul_one_div_cancel hden.ne'] at hlt
    exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg μ)).trans_lt hlt
  obtain ⟨hdet_sc, htr_sc⟩ :=
    schurCohn_of_near_neg_exp_id hμ_pos hC_R_nn hμ_le_pi hbd1 hbd2 hM_det hM_sub
  have hfield_an : AnalyticOnNhd ℝ (fun q : ℝ × (ℝ × ℝ) ↦
      averagedField a μ (fun r ↦ μ * f r) q.1 q.2) univ := fun q _ ↦
    AnalyticAt.comp (f := fun r : ℝ × (ℝ × ℝ) ↦ (r.1, μ, r.2))
      (g := fun r : ℝ × ℝ × (ℝ × ℝ) ↦ averagedField a μ (fun s ↦ r.2.1 * f s) r.1 r.2.2)
      (analyticOnNhd_averagedField_param a μ hf_an (q.1, μ, q.2) trivial)
      (analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd))
  have hfield_c1 : ContDiffOn ℝ 1 (Function.uncurry
      (averagedField a μ (fun r ↦ μ * f r))) univ :=
    hfield_an.contDiffOn isOpen_univ.uniqueDiffOn
  have hfield_per : ∀ t w, averagedField a μ (fun r ↦ μ * f r) (t + 2 * Real.pi) w =
      averagedField a μ (fun r ↦ μ * f r) t w := fun t w ↦ by
    simp only [averagedField_apply, hf_per t]
  have hmon_eq : TauCeti.monodromyOp A_mu (2 * Real.pi) 0 = M :=
    TauCeti.monodromyOp_zero_right A_mu (2 * Real.pi)
  refine ⟨by rw [hmon_eq]; exact ⟨hdet_sc, htr_sc⟩, fun t₀ ↦ ?_⟩
  exact ODE.isNonautAsymptoticallyStableOn_of_monodromy_schurCohn Real.two_pi_pos isOpen_univ
    hfield_c1 hfield_per hx_sol (fun _ _ ↦ trivial)
    (by rw [hmon_eq]; exact hdet_sc) (by rw [hmon_eq]; exact htr_sc) t₀

private lemma proposition_two_equilibrium_branch {a φ₀ lam : ℝ}
    (hsin : Real.sin φ₀ = 0) (hlam_pos : 0 < lam)
    (hlam_sq : lam ^ 2 = Real.cos φ₀ + a ^ 2 / 2)
    (hlam : ∀ n : ℤ, lam ≠ (n : ℝ)) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (φ₀, (0 : ℝ)) ∈ O ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (φ₀, 0) ∧
          ∃ x : ℝ → ℝ → ℝ × ℝ, ∃ δ > 0, ∃ C ≥ 0,
            (∀ μ ∈ V,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (averagedField a μ (fun s ↦ μ * f s)) (x μ) ∧
              x μ 0 = z₀ μ ∧ x μ 0 ∈ O) ∧
            (∀ t : ℝ, x 0 t = (φ₀, 0)) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (averagedField a μ (fun s ↦ μ * f s)) y →
              y 0 ∈ O → ∀ t : ℝ, y t = x μ t) ∧
            (∀ μ ∈ Ioo 0 δ, μ ∈ V ∧
              (∀ t : ℝ, ‖x μ t - (φ₀, (0 : ℝ))‖ ≤ C * μ) ∧
              (let M := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
                  let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
                  let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ μ * f r) s z) (x μ s)
                    (if j = 0 then (1, 0) else (0, 1))
                  if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
                |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
              ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
                (averagedField a μ (fun s ↦ μ * f s)) (x μ) t₀) := by
  let s₀ : ℝ := Real.cos φ₀
  have hcos2 : Real.cos (2 * φ₀) = 1 := by
    rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq φ₀, hsin]
  have hsin2 : Real.sin (2 * φ₀) = 0 := by rw [Real.sin_two_mul, hsin]; ring
  let g_nl : ℝ → ℝ := fun u ↦ s₀ * (u - Real.sin u) + (a ^ 2 / 4) * (2 * u - Real.sin (2 * u))
  let S : ℝ × ℝ → ℝ := fun w ↦
    -(s₀ * ((2 * lam)⁻¹ * w.2 ^ 2 + lam * Real.cos (w.2 / lam)) +
      (a ^ 2 / 4) * (lam⁻¹ * w.2 ^ 2 + (lam / 2) * Real.cos (2 * w.2 / lam)))
  let fx : ℝ × ℝ → ℝ := fun w ↦ g_nl (w.2 / lam)
  let fy : ℝ × ℝ → ℝ := fun _ ↦ 0
  let Fx : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun q ↦ -q.2.1.1 + s₀ * f q.1 * Real.cos (q.2.1.2 / lam)
  let Fy : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun _ ↦ 0
  have hS_an : AnalyticOnNhd ℝ S univ := fun w _ ↦ by
    have hy : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ r.2) w := analyticAt_snd
    have hc1 : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ Real.cos (r.2 / lam)) w :=
      Real.analyticAt_cos.comp (hy.mul analyticAt_const)
    have hc2 : AnalyticAt ℝ (fun r : ℝ × ℝ ↦ Real.cos (2 * r.2 / lam)) w :=
      Real.analyticAt_cos.comp ((analyticAt_const.mul hy).mul analyticAt_const)
    exact ((analyticAt_const.mul ((analyticAt_const.mul (hy.pow 2)).add
      (analyticAt_const.mul hc1))).add (analyticAt_const.mul
        ((analyticAt_const.mul (hy.pow 2)).add (analyticAt_const.mul hc2)))).neg
  have hS_deriv_y : ∀ (x₀ y₀ : ℝ),
      HasDerivAt (fun y : ℝ ↦ S (x₀, y)) (-g_nl (y₀ / lam)) y₀ := fun x₀ y₀ ↦ by
    have hyd : HasDerivAt (fun y : ℝ ↦ y / lam) (1 / lam) y₀ := (hasDerivAt_id' y₀).div_const lam
    have h2yd : HasDerivAt (fun y : ℝ ↦ 2 * y / lam) (2 / lam) y₀ := by
      simpa [mul_div_assoc] using ((hasDerivAt_id' y₀).const_mul 2).div_const lam
    have h1 : HasDerivAt (fun y : ℝ ↦ (2 * lam)⁻¹ * y ^ 2 + lam * Real.cos (y / lam))
        (y₀ / lam - Real.sin (y₀ / lam)) y₀ := by
      have ha1 := ((hasDerivAt_id' y₀).pow 2).const_mul (2 * lam)⁻¹
      have ha2 := ((Real.hasDerivAt_cos (y₀ / lam)).comp y₀ hyd).const_mul lam
      exact (ha1.add ha2).congr_deriv (by field_simp [hlam_pos.ne']; ring)
    have h2 : HasDerivAt (fun y : ℝ ↦ lam⁻¹ * y ^ 2 + (lam / 2) * Real.cos (2 * y / lam))
        (2 * (y₀ / lam) - Real.sin (2 * (y₀ / lam))) y₀ := by
      have hb1 := ((hasDerivAt_id' y₀).pow 2).const_mul lam⁻¹
      have hb2 := ((Real.hasDerivAt_cos (2 * y₀ / lam)).comp y₀ h2yd).const_mul (lam / 2)
      rw [show 2 * y₀ / lam = 2 * (y₀ / lam) by ring] at hb2
      exact (hb1.add hb2).congr_deriv (by field_simp [hlam_pos.ne']; ring)
    exact ((h1.const_mul s₀).add (h2.const_mul (a ^ 2 / 4))).neg
  have hfx_ham : ∀ w ∈ (univ : Set (ℝ × ℝ)), fx w = -fderiv ℝ (fun y ↦ S (w.1, y)) w.2 1 :=
    fun w _ ↦ by rw [(hS_deriv_y w.1 w.2).hasFDerivAt.fderiv]; simp [fx]
  have hfy_ham : ∀ w ∈ (univ : Set (ℝ × ℝ)), fy w = fderiv ℝ (fun x ↦ S (x, w.2)) w.1 1 :=
    fun w _ ↦ by
      have hc : (fun x : ℝ ↦ S (x, w.2)) = fun _ ↦ S (0, w.2) := by ext x; rfl
      simp [hc, fy]
  have hfx0 : fx (0, 0) = 0 := by simp [fx, g_nl]
  have hfy0 : fy (0, 0) = 0 := rfl
  have hdfx0 : fderiv ℝ fx (0, 0) = 0 := by
    have hg_d0 : HasDerivAt g_nl 0 0 := by
      have h1 := (hasDerivAt_id' (0 : ℝ)).sub (Real.hasDerivAt_sin 0)
      have h2 := ((hasDerivAt_id' (0 : ℝ)).const_mul 2).sub
        (((hasDerivAt_id' (0 : ℝ)).const_mul 2).sin)
      exact ((h1.const_mul s₀).add (h2.const_mul (a ^ 2 / 4))).congr_deriv (by simp)
    have hsnd : HasFDerivAt (fun w : ℝ × ℝ ↦ w.2 / lam)
        (lam⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 0) := by
      simpa [div_eq_mul_inv, mul_comm] using
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).const_mul lam⁻¹
    have hcomp := (zero_div lam ▸ hg_d0).comp_hasFDerivAt ((0 : ℝ), (0 : ℝ)) hsnd
    rw [zero_div, zero_smul] at hcomp
    rw [show (g_nl ∘ fun w : ℝ × ℝ ↦ w.2 / lam) = fx from rfl] at hcomp
    exact hcomp.fderiv
  have hdfy0 : fderiv ℝ fy (0, 0) = 0 := by simp [fy]
  have hFx_an : AnalyticOnNhd ℝ Fx (univ ×ˢ univ ×ˢ univ) := fun q _ ↦ by
    have hy : AnalyticAt ℝ (fun r : ℝ × (ℝ × ℝ) × ℝ ↦ r.2.1.2) q :=
      analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)
    exact (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd)).neg.add
      ((analyticAt_const.mul ((hf_an q.1 trivial).comp analyticAt_fst)).mul
        (Real.analyticAt_cos.comp (hy.mul analyticAt_const)))
  have hFy_an : AnalyticOnNhd ℝ Fy (univ ×ˢ univ ×ˢ univ) := analyticOnNhd_const
  have hFx_per : ∀ t w μ, Fx (t + 2 * Real.pi, w, μ) = Fx (t, w, μ) := fun t w μ ↦ by
    simp only [Fx, hf_per t]
  have hFy_per : ∀ t w μ, Fy (t + 2 * Real.pi, w, μ) = Fy (t, w, μ) := fun _ _ _ ↦ rfl
  obtain ⟨V, hV_open, h0_V, _, O_lyap, hO_lyap_open, h0_O_lyap, _,
      z₀_lyap, hz₀_an, hz₀_base, z_lyap, hz_spec, hz_zero, hz_uniq⟩ :=
    ODE.existsUnique_analyticOnNhd_periodic_lyapunovSystem isOpen_univ (mem_univ _) isOpen_univ
      (mem_univ _) hS_an hfx_ham hfy_ham hfx0 hfy0 hdfx0 hdfy0 hFx_an hFy_an hFx_per hFy_per hlam
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearEquiv.equivOfInverse
      { toFun := fun w ↦ (w.2 / lam, w.1)
        map_add' := fun _ _ ↦ by ext <;> simp [add_div]
        map_smul' := fun _ _ ↦ by ext <;> simp [mul_div_assoc]
        cont := by fun_prop }
      { toFun := fun w ↦ (w.2, lam * w.1)
        map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
        map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm]
        cont := by fun_prop }
      (fun ⟨a₁, a₂⟩ ↦ by ext <;> simp [mul_div_cancel₀ _ hlam_pos.ne'])
      (fun ⟨b₁, b₂⟩ ↦ by ext <;> simp [mul_div_cancel_left₀ _ hlam_pos.ne'])
  have he_symm : ∀ w : ℝ × ℝ, e.symm w = (w.2, lam * w.1) := fun _ ↦ rfl
  have hconj_field : ∀ μ t u,
      e (ODE.lyapunovSystemField lam fx fy Fx Fy t μ (e.symm u)) =
        averagedField a μ (fun s ↦ μ * f s) t (φ₀ + u.1, u.2) := fun μ t u ↦ by
    have hsin_s : Real.sin (φ₀ + u.1) = s₀ * Real.sin u.1 := by
      rw [Real.sin_add, hsin, zero_mul, zero_add, mul_comm]
    have hcos_s : Real.cos (φ₀ + u.1) = s₀ * Real.cos u.1 := by
      rw [Real.cos_add, hsin, zero_mul, sub_zero]
    have hsin2_s : Real.sin (2 * (φ₀ + u.1)) = Real.sin (2 * u.1) := by
      rw [show 2 * (φ₀ + u.1) = 2 * φ₀ + 2 * u.1 by ring, Real.sin_add, hsin2, hcos2]; ring
    ext
    · simp [e, ODE.lyapunovSystemField_apply, fy, Fy, averagedField_apply,
        mul_div_cancel_left₀ _ hlam_pos.ne']
    · simp only [e, he_symm, ContinuousLinearEquiv.equivOfInverse_apply,
        ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        ODE.lyapunovSystemField_apply, fx, Fx, g_nl, averagedField_apply,
        mul_div_cancel_left₀ _ hlam_pos.ne', hsin_s, hcos_s, hsin2_s]
      linear_combination -u.1 * hlam_sq
  let O : Set (ℝ × ℝ) := (fun w : ℝ × ℝ ↦ (w.2, lam * (w.1 - φ₀))) ⁻¹' O_lyap
  have hO_open : IsOpen O := hO_lyap_open.preimage (by fun_prop)
  have h0_O : (φ₀, (0 : ℝ)) ∈ O := by simpa [O] using h0_O_lyap
  let z₀ : ℝ → ℝ × ℝ := fun μ ↦ (φ₀ + (z₀_lyap μ).2 / lam, (z₀_lyap μ).1)
  have hz₀_an' : AnalyticOnNhd ℝ z₀ V := fun μ hμ ↦
    (analyticAt_const.add ((analyticAt_snd.comp (hz₀_an μ hμ)).mul analyticAt_const)).prod
      (analyticAt_fst.comp (hz₀_an μ hμ))
  have hz₀_base' : z₀ 0 = (φ₀, 0) := by simp [z₀, hz₀_base]
  let x : ℝ → ℝ → ℝ × ℝ := fun μ t ↦ (φ₀ + (z_lyap μ t).2 / lam, (z_lyap μ t).1)
  have hx_sol : ∀ μ ∈ V, ODE.IsNonautPeriodicODESol (2 * Real.pi)
      (averagedField a μ (fun s ↦ μ * f s)) (x μ) ∧ x μ 0 = z₀ μ ∧ x μ 0 ∈ O := fun μ hμ ↦ by
    obtain ⟨hz_per, hz0, hz0_O, _⟩ := hz_spec μ hμ
    refine ⟨⟨fun t ↦ by simp only [x, hz_per.1 t], fun t ↦ ?_⟩, by simp [x, z₀, hz0],
      by simpa [O, x, hz0, mul_div_cancel₀ _ hlam_pos.ne'] using hz0_O⟩
    have hu := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
      (hz_per.2 t)).div_const lam
    have hp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hz_per.2 t)
    refine ((hu.const_add φ₀).prodMk hp).congr_deriv ?_
    have hcf := hconj_field μ t ((z_lyap μ t).2 / lam, (z_lyap μ t).1)
    rw [show e.symm ((z_lyap μ t).2 / lam, (z_lyap μ t).1) = z_lyap μ t by
      ext <;> simp [e, mul_div_cancel₀ _ hlam_pos.ne']] at hcf
    simpa [e, x] using hcf
  have hx0_eq : ∀ t : ℝ, x 0 t = (φ₀, 0) := fun t ↦ by simp [x, hz_zero t]
  have hx_uniq : ∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ (fun s ↦ μ * f s)) y →
      y 0 ∈ O → ∀ t : ℝ, y t = x μ t := fun μ hμ y hy_per hy0 t ↦ by
    let y_lyap : ℝ → ℝ × ℝ := fun s ↦ ((y s).2, lam * ((y s).1 - φ₀))
    have hy_lyap_sol : ODE.IsNonautPeriodicODESol (2 * Real.pi)
        (fun s ↦ ODE.lyapunovSystemField lam fx fy Fx Fy s μ) y_lyap := by
      refine ⟨fun s ↦ by simp [y_lyap, hy_per.1 s], fun s ↦ ?_⟩
      have hd1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hy_per.2 s)
      have hd2 := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
        (hy_per.2 s)).sub_const φ₀).const_mul lam
      refine (hd1.prodMk hd2).congr_deriv ?_
      have hcf := hconj_field μ s ((y s).1 - φ₀, (y s).2)
      rw [show (φ₀ + ((y s).1 - φ₀), (y s).2) = y s by ext <;> simp] at hcf
      have he_eq := congrArg e.symm hcf
      rw [ContinuousLinearEquiv.symm_apply_apply] at he_eq
      exact he_eq.symm
    have heq := hz_uniq μ hμ y_lyap hy_lyap_sol hy0 (fun _ _ ↦ trivial) t
    have hdiv := congrArg (fun r ↦ r / lam) (congrArg Prod.snd heq)
    rw [show (lam * ((y t).1 - φ₀)) / lam = (y t).1 - φ₀ from
      mul_div_cancel_left₀ _ hlam_pos.ne'] at hdiv
    ext
    · simp only [x]; linarith
    · exact congrArg Prod.fst heq
  obtain ⟨C₀, hC₀_ev⟩ := ((hz₀_an 0 h0_V).differentiableAt.hasFDerivAt.isBigO_sub).bound
  obtain ⟨C₀', hC₀'_nn, hC₀'_ev⟩ : ∃ C₀' ≥ 0, ∀ᶠ μ : ℝ in 𝓝 0, ‖z₀_lyap μ‖ ≤ C₀' * |μ| := by
    refine ⟨max C₀ 0, le_max_right _ _, hC₀_ev.mono fun μ hμ ↦ ?_⟩
    rw [hz₀_base, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, sub_zero, sub_zero,
      Real.norm_eq_abs] at hμ
    exact hμ.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  let C₁ : ℝ := max (1 / lam) 1 * C₀'
  obtain ⟨L, M_f, hL_pos, hM_f_nn, hM_f_bd, hgr⟩ := averagedField_gronwall_bound (a := a)
    (φ₀ := φ₀) zero_le_one zero_le_one hsin hf_an.continuous
  let C_w : ℝ := C₁ * Real.exp (L * (2 * Real.pi)) + M_f / L * (Real.exp (L * (2 * Real.pi)) - 1)
  have hC_w_nn : 0 ≤ C_w := add_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (mul_nonneg (div_nonneg hM_f_nn hL_pos.le)
      (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL_pos.le Real.two_pi_pos.le))))
  have hμ1_ev : ∀ᶠ μ : ℝ in 𝓝 0, |μ| ≤ 1 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun μ hμ ↦ by
      simpa [Real.dist_eq] using (Metric.mem_ball.mp hμ).le
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ :=
    Metric.mem_nhds_iff.mp ((hV_open.eventually_mem h0_V).and (hμ1_ev.and hC₀'_ev))
  have h_w_bound : ∀ μ : ℝ, |μ| < δ₁ →
      μ ∈ V ∧ |μ| ≤ 1 ∧ ∀ t : ℝ, ‖x μ t - (φ₀, (0 : ℝ))‖ ≤ C_w * |μ| := fun μ hμ_lt ↦ by
    obtain ⟨hμV, hμ1, hz0_bd⟩ := hδ₁_ball (by simpa [Metric.mem_ball, dist_zero_right] using hμ_lt)
    refine ⟨hμV, hμ1, fun t ↦ ?_⟩
    have h0_bd : ‖x μ 0 - (φ₀, (0 : ℝ))‖ ≤ C₁ * |μ| := by
      have hx0_d : x μ 0 - (φ₀, (0 : ℝ)) = ((z₀_lyap μ).2 / lam, (z₀_lyap μ).1) := by
        ext <;> simp [x, (hx_sol μ hμV).2.1, z₀]
      rw [hx0_d, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(z₀_lyap μ).2 / lam| ≤ max (1 / lam) 1 * ‖z₀_lyap μ‖ := by
        rw [abs_div, abs_of_pos hlam_pos, div_eq_inv_mul, one_div]
        exact mul_le_mul (le_max_left _ _)
          (by simpa only [Real.norm_eq_abs] using norm_snd_le (z₀_lyap μ))
          (abs_nonneg _) (by positivity)
      have h2 : |(z₀_lyap μ).1| ≤ max (1 / lam) 1 * ‖z₀_lyap μ‖ :=
        (Real.norm_eq_abs _ ▸ norm_fst_le (z₀_lyap μ)).trans
          (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
      exact (max_le h1 h2).trans
        ((mul_le_mul_of_nonneg_left hz0_bd (by positivity)).trans_eq (by dsimp only [C₁]; ring))
    have hgr_t := hgr hμ1 hμ1 (hx_sol μ hμV).1 t
    rw [gronwallBound_of_K_ne_0 hL_pos.ne'] at hgr_t
    calc ‖x μ t - (φ₀, (0 : ℝ))‖
        ≤ ‖x μ 0 - (φ₀, (0 : ℝ))‖ * Real.exp (L * (2 * Real.pi)) +
            M_f * |μ| / L * (Real.exp (L * (2 * Real.pi)) - 1) := hgr_t
      _ ≤ (C₁ * |μ|) * Real.exp (L * (2 * Real.pi)) +
            M_f * |μ| / L * (Real.exp (L * (2 * Real.pi)) - 1) := by gcongr
      _ = C_w * |μ| := by dsimp only [C_w]; ring
  by_cases hlam2 : ∀ n : ℤ, 2 * lam ≠ (n : ℝ)
  · obtain ⟨V', hV'_open, h0_V', _, O', hO'_open, h0_O', _, z₀', _, _,
        z', _, _, hz'_uniq, δ₀', hδ₀'_pos, hstab'⟩ :=
      repaired_theorem_one_lyapunov_system_schurCohn isOpen_univ (mem_univ _) isOpen_univ
        (mem_univ _) hS_an hfx_ham hfy_ham hfx0 hfy0 hdfx0 hdfy0 hFx_an hFy_an hFx_per hFy_per
        hlam2
    have hz_in_O' : ∀ᶠ μ : ℝ in 𝓝 0, μ ∈ V' ∧ z₀_lyap μ ∈ O' :=
      (hV'_open.eventually_mem h0_V').and
        ((hz₀_an 0 h0_V).continuousAt.eventually_mem
          (hO'_open.mem_nhds (by simpa [hz₀_base] using h0_O')))
    obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := Metric.mem_nhds_iff.mp hz_in_O'
    let δ : ℝ := min δ₁ (min δ₂ δ₀')
    refine ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an', hz₀_base', x, δ,
      lt_min hδ₁_pos (lt_min hδ₂_pos hδ₀'_pos), C_w, hC_w_nn, hx_sol, hx0_eq, hx_uniq,
      fun μ hμ ↦ ?_⟩
    obtain ⟨hμ1', hμ_t⟩ := lt_min_iff.mp hμ.2; obtain ⟨hμ2', hμ0'⟩ := lt_min_iff.mp hμ_t
    obtain ⟨hμV, _, hbd_x⟩ := h_w_bound μ ((abs_of_pos hμ.1).symm ▸ hμ1')
    obtain ⟨hμV', hz₀_O'⟩ := hδ₂_ball
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hμ.1]; exact hμ2')
    have hz_eq_z' : z_lyap μ = z' μ := funext fun t ↦
      hz'_uniq μ hμV' (z_lyap μ) (hz_spec μ hμV).1
        (by simpa [(hz_spec μ hμV).2.1] using hz₀_O') (fun _ _ ↦ trivial) t
    have hdiv_neg : μ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        (fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
          fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1) < 0 := by
      have hcongr : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi),
          fderiv ℝ (fun x ↦ Fx (t, (x, 0), 0)) 0 1 +
            fderiv ℝ (fun y ↦ Fy (t, (0, y), 0)) 0 1 = -1 := fun t _ ↦ by
        have hdx : HasDerivAt (fun x : ℝ ↦ Fx (t, (x, 0), 0)) (-1) 0 := by
          simpa [Fx] using ((hasDerivAt_id' (0 : ℝ)).neg.add_const (s₀ * f t))
        have hdy : HasDerivAt (fun y : ℝ ↦ Fy (t, (0, y), 0)) 0 0 := hasDerivAt_const 0 0
        rw [hdx.hasFDerivAt.fderiv, hdy.hasFDerivAt.fderiv]; simp
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_neg_one]
      linarith [mul_pos hμ.1 Real.pi_pos]
    obtain ⟨hSC_lyap, hstab_z'⟩ := hstab' μ hμV' ((abs_of_pos hμ.1).symm ▸ hμ0') hdiv_neg
    have hSC_avg : let M := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
          let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ μ * f r) s z) (x μ s)
            (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
        |M.det| < 1 ∧ |M.trace| < 1 + M.det := by
      let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / lam], ![1, 0]]
      let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![lam, 0]]
      have hPQ : P * Q = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, hlam_pos.ne']
      have hQP : Q * P = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, hlam_pos.ne']
      let A_avg : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ Matrix.of fun i j : Fin 2 ↦
        let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ μ * f r) s z) (x μ s)
          (if j = 0 then (1, 0) else (0, 1))
        if i = 0 then vec.1 else vec.2
      let A_lyap : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
        ODE.lyapunovVariationalMatrix lam fx fy Fx Fy μ (z_lyap μ)
      have hA_avg_eq : ∀ t : ℝ, A_avg t =
          let s : ℝ := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
          Matrix.of ![![0, 1], ![-Real.cos (x μ s).1 - (a ^ 2 / 2) * Real.cos (2 * (x μ s).1) -
            (μ * f s) * Real.sin (x μ s).1, -μ]] := fun t ↦ by
        ext i j; dsimp only [A_avg]; simp only [Matrix.of_apply]
        rw [show (fun z ↦ averagedField a μ (fun r ↦ μ * f r) _ z) =
            averagedField a μ (fun r ↦ μ * f r) _ from rfl,
          (hasFDerivAt_averagedField a μ (fun r ↦ μ * f r) _ _).fderiv]
        fin_cases i <;> fin_cases j <;> simp [ODE.prodMatrixCLM_apply]
      have hA_avg_cont : Continuous A_avg := by
        rw [funext hA_avg_eq]; refine continuous_matrix fun i j ↦ ?_
        have hs_cont : Continuous
            (fun t : ℝ ↦ (projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t : ℝ)) :=
          continuous_subtype_val.comp (continuous_projIcc (h := Real.two_pi_pos.le))
        have hx_cont := continuous_fst.comp ((hx_sol μ hμV).1.continuous.comp hs_cont)
        have hf_cont' := hf_an.continuous.comp hs_cont
        fin_cases i <;> fin_cases j <;> first | exact continuous_const |
          exact (((Real.continuous_cos.comp hx_cont).neg).sub
            (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul hx_cont)))).sub
            ((continuous_const.mul hf_cont').mul (Real.continuous_sin.comp hx_cont))
      have hA_rel : ∀ t : ℝ, A_avg t = P * A_lyap t * Q := fun t ↦ by
        let s : ℝ := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
        let g_lyap : (ℝ × ℝ) → (ℝ × ℝ) := ODE.lyapunovSystemField lam fx fy Fx Fy s μ
        let g_avg : (ℝ × ℝ) → (ℝ × ℝ) := averagedField a μ (fun r ↦ μ * f r) s
        have hg_eq : g_avg = fun w ↦ e (g_lyap (e.symm (w - (φ₀, (0 : ℝ))))) := by
          funext w
          simp only [g_avg, g_lyap, hconj_field μ s (w - (φ₀, (0 : ℝ)))]
          congr 1; ext <;> simp
        have hg_lyap_diff : DifferentiableAt ℝ g_lyap (z_lyap μ s) := by
          have hfx_d : DifferentiableAt ℝ fx (z_lyap μ s) := by
            have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ s₀ * (u - Real.sin u))
                ((z_lyap μ s).2 / lam) := by fun_prop
            have h2 : DifferentiableAt ℝ (fun u : ℝ ↦ (a ^ 2 / 4) * (2 * u - Real.sin (2 * u)))
                ((z_lyap μ s).2 / lam) := by fun_prop
            have hdiv : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ w.2 / lam) (z_lyap μ s) := by
              fun_prop
            exact (h1.add h2).comp (z_lyap μ s) hdiv
          have hFx_d : DifferentiableAt ℝ (fun w : ℝ × ℝ ↦ Fx (s, w, μ)) (z_lyap μ s) := by
            rw [show (fun w : ℝ × ℝ ↦ Fx (s, w, μ)) =
                fun w ↦ -w.1 + s₀ * f s * Real.cos (w.2 / lam) from rfl]
            fun_prop
          dsimp only [g_lyap]
          rw [show ODE.lyapunovSystemField lam fx fy Fx Fy s μ = fun w : ℝ × ℝ ↦
              (-lam * w.2 + fx w + μ * Fx (s, w, μ),
                lam * w.1 + fy w + μ * Fy (s, w, μ)) from rfl]
          have hcomp1 : DifferentiableAt ℝ
              (fun w : ℝ × ℝ ↦ -lam * w.2 + fx w + μ * Fx (s, w, μ)) (z_lyap μ s) :=
            (((differentiableAt_const (-lam)).mul differentiableAt_snd).add hfx_d).add
              ((differentiableAt_const μ).mul hFx_d)
          have hcomp2 : DifferentiableAt ℝ
              (fun w : ℝ × ℝ ↦ lam * w.1 + fy w + μ * Fy (s, w, μ)) (z_lyap μ s) := by
            dsimp only [fy, Fy]
            fun_prop
          exact hcomp1.prodMk hcomp2
        have hsub_fd : HasFDerivAt (fun w : ℝ × ℝ ↦ e.symm (w - (φ₀, (0 : ℝ))))
            e.symm.toContinuousLinearMap (x μ s) :=
          e.symm.toContinuousLinearMap.hasFDerivAt.comp (x μ s)
            ((hasFDerivAt_id (x μ s)).sub_const _)
        have hcomp_fd : HasFDerivAt g_avg
            (e.toContinuousLinearMap.comp
              ((fderiv ℝ g_lyap (z_lyap μ s)).comp e.symm.toContinuousLinearMap)) (x μ s) := by
          rw [hg_eq]
          have hzx : e.symm (x μ s - (φ₀, (0 : ℝ))) = z_lyap μ s := by
            ext <;> simp [x, he_symm, mul_div_cancel₀ _ hlam_pos.ne']
          have hlyap_fd : HasFDerivAt g_lyap (fderiv ℝ g_lyap (z_lyap μ s))
              (e.symm (x μ s - (φ₀, (0 : ℝ)))) := by
            rw [hzx]; exact hg_lyap_diff.hasFDerivAt
          have h2 := hlyap_fd.comp (x μ s) hsub_fd
          have h3 := e.toContinuousLinearMap.hasFDerivAt.comp (x μ s) h2
          exact h3
        have hfd_apply : ∀ v : ℝ × ℝ, fderiv ℝ g_avg (x μ s) v =
            e (fderiv ℝ g_lyap (z_lyap μ s) (e.symm v)) := fun v ↦ by
          rw [hcomp_fd.fderiv]; rfl
        have h01 : fderiv ℝ g_lyap (z_lyap μ s) (0, lam) =
            lam • fderiv ℝ g_lyap (z_lyap μ s) (0, 1) := by
          rw [show ((0 : ℝ), lam) = lam • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul]
        have hs10 : e.symm (1, 0) = (0, lam) := by simp [he_symm]
        have hs01 : e.symm (0, 1) = (1, 0) := by simp [he_symm]
        have hv10 : fderiv ℝ g_avg (x μ s) (1, 0) =
            (lam * (fderiv ℝ g_lyap (z_lyap μ s) (0, 1)).2 / lam,
              lam * (fderiv ℝ g_lyap (z_lyap μ s) (0, 1)).1) := by
          rw [hfd_apply (1, 0), hs10, h01]
          rfl
        have hv01 : fderiv ℝ g_avg (x μ s) (0, 1) =
            ((fderiv ℝ g_lyap (z_lyap μ s) (1, 0)).2 / lam,
              (fderiv ℝ g_lyap (z_lyap μ s) (1, 0)).1) := by
          rw [hfd_apply (0, 1), hs01]
          rfl
        have h10_ne : (1 : Fin 2) ≠ 0 := by decide
        have hAvg00 : A_avg t 0 0 = (fderiv ℝ g_avg (x μ s) (1, 0)).1 := rfl
        have hAvg01 : A_avg t 0 1 = (fderiv ℝ g_avg (x μ s) (0, 1)).1 := by
          dsimp only [A_avg, g_avg]
          simp only [Matrix.of_apply, ite_eq_right h10_ne.elim]; rfl
        have hAvg10 : A_avg t 1 0 = (fderiv ℝ g_avg (x μ s) (1, 0)).2 := by
          dsimp only [A_avg, g_avg]
          simp only [Matrix.of_apply, ite_eq_right h10_ne.elim]; rfl
        have hAvg11 : A_avg t 1 1 = (fderiv ℝ g_avg (x μ s) (0, 1)).2 := by
          dsimp only [A_avg, g_avg]
          simp only [Matrix.of_apply, ite_eq_right h10_ne.elim]; rfl
        have hLyap00 : A_lyap t 0 0 = (fderiv ℝ g_lyap (z_lyap μ s) (1, 0)).1 := by
          dsimp only [A_lyap, g_lyap]
          rw [ODE.lyapunovVariationalMatrix_apply]
          rfl
        have hLyap01 : A_lyap t 0 1 = (fderiv ℝ g_lyap (z_lyap μ s) (0, 1)).1 := by
          dsimp only [A_lyap, g_lyap]
          rw [ODE.lyapunovVariationalMatrix_apply]
          simp only [ite_eq_right h10_ne.elim]; rfl
        have hLyap10 : A_lyap t 1 0 = (fderiv ℝ g_lyap (z_lyap μ s) (1, 0)).2 := by
          dsimp only [A_lyap, g_lyap]
          rw [ODE.lyapunovVariationalMatrix_apply]
          simp only [ite_eq_right h10_ne.elim]; rfl
        have hLyap11 : A_lyap t 1 1 = (fderiv ℝ g_lyap (z_lyap μ s) (0, 1)).2 := by
          dsimp only [A_lyap, g_lyap]
          rw [ODE.lyapunovVariationalMatrix_apply]
          simp only [ite_eq_right h10_ne.elim]; rfl
        ext i j
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
          simp only [Matrix.mul_apply, Fin.sum_univ_two, P, Q, Matrix.of_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero, one_mul,
            mul_one]
        · rw [hAvg00, hv10, hLyap11]; field_simp [hlam_pos.ne']; ring
        · rw [hAvg01, hv01, hLyap10]; ring
        · rw [hAvg10, hv10, hLyap01]; dsimp only; ring
        · rw [hAvg11, hv01, hLyap00]; simp
      have hA_lyap_eq : ∀ t : ℝ, A_lyap t = Q * A_avg t * P := fun t ↦ by
        rw [hA_rel t, ← mul_assoc, ← mul_assoc, hQP, one_mul, mul_assoc, hQP, mul_one]
      have hA_lyap_cont : Continuous A_lyap := by
        rw [funext hA_lyap_eq]
        exact ((continuous_const : Continuous fun _ : ℝ ↦ Q).mul hA_avg_cont).mul
          (continuous_const : Continuous fun _ : ℝ ↦ P)
      have hD_eq : TauCeti.dysonSeriesLeft A_avg (2 * Real.pi) =
          P * TauCeti.dysonSeriesLeft A_lyap (2 * Real.pi) * Q := by
        let X : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ P * TauCeti.dysonSeriesLeft A_lyap t * Q
        have hX0 : X 0 = 1 := by
          dsimp only [X]; rw [TauCeti.dysonSeriesLeft_zero, mul_one, hPQ]
        have hXd : ∀ t : ℝ, HasDerivAt X (A_avg t * X t) t := fun t ↦ by
          have hd := ((hasDerivAt_const t P).mul
            (TauCeti.hasDerivAt_dysonSeriesLeft hA_lyap_cont t)).mul (hasDerivAt_const t Q)
          refine hd.congr_deriv ?_
          dsimp only [X]; rw [hA_rel t]
          change (0 * TauCeti.dysonSeriesLeft A_lyap t +
              P * (A_lyap t * TauCeti.dysonSeriesLeft A_lyap t)) * Q +
              (P * TauCeti.dysonSeriesLeft A_lyap t) * 0 =
            (P * A_lyap t * Q) * (P * TauCeti.dysonSeriesLeft A_lyap t * Q)
          rw [zero_mul, zero_add, mul_zero, add_zero]
          calc P * (A_lyap t * TauCeti.dysonSeriesLeft A_lyap t) * Q
              = P * A_lyap t * 1 * TauCeti.dysonSeriesLeft A_lyap t * Q := by
                  simp only [mul_one, mul_assoc]
            _ = P * A_lyap t * (Q * P) * TauCeti.dysonSeriesLeft A_lyap t * Q := by rw [hQP]
            _ = (P * A_lyap t * Q) * (P * TauCeti.dysonSeriesLeft A_lyap t * Q) := by
                  simp only [mul_assoc]
        have heq := TauCeti.eq_dysonSeriesLeft_mul hA_avg_cont hXd (2 * Real.pi)
        rw [hX0, mul_one] at heq; exact heq.symm
      have hM_avg_eq : TauCeti.monodromyOp A_avg (2 * Real.pi) 0 =
          P * TauCeti.monodromyOp A_lyap (2 * Real.pi) 0 * Q := by
        rw [TauCeti.monodromyOp_zero_right, TauCeti.monodromyOp_zero_right, hD_eq]
      have hdetPQ : P.det * Q.det = 1 := by rw [← Matrix.det_mul, hPQ, Matrix.det_one]
      have hdet_eq : (TauCeti.monodromyOp A_avg (2 * Real.pi) 0).det =
          (TauCeti.monodromyOp A_lyap (2 * Real.pi) 0).det := by
        rw [hM_avg_eq, Matrix.det_mul, Matrix.det_mul]
        calc P.det * (TauCeti.monodromyOp A_lyap (2 * Real.pi) 0).det * Q.det
            = (P.det * Q.det) * (TauCeti.monodromyOp A_lyap (2 * Real.pi) 0).det := by ring
          _ = (TauCeti.monodromyOp A_lyap (2 * Real.pi) 0).det := by rw [hdetPQ, one_mul]
      have htr_eq : (TauCeti.monodromyOp A_avg (2 * Real.pi) 0).trace =
          (TauCeti.monodromyOp A_lyap (2 * Real.pi) 0).trace := by
        rw [hM_avg_eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, one_mul]
      change |((TauCeti.monodromyOp A_avg (2 * Real.pi) 0).det)| < 1 ∧
        |((TauCeti.monodromyOp A_avg (2 * Real.pi) 0).trace)| <
          1 + (TauCeti.monodromyOp A_avg (2 * Real.pi) 0).det
      rw [hdet_eq, htr_eq]
      dsimp only [A_lyap]
      rw [hz_eq_z']
      exact hSC_lyap
    refine ⟨hμV, fun t ↦ by simpa [abs_of_pos hμ.1] using hbd_x t, hSC_avg, fun t₀ ↦ ?_⟩
    have hstab_z := hstab_z' t₀
    rw [← hz_eq_z'] at hstab_z
    have hstab_conj := (ODE.isNonautAsymptoticallyStableOn_conj_iff e
      (fun t ↦ ODE.lyapunovSystemField lam fx fy Fx Fy t μ) (z_lyap μ) t₀).mpr hstab_z
    have heq_f : (fun t w ↦ e (ODE.lyapunovSystemField lam fx fy Fx Fy t μ (e.symm w))) =
        fun t w ↦ averagedField a μ (fun s ↦ μ * f s) t (w + (φ₀, (0 : ℝ))) := funext fun t ↦
      funext fun w ↦ by rw [hconj_field μ t w, show (φ₀ + w.1, w.2) = w + (φ₀, (0 : ℝ)) by
        ext <;> [exact add_comm _ _; exact (add_zero _).symm]]
    have heq_x : (fun t ↦ e (z_lyap μ t)) = fun t ↦ x μ t - (φ₀, (0 : ℝ)) := by
      ext t <;> simp [e, x]
    rw [heq_f, heq_x] at hstab_conj
    exact (isNonautAsymptoticallyStableOn_add_const_iff (φ₀, (0 : ℝ))
      (averagedField a μ (fun s ↦ μ * f s)) (x μ) t₀).mp hstab_conj
  · push Not at hlam2
    obtain ⟨δ_res, hδ_res_pos, hstab_res⟩ := proposition_two_resonant_stab hsin hlam_pos hlam_sq
      hlam hlam2 hf_an hf_per hC_w_nn hM_f_nn hM_f_bd
    refine ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an', hz₀_base', x, min δ₁ δ_res,
      lt_min hδ₁_pos hδ_res_pos, C_w, hC_w_nn, hx_sol, hx0_eq, hx_uniq, fun μ hμ ↦ ?_⟩
    obtain ⟨hμV, _, hbd_x⟩ := h_w_bound μ
      (by rw [abs_of_pos hμ.1]; exact hμ.2.trans_le (min_le_left _ _))
    have hbd_pos : ∀ t : ℝ, ‖x μ t - (φ₀, (0 : ℝ))‖ ≤ C_w * μ := fun t ↦ by
      simpa [abs_of_pos hμ.1] using hbd_x t
    have hres := hstab_res ⟨hμ.1, hμ.2.trans_le (min_le_right _ _)⟩ (hx_sol μ hμV).1 hbd_pos
    exact ⟨hμV, hbd_pos, hres.1, hres.2⟩

/-- **Proposition 2 (analytic branch around the downward equilibrium `(0, 0)`)**: for any
`a : ℝ` with `√(1 + a ^ 2 / 2) ∉ ℤ` and any real-analytic `2π`-periodic `f`, the averaged system
`\eqref{eq3}` with `F(t) = μ f(t)` admits a locally unique real-analytic `2π`-periodic branch
`x μ` coinciding with `(0, 0)` at `μ = 0` that satisfies `‖x μ t‖ ≤ C * μ` and is locally
asymptotically stable on `Set.Ici t₀` for all `t₀ : ℝ` and sufficiently small `μ > 0`
(including the half-integer resonance case `2 √(1 + a ^ 2 / 2) ∈ ℤ` and correcting the sign
`-μ x` in the harmonic-oscillator normal form). -/
theorem proposition_two_downward_branch (a : ℝ) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hlam : ∀ n : ℤ, Real.sqrt (1 + a ^ 2 / 2) ≠ (n : ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ ((0 : ℝ), (0 : ℝ)) ∈ O ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (0, 0) ∧
          ∃ x : ℝ → ℝ → ℝ × ℝ, ∃ δ > 0, ∃ C ≥ 0,
            (∀ μ ∈ V,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (averagedField a μ (fun s ↦ μ * f s)) (x μ) ∧
              x μ 0 = z₀ μ ∧ x μ 0 ∈ O) ∧
            (∀ t : ℝ, x 0 t = (0, 0)) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (averagedField a μ (fun s ↦ μ * f s)) y →
              y 0 ∈ O → ∀ t : ℝ, y t = x μ t) ∧
            (∀ μ ∈ Ioo 0 δ, μ ∈ V ∧
              (∀ t : ℝ, ‖x μ t‖ ≤ C * μ) ∧
              ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
                (averagedField a μ (fun s ↦ μ * f s)) (x μ) t₀) := by
  have hlam_pos : 0 < Real.sqrt (1 + a ^ 2 / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : Real.sqrt (1 + a ^ 2 / 2) ^ 2 = Real.cos 0 + a ^ 2 / 2 := by
    rw [Real.sq_sqrt (by positivity), Real.cos_zero]
  obtain ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an, hz₀_base, x, δ, hδ, C, hC,
      hx_sol, hx0, hx_uniq, hx_pos⟩ :=
    proposition_two_equilibrium_branch Real.sin_zero hlam_pos hlam_sq hlam hf_an hf_per
  refine ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an, hz₀_base, x, δ, hδ, C, hC,
    hx_sol, hx0, hx_uniq, fun μ hμ ↦ ?_⟩
  obtain ⟨hμV, hbd, _, hstab⟩ := hx_pos μ hμ
  exact ⟨hμV, (by simpa [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl] using hbd), hstab⟩

/-- **Proposition 2 (Section 3.1, literal downward statement)**: for any `a : ℝ` with
`√(1 + a ^ 2 / 2) ∉ ℤ` and any real-analytic `2π`-periodic `f`, there exists `δ > 0` such that
for all `μ ∈ (0, δ)` the averaged system `\eqref{eq3}` with `F(t) = μ f(t)` admits a
`2π`-periodic, asymptotically stable solution `x μ` converging uniformly to `(0, 0)` as
`μ → 0⁺`. -/
theorem proposition_two_downward (a : ℝ) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hlam : ∀ n : ℤ, Real.sqrt (1 + a ^ 2 / 2) ≠ (n : ℝ)) :
    ∃ x : ℝ → ℝ → ℝ × ℝ, ∃ δ > 0,
      (∀ μ ∈ Ioo 0 δ,
        ODE.IsNonautPeriodicODESol (2 * Real.pi)
          (averagedField a μ (fun s ↦ μ * f s)) (x μ) ∧
        ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
          (averagedField a μ (fun s ↦ μ * f s)) (x μ) t₀) ∧
      (∀ t : ℝ, x 0 t = (0, 0)) ∧
      (∀ ε > 0, ∃ δ' ∈ Ioo 0 δ, ∀ μ ∈ Ioo 0 δ', ∀ t : ℝ, ‖x μ t‖ < ε) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, x, δ, hδ, C, hC, hx_sol, hx0, _, hx_pos⟩ :=
    proposition_two_downward_branch a hf_an hf_per hlam
  refine ⟨x, δ, hδ, fun μ hμ ↦ ⟨(hx_sol μ (hx_pos μ hμ).1).1, (hx_pos μ hμ).2.2⟩, hx0,
    fun ε hε ↦ ?_⟩
  let δ' : ℝ := min (δ / 2) (ε / (C + 1))
  have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  refine ⟨δ', ⟨lt_min (half_pos hδ) (div_pos hε (by linarith)), hδ'_lt⟩, fun μ hμ t ↦ ?_⟩
  have hbd := (hx_pos μ ⟨hμ.1, hμ.2.trans hδ'_lt⟩).2.1 t
  have hC_lt := mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hμ.1.le
  have hmul_lt := (lt_div_iff₀' (by linarith : (0 : ℝ) < C + 1)).mp
    (hμ.2.trans_le (min_le_right _ _))
  linarith

/-- **Proposition 2 (analytic non-falling branch around `(π, 0)`)**: for `2 < a ^ 2` with
`√(a ^ 2 / 2 - 1) ∉ ℤ` and any real-analytic `2π`-periodic `f`, the averaged system `\eqref{eq3}`
with `F(t) = μ f(t)` admits a locally unique real-analytic `2π`-periodic branch `x μ` coinciding
with `upwardEquilibrium` at `μ = 0` that is strictly non-falling (`‖x μ t - (π, 0)‖ ≤ C * μ`)
and locally asymptotically stable on `Set.Ici t₀` for all `t₀ : ℝ` and sufficiently small `μ > 0`
(including `2 √(a ^ 2 / 2 - 1) ∈ ℤ`). -/
theorem proposition_two_upward_nonfalling_branch {a : ℝ} (ha : 2 < a ^ 2) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hlam : ∀ n : ℤ, Real.sqrt (a ^ 2 / 2 - 1) ≠ (n : ℝ)) :
    ∃ V : Set ℝ, IsOpen V ∧ (0 : ℝ) ∈ V ∧
      ∃ O : Set (ℝ × ℝ), IsOpen O ∧ (Real.pi, (0 : ℝ)) ∈ O ∧
        ∃ z₀ : ℝ → ℝ × ℝ, AnalyticOnNhd ℝ z₀ V ∧ z₀ 0 = (Real.pi, 0) ∧
          ∃ x : ℝ → ℝ → ℝ × ℝ, ∃ δ > 0, ∃ C ≥ 0,
            (∀ μ ∈ V,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (averagedField a μ (fun s ↦ μ * f s)) (x μ) ∧
              x μ 0 = z₀ μ ∧ x μ 0 ∈ O) ∧
            (∀ t : ℝ, x 0 t = upwardEquilibrium t) ∧
            (∀ μ ∈ V, ∀ y : ℝ → ℝ × ℝ,
              ODE.IsNonautPeriodicODESol (2 * Real.pi)
                (averagedField a μ (fun s ↦ μ * f s)) y →
              y 0 ∈ O → ∀ t : ℝ, y t = x μ t) ∧
            (∀ μ ∈ Ioo 0 δ, μ ∈ V ∧
              IsStrictNonFalling (fun t ↦ (x μ t).1) ∧
              (∀ t : ℝ, ‖x μ t - (Real.pi, (0 : ℝ))‖ ≤ C * μ) ∧
              ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
                (averagedField a μ (fun s ↦ μ * f s)) (x μ) t₀) := by
  have hlam_pos : 0 < Real.sqrt (a ^ 2 / 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : Real.sqrt (a ^ 2 / 2 - 1) ^ 2 = Real.cos Real.pi + a ^ 2 / 2 := by
    rw [Real.sq_sqrt (by linarith), Real.cos_pi]; ring
  obtain ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an, hz₀_base, x, δ₁, hδ₁, C, hC,
      hx_sol, hx0, hx_uniq, hx_pos⟩ :=
    proposition_two_equilibrium_branch Real.sin_pi hlam_pos hlam_sq hlam hf_an hf_per
  let δ : ℝ := min δ₁ (Real.pi / (2 * (C + 1)))
  refine ⟨V, hV_open, h0_V, O, hO_open, h0_O, z₀, hz₀_an, hz₀_base, x, δ,
    lt_min hδ₁ (div_pos Real.pi_pos (by positivity)), C, hC, hx_sol, hx0, hx_uniq, fun μ hμ ↦ ?_⟩
  obtain ⟨hμV, hbd, _, hstab⟩ := hx_pos μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  refine ⟨hμV, fun t ↦ ?_, hbd, hstab⟩
  have hC_lt := mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hμ.1.le
  have h2 := (lt_div_iff₀' (by linarith : (0 : ℝ) < C + 1)).mp
    (by simpa [div_div] using hμ.2.trans_le (min_le_right _ _) : μ < (Real.pi / 2) / (C + 1))
  have hphi_abs : |(x μ t).1 - Real.pi| < Real.pi / 2 :=
    ((le_max_left _ _ : |(x μ t).1 - Real.pi| ≤ ‖x μ t - (Real.pi, (0 : ℝ))‖).trans
      (hbd t)).trans_lt (by linarith)
  rcases abs_lt.mp hphi_abs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

/-- **Proposition 2 (upward non-falling companion)**: for `2 < a ^ 2` with
`√(a ^ 2 / 2 - 1) ∉ ℤ` and any real-analytic `2π`-periodic `f`, there exists `δ > 0` such that
for all `μ ∈ (0, δ)` the averaged system `\eqref{eq3}` with `F(t) = μ f(t)` admits a
`2π`-periodic, strictly non-falling, locally asymptotically stable solution `x`. -/
theorem proposition_two_upward_nonfalling {a : ℝ} (ha : 2 < a ^ 2) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hlam : ∀ n : ℤ, Real.sqrt (a ^ 2 / 2 - 1) ≠ (n : ℝ)) :
    ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ (fun s ↦ μ * f s)) x ∧
      IsStrictNonFalling (fun t ↦ (x t).1) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
        (averagedField a μ (fun s ↦ μ * f s)) x t₀ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, x, δ, hδ, _, _, hx_sol, _, _, hx_pos⟩ :=
    proposition_two_upward_nonfalling_branch ha hf_an hf_per hlam
  refine ⟨δ, hδ, fun μ hμ ↦ ⟨x μ, (hx_sol μ (hx_pos μ hμ).1).1, (hx_pos μ hμ).2.1,
    (hx_pos μ hμ).2.2.2⟩⟩

/-- **Proposition 2 (upward non-falling companion with strict Schur–Cohn monodromy)**:
refines `proposition_two_upward_nonfalling` by also returning strict Schur–Cohn monodromy of the
averaged variational matrix along `x`, enabling direct lifting to the original system
`\eqref{eq2}`. -/
theorem proposition_two_upward_nonfalling_monodromy {a : ℝ} (ha : 2 < a ^ 2) {f : ℝ → ℝ}
    (hf_an : AnalyticOnNhd ℝ f univ) (hf_per : Function.Periodic f (2 * Real.pi))
    (hlam : ∀ n : ℤ, Real.sqrt (a ^ 2 / 2 - 1) ≠ (n : ℝ)) :
    ∃ δ > 0, ∀ μ ∈ Ioo 0 δ, ∃ x : ℝ → ℝ × ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ (fun s ↦ μ * f s)) x ∧
      IsStrictNonFalling (fun t ↦ (x t).1) ∧
      (let M := TauCeti.monodromyOp (fun t ↦ Matrix.of fun i j : Fin 2 ↦
          let s := projIcc 0 (2 * Real.pi) Real.two_pi_pos.le t
          let vec := fderiv ℝ (fun z ↦ averagedField a μ (fun r ↦ μ * f r) s z) (x s)
            (if j = 0 then (1, 0) else (0, 1))
          if i = 0 then vec.1 else vec.2) (2 * Real.pi) 0;
        |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
        (averagedField a μ (fun s ↦ μ * f s)) x t₀ := by
  have hlam_pos : 0 < Real.sqrt (a ^ 2 / 2 - 1) := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : Real.sqrt (a ^ 2 / 2 - 1) ^ 2 = Real.cos Real.pi + a ^ 2 / 2 := by
    rw [Real.sq_sqrt (by linarith), Real.cos_pi]; ring
  obtain ⟨V, _, _, O, _, _, z₀, _, _, x, δ₁, hδ₁, C, hC, hx_sol, _, _, hx_pos⟩ :=
    proposition_two_equilibrium_branch Real.sin_pi hlam_pos hlam_sq hlam hf_an hf_per
  let δ : ℝ := min δ₁ (Real.pi / (2 * (C + 1)))
  refine ⟨δ, lt_min hδ₁ (div_pos Real.pi_pos (by positivity)), fun μ hμ ↦ ?_⟩
  obtain ⟨hμV, hbd, hSC, hstab⟩ := hx_pos μ ⟨hμ.1, hμ.2.trans_le (min_le_left _ _)⟩
  refine ⟨x μ, (hx_sol μ hμV).1, fun t ↦ ?_, hSC, hstab⟩
  have hC_lt := mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) hμ.1.le
  have h2 := (lt_div_iff₀' (by linarith : (0 : ℝ) < C + 1)).mp
    (by simpa [div_div] using hμ.2.trans_le (min_le_right _ _) : μ < (Real.pi / 2) / (C + 1))
  have hphi_abs : |(x μ t).1 - Real.pi| < Real.pi / 2 :=
    ((le_max_left _ _ : |(x μ t).1 - Real.pi| ≤ ‖x μ t - (Real.pi, (0 : ℝ))‖).trans
      (hbd t)).trans_lt (by linarith)
  rcases abs_lt.mp hphi_abs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith⟩

end PropositionTwo

end Papers.arxiv_2205_12057
