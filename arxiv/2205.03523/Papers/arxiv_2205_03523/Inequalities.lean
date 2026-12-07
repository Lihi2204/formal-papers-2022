module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v1), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.Perturbation
public import Papers.arxiv_2205_03523.LogTransforms

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tensor Tail Inequalities via Parametrization Double Tensor Integrals

Formalizes the deterministic operator-norm inequalities and Markov tail probability bounds of
Section 6 of `arXiv:2205.03523v1`, combining the divided-difference and divided-sum PDTI
perturbation formulas (`perturbation_sandwich_sub_of_eqOn_ne`,
`perturbation_sandwich_add_of_eqOn_ne`) with the $H^1(\mathbb{R})$ Fourier log-ratio symbol-norm
bounds (`cor1_fourier_psiNorm_le_real`) and Ando's fractional-power operator norm inequality
(`norm_rpow_sub_rpow_le`).

## Main declarations

* `thm3_heinz_kernel`, `thm3_heinz_deterministic`, `thm3_heinz_tail_bound`,
  `thm3_heinz_boundary_zero_norm_eq`, `thm3_heinz_boundary_self_norm_eq`: repaired higher-order
  Heinz divided-difference norm, tail probability bounds, and boundary identities (Theorem 3).
* `cor4_heinz_sum_kernel`, `cor4_heinz_sum_deterministic`, `cor4_heinz_sum_tail_bound`,
  `cor4_heinz_sum_boundary_zero_norm_eq`, `cor4_heinz_sum_boundary_self_norm_eq`: repaired
  higher-order Heinz divided-sum norm, tail probability bounds, and boundary identities
  (Corollary 4).
* `thm4_commutator_kernel`, `thm4_commutator_deterministic`, `thm4_commutator_tail_bound`,
  `thm4_commutator_deterministic_at_one`, `thm4_commutator_boundary_zero_norm_eq`:
  fractional modulus commutator norm, tail probability bounds on $0 < \nu \le 1$, and boundary
  identities (Theorem 4).
* `thm5_bks_kernel`, `thm5_bks_deterministic`, `thm5_bks_deterministic_rpow`,
  `thm5_bks_tail_bound`, `thm5_bks_tail_bound_rpow`, `thm5_bks_ando_deterministic`,
  `thm5_bks_ando_tail_bound`: Birman–Koplienko–Solomyak fractional-power norm and tail probability
  bounds via Ando's inequality, including the closed-interval $0 \le \omega \le 1$ sharp tail bound
  (Theorem 5).
* `thm6_general_diff_kernel`, `thm6_general_diff_deterministic`, `thm6_general_diff_tail_bound`:
  generalized asymmetric Heinz divided-difference norm and tail probability bounds (Theorem 6).
* `cor5_general_sum_kernel`, `cor5_general_sum_deterministic`, `cor5_general_sum_tail_bound`:
  generalized asymmetric Heinz divided-sum norm and tail probability bounds (Corollary 5).

## Source correspondence

* Section 6 (`\label{thm:11lma}`, lines 1061–1115): `thm3_heinz_kernel`,
  `thm3_heinz_deterministic`, `thm3_heinz_tail_bound`.
* Section 6 (`\label{cor:11lma}`, lines 1122–1138): `cor4_heinz_sum_kernel`,
  `cor4_heinz_sum_deterministic`, `cor4_heinz_sum_tail_bound`.
* Section 6 (`\label{thm:15lma}`, lines 1154–1208): `thm4_commutator_kernel`,
  `thm4_commutator_deterministic`, `thm4_commutator_tail_bound`.
* Section 6 (`\label{thm:16thm}`, lines 1213–1304): `thm5_bks_kernel`,
  `thm5_bks_deterministic`, `thm5_bks_deterministic_rpow`, `thm5_bks_tail_bound`,
  `thm5_bks_tail_bound_rpow`.
* Section 6 (`\label{thm:17lma}`, lines 1307–1359): `thm6_general_diff_kernel`,
  `thm6_general_diff_deterministic`, `thm6_general_diff_tail_bound`.
* Section 6 (`\label{cor:17lma}`, lines 1365–1380): `cor5_general_sum_kernel`,
  `cor5_general_sum_deterministic`, `cor5_general_sum_tail_bound`.

## Formalization Notes

* In `\label{thm:11lma}` (line 1063), `\label{cor:11lma}` (line 1124), `\label{thm:17lma}`
  (line 1309), and `\label{cor:17lma}` (line 1367 of `arXiv:2205.03523v1`), $\mathcal{A}$ and
  $\mathcal{B}$ are stated to be random Hermitian tensors rather than random positive-definite
  tensors (contrasting with `\label{thm:15lma}` and `\label{thm:16thm}` on lines 1156 and 1215),
  even though the proofs substitute $t = \log(\lambda_{\mathcal{A}} / \lambda_{\mathcal{B}})$ or
  $t = \log(\lambda_{\mathcal{A}}^m / \lambda_{\mathcal{B}}^n)$. All four Hermitian claims are
  false even for integer or normal square-root powers on $1 \times 1$ Hermitian tensors
  $\mathcal{A} = I, \mathcal{B} = -I, \mathcal{X} = I$ (`erratum_thm3_hermitian_counterexample`,
  `erratum_cor4_hermitian_counterexample`, `erratum_thm6_hermitian_counterexample`,
  `erratum_cor5_hermitian_counterexample`), and hold on positive-definite tensors as proved below.
* Across Section 6, `arXiv:2205.03523v1` states closed
  parameter intervals ($0 \le \omega \le m$; $0 \le \nu \le 1$ with $r_0, r_1 \ge 0, r_0 + r_1 = 1$;
  $0 \le \omega \le 1$; $0 \le \alpha, \beta \le 1$). At the excluded boundary parameters (except
  $\nu = 1$ in Theorem 4 where $g \equiv 0 \in H^1(\mathbb{R})$ and both sides vanish, and
  $\alpha = 0$ or $\beta = 0$ with the other $< 1$ in Theorem 6 and Corollary 5), the multiplier
  $g(t)$ fails to lie in $L^2(\mathbb{R})$ (`eRealFourierBoundInf g = ⊤`, proved as exact `iff`s in
  `InequalitiesBoundary.lean`), and Theorem 5 at $\omega = 0$ divides by $\omega = 0$.
  Direct sharp boundary identities and closed-interval Ando bounds are provided alongside the
  $H^1(\mathbb{R})$ multiplier bounds.
* In `\label{thm:11lma}` (Eqs. (64), (66), (68), (69), lines 1066–1109) and `\label{cor:11lma}`
  (Eq. (72), line 1127 of `arXiv:2205.03523v1`), the left-hand side prints exponents $(m, \omega)$
  and $(\omega, m)$ instead of $(m - \omega, \omega)$ and $(\omega, m - \omega)$ (whereas Eq. (67)
  on line 1090 and the $m = 1$ Heinz specialization on line 1116 use $m - \omega$). For $m = 2$,
  $\omega = 1$, $g(t) \equiv 0$ so the right-hand side is $0$ while $\|\mathcal{A}^2 \mathcal{X}
  \mathcal{B}^1 - \mathcal{A}^1 \mathcal{X} \mathcal{B}^2\| = 2 > 0$ at $\mathcal{A} = 2I$,
  $\mathcal{B} = \mathcal{X} = I$ (`erratum_thm3_heinz_lhs_exponent_counterexample`).
* In `\label{cor:11lma}` (`\label{eq2:cor:11lma}`, line 1135 of `arXiv:2205.03523v1`), the
  multiplier $g(t)$ prints the tail threshold $\theta$ in place of the exponent parameter $\omega$.
  `cor4_heinz_sum_kernel` uses $\omega$, matching the divided-sum symbol; the literal $\theta$
  formula is refuted in `erratum_cor4_theta_exponent_counterexample`.
* In `\label{thm:16thm}` (line 1233 of `arXiv:2205.03523v1`), the proof claims that up to a sign it
  suffices to assume $\mathcal{A}^n - \mathcal{B}^m$ is positive definite, which fails even for
  $2 \times 2$ diagonal positive-definite tensors (`erratum_thm5_diff_not_posDef_counterexample`).
  `thm5_bks_deterministic` proves the bound directly from `norm_rpow_sub_rpow_le` and
  `abs_div_two_mul_le_realFourierBoundInf_rawExpDiffRatio` under standard Lean axioms.
-/

public section

open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder BigOperators NNReal

namespace Papers.arxiv_2205_03523

/-! ### Spectral Power Calculus, Hyperbolic Identities, and Markov Tail Helpers -/

section Helpers

variable {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}

private lemma spectrum_pos_of_posDef (hA : A.PosDef) {x : ℝ} (hx : x ∈ spectrum ℝ A) : 0 < x := by
  rw [spectrum_eq_range_eigenVal hA.isHermitian] at hx
  rcases hx with ⟨i, rfl⟩
  exact eigenVal_pos_of_posDef hA i

private lemma rpow_natCast_eq_pow (hA : A.PosDef) (m : ℕ) : A ^ (m : ℝ) = A ^ m := by
  rw [← spectralFunSum_rpow_eq hA m, ← spectralFunSum_natPow hA.isHermitian m]
  refine spectralFunSum_congr hA.isHermitian fun x _ ↦ ?_
  rw [Real.rpow_natCast, Complex.ofReal_pow]

private lemma rpow_zero_of_posDef (hA : A.PosDef) : A ^ (0 : ℝ) = 1 := by
  simpa using rpow_natCast_eq_pow hA 0

private lemma posDef_natPow (hA : A.PosDef) (m : ℕ) : (A ^ m).PosDef :=
  rpow_natCast_eq_pow hA m ▸ posDef_rpow hA m

private lemma einsteinProd_rpow_rpow (hA : A.PosDef) (p q : ℝ) :
    einsteinProd (A ^ p) (A ^ q) = A ^ (p + q) := by
  rw [← spectralFunSum_rpow_eq hA p, ← spectralFunSum_rpow_eq hA q, ← spectralFunSum_rpow_eq hA,
    einsteinProd_spectralFunSum]
  refine spectralFunSum_congr hA.isHermitian fun x hx ↦ ?_
  rw [← Complex.ofReal_mul, Real.rpow_add (spectrum_pos_of_posDef hA hx)]

private lemma natPow_rpow_eq_rpow_mul (hA : A.PosDef) (m : ℕ) (ω : ℝ) :
    (A ^ m) ^ ω = A ^ ((m : ℝ) * ω) := by
  rw [← spectralFunSum_rpow_eq (posDef_natPow hA m) ω,
    ← spectralFunSum_rpow_eq hA ((m : ℝ) * ω),
    spectralFunSum_ofReal_eq_cfc, ← spectralFunSum_comp_natPow_eq_cfc hA.isHermitian]
  refine spectralFunSum_congr hA.isHermitian fun x hx ↦ ?_
  rw [← Real.rpow_natCast x m, ← Real.rpow_mul (spectrum_pos_of_posDef hA hx).le]

private lemma rawExpDiffRatio_log_div_eq {a b c X Y : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hden : X ^ (2 * c) - Y ^ (2 * c) ≠ 0) :
    rawExpDiffRatio a b c (Real.log (X / Y)) =
      (X ^ (a + c) * Y ^ (c - a) - X ^ (b + c) * Y ^ (c - b)) / (X ^ (2 * c) - Y ^ (2 * c)) := by
  rw [rawExpDiffRatio_def]
  simp_rw [mul_comm _ (Real.log (X / Y)), ← Real.rpow_def_of_pos (div_pos hX hY),
    Real.div_rpow hX.le hY.le]
  have ha1 : X ^ a * X ^ c = X ^ (a + c) := (Real.rpow_add hX a c).symm
  have ha2 : Y ^ c * (Y ^ a)⁻¹ = Y ^ (c - a) := by
    rw [← Real.rpow_neg hY.le, ← Real.rpow_add hY]; congr 1
  have hb1 : X ^ b * X ^ c = X ^ (b + c) := (Real.rpow_add hX b c).symm
  have hb2 : Y ^ c * (Y ^ b)⁻¹ = Y ^ (c - b) := by
    rw [← Real.rpow_neg hY.le, ← Real.rpow_add hY]; congr 1
  have hc1 : X ^ c * X ^ c = X ^ (2 * c) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have hc2 : Y ^ c * (Y ^ (-c))⁻¹ = Y ^ (2 * c) := by
    rw [← Real.rpow_neg hY.le, ← Real.rpow_add hY]; congr 1; ring
  have hc3 : X ^ (-c) * X ^ c = 1 := by
    rw [← Real.rpow_add hX, neg_add_cancel, Real.rpow_zero]
  have hc4 : Y ^ c * (Y ^ c)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hY c).ne'
  set pa := X ^ a; set qa := Y ^ a; set pb := X ^ b; set qb := Y ^ b
  set pc := X ^ c; set qc := Y ^ c; set qnc := Y ^ (-c); set pnc := X ^ (-c)
  have hpc : pc ≠ 0 := (Real.rpow_pos_of_pos hX c).ne'
  have hqc : qc ≠ 0 := (Real.rpow_pos_of_pos hY c).ne'
  have hden2 : pc / qc - pnc / qnc ≠ 0 := by
    intro h0
    have hmul := congr_arg (fun z ↦ z * (pc * qc)) h0
    simp only [zero_mul] at hmul
    have hexp : (pc / qc - pnc / qnc) * (pc * qc) = X ^ (2 * c) - Y ^ (2 * c) := by
      calc (pc / qc - pnc / qnc) * (pc * qc)
          = (pc * pc) * (qc * qc⁻¹) - (pnc * pc) * (qc * qnc⁻¹) := by
              simp only [div_eq_mul_inv]; ring
        _ = X ^ (2 * c) - Y ^ (2 * c) := by rw [hc1, hc4, hc3, hc2, mul_one, one_mul]
    exact hden (hexp ▸ hmul)
  rw [eq_div_iff hden, div_mul_eq_mul_div, div_eq_iff hden2]
  calc (pa / qa - pb / qb) * (X ^ (2 * c) - Y ^ (2 * c))
      = ((pa / qa - pb / qb) * (pc * qc)) *
          ((pc * pc) * (qc * qc⁻¹) - (pnc * pc) * (qc * qnc⁻¹)) / (pc * qc) := by
          rw [hc1, hc4, hc3, hc2, mul_one, one_mul]
          field_simp [hpc, hqc]
    _ = ((pa * pc) * (qc * qa⁻¹) - (pb * pc) * (qc * qb⁻¹)) *
          (pc / qc - pnc / qnc) := by
          simp only [div_eq_mul_inv]
          field_simp [hpc, hqc]
    _ = (X ^ (a + c) * Y ^ (c - a) - X ^ (b + c) * Y ^ (c - b)) *
          (pc / qc - pnc / qnc) := by rw [ha1, ha2, hb1, hb2]

private lemma expSumRatio_log_div_eq {a b c X Y : ℝ}
    (hX : 0 < X) (hY : 0 < Y) (hden : X ^ (2 * c) + Y ^ (2 * c) ≠ 0) :
    expSumRatio a b c (Real.log (X / Y)) =
      (X ^ (a + c) * Y ^ (c - a) + X ^ (b + c) * Y ^ (c - b)) / (X ^ (2 * c) + Y ^ (2 * c)) := by
  rw [expSumRatio_def]
  simp_rw [mul_comm _ (Real.log (X / Y)), ← Real.rpow_def_of_pos (div_pos hX hY),
    Real.div_rpow hX.le hY.le]
  have ha1 : X ^ a * X ^ c = X ^ (a + c) := (Real.rpow_add hX a c).symm
  have ha2 : Y ^ c * (Y ^ a)⁻¹ = Y ^ (c - a) := by
    rw [← Real.rpow_neg hY.le, ← Real.rpow_add hY]; congr 1
  have hb1 : X ^ b * X ^ c = X ^ (b + c) := (Real.rpow_add hX b c).symm
  have hb2 : Y ^ c * (Y ^ b)⁻¹ = Y ^ (c - b) := by
    rw [← Real.rpow_neg hY.le, ← Real.rpow_add hY]; congr 1
  have hc1 : X ^ c * X ^ c = X ^ (2 * c) := by
    rw [← Real.rpow_add hX]; congr 1; ring
  have hc2 : Y ^ c * (Y ^ (-c))⁻¹ = Y ^ (2 * c) := by
    rw [← Real.rpow_neg hY.le, ← Real.rpow_add hY]; congr 1; ring
  have hc3 : X ^ (-c) * X ^ c = 1 := by
    rw [← Real.rpow_add hX, neg_add_cancel, Real.rpow_zero]
  have hc4 : Y ^ c * (Y ^ c)⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.rpow_pos_of_pos hY c).ne'
  set pa := X ^ a; set qa := Y ^ a; set pb := X ^ b; set qb := Y ^ b
  set pc := X ^ c; set qc := Y ^ c; set qnc := Y ^ (-c); set pnc := X ^ (-c)
  have hpc : pc ≠ 0 := (Real.rpow_pos_of_pos hX c).ne'
  have hqc : qc ≠ 0 := (Real.rpow_pos_of_pos hY c).ne'
  have hden2 : pc / qc + pnc / qnc ≠ 0 :=
    (add_pos (div_pos (Real.rpow_pos_of_pos hX c) (Real.rpow_pos_of_pos hY c))
      (div_pos (Real.rpow_pos_of_pos hX (-c)) (Real.rpow_pos_of_pos hY (-c)))).ne'
  rw [eq_div_iff hden, div_mul_eq_mul_div, div_eq_iff hden2]
  calc (pa / qa + pb / qb) * (X ^ (2 * c) + Y ^ (2 * c))
      = ((pa / qa + pb / qb) * (pc * qc)) *
          ((pc * pc) * (qc * qc⁻¹) + (pnc * pc) * (qc * qnc⁻¹)) / (pc * qc) := by
          rw [hc1, hc4, hc3, hc2, mul_one, one_mul]
          field_simp [hpc, hqc]
    _ = ((pa * pc) * (qc * qa⁻¹) + (pb * pc) * (qc * qb⁻¹)) *
          (pc / qc + pnc / qnc) := by
          simp only [div_eq_mul_inv]
          field_simp [hpc, hqc]
    _ = (X ^ (a + c) * Y ^ (c - a) + X ^ (b + c) * Y ^ (c - b)) *
          (pc / qc + pnc / qnc) := by rw [ha1, ha2, hb1, hb2]

private lemma prob_norm_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L Y : Ω → ℝ} {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 < θ) (hY_nn : ∀ ω', 0 ≤ Y ω') (hY_int : Integrable Y P)
    (hdom : ∀ ω', L ω' ≤ C * Y ω') :
    P.real {ω' | θ ≤ L ω'} ≤ (C / θ) * ∫ ω', Y ω' ∂P := by
  have hsub : {ω' | θ ≤ L ω'} ⊆ {ω' | θ ≤ C * Y ω'} := fun ω' hω' ↦ hω'.trans (hdom ω')
  have hmarkov : θ * P.real {ω' | θ ≤ C * Y ω'} ≤ ∫ ω', C * Y ω' ∂P :=
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω' ↦ mul_nonneg hC (hY_nn ω'))
      (hY_int.const_mul C) θ
  rw [integral_const_mul] at hmarkov
  calc P.real {ω' | θ ≤ L ω'}
      ≤ P.real {ω' | θ ≤ C * Y ω'} := measureReal_mono hsub
    _ ≤ (C * ∫ ω', Y ω' ∂P) / θ := (le_div_iff₀' hθ).mpr hmarkov
    _ = (C / θ) * ∫ ω', Y ω' ∂P := (div_mul_eq_mul_div C θ (∫ ω', Y ω' ∂P)).symm

private lemma psiNorm_rawExpDiffRatio_log_div_le {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ m else 1
    let κ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ n else 1
    MemPsi (fun p ↦ (smoothExpDiffRatio u v c (Real.log (γ p.1 / κ p.2)) : ℂ)) ∧
      psiNorm (fun p ↦ (smoothExpDiffRatio u v c (Real.log (γ p.1 / κ p.2)) : ℂ)) ≤
        realFourierBoundInf (rawExpDiffRatio u v c) := by
  intro γ κ
  have hγ : ∀ x : ℝ, 0 < γ x := fun x ↦ by
    dsimp only [γ]; split_ifs with hx
    · exact pow_pos hx m
    · exact zero_lt_one
  have hκ : ∀ y : ℝ, 0 < κ y := fun y ↦ by
    dsimp only [κ]; split_ifs with hy
    · exact pow_pos hy n
    · exact zero_lt_one
  have _ := hm; have _ := hn
  obtain ⟨hmem, hpsi⟩ := cor1_fourier_psiNorm_le_real (differentiable_smoothExpDiffRatio hc)
    (memLp_smoothExpDiffRatio hc hu hv) (memLp_deriv_smoothExpDiffRatio hc hu hv) hγ hκ
  rw [← realFourierBoundInf_rawExpDiffRatio_eq_smoothExpDiffRatio] at hpsi
  exact ⟨hmem, hpsi⟩

private lemma psiNorm_expSumRatio_log_div_le {u v c : ℝ}
    (hc : 0 < c) (hu : |u| < c) (hv : |v| < c) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ m else 1
    let κ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ n else 1
    MemPsi (fun p ↦ (expSumRatio u v c (Real.log (γ p.1 / κ p.2)) : ℂ)) ∧
      psiNorm (fun p ↦ (expSumRatio u v c (Real.log (γ p.1 / κ p.2)) : ℂ)) ≤
        realFourierBoundInf (expSumRatio u v c) := by
  intro γ κ
  have hγ : ∀ x : ℝ, 0 < γ x := fun x ↦ by
    dsimp only [γ]; split_ifs with hx
    · exact pow_pos hx m
    · exact zero_lt_one
  have hκ : ∀ y : ℝ, 0 < κ y := fun y ↦ by
    dsimp only [κ]; split_ifs with hy
    · exact pow_pos hy n
    · exact zero_lt_one
  have _ := hm; have _ := hn
  exact cor1_fourier_psiNorm_le_real (differentiable_expSumRatio u v c)
    (memLp_expSumRatio hu hv) (memLp_deriv_expSumRatio hc hu hv) hγ hκ

end Helpers

/-! ### Theorem 3: Higher-Order Heinz Divided-Difference Inequality -/

section Theorem3

/-- Hyperbolic divided-difference multiplier kernel of Theorem 3:
$g(t) = \frac{\exp((m - 2\omega)t/2) - \exp((2\omega - m)t/2)}{\exp(mt/2) - \exp(-mt/2)}$. -/
noncomputable def thm3_heinz_kernel (m : ℕ) (ω : ℝ) : ℝ → ℝ :=
  rawExpDiffRatio (((m : ℝ) - 2 * ω) / 2) ((2 * ω - (m : ℝ)) / 2) ((m : ℝ) / 2)

/-- Explicit formula for `thm3_heinz_kernel`. -/
theorem thm3_heinz_kernel_def (m : ℕ) (ω t : ℝ) :
    thm3_heinz_kernel m ω t =
      rawExpDiffRatio (((m : ℝ) - 2 * ω) / 2) ((2 * ω - (m : ℝ)) / 2) ((m : ℝ) / 2) t := by
  rfl

private lemma thm3_kernel_params {m : ℕ} {ω : ℝ} (hω0 : 0 < ω) (hωm : ω < (m : ℝ)) :
    0 < (m : ℝ) / 2 ∧
      |((m : ℝ) - 2 * ω) / 2| < (m : ℝ) / 2 ∧
      |(2 * ω - (m : ℝ)) / 2| < (m : ℝ) / 2 := by
  have hm_pos : 0 < (m : ℝ) := hω0.trans hωm
  refine ⟨by positivity, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two
  · rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two

private lemma thm3_scalar_identity {m : ℕ} {ω x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ^ m ≠ y ^ m) :
    thm3_heinz_kernel m ω (Real.log (x / y)) =
      x ^ ω * ((x ^ ((m : ℝ) - 2 * ω) - y ^ ((m : ℝ) - 2 * ω)) / (x ^ m - y ^ m)) * y ^ ω := by
  have h2c : 2 * ((m : ℝ) / 2) = (m : ℝ) := by ring
  have hden : x ^ (2 * ((m : ℝ) / 2)) - y ^ (2 * ((m : ℝ) / 2)) ≠ 0 := by
    rw [h2c, Real.rpow_natCast, Real.rpow_natCast]; exact sub_ne_zero.mpr hxy
  rw [thm3_heinz_kernel_def, rawExpDiffRatio_log_div_eq hx hy hden, h2c,
    Real.rpow_natCast, Real.rpow_natCast,
    show ((m : ℝ) - 2 * ω) / 2 + (m : ℝ) / 2 = ω + ((m : ℝ) - 2 * ω) by ring,
    show (m : ℝ) / 2 - ((m : ℝ) - 2 * ω) / 2 = ω by ring,
    show (2 * ω - (m : ℝ)) / 2 + (m : ℝ) / 2 = ω by ring,
    show (m : ℝ) / 2 - (2 * ω - (m : ℝ)) / 2 = ((m : ℝ) - 2 * ω) + ω by ring,
    Real.rpow_add hx, Real.rpow_add hy]
  ring

/-- Repaired deterministic higher-order Heinz divided-difference operator norm inequality
(Theorem 3): for positive-definite tensors $\mathcal{A}, \mathcal{B}$, any
square tensor $\mathcal{X}$, and $0 < \omega < m$,
$\|\mathcal{A}^{m - \omega} \star_N \mathcal{X} \star_N \mathcal{B}^\omega -
\mathcal{A}^\omega \star_N \mathcal{X} \star_N \mathcal{B}^{m - \omega}\| \le
(\mathbb{I}_1^N)^2 \|g\|_{H^1} \|\mathcal{A}^m \star_N \mathcal{X} -
\mathcal{X} \star_N \mathcal{B}^m\|$. -/
theorem thm3_heinz_deterministic {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I)
    {m : ℕ} {ω : ℝ} (hω0 : 0 < ω) (hωm : ω < (m : ℝ)) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) - ω)) X) (B ^ ω) -
        einsteinProd (einsteinProd (A ^ ω) X) (B ^ ((m : ℝ) - ω))‖ ≤
      (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm3_heinz_kernel m ω) *
        ‖einsteinProd (A ^ m) X - einsteinProd X (B ^ m)‖ := by
  obtain ⟨hc, hu, hv⟩ := thm3_kernel_params hω0 hωm
  let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ 1 else 1
  let κ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ 1 else 1
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    (smoothExpDiffRatio (((m : ℝ) - 2 * ω) / 2) ((2 * ω - (m : ℝ)) / 2) ((m : ℝ) / 2)
      (Real.log (γ p.1 / κ p.2)) : ℂ)
  obtain ⟨hψ_mem, hψ_norm⟩ :=
    psiNorm_rawExpDiffRatio_log_div_le hc hu hv zero_lt_one zero_lt_one
  have hid : einsteinProd (einsteinProd (A ^ ((m : ℝ) - ω)) X) (B ^ ω) -
      einsteinProd (einsteinProd (A ^ ω) X) (B ^ ((m : ℝ) - ω)) =
      pdti hA.isHermitian hB.isHermitian ψ (einsteinProd (A ^ m) X - einsteinProd X (B ^ m)) := by
    have hAm_eq : A ^ ((m : ℝ) - ω) = A ^ (ω + ((m : ℝ) - 2 * ω)) := by congr 1; ring
    have hBm_eq : B ^ ((m : ℝ) - ω) = B ^ (((m : ℝ) - 2 * ω) + ω) := by congr 1; ring
    have hlhs : einsteinProd (einsteinProd (A ^ ((m : ℝ) - ω)) X) (B ^ ω) -
        einsteinProd (einsteinProd (A ^ ω) X) (B ^ ((m : ℝ) - ω)) =
        einsteinProd (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ω : ℝ) : ℂ))
          (einsteinProd
              (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ((m : ℝ) - 2 * ω) : ℝ) : ℂ)) X -
            einsteinProd X
              (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ((m : ℝ) - 2 * ω) : ℝ) : ℂ))))
          (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ω : ℝ) : ℂ)) := by
      rw [spectralFunSum_rpow_eq hA, spectralFunSum_rpow_eq hA,
        spectralFunSum_rpow_eq hB, spectralFunSum_rpow_eq hB,
        einsteinProd_sub, sub_einsteinProd, ← einsteinProd_assoc,
        einsteinProd_rpow_rpow hA, ← hAm_eq,
        einsteinProd_assoc (A ^ ω) (einsteinProd X (B ^ ((m : ℝ) - 2 * ω))) (B ^ ω),
        einsteinProd_assoc X (B ^ ((m : ℝ) - 2 * ω)) (B ^ ω),
        einsteinProd_rpow_rpow hB, ← hBm_eq,
        ← einsteinProd_assoc (A ^ ω) X (B ^ ((m : ℝ) - ω))]
    have hrhs : einsteinProd (A ^ m) X - einsteinProd X (B ^ m) =
        einsteinProd (einsteinProd (spectralFunSum hA.isHermitian 1)
          (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x : ℂ) ^ m)) X -
            einsteinProd X (spectralFunSum hB.isHermitian fun y ↦ ((y : ℂ) ^ m))))
          (spectralFunSum hB.isHermitian 1) := by
      rw [spectralFunSum_one, spectralFunSum_one, spectralFunSum_natPow, spectralFunSum_natPow,
        one_einsteinProd, einsteinProd_one]
    rw [hlhs, hrhs]
    refine perturbation_sandwich_sub_of_eqOn_ne hA.isHermitian hB.isHermitian
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      (fun x hx y hy hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_) X
    · have hxy' : x ^ m = y ^ m := by exact_mod_cast hxy
      have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
      have hy_pos : 0 < y := spectrum_pos_of_posDef hB hy
      have hxy_eq : x = y := by
        have hm0 : m ≠ 0 := by
          intro h0; subst h0; simp at hωm; linarith
        exact (pow_left_inj₀ hx_pos.le hy_pos.le hm0).mp hxy'
      rw [hxy_eq]
    · have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
      have hy_pos : 0 < y := spectrum_pos_of_posDef hB hy
      have hxy' : x ^ m ≠ y ^ m := fun h ↦ hxy (by exact_mod_cast h)
      have hγx : γ x = x := (ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h).trans (pow_one x)
      have hκy : κ y = y := (ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h).trans (pow_one y)
      have hlog_ne : Real.log (γ x / κ y) ≠ 0 := by
        rw [hγx, hκy, ne_eq, Real.log_eq_zero]
        push Not
        refine ⟨(div_pos hx_pos hy_pos).ne', ?_, ?_⟩
        · rw [ne_eq, div_eq_one_iff_eq hy_pos.ne']
          exact fun h ↦ hxy' (by rw [h])
        · intro hneg; linarith [div_pos hx_pos hy_pos]
      dsimp only [ψ]
      rw [smoothExpDiffRatio_of_ne_zero _ _ _ hlog_ne, hγx, hκy, ← thm3_heinz_kernel_def,
        thm3_scalar_identity hx_pos hy_pos hxy']
      simp only [div_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_pow]
  rw [hid]
  exact (lemma2_norm_pdti_le hA.isHermitian hB.isHermitian hψ_mem _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hψ_norm (sq_nonneg _)) (norm_nonneg _))

/-- Repaired tail probability inequality of Theorem 3. -/
theorem thm3_heinz_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    (X : SquareTensor N I) {m : ℕ} {ω θ : ℝ}
    (hω0 : 0 < ω) (hωm : ω < (m : ℝ)) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ m)‖) P) :
    P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) - ω)) X) (B ω' ^ ω) -
        einsteinProd (einsteinProd (A ω' ^ ω) X) (B ω' ^ ((m : ℝ) - ω))‖} ≤
      ((dimProd N I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm3_heinz_kernel m ω) *
        ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ m)‖ ∂P := by
  have hC : 0 ≤ (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm3_heinz_kernel m ω) :=
    mul_nonneg (sq_nonneg _) (realFourierBoundInf_nonneg _)
  simpa only [mul_div_right_comm] using
    prob_norm_ge_le hC hθ (fun _ ↦ norm_nonneg _) hint fun ω' ↦
      thm3_heinz_deterministic (hA ω') (hB ω') X hω0 hωm

/-- Direct boundary norm identity for Theorem 3 at $\omega = 0$ (where `thm3_heinz_kernel m 0` fails
to lie in $L^2(\mathbb{R})$ for $m \ge 1$): the left-hand norm equals
$\|\mathcal{A}^m \star_N \mathcal{X} - \mathcal{X} \star_N \mathcal{B}^m\|$. -/
theorem thm3_heinz_boundary_zero_norm_eq {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I) (m : ℕ) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) - 0)) X) (B ^ (0 : ℝ)) -
        einsteinProd (einsteinProd (A ^ (0 : ℝ)) X) (B ^ ((m : ℝ) - 0))‖ =
      ‖einsteinProd (A ^ m) X - einsteinProd X (B ^ m)‖ := by
  rw [sub_zero, rpow_natCast_eq_pow hA m, rpow_natCast_eq_pow hB m,
    rpow_zero_of_posDef hA, rpow_zero_of_posDef hB, einsteinProd_one, one_einsteinProd]

/-- Direct boundary norm identity for Theorem 3 at $\omega = m$ (where `thm3_heinz_kernel m m` fails
to lie in $L^2(\mathbb{R})$ for $m \ge 1$). -/
theorem thm3_heinz_boundary_self_norm_eq {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I) (m : ℕ) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) - (m : ℝ))) X) (B ^ (m : ℝ)) -
        einsteinProd (einsteinProd (A ^ (m : ℝ)) X) (B ^ ((m : ℝ) - (m : ℝ)))‖ =
      ‖einsteinProd (A ^ m) X - einsteinProd X (B ^ m)‖ := by
  rw [sub_self, rpow_natCast_eq_pow hA m, rpow_natCast_eq_pow hB m,
    rpow_zero_of_posDef hA, rpow_zero_of_posDef hB, one_einsteinProd, einsteinProd_one,
    norm_sub_rev]

end Theorem3

/-! ### Corollary 4: Higher-Order Heinz Divided-Sum Inequality -/

section Corollary4

/-- Repaired hyperbolic divided-sum multiplier kernel of Corollary 4:
$g(t) = \frac{\exp((m - 2\omega)t/2) + \exp((2\omega - m)t/2)}{\exp(mt/2) + \exp(-mt/2)}$. -/
noncomputable def cor4_heinz_sum_kernel (m : ℕ) (ω : ℝ) : ℝ → ℝ :=
  expSumRatio (((m : ℝ) - 2 * ω) / 2) ((2 * ω - (m : ℝ)) / 2) ((m : ℝ) / 2)

/-- Explicit formula for `cor4_heinz_sum_kernel`. -/
theorem cor4_heinz_sum_kernel_def (m : ℕ) (ω t : ℝ) :
    cor4_heinz_sum_kernel m ω t =
      expSumRatio (((m : ℝ) - 2 * ω) / 2) ((2 * ω - (m : ℝ)) / 2) ((m : ℝ) / 2) t := by
  rfl

private lemma cor4_scalar_identity {m : ℕ} {ω x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cor4_heinz_sum_kernel m ω (Real.log (x / y)) =
      x ^ ω * ((x ^ ((m : ℝ) - 2 * ω) + y ^ ((m : ℝ) - 2 * ω)) / (x ^ m + y ^ m)) * y ^ ω := by
  have h2c : 2 * ((m : ℝ) / 2) = (m : ℝ) := by ring
  have hden : x ^ (2 * ((m : ℝ) / 2)) + y ^ (2 * ((m : ℝ) / 2)) ≠ 0 := by
    rw [h2c, Real.rpow_natCast, Real.rpow_natCast]
    exact (add_pos (pow_pos hx m) (pow_pos hy m)).ne'
  rw [cor4_heinz_sum_kernel_def, expSumRatio_log_div_eq hx hy hden, h2c,
    Real.rpow_natCast, Real.rpow_natCast,
    show ((m : ℝ) - 2 * ω) / 2 + (m : ℝ) / 2 = ω + ((m : ℝ) - 2 * ω) by ring,
    show (m : ℝ) / 2 - ((m : ℝ) - 2 * ω) / 2 = ω by ring,
    show (2 * ω - (m : ℝ)) / 2 + (m : ℝ) / 2 = ω by ring,
    show (m : ℝ) / 2 - (2 * ω - (m : ℝ)) / 2 = ((m : ℝ) - 2 * ω) + ω by ring,
    Real.rpow_add hx, Real.rpow_add hy]
  ring

/-- Repaired deterministic higher-order Heinz divided-sum operator norm inequality (Corollary 4). -/
theorem cor4_heinz_sum_deterministic {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I)
    {m : ℕ} {ω : ℝ} (hω0 : 0 < ω) (hωm : ω < (m : ℝ)) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) - ω)) X) (B ^ ω) +
        einsteinProd (einsteinProd (A ^ ω) X) (B ^ ((m : ℝ) - ω))‖ ≤
      (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (cor4_heinz_sum_kernel m ω) *
        ‖einsteinProd (A ^ m) X + einsteinProd X (B ^ m)‖ := by
  obtain ⟨hc, hu, hv⟩ := thm3_kernel_params hω0 hωm
  let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ 1 else 1
  let κ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ 1 else 1
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    (expSumRatio (((m : ℝ) - 2 * ω) / 2) ((2 * ω - (m : ℝ)) / 2) ((m : ℝ) / 2)
      (Real.log (γ p.1 / κ p.2)) : ℂ)
  obtain ⟨hψ_mem, hψ_norm⟩ :=
    psiNorm_expSumRatio_log_div_le hc hu hv zero_lt_one zero_lt_one
  have hid : einsteinProd (einsteinProd (A ^ ((m : ℝ) - ω)) X) (B ^ ω) +
      einsteinProd (einsteinProd (A ^ ω) X) (B ^ ((m : ℝ) - ω)) =
      pdti hA.isHermitian hB.isHermitian ψ (einsteinProd (A ^ m) X + einsteinProd X (B ^ m)) := by
    have hAm_eq : A ^ ((m : ℝ) - ω) = A ^ (ω + ((m : ℝ) - 2 * ω)) := by congr 1; ring
    have hBm_eq : B ^ ((m : ℝ) - ω) = B ^ (((m : ℝ) - 2 * ω) + ω) := by congr 1; ring
    have hlhs : einsteinProd (einsteinProd (A ^ ((m : ℝ) - ω)) X) (B ^ ω) +
        einsteinProd (einsteinProd (A ^ ω) X) (B ^ ((m : ℝ) - ω)) =
        einsteinProd (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ω : ℝ) : ℂ))
          (einsteinProd
              (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ((m : ℝ) - 2 * ω) : ℝ) : ℂ)) X +
            einsteinProd X
              (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ((m : ℝ) - 2 * ω) : ℝ) : ℂ))))
          (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ω : ℝ) : ℂ)) := by
      rw [spectralFunSum_rpow_eq hA, spectralFunSum_rpow_eq hA,
        spectralFunSum_rpow_eq hB, spectralFunSum_rpow_eq hB,
        einsteinProd_add, add_einsteinProd, ← einsteinProd_assoc,
        einsteinProd_rpow_rpow hA, ← hAm_eq,
        einsteinProd_assoc (A ^ ω) (einsteinProd X (B ^ ((m : ℝ) - 2 * ω))) (B ^ ω),
        einsteinProd_assoc X (B ^ ((m : ℝ) - 2 * ω)) (B ^ ω),
        einsteinProd_rpow_rpow hB, ← hBm_eq,
        ← einsteinProd_assoc (A ^ ω) X (B ^ ((m : ℝ) - ω))]
    have hrhs : einsteinProd (A ^ m) X + einsteinProd X (B ^ m) =
        einsteinProd (einsteinProd (spectralFunSum hA.isHermitian 1)
          (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x : ℂ) ^ m)) X +
            einsteinProd X (spectralFunSum hB.isHermitian fun y ↦ ((y : ℂ) ^ m))))
          (spectralFunSum hB.isHermitian 1) := by
      rw [spectralFunSum_one, spectralFunSum_one, spectralFunSum_natPow, spectralFunSum_natPow,
        one_einsteinProd, einsteinProd_one]
    rw [hlhs, hrhs]
    refine perturbation_sandwich_add_of_eqOn_ne hA.isHermitian hB.isHermitian
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      (fun x hx y hy hxy ↦ ?_) (fun x hx y hy _ ↦ ?_) X
    · have hxy' : (x : ℝ) ^ m + y ^ m = 0 := by exact_mod_cast hxy
      exfalso
      linarith [pow_pos (spectrum_pos_of_posDef hA hx) m, pow_pos (spectrum_pos_of_posDef hB hy) m]
    · have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
      have hy_pos : 0 < y := spectrum_pos_of_posDef hB hy
      have hγx : γ x = x := (ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h).trans (pow_one x)
      have hκy : κ y = y := (ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h).trans (pow_one y)
      dsimp only [ψ]
      rw [hγx, hκy, ← cor4_heinz_sum_kernel_def, cor4_scalar_identity hx_pos hy_pos]
      simp only [div_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_pow]
  rw [hid]
  exact (lemma2_norm_pdti_le hA.isHermitian hB.isHermitian hψ_mem _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hψ_norm (sq_nonneg _)) (norm_nonneg _))

/-- Repaired tail probability inequality of Corollary 4. -/
theorem cor4_heinz_sum_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    (X : SquareTensor N I) {m : ℕ} {ω θ : ℝ}
    (hω0 : 0 < ω) (hωm : ω < (m : ℝ)) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ m)‖) P) :
    P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) - ω)) X) (B ω' ^ ω) +
        einsteinProd (einsteinProd (A ω' ^ ω) X) (B ω' ^ ((m : ℝ) - ω))‖} ≤
      ((dimProd N I : ℝ) ^ 2 / θ) * realFourierBoundInf (cor4_heinz_sum_kernel m ω) *
        ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ m)‖ ∂P := by
  have hC : 0 ≤ (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (cor4_heinz_sum_kernel m ω) :=
    mul_nonneg (sq_nonneg _) (realFourierBoundInf_nonneg _)
  simpa only [mul_div_right_comm] using
    prob_norm_ge_le hC hθ (fun _ ↦ norm_nonneg _) hint fun ω' ↦
      cor4_heinz_sum_deterministic (hA ω') (hB ω') X hω0 hωm

/-- Direct boundary norm identity for Corollary 4 at $\omega = 0$ (where `cor4_heinz_sum_kernel m 0`
equals $1 \notin L^2(\mathbb{R})$). -/
theorem cor4_heinz_sum_boundary_zero_norm_eq {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I) (m : ℕ) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) - 0)) X) (B ^ (0 : ℝ)) +
        einsteinProd (einsteinProd (A ^ (0 : ℝ)) X) (B ^ ((m : ℝ) - 0))‖ =
      ‖einsteinProd (A ^ m) X + einsteinProd X (B ^ m)‖ := by
  rw [sub_zero, rpow_natCast_eq_pow hA m, rpow_natCast_eq_pow hB m,
    rpow_zero_of_posDef hA, rpow_zero_of_posDef hB, einsteinProd_one, one_einsteinProd]

/-- Direct boundary norm identity for Corollary 4 at $\omega = m$ (where `cor4_heinz_sum_kernel m m`
equals $1 \notin L^2(\mathbb{R})$). -/
theorem cor4_heinz_sum_boundary_self_norm_eq {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I) (m : ℕ) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) - (m : ℝ))) X) (B ^ (m : ℝ)) +
        einsteinProd (einsteinProd (A ^ (m : ℝ)) X) (B ^ ((m : ℝ) - (m : ℝ)))‖ =
      ‖einsteinProd (A ^ m) X + einsteinProd X (B ^ m)‖ := by
  rw [sub_self, rpow_natCast_eq_pow hA m, rpow_natCast_eq_pow hB m,
    rpow_zero_of_posDef hA, rpow_zero_of_posDef hB, one_einsteinProd, einsteinProd_one, add_comm]

end Corollary4

/-! ### Theorem 4: Fractional Modulus Commutator Inequality -/

section Theorem4

/-- Hyperbolic divided-difference multiplier kernel of Theorem 4:
$g(t) = \frac{\exp((1 - 2 r_1 \nu)t/2) - \exp((2 r_0 \nu - 1)t/2)}{\exp(t/2) - \exp(-t/2)}$. -/
noncomputable def thm4_commutator_kernel (ν r₀ r₁ : ℝ) : ℝ → ℝ :=
  rawExpDiffRatio ((1 - 2 * r₁ * ν) / 2) ((2 * r₀ * ν - 1) / 2) (1 / 2)

/-- Explicit formula for `thm4_commutator_kernel`. -/
theorem thm4_commutator_kernel_def (ν r₀ r₁ t : ℝ) :
    thm4_commutator_kernel ν r₀ r₁ t =
      rawExpDiffRatio ((1 - 2 * r₁ * ν) / 2) ((2 * r₀ * ν - 1) / 2) (1 / 2) t := by
  rfl

private lemma thm4_kernel_params {ν r₀ r₁ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₀ + r₁ = 1) :
    (0 : ℝ) < 1 / 2 ∧
      |(1 - 2 * r₁ * ν) / 2| < 1 / 2 ∧
      |(2 * r₀ * ν - 1) / 2| < 1 / 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have h1 : 0 < r₁ * ν := mul_pos hr₁ hν0
    have h2 : r₁ * ν < 1 := by nlinarith
    exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two
  · rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have h1 : 0 < r₀ * ν := mul_pos hr₀ hν0
    have h2 : r₀ * ν < 1 := by nlinarith
    exact div_lt_div_of_pos_right (abs_lt.mpr ⟨by linarith, by linarith⟩) zero_lt_two

private lemma thm4_scalar_identity {ν r₀ r₁ x y : ℝ} (hr : r₀ + r₁ = 1)
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    thm4_commutator_kernel ν r₀ r₁ (Real.log (x / y)) =
      (1 / x ^ (-r₀ * ν)) * ((x ^ (1 - ν) - y ^ (1 - ν)) / (x - y)) * (1 / y ^ (-r₁ * ν)) := by
  have h2c : 2 * ((1 : ℝ) / 2) = 1 := by norm_num
  have hden : x ^ (2 * ((1 : ℝ) / 2)) - y ^ (2 * ((1 : ℝ) / 2)) ≠ 0 := by
    rw [h2c, Real.rpow_one, Real.rpow_one]; exact sub_ne_zero.mpr hxy
  have ha1 : (1 - 2 * r₁ * ν) / 2 + 1 / 2 = r₀ * ν + (1 - ν) := by
    calc (1 - 2 * r₁ * ν) / 2 + 1 / 2 = 1 - r₁ * ν := by ring
      _ = r₀ * ν + (1 - ν) := by linear_combination -ν * hr
  have hb2 : 1 / 2 - (2 * r₀ * ν - 1) / 2 = (1 - ν) + r₁ * ν := by
    calc 1 / 2 - (2 * r₀ * ν - 1) / 2 = 1 - r₀ * ν := by ring
      _ = (1 - ν) + r₁ * ν := by linear_combination -ν * hr
  have hxinv : 1 / x ^ (-r₀ * ν) = x ^ (r₀ * ν) := by
    rw [neg_mul, Real.rpow_neg hx.le, one_div, inv_inv]
  have hyinv : 1 / y ^ (-r₁ * ν) = y ^ (r₁ * ν) := by
    rw [neg_mul, Real.rpow_neg hy.le, one_div, inv_inv]
  rw [thm4_commutator_kernel_def, rawExpDiffRatio_log_div_eq hx hy hden, h2c,
    Real.rpow_one, Real.rpow_one, hxinv, hyinv, ha1, hb2,
    show (1 : ℝ) / 2 - (1 - 2 * r₁ * ν) / 2 = r₁ * ν by ring,
    show (2 * r₀ * ν - 1) / 2 + 1 / 2 = r₀ * ν by ring,
    Real.rpow_add hx, Real.rpow_add hy]
  ring

/-- Boundary case $\nu = 1$ of Theorem 4: for any positive-definite
$\mathcal{A}$, square tensor $\mathcal{B}$, and arbitrary $r_0, r_1 \in \mathbb{R}$,
$\mathcal{A} \star_N |\mathcal{A}|^{-1} = I$ commutes with $\mathcal{B}$, so the deterministic
commutator inequality holds (including at $r_0 = 0, r_1 = 1$ and $r_0 = 1, r_1 = 0$, where for
$r_0 + r_1 = 1$ we also have `thm4_commutator_kernel 1 r₀ r₁ = 0`). -/
theorem thm4_commutator_deterministic_at_one {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}
    (hA : A.PosDef) (B : SquareTensor N I) (r₀ r₁ : ℝ) :
    ‖tensorCommutator (einsteinProd A ((tensorAbs A) ^ (-(1 : ℝ)))) B‖ ≤
      (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm4_commutator_kernel 1 r₀ r₁) *
        ‖einsteinProd (einsteinProd ((tensorAbs A) ^ (-r₀ * 1)) (tensorCommutator A B))
          ((tensorAbs A) ^ (-r₁ * 1))‖ := by
  rw [tensorAbs_eq_self_of_posSemidef hA.posSemidef]
  have hA_one : einsteinProd A (A ^ (-(1 : ℝ))) = 1 := by
    have hA1 : A ^ (1 : ℝ) = A := by rw [← Nat.cast_one, rpow_natCast_eq_pow hA 1, pow_one]
    calc einsteinProd A (A ^ (-(1 : ℝ)))
        = einsteinProd (A ^ (1 : ℝ)) (A ^ (-(1 : ℝ))) := by rw [hA1]
      _ = A ^ ((1 : ℝ) + -(1 : ℝ)) := einsteinProd_rpow_rpow hA 1 (-1)
      _ = 1 := by rw [add_neg_cancel, rpow_zero_of_posDef hA]
  have hcomm : tensorCommutator (1 : SquareTensor N I) B = 0 := by
    rw [tensorCommutator_def, one_einsteinProd, einsteinProd_one, sub_self]
  rw [hA_one, hcomm, norm_zero]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (realFourierBoundInf_nonneg _)) (norm_nonneg _)

/-- Direct boundary norm identity for Theorem 4 at $\nu = 0$ (where `thm4_commutator_kernel 0 r₀ r₁`
equals $1$ away from $0$ and fails to lie in $L^2(\mathbb{R})$): both commutator norms equal
$\|[\mathcal{A}, \mathcal{B}]\|$. -/
theorem thm4_commutator_boundary_zero_norm_eq {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}
    (hA : A.PosDef) (B : SquareTensor N I) (r₀ r₁ : ℝ) :
    ‖tensorCommutator (einsteinProd A ((tensorAbs A) ^ (-(0 : ℝ)))) B‖ =
      ‖einsteinProd (einsteinProd ((tensorAbs A) ^ (-r₀ * 0)) (tensorCommutator A B))
        ((tensorAbs A) ^ (-r₁ * 0))‖ := by
  rw [tensorAbs_eq_self_of_posSemidef hA.posSemidef, neg_zero, mul_zero, mul_zero,
    rpow_zero_of_posDef hA, einsteinProd_one, one_einsteinProd, einsteinProd_one]

/-- Deterministic fractional modulus commutator norm inequality (Theorem 4):
for positive-definite $\mathcal{A}$, any square tensor $\mathcal{B}$, $0 < \nu \le 1$, and
$r_0, r_1 > 0$ with $r_0 + r_1 = 1$,
$\|[\mathcal{A} \star_N |\mathcal{A}|^{-\nu}, \mathcal{B}]\| \le
(\mathbb{I}_1^N)^2 \|g\|_{H^1} \||\mathcal{A}|^{-r_0\nu} \star_N [\mathcal{A}, \mathcal{B}]
\star_N |\mathcal{A}|^{-r_1\nu}\|$. -/
theorem thm4_commutator_deterministic {N : ℕ} {I : Fin N → ℕ} {A : SquareTensor N I}
    (hA : A.PosDef) (B : SquareTensor N I) {ν r₀ r₁ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₀ + r₁ = 1) :
    ‖tensorCommutator (einsteinProd A ((tensorAbs A) ^ (-ν))) B‖ ≤
      (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm4_commutator_kernel ν r₀ r₁) *
        ‖einsteinProd (einsteinProd ((tensorAbs A) ^ (-r₀ * ν)) (tensorCommutator A B))
          ((tensorAbs A) ^ (-r₁ * ν))‖ := by
  rcases lt_or_eq_of_le hν1 with hν_lt | rfl
  · obtain ⟨hc, hu, hv⟩ := thm4_kernel_params hν0 hν_lt hr₀ hr₁ hr
    let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ 1 else 1
    let ψ : ℝ × ℝ → ℂ := fun p ↦
      (smoothExpDiffRatio ((1 - 2 * r₁ * ν) / 2) ((2 * r₀ * ν - 1) / 2) (1 / 2)
        (Real.log (γ p.1 / γ p.2)) : ℂ)
    obtain ⟨hψ_mem, hψ_norm⟩ :=
      psiNorm_rawExpDiffRatio_log_div_le hc hu hv zero_lt_one zero_lt_one
    rw [tensorAbs_eq_self_of_posSemidef hA.posSemidef]
    have hA_prod : einsteinProd A (A ^ (-ν)) = A ^ (1 - ν) := by
      have hA1 : A ^ (1 : ℝ) = A := by rw [← Nat.cast_one, rpow_natCast_eq_pow hA 1, pow_one]
      calc einsteinProd A (A ^ (-ν)) = einsteinProd (A ^ (1 : ℝ)) (A ^ (-ν)) := by rw [hA1]
        _ = A ^ (1 + -ν) := einsteinProd_rpow_rpow hA 1 (-ν)
        _ = A ^ (1 - ν) := by rw [sub_eq_add_neg]
    have hid : tensorCommutator (einsteinProd A (A ^ (-ν))) B =
        pdti hA.isHermitian hA.isHermitian ψ
          (einsteinProd (einsteinProd (A ^ (-r₀ * ν)) (tensorCommutator A B)) (A ^ (-r₁ * ν))) := by
      rw [hA_prod, tensorCommutator_def, tensorCommutator_def]
      have hlhs : einsteinProd (A ^ (1 - ν)) B - einsteinProd B (A ^ (1 - ν)) =
          einsteinProd (einsteinProd (spectralFunSum hA.isHermitian 1)
            (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x ^ (1 - ν) : ℝ) : ℂ)) B -
              einsteinProd B (spectralFunSum hA.isHermitian fun y ↦ ((y ^ (1 - ν) : ℝ) : ℂ))))
            (spectralFunSum hA.isHermitian 1) := by
        rw [spectralFunSum_one, spectralFunSum_rpow_eq hA, one_einsteinProd, einsteinProd_one]
      have hrhs : einsteinProd (einsteinProd (A ^ (-r₀ * ν))
          (einsteinProd A B - einsteinProd B A)) (A ^ (-r₁ * ν)) =
          einsteinProd (einsteinProd
            (spectralFunSum hA.isHermitian fun x ↦ ((x ^ (-r₀ * ν) : ℝ) : ℂ))
            (einsteinProd (spectralFunSum hA.isHermitian fun x : ℝ ↦ (x : ℂ)) B -
              einsteinProd B (spectralFunSum hA.isHermitian fun y : ℝ ↦ (y : ℂ))))
            (spectralFunSum hA.isHermitian fun y ↦ ((y ^ (-r₁ * ν) : ℝ) : ℂ)) := by
        rw [spectralFunSum_rpow_eq hA, spectralFunSum_rpow_eq hA, spectralFunSum_id]
      rw [hlhs, hrhs]
      refine perturbation_sandwich_sub_of_eqOn_ne hA.isHermitian hA.isHermitian
        (fun x hx _ ↦ ?_) (fun y hy _ ↦ ?_)
        (fun x _ y _ hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_) B
      · exact absurd (Complex.ofReal_eq_zero.mp ‹_›)
          (Real.rpow_pos_of_pos (spectrum_pos_of_posDef hA hx) _).ne'
      · exact absurd (Complex.ofReal_eq_zero.mp ‹_›)
          (Real.rpow_pos_of_pos (spectrum_pos_of_posDef hA hy) _).ne'
      · have hxy' : x = y := by exact_mod_cast hxy
        rw [hxy']
      · have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
        have hy_pos : 0 < y := spectrum_pos_of_posDef hA hy
        have hxy' : x ≠ y := fun h ↦ hxy (by exact_mod_cast h)
        have hγx : γ x = x := (ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h).trans (pow_one x)
        have hγy : γ y = y := (ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h).trans (pow_one y)
        have hlog_ne : Real.log (γ x / γ y) ≠ 0 := by
          rw [hγx, hγy, ne_eq, Real.log_eq_zero]
          push Not
          refine ⟨(div_pos hx_pos hy_pos).ne', ?_, ?_⟩
          · rwa [ne_eq, div_eq_one_iff_eq hy_pos.ne']
          · intro hneg; linarith [div_pos hx_pos hy_pos]
        dsimp only [ψ]
        rw [smoothExpDiffRatio_of_ne_zero _ _ _ hlog_ne, hγx, hγy, ← thm4_commutator_kernel_def,
          thm4_scalar_identity hr hx_pos hy_pos hxy']
        simp only [Pi.one_apply, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
          Complex.ofReal_one]
    rw [hid]
    exact (lemma2_norm_pdti_le hA.isHermitian hA.isHermitian hψ_mem _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hψ_norm (sq_nonneg _)) (norm_nonneg _))
  · exact thm4_commutator_deterministic_at_one hA B r₀ r₁

/-- Tail probability inequality of Theorem 4 on $0 < \nu \le 1$ with
$r_0, r_1 > 0$, $r_0 + r_1 = 1$. -/
theorem thm4_commutator_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) {ν r₀ r₁ θ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hr : r₀ + r₁ = 1) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦
      ‖einsteinProd (einsteinProd ((tensorAbs (A ω')) ^ (-r₀ * ν))
        (tensorCommutator (A ω') (B ω'))) ((tensorAbs (A ω')) ^ (-r₁ * ν))‖) P) :
    P.real {ω' | θ ≤ ‖tensorCommutator (einsteinProd (A ω') ((tensorAbs (A ω')) ^ (-ν)))
        (B ω')‖} ≤
      ((dimProd N I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm4_commutator_kernel ν r₀ r₁) *
        ∫ ω', ‖einsteinProd (einsteinProd ((tensorAbs (A ω')) ^ (-r₀ * ν))
          (tensorCommutator (A ω') (B ω'))) ((tensorAbs (A ω')) ^ (-r₁ * ν))‖ ∂P := by
  have hC : 0 ≤ (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm4_commutator_kernel ν r₀ r₁) :=
    mul_nonneg (sq_nonneg _) (realFourierBoundInf_nonneg _)
  simpa only [mul_div_right_comm] using
    prob_norm_ge_le hC hθ (fun _ ↦ norm_nonneg _) hint fun ω' ↦
      thm4_commutator_deterministic (hA ω') (B ω') hν0 hν1 hr₀ hr₁ hr

end Theorem4

/-! ### Theorem 5: Birman–Koplienko–Solomyak Fractional-Power Inequality -/

section Theorem5

/-- Hyperbolic divided-difference multiplier kernel of Theorem 5:
$g(t) = \frac{\exp(\omega t / 2) - \exp(-\omega t / 2)}{\exp(t / 2) - \exp(-t / 2)}$. -/
noncomputable def thm5_bks_kernel (ω : ℝ) : ℝ → ℝ :=
  rawExpDiffRatio (ω / 2) (-ω / 2) (1 / 2)

/-- Explicit formula for `thm5_bks_kernel`. -/
theorem thm5_bks_kernel_def (ω t : ℝ) :
    thm5_bks_kernel ω t = rawExpDiffRatio (ω / 2) (-ω / 2) (1 / 2) t := by
  rfl

private lemma omega_le_realFourierBoundInf_thm5_bks_kernel {ω : ℝ}
    (hω0 : 0 < ω) (hω1 : ω < 1) :
    ω ≤ realFourierBoundInf (thm5_bks_kernel ω) := by
  have hu : |ω / 2| < 1 / 2 := by
    rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hω0]; linarith
  have hv : |-ω / 2| < 1 / 2 := by
    rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_pos hω0]
    linarith
  have h := abs_div_two_mul_le_realFourierBoundInf_rawExpDiffRatio
    (by norm_num : (0 : ℝ) < 1 / 2) hu hv
  rw [show rawExpDiffRatio (ω / 2) (-ω / 2) (1 / 2) = thm5_bks_kernel ω from rfl,
    show ω / 2 - -ω / 2 = ω by ring, abs_of_pos hω0,
    show 2 * ((1 : ℝ) / 2) = 1 by norm_num, div_one] at h
  exact h

/-- Deterministic Birman–Koplienko–Solomyak fractional-power operator norm inequality (Theorem
5): for positive-definite tensors $\mathcal{A}, \mathcal{B}$, $0 < \omega < 1$,
and $m, n > 0$,
$\|(\mathcal{A}^n)^\omega - (\mathcal{B}^m)^\omega\| \le
\frac{(\mathbb{I}_1^N)^2}{\omega} \|g\|_{H^1} \|\mathcal{A}^n - \mathcal{B}^m\|^\omega$. -/
theorem thm5_bks_deterministic {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    ‖(A ^ n) ^ ω - (B ^ m) ^ ω‖ ≤
      ((dimProd N I : ℝ) ^ 2 / ω) * realFourierBoundInf (thm5_bks_kernel ω) *
        ‖A ^ n - B ^ m‖ ^ ω := by
  have _ := hm; have _ := hn
  rcases isEmpty_or_nonempty (TensorIdx N I) with hemp | hne
  · have hzero : (A ^ n) ^ ω - (B ^ m) ^ ω = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hω0.le) (realFourierBoundInf_nonneg _))
      (Real.rpow_nonneg (norm_nonneg _) _)
  · have hando := norm_rpow_sub_rpow_le (posDef_natPow hA n).posSemidef
      (posDef_natPow hB m).posSemidef ⟨hω0.le, hω1.le⟩
    have hdim : (1 : ℝ) ≤ (dimProd N I : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt ((dimProd_pos_iff N I).mpr hne)
    have hdim_sq : (1 : ℝ) ≤ (dimProd N I : ℝ) ^ 2 := by nlinarith
    have hfb : (1 : ℝ) ≤ realFourierBoundInf (thm5_bks_kernel ω) / ω :=
      (le_div_iff₀ hω0).mpr
        ((one_mul ω).symm ▸ omega_le_realFourierBoundInf_thm5_bks_kernel hω0 hω1)
    have hconst :
        (1 : ℝ) ≤ ((dimProd N I : ℝ) ^ 2 / ω) * realFourierBoundInf (thm5_bks_kernel ω) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (dimProd N I : ℝ) ^ 2 * (realFourierBoundInf (thm5_bks_kernel ω) / ω) :=
            mul_le_mul hdim_sq hfb zero_le_one (by positivity)
        _ = ((dimProd N I : ℝ) ^ 2 / ω) * realFourierBoundInf (thm5_bks_kernel ω) := by ring
    exact hando.trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (norm_nonneg _) _)))

/-- Equivalent form of `thm5_bks_deterministic` written with `A ^ (n * ω)` and `B ^ (m * ω)`. -/
theorem thm5_bks_deterministic_rpow {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) :
    ‖A ^ ((n : ℝ) * ω) - B ^ ((m : ℝ) * ω)‖ ≤
      ((dimProd N I : ℝ) ^ 2 / ω) * realFourierBoundInf (thm5_bks_kernel ω) *
        ‖A ^ n - B ^ m‖ ^ ω := by
  rw [← natPow_rpow_eq_rpow_mul hA n ω, ← natPow_rpow_eq_rpow_mul hB m ω]
  exact thm5_bks_deterministic hA hB hm hn hω0 hω1

/-- Tail probability inequality of Theorem 5. -/
theorem thm5_bks_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {ω θ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖A ω' ^ n - B ω' ^ m‖ ^ ω) P) :
    P.real {ω' | θ ≤ ‖(A ω' ^ n) ^ ω - (B ω' ^ m) ^ ω‖} ≤
      ((dimProd N I : ℝ) ^ 2 / (ω * θ)) * realFourierBoundInf (thm5_bks_kernel ω) *
        ∫ ω', ‖A ω' ^ n - B ω' ^ m‖ ^ ω ∂P := by
  have hC : 0 ≤ ((dimProd N I : ℝ) ^ 2 / ω) * realFourierBoundInf (thm5_bks_kernel ω) :=
    mul_nonneg (div_nonneg (sq_nonneg _) hω0.le) (realFourierBoundInf_nonneg _)
  have hdiv : (((dimProd N I : ℝ) ^ 2 / ω) * realFourierBoundInf (thm5_bks_kernel ω)) / θ =
      ((dimProd N I : ℝ) ^ 2 / (ω * θ)) * realFourierBoundInf (thm5_bks_kernel ω) := by
    field_simp [hω0.ne', hθ.ne']
  rw [← hdiv]
  exact prob_norm_ge_le hC hθ (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint fun ω' ↦
    thm5_bks_deterministic (hA ω') (hB ω') hm hn hω0 hω1

/-- Equivalent form of `thm5_bks_tail_bound` written with `A ^ (n * ω)` and `B ^ (m * ω)`. -/
theorem thm5_bks_tail_bound_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {ω θ : ℝ} (hω0 : 0 < ω) (hω1 : ω < 1) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖A ω' ^ n - B ω' ^ m‖ ^ ω) P) :
    P.real {ω' | θ ≤ ‖A ω' ^ ((n : ℝ) * ω) - B ω' ^ ((m : ℝ) * ω)‖} ≤
      ((dimProd N I : ℝ) ^ 2 / (ω * θ)) * realFourierBoundInf (thm5_bks_kernel ω) *
        ∫ ω', ‖A ω' ^ n - B ω' ^ m‖ ^ ω ∂P := by
  have hset : {ω' | θ ≤ ‖A ω' ^ ((n : ℝ) * ω) - B ω' ^ ((m : ℝ) * ω)‖} =
      {ω' | θ ≤ ‖(A ω' ^ n) ^ ω - (B ω' ^ m) ^ ω‖} := by
    ext ω'; simp only [Set.mem_ofPred_eq, natPow_rpow_eq_rpow_mul (hA ω'),
      natPow_rpow_eq_rpow_mul (hB ω')]
  rw [hset]
  exact thm5_bks_tail_bound hA hB hm hn hω0 hω1 hθ hint

/-- Sharp closed-interval deterministic Birman–Koplienko–Solomyak / Ando norm inequality valid for
all $0 \le \omega \le 1$ (including $\omega = 0$, where Eq. (84) divides by $\omega = 0$, and
$\omega = 1$, where `thm5_bks_kernel 1` fails to lie in $L^2(\mathbb{R})$). -/
theorem thm5_bks_ando_deterministic {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (m n : ℕ) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) :
    ‖(A ^ n) ^ ω - (B ^ m) ^ ω‖ ≤ ‖A ^ n - B ^ m‖ ^ ω :=
  norm_rpow_sub_rpow_le (posDef_natPow hA n).posSemidef (posDef_natPow hB m).posSemidef
    ⟨hω0, hω1⟩

/-- Sharp closed-interval Birman–Koplienko–Solomyak / Ando tail probability bound valid across the
full closed interval $0 \le \omega \le 1$. -/
theorem thm5_bks_ando_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    (m n : ℕ) {ω θ : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖A ω' ^ n - B ω' ^ m‖ ^ ω) P) :
    P.real {ω' | θ ≤ ‖(A ω' ^ n) ^ ω - (B ω' ^ m) ^ ω‖} ≤
      (1 / θ) * ∫ ω', ‖A ω' ^ n - B ω' ^ m‖ ^ ω ∂P :=
  prob_norm_ge_le zero_le_one hθ (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hint fun ω' ↦ by
    simpa only [one_mul] using thm5_bks_ando_deterministic (hA ω') (hB ω') m n hω0 hω1

end Theorem5

/-! ### Theorem 6: Generalized Asymmetric Heinz Divided-Difference Inequality -/

section Theorem6

/-- Hyperbolic divided-difference multiplier kernel of Theorem 6:
$g(t) = \frac{\exp(\alpha t / 2) - \exp(-\beta t / 2)}{\exp(t / 2) - \exp(-t / 2)}$. -/
noncomputable def thm6_general_diff_kernel (α β : ℝ) : ℝ → ℝ :=
  rawExpDiffRatio (α / 2) (-β / 2) (1 / 2)

/-- Explicit formula for `thm6_general_diff_kernel`. -/
theorem thm6_general_diff_kernel_def (α β t : ℝ) :
    thm6_general_diff_kernel α β t = rawExpDiffRatio (α / 2) (-β / 2) (1 / 2) t := by
  rfl

private lemma thm6_kernel_params {α β : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    (0 : ℝ) < 1 / 2 ∧ |α / 2| < 1 / 2 ∧ |-β / 2| < 1 / 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hα0]; linarith
  · rw [neg_div, abs_neg, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), abs_of_nonneg hβ0]
    linarith

private lemma thm6_scalar_identity {m n : ℕ} {α β x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ^ m ≠ y ^ n) :
    thm6_general_diff_kernel α β (Real.log (x ^ m / y ^ n)) =
      x ^ ((m : ℝ) * (1 - β) / 2) *
        ((x ^ ((m : ℝ) * (α + β) / 2) - y ^ ((n : ℝ) * (α + β) / 2)) / (x ^ m - y ^ n)) *
        y ^ ((n : ℝ) * (1 - α) / 2) := by
  have hxm_pos : 0 < x ^ m := pow_pos hx m
  have hyn_pos : 0 < y ^ n := pow_pos hy n
  have h2c : 2 * ((1 : ℝ) / 2) = 1 := by norm_num
  have hden : (x ^ m) ^ (2 * ((1 : ℝ) / 2)) - (y ^ n) ^ (2 * ((1 : ℝ) / 2)) ≠ 0 := by
    rw [h2c, Real.rpow_one, Real.rpow_one]; exact sub_ne_zero.mpr hxy
  have hxm_rpow : ∀ p : ℝ, (x ^ m) ^ p = x ^ ((m : ℝ) * p) := fun p ↦ by
    rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx.le]
  have hyn_rpow : ∀ p : ℝ, (y ^ n) ^ p = y ^ ((n : ℝ) * p) := fun p ↦ by
    rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy.le]
  rw [thm6_general_diff_kernel_def, rawExpDiffRatio_log_div_eq hxm_pos hyn_pos hden, h2c,
    Real.rpow_one, Real.rpow_one, hxm_rpow, hyn_rpow, hxm_rpow, hyn_rpow,
    show (m : ℝ) * (α / 2 + 1 / 2) = (m : ℝ) * (1 - β) / 2 + (m : ℝ) * (α + β) / 2 by ring,
    show (n : ℝ) * (1 / 2 - α / 2) = (n : ℝ) * (1 - α) / 2 by ring,
    show (m : ℝ) * (-β / 2 + 1 / 2) = (m : ℝ) * (1 - β) / 2 by ring,
    show (n : ℝ) * (1 / 2 - -β / 2) = (n : ℝ) * (α + β) / 2 + (n : ℝ) * (1 - α) / 2 by ring,
    Real.rpow_add hx, Real.rpow_add hy]
  ring

/-- Deterministic generalized asymmetric Heinz divided-difference operator norm inequality
(Theorem 6). -/
theorem thm6_general_diff_deterministic {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 + α) / 2)) X)
          (B ^ ((n : ℝ) * (1 - α) / 2)) -
        einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 - β) / 2)) X)
          (B ^ ((n : ℝ) * (1 + β) / 2))‖ ≤
      (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm6_general_diff_kernel α β) *
        ‖einsteinProd (A ^ m) X - einsteinProd X (B ^ n)‖ := by
  obtain ⟨hc, hu, hv⟩ := thm6_kernel_params hα0 hα1 hβ0 hβ1
  let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ m else 1
  let κ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ n else 1
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    (smoothExpDiffRatio (α / 2) (-β / 2) (1 / 2) (Real.log (γ p.1 / κ p.2)) : ℂ)
  obtain ⟨hψ_mem, hψ_norm⟩ := psiNorm_rawExpDiffRatio_log_div_le hc hu hv hm hn
  have hid : einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 + α) / 2)) X)
        (B ^ ((n : ℝ) * (1 - α) / 2)) -
      einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 - β) / 2)) X)
        (B ^ ((n : ℝ) * (1 + β) / 2)) =
      pdti hA.isHermitian hB.isHermitian ψ (einsteinProd (A ^ m) X - einsteinProd X (B ^ n)) := by
    have hAexp : A ^ ((m : ℝ) * (1 + α) / 2) =
        A ^ ((m : ℝ) * (1 - β) / 2 + (m : ℝ) * (α + β) / 2) := by congr 1; ring
    have hBexp : B ^ ((n : ℝ) * (1 + β) / 2) =
        B ^ ((n : ℝ) * (α + β) / 2 + (n : ℝ) * (1 - α) / 2) := by congr 1; ring
    have hlhs : einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 + α) / 2)) X)
          (B ^ ((n : ℝ) * (1 - α) / 2)) -
        einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 - β) / 2)) X)
          (B ^ ((n : ℝ) * (1 + β) / 2)) =
        einsteinProd
          (einsteinProd
            (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ((m : ℝ) * (1 - β) / 2) : ℝ) : ℂ))
            (einsteinProd
                (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ((m : ℝ) * (α + β) / 2) : ℝ) : ℂ)) X -
              einsteinProd X
                (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ((n : ℝ) * (α + β) / 2) : ℝ) : ℂ))))
          (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ((n : ℝ) * (1 - α) / 2) : ℝ) : ℂ)) := by
      rw [spectralFunSum_rpow_eq hA, spectralFunSum_rpow_eq hA,
        spectralFunSum_rpow_eq hB, spectralFunSum_rpow_eq hB,
        einsteinProd_sub, sub_einsteinProd, ← einsteinProd_assoc,
        einsteinProd_rpow_rpow hA, ← hAexp,
        einsteinProd_assoc (A ^ ((m : ℝ) * (1 - β) / 2))
          (einsteinProd X (B ^ ((n : ℝ) * (α + β) / 2))) (B ^ ((n : ℝ) * (1 - α) / 2)),
        einsteinProd_assoc X (B ^ ((n : ℝ) * (α + β) / 2)) (B ^ ((n : ℝ) * (1 - α) / 2)),
        einsteinProd_rpow_rpow hB, ← hBexp,
        ← einsteinProd_assoc (A ^ ((m : ℝ) * (1 - β) / 2)) X (B ^ ((n : ℝ) * (1 + β) / 2))]
    have hrhs : einsteinProd (A ^ m) X - einsteinProd X (B ^ n) =
        einsteinProd (einsteinProd (spectralFunSum hA.isHermitian 1)
          (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x : ℂ) ^ m)) X -
            einsteinProd X (spectralFunSum hB.isHermitian fun y ↦ ((y : ℂ) ^ n))))
          (spectralFunSum hB.isHermitian 1) := by
      rw [spectralFunSum_one, spectralFunSum_one, spectralFunSum_natPow, spectralFunSum_natPow,
        one_einsteinProd, einsteinProd_one]
    rw [hlhs, hrhs]
    refine perturbation_sandwich_sub_of_eqOn_ne hA.isHermitian hB.isHermitian
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      (fun x hx y hy hxy ↦ ?_) (fun x hx y hy hxy ↦ ?_) X
    · have hxy' : x ^ m = y ^ n := by exact_mod_cast hxy
      have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
      have hy_pos : 0 < y := spectrum_pos_of_posDef hB hy
      have hsub : x ^ ((m : ℝ) * (α + β) / 2) = y ^ ((n : ℝ) * (α + β) / 2) := by
        calc x ^ ((m : ℝ) * (α + β) / 2)
            = x ^ ((m : ℝ) * ((α + β) / 2)) := by congr 1; ring
          _ = (x ^ m) ^ ((α + β) / 2) := by
              rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx_pos.le]
          _ = (y ^ n) ^ ((α + β) / 2) := by rw [hxy']
          _ = y ^ ((n : ℝ) * ((α + β) / 2)) := by
              rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy_pos.le]
          _ = y ^ ((n : ℝ) * (α + β) / 2) := by congr 1; ring
      rw [hsub]
    · have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
      have hy_pos : 0 < y := spectrum_pos_of_posDef hB hy
      have hxy' : x ^ m ≠ y ^ n := fun h ↦ hxy (by exact_mod_cast h)
      have hγx : γ x = x ^ m := ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h
      have hκy : κ y = y ^ n := ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h
      have hlog_ne : Real.log (γ x / κ y) ≠ 0 := by
        rw [hγx, hκy, ne_eq, Real.log_eq_zero]
        push Not
        refine ⟨(div_pos (pow_pos hx_pos m) (pow_pos hy_pos n)).ne', ?_, ?_⟩
        · rwa [ne_eq, div_eq_one_iff_eq (pow_pos hy_pos n).ne']
        · intro hneg; linarith [div_pos (pow_pos hx_pos m) (pow_pos hy_pos n)]
      dsimp only [ψ]
      rw [smoothExpDiffRatio_of_ne_zero _ _ _ hlog_ne, hγx, hκy, ← thm6_general_diff_kernel_def,
        thm6_scalar_identity hx_pos hy_pos hxy']
      simp only [div_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
        Complex.ofReal_pow]
  rw [hid]
  exact (lemma2_norm_pdti_le hA.isHermitian hB.isHermitian hψ_mem _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hψ_norm (sq_nonneg _)) (norm_nonneg _))

/-- Tail probability inequality of Theorem 6. -/
theorem thm6_general_diff_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    (X : SquareTensor N I) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ n)‖) P) :
    P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 + α) / 2)) X)
          (B ω' ^ ((n : ℝ) * (1 - α) / 2)) -
        einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 - β) / 2)) X)
          (B ω' ^ ((n : ℝ) * (1 + β) / 2))‖} ≤
      ((dimProd N I : ℝ) ^ 2 / θ) * realFourierBoundInf (thm6_general_diff_kernel α β) *
        ∫ ω', ‖einsteinProd (A ω' ^ m) X - einsteinProd X (B ω' ^ n)‖ ∂P := by
  have hC : 0 ≤ (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (thm6_general_diff_kernel α β) :=
    mul_nonneg (sq_nonneg _) (realFourierBoundInf_nonneg _)
  simpa only [mul_div_right_comm] using
    prob_norm_ge_le hC hθ (fun _ ↦ norm_nonneg _) hint fun ω' ↦
      thm6_general_diff_deterministic (hA ω') (hB ω') X hm hn hα0 hα1 hβ0 hβ1

end Theorem6

/-! ### Corollary 5: Generalized Asymmetric Heinz Divided-Sum Inequality -/

section Corollary5

/-- Hyperbolic divided-sum multiplier kernel of Corollary 5:
$g(t) = \frac{\exp(\alpha t / 2) + \exp(-\beta t / 2)}{\exp(t / 2) + \exp(-t / 2)}$. -/
noncomputable def cor5_general_sum_kernel (α β : ℝ) : ℝ → ℝ :=
  expSumRatio (α / 2) (-β / 2) (1 / 2)

/-- Explicit formula for `cor5_general_sum_kernel`. -/
theorem cor5_general_sum_kernel_def (α β t : ℝ) :
    cor5_general_sum_kernel α β t = expSumRatio (α / 2) (-β / 2) (1 / 2) t := by
  rfl

private lemma cor5_scalar_identity {m n : ℕ} {α β x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    cor5_general_sum_kernel α β (Real.log (x ^ m / y ^ n)) =
      x ^ ((m : ℝ) * (1 - β) / 2) *
        ((x ^ ((m : ℝ) * (α + β) / 2) + y ^ ((n : ℝ) * (α + β) / 2)) / (x ^ m + y ^ n)) *
        y ^ ((n : ℝ) * (1 - α) / 2) := by
  have hxm_pos : 0 < x ^ m := pow_pos hx m
  have hyn_pos : 0 < y ^ n := pow_pos hy n
  have h2c : 2 * ((1 : ℝ) / 2) = 1 := by norm_num
  have hden : (x ^ m) ^ (2 * ((1 : ℝ) / 2)) + (y ^ n) ^ (2 * ((1 : ℝ) / 2)) ≠ 0 := by
    rw [h2c, Real.rpow_one, Real.rpow_one]; exact (add_pos hxm_pos hyn_pos).ne'
  have hxm_rpow : ∀ p : ℝ, (x ^ m) ^ p = x ^ ((m : ℝ) * p) := fun p ↦ by
    rw [← Real.rpow_natCast x m, ← Real.rpow_mul hx.le]
  have hyn_rpow : ∀ p : ℝ, (y ^ n) ^ p = y ^ ((n : ℝ) * p) := fun p ↦ by
    rw [← Real.rpow_natCast y n, ← Real.rpow_mul hy.le]
  rw [cor5_general_sum_kernel_def, expSumRatio_log_div_eq hxm_pos hyn_pos hden, h2c,
    Real.rpow_one, Real.rpow_one, hxm_rpow, hyn_rpow, hxm_rpow, hyn_rpow,
    show (m : ℝ) * (α / 2 + 1 / 2) = (m : ℝ) * (1 - β) / 2 + (m : ℝ) * (α + β) / 2 by ring,
    show (n : ℝ) * (1 / 2 - α / 2) = (n : ℝ) * (1 - α) / 2 by ring,
    show (m : ℝ) * (-β / 2 + 1 / 2) = (m : ℝ) * (1 - β) / 2 by ring,
    show (n : ℝ) * (1 / 2 - -β / 2) = (n : ℝ) * (α + β) / 2 + (n : ℝ) * (1 - α) / 2 by ring,
    Real.rpow_add hx, Real.rpow_add hy]
  ring

/-- Deterministic generalized asymmetric Heinz divided-sum operator norm inequality
(Corollary 5). -/
theorem cor5_general_sum_deterministic {N : ℕ} {I : Fin N → ℕ} {A B : SquareTensor N I}
    (hA : A.PosDef) (hB : B.PosDef) (X : SquareTensor N I)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ‖einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 + α) / 2)) X)
          (B ^ ((n : ℝ) * (1 - α) / 2)) +
        einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 - β) / 2)) X)
          (B ^ ((n : ℝ) * (1 + β) / 2))‖ ≤
      (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (cor5_general_sum_kernel α β) *
        ‖einsteinProd (A ^ m) X + einsteinProd X (B ^ n)‖ := by
  obtain ⟨hc, hu, hv⟩ := thm6_kernel_params hα0 hα1 hβ0 hβ1
  let γ : ℝ → ℝ := fun x ↦ if 0 < x then x ^ m else 1
  let κ : ℝ → ℝ := fun y ↦ if 0 < y then y ^ n else 1
  let ψ : ℝ × ℝ → ℂ := fun p ↦
    (expSumRatio (α / 2) (-β / 2) (1 / 2) (Real.log (γ p.1 / κ p.2)) : ℂ)
  obtain ⟨hψ_mem, hψ_norm⟩ := psiNorm_expSumRatio_log_div_le hc hu hv hm hn
  have hid : einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 + α) / 2)) X)
        (B ^ ((n : ℝ) * (1 - α) / 2)) +
      einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 - β) / 2)) X)
        (B ^ ((n : ℝ) * (1 + β) / 2)) =
      pdti hA.isHermitian hB.isHermitian ψ (einsteinProd (A ^ m) X + einsteinProd X (B ^ n)) := by
    have hAexp : A ^ ((m : ℝ) * (1 + α) / 2) =
        A ^ ((m : ℝ) * (1 - β) / 2 + (m : ℝ) * (α + β) / 2) := by congr 1; ring
    have hBexp : B ^ ((n : ℝ) * (1 + β) / 2) =
        B ^ ((n : ℝ) * (α + β) / 2 + (n : ℝ) * (1 - α) / 2) := by congr 1; ring
    have hlhs : einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 + α) / 2)) X)
          (B ^ ((n : ℝ) * (1 - α) / 2)) +
        einsteinProd (einsteinProd (A ^ ((m : ℝ) * (1 - β) / 2)) X)
          (B ^ ((n : ℝ) * (1 + β) / 2)) =
        einsteinProd
          (einsteinProd
            (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ((m : ℝ) * (1 - β) / 2) : ℝ) : ℂ))
            (einsteinProd
                (spectralFunSum hA.isHermitian fun x ↦ ((x ^ ((m : ℝ) * (α + β) / 2) : ℝ) : ℂ)) X +
              einsteinProd X
                (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ((n : ℝ) * (α + β) / 2) : ℝ) : ℂ))))
          (spectralFunSum hB.isHermitian fun y ↦ ((y ^ ((n : ℝ) * (1 - α) / 2) : ℝ) : ℂ)) := by
      rw [spectralFunSum_rpow_eq hA, spectralFunSum_rpow_eq hA,
        spectralFunSum_rpow_eq hB, spectralFunSum_rpow_eq hB,
        einsteinProd_add, add_einsteinProd, ← einsteinProd_assoc,
        einsteinProd_rpow_rpow hA, ← hAexp,
        einsteinProd_assoc (A ^ ((m : ℝ) * (1 - β) / 2))
          (einsteinProd X (B ^ ((n : ℝ) * (α + β) / 2))) (B ^ ((n : ℝ) * (1 - α) / 2)),
        einsteinProd_assoc X (B ^ ((n : ℝ) * (α + β) / 2)) (B ^ ((n : ℝ) * (1 - α) / 2)),
        einsteinProd_rpow_rpow hB, ← hBexp,
        ← einsteinProd_assoc (A ^ ((m : ℝ) * (1 - β) / 2)) X (B ^ ((n : ℝ) * (1 + β) / 2))]
    have hrhs : einsteinProd (A ^ m) X + einsteinProd X (B ^ n) =
        einsteinProd (einsteinProd (spectralFunSum hA.isHermitian 1)
          (einsteinProd (spectralFunSum hA.isHermitian fun x ↦ ((x : ℂ) ^ m)) X +
            einsteinProd X (spectralFunSum hB.isHermitian fun y ↦ ((y : ℂ) ^ n))))
          (spectralFunSum hB.isHermitian 1) := by
      rw [spectralFunSum_one, spectralFunSum_one, spectralFunSum_natPow, spectralFunSum_natPow,
        one_einsteinProd, einsteinProd_one]
    rw [hlhs, hrhs]
    refine perturbation_sandwich_add_of_eqOn_ne hA.isHermitian hB.isHermitian
      (fun _ _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero)
      (fun x hx y hy hxy ↦ ?_) (fun x hx y hy _ ↦ ?_) X
    · have hxy' : x ^ m + y ^ n = 0 := by exact_mod_cast hxy
      exfalso
      linarith [pow_pos (spectrum_pos_of_posDef hA hx) m, pow_pos (spectrum_pos_of_posDef hB hy) n]
    · have hx_pos : 0 < x := spectrum_pos_of_posDef hA hx
      have hy_pos : 0 < y := spectrum_pos_of_posDef hB hy
      have hγx : γ x = x ^ m := ite_eq_left_iff.mpr fun h ↦ absurd hx_pos h
      have hκy : κ y = y ^ n := ite_eq_left_iff.mpr fun h ↦ absurd hy_pos h
      dsimp only [ψ]
      rw [hγx, hκy, ← cor5_general_sum_kernel_def, cor5_scalar_identity hx_pos hy_pos]
      simp only [div_one, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
        Complex.ofReal_pow]
  rw [hid]
  exact (lemma2_norm_pdti_le hA.isHermitian hB.isHermitian hψ_mem _).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hψ_norm (sq_nonneg _)) (norm_nonneg _))

/-- Tail probability inequality of Corollary 5. -/
theorem cor5_general_sum_tail_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {I : Fin N → ℕ}
    {A B : Ω → SquareTensor N I} (hA : ∀ ω', (A ω').PosDef) (hB : ∀ ω', (B ω').PosDef)
    (X : SquareTensor N I) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {α β θ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hθ : 0 < θ)
    (hint : Integrable (fun ω' ↦ ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ n)‖) P) :
    P.real {ω' | θ ≤ ‖einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 + α) / 2)) X)
          (B ω' ^ ((n : ℝ) * (1 - α) / 2)) +
        einsteinProd (einsteinProd (A ω' ^ ((m : ℝ) * (1 - β) / 2)) X)
          (B ω' ^ ((n : ℝ) * (1 + β) / 2))‖} ≤
      ((dimProd N I : ℝ) ^ 2 / θ) * realFourierBoundInf (cor5_general_sum_kernel α β) *
        ∫ ω', ‖einsteinProd (A ω' ^ m) X + einsteinProd X (B ω' ^ n)‖ ∂P := by
  have hC : 0 ≤ (dimProd N I : ℝ) ^ 2 * realFourierBoundInf (cor5_general_sum_kernel α β) :=
    mul_nonneg (sq_nonneg _) (realFourierBoundInf_nonneg _)
  simpa only [mul_div_right_comm] using
    prob_norm_ge_le hC hθ (fun _ ↦ norm_nonneg _) hint fun ω' ↦
      cor5_general_sum_deterministic (hA ω') (hB ω') X hm hn hα0 hα1 hβ0 hβ1

end Corollary5

end Papers.arxiv_2205_03523
