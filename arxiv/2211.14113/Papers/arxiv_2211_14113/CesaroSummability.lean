module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Pijnenburg, Giulia Cusin, Cyril
   Pitrou, Jean-Philippe Uzan, "Rutherford scattering of quantum and classical fields",
   arXiv:2211.14113 (v1), https://arxiv.org/abs/2211.14113. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14113.MultipoleSeries

import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Resummed Multipole Series, Summation Uniqueness, and Cesàro `(C, 1)` Summability

Formalizes the generalized summation uniqueness proof of Section 4.2 and the
Cesàro `(C, 1)` summability and antipodal divergence analysis of Section 4.2 and Appendix C of
Pijnenburg, Cusin, Pitrou, and Uzan (`arXiv:2211.14113v1`), under standard
Lean axioms.

## Main declarations
- `coulombPhaseFactor_mul_diff_eq_gamma_ratio`, `hasSum_resummedMultipoleTerm`,
  `tendsto_sum_resummedMultipoleTerm`, `angularVar_mul_sum_rutherfordMultipoleTerm`
- `SummationMethod.sum_rutherfordMultipoleTerm_eq`, `cesaroSummationMethod`,
  `cesaroSummationMethod_summable_iff`, `cesaroSummationMethod_sum_eq`
- `tendsto_cesaroPartialSum_rutherfordMultipoleTerm`,
  `tendsto_cesaroPartialSum_rutherfordMultipoleTerm_of_mem_Ioo`,
  `not_exists_tendsto_cesaroPartialSum_rutherfordMultipoleTerm_pi`

## Formalization Notes
- Section 4.2 and Appendix C (`arXiv:2211.14113v1`) state Cesàro `(C, 1)` convergence of eq.
  `nightmare` for $\theta \neq 0$; `(C, 1)` partial sums converge for $\cos\theta \in (-1, 1)$
  (`tendsto_cesaroPartialSum_rutherfordMultipoleTerm`) but diverge at $\theta = \pi$ when
  $\gamma \neq 0$ (`not_exists_tendsto_cesaroPartialSum_rutherfordMultipoleTerm_pi`), while any
  summation method summing the series there still yields `rutherfordAmplitudePhased` by uniqueness.
-/

public section

namespace Papers.arxiv_2211_14113

open Complex Filter Real Set
open scoped Real Topology

/-- Gamma-ratio identity rewriting $e^{2i\delta_\ell}\left(\frac{\ell}{\ell + i\gamma} -
\frac{\ell + 1}{\ell + 1 - i\gamma}\right)$ in terms of $e^{2i\delta_0}$ and
$\Gamma(\ell + i\gamma) / \Gamma(\ell + 2 - i\gamma)$ for $\gamma \neq 0$. -/
theorem coulombPhaseFactor_mul_diff_eq_gamma_ratio (ℓ : ℕ) {γ : ℝ} (hγ : γ ≠ 0) :
    coulombPhaseFactor ℓ γ *
        (((ℓ : ℂ) / ((ℓ : ℂ) + Complex.I * (γ : ℂ))) -
          (((ℓ : ℂ) + 1) / ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)))) =
      -(2 * (ℓ : ℂ) + 1) * coulombPhaseFactor 0 γ *
        ((Complex.Gamma ((ℓ : ℂ) + Complex.I * (γ : ℂ)) *
            Complex.Gamma (1 - Complex.I * (γ : ℂ))) /
          (Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) *
            Complex.Gamma (Complex.I * (γ : ℂ)))) := by
  have hIγ : Complex.I * (γ : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hγ)
  have hℓp : (ℓ : ℂ) + Complex.I * (γ : ℂ) ≠ 0 := fun h0 ↦
    hγ (by simpa using congr_arg Complex.im h0)
  have hℓm := nat_add_one_sub_I_ne ℓ γ
  have hGIγ : Complex.Gamma (Complex.I * (γ : ℂ)) ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦
    hγ (by simpa using congr_arg Complex.im hm)
  have hG1m : Complex.Gamma (1 - Complex.I * (γ : ℂ)) ≠ 0 := by
    simpa using Gamma_nat_add_one_sub_I_mul_ne_zero 0 γ
  have hG2m : Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) =
      ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) *
        Complex.Gamma ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) := by
    rw [show (ℓ : ℂ) + 2 - Complex.I * (γ : ℂ) = ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)) + 1 by ring,
      Complex.Gamma_add_one _ hℓm]
  rw [coulombPhaseFactor_def, coulombPhaseFactor_def, Nat.cast_zero, zero_add,
    show (ℓ : ℂ) + 1 + Complex.I * (γ : ℂ) = ((ℓ : ℂ) + Complex.I * (γ : ℂ)) + 1 by ring,
    Complex.Gamma_add_one _ hℓp,
    show (1 : ℂ) + Complex.I * (γ : ℂ) = Complex.I * (γ : ℂ) + 1 by ring,
    Complex.Gamma_add_one _ hIγ, hG2m]
  field_simp [hℓp, hℓm, hGIγ, hG1m, Gamma_nat_add_one_sub_I_mul_ne_zero ℓ γ]
  ring

private lemma resummedMultipoleTerm_eq_inter (k : ℝ) {γ : ℝ} (hγ : γ ≠ 0) (θ : ℝ) (ℓ : ℕ) :
    resummedMultipoleTerm k γ θ ℓ =
      (-((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor 0 γ) *
        (-Complex.I * (γ : ℂ) * (2 * (ℓ : ℂ) + 1) *
          (Complex.Gamma ((ℓ : ℂ) + Complex.I * (γ : ℂ)) *
              Complex.Gamma (-Complex.I * (γ : ℂ)) /
            (Complex.Gamma ((ℓ : ℂ) + 2 - Complex.I * (γ : ℂ)) *
              Complex.Gamma (Complex.I * (γ : ℂ)))) *
          (((Polynomial.legendre ℓ).eval (Real.cos θ) : ℝ) : ℂ)) := by
  have hnIγ : -Complex.I * (γ : ℂ) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hγ)
  have hG1m : Complex.Gamma (1 - Complex.I * (γ : ℂ)) =
      (-Complex.I * (γ : ℂ)) * Complex.Gamma (-Complex.I * (γ : ℂ)) := by
    rw [show (1 : ℂ) - Complex.I * (γ : ℂ) = (-Complex.I * (γ : ℂ)) + 1 by ring,
      Complex.Gamma_add_one _ hnIγ]
  rw [resummedMultipoleTerm_def,
    show ((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor ℓ γ *
        (((ℓ : ℂ) / ((ℓ : ℂ) + Complex.I * (γ : ℂ))) -
          (((ℓ : ℂ) + 1) / ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ)))) =
      ((γ : ℂ) / (k : ℂ)) * (coulombPhaseFactor ℓ γ *
        (((ℓ : ℂ) / ((ℓ : ℂ) + Complex.I * (γ : ℂ))) -
          (((ℓ : ℂ) + 1) / ((ℓ : ℂ) + 1 - Complex.I * (γ : ℂ))))) by ring,
    coulombPhaseFactor_mul_diff_eq_gamma_ratio ℓ hγ, hG1m]
  ring

private lemma angularVar_mul_rutherfordAmplitudePhased_eq {k : ℝ} (hk : k ≠ 0) (γ : ℝ)
    {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    ((angularVar θ : ℝ) : ℂ) * rutherfordAmplitudePhased k γ θ =
      (-((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor 0 γ) *
        Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ)) := by
  have hs := angularVar_pos_of_cos_ne_one hθ
  have hsin_eq := angularVar_eq_two_mul_sin_sq θ
  have hsin0 : Real.sin (θ / 2) ≠ 0 := fun h0 ↦ by rw [h0] at hsin_eq; norm_num at hsin_eq; linarith
  have hreal : angularVar θ * -(γ / (2 * k * Real.sin (θ / 2) ^ 2)) = -(γ / k) := by
    rw [hsin_eq]; field_simp [hk, hsin0]
  have hlog : Complex.exp (-Complex.I * ((γ * Real.log (angularVar θ / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((γ * Real.log (2 / angularVar θ) : ℝ) : ℂ)) := by
    rw [show 2 / angularVar θ = (angularVar θ / 2)⁻¹ by field_simp [hs.ne'], Real.log_inv]
    congr 1; push_cast; ring
  rw [rutherfordAmplitudePhased_def, rutherfordAmplitude_def, hlog, ← mul_assoc, ← mul_assoc,
    show ((angularVar θ : ℝ) : ℂ) * (-(((γ / (2 * k * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ))) =
      ((angularVar θ * -(γ / (2 * k * Real.sin (θ / 2) ^ 2)) : ℝ) : ℂ) by push_cast; ring,
    hreal]
  push_cast; ring

/-- Unconditional summability (`HasSum`) of the resummed multipole series to
$(1 - \cos\theta) f(\theta)$ for all $k \neq 0$, $\gamma \in \mathbb{R}$, and
$\cos\theta \in (-1, 1)$. -/
theorem hasSum_resummedMultipoleTerm {k : ℝ} (hk : k ≠ 0) (γ : ℝ) {θ : ℝ}
    (hθ : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1) :
    HasSum (resummedMultipoleTerm k γ θ)
      (((angularVar θ : ℝ) : ℂ) * rutherfordAmplitudePhased k γ θ) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · rw [show resummedMultipoleTerm k 0 θ = 0 by ext ℓ; simp [resummedMultipoleTerm_def],
      show ((angularVar θ : ℝ) : ℂ) * rutherfordAmplitudePhased k 0 θ = 0 by
        simp [rutherfordAmplitudePhased_def, rutherfordAmplitude_def]]
    exact hasSum_zero
  · rw [angularVar_mul_rutherfordAmplitudePhased_eq hk γ hθ.2.ne]
    exact ((hasSum_legendre_coulomb_inter hγ hθ).mul_left
      (-((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor 0 γ)).congr_fun fun ℓ ↦
        resummedMultipoleTerm_eq_inter k hγ θ ℓ

/-- Ordinary partial-sum convergence of the resummed multipole series to
$(1 - \cos\theta) f(\theta)$ for all $k \neq 0$, $\gamma \in \mathbb{R}$, and all non-forward
angles $\cos\theta \neq 1$ (including $\theta = \pi$). -/
theorem tendsto_sum_resummedMultipoleTerm {k : ℝ} (hk : k ≠ 0) (γ : ℝ) {θ : ℝ}
    (hθ : Real.cos θ ≠ 1) :
    Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, resummedMultipoleTerm k γ θ ℓ)
      atTop (𝓝 (((angularVar θ : ℝ) : ℂ) * rutherfordAmplitudePhased k γ θ)) := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [resummedMultipoleTerm_def, rutherfordAmplitudePhased_def, rutherfordAmplitude_def]
  · rw [angularVar_mul_rutherfordAmplitudePhased_eq hk γ hθ]
    have hmul := (tendsto_const_nhds
      (x := -((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor 0 γ)).mul
      (tendsto_legendre_coulomb_inter hγ hθ)
    refine hmul.congr fun N ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ (resummedMultipoleTerm_eq_inter k hγ θ ℓ).symm

/-- Exact finite Bonnet partial-sum identity relating $(1 - \cos\theta) \sum_{\ell=0}^N a_\ell$ to
the resummed partial sum $\sum_{\ell=0}^N r_\ell$ plus an explicit two-term boundary remainder. -/
theorem angularVar_mul_sum_rutherfordMultipoleTerm {k : ℝ} (hk : k ≠ 0) (γ θ : ℝ) (N : ℕ) :
    ((angularVar θ : ℝ) : ℂ) * ∑ ℓ ∈ Finset.range (N + 1), rutherfordMultipoleTerm k γ θ ℓ =
      (∑ ℓ ∈ Finset.range (N + 1), resummedMultipoleTerm k γ θ ℓ) +
        (((N : ℂ) + 1) / (2 * Complex.I * (k : ℂ))) *
          ((coulombPhaseFactor (N + 1) γ - 1) *
              (((Polynomial.legendre N).eval (Real.cos θ) : ℝ) : ℂ) -
            (coulombPhaseFactor N γ - 1) *
              (((Polynomial.legendre (N + 1)).eval (Real.cos θ) : ℝ) : ℂ)) := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have h2Ik : (2 : ℂ) * Complex.I * (k : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hkC
  induction N with
  | zero =>
      simp only [Finset.range_one, Finset.sum_singleton, angularVar_def,
        rutherfordMultipoleTerm_def, resummedMultipoleTerm_def, Nat.cast_zero, mul_zero,
        zero_add, zero_div, zero_sub, Polynomial.legendre_zero, Polynomial.legendre_one,
        Polynomial.eval_one, Polynomial.eval_X, Complex.ofReal_sub, Complex.ofReal_one, mul_one]
      rw [coulombPhaseFactor_succ 0 γ, Nat.cast_zero, zero_add]
      have h0 : (1 : ℂ) - Complex.I * (γ : ℂ) ≠ 0 := by simpa using nat_add_one_sub_I_ne 0 γ
      field_simp [hkC, h2Ik, h0, Complex.I_ne_zero]
      ring
  | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ (n + 1), mul_add, ih]
      let P : ℕ → ℂ := fun m ↦ (((Polynomial.legendre m).eval (Real.cos θ) : ℝ) : ℂ)
      have hbonnet : (2 * (n : ℂ) + 3) * (Real.cos θ : ℂ) * P (n + 1) =
          ((n : ℂ) + 2) * P (n + 2) + ((n : ℂ) + 1) * P n := by
        dsimp only [P]; linear_combination -(legendre_rec_complex n (Real.cos θ))
      have hsucc := coulombPhaseFactor_succ (n + 1) γ
      have hpred := coulombPhaseFactor_pred (Nat.le_add_left 1 n) γ
      rw [Nat.add_sub_cancel] at hpred
      have hn2m' : (n : ℂ) + 1 + 1 - Complex.I * (γ : ℂ) ≠ 0 := by
        rw [add_assoc, one_add_one_eq_two]; exact nat_add_two_sub_I_ne n γ
      have hphase : ((2 * (n : ℂ) + 3) * (coulombPhaseFactor (n + 1) γ - 1) -
          ((n : ℂ) + 2) * (coulombPhaseFactor (n + 2) γ - 1) -
          ((n : ℂ) + 1) * (coulombPhaseFactor n γ - 1)) / (2 * Complex.I * (k : ℂ)) =
          ((γ : ℂ) / (k : ℂ)) * coulombPhaseFactor (n + 1) γ *
            ((((n : ℂ) + 1) / ((n : ℂ) + 1 + Complex.I * (γ : ℂ))) -
              (((n : ℂ) + 2) / ((n : ℂ) + 2 - Complex.I * (γ : ℂ)))) := by
        rw [show n + 2 = (n + 1) + 1 from rfl, hsucc, hpred]
        push_cast
        field_simp [hkC, h2Ik, nat_add_one_add_I_ne n γ, nat_add_two_sub_I_ne n γ, hn2m',
          Complex.I_ne_zero]
        ring
      rw [angularVar_def, rutherfordMultipoleTerm_def, resummedMultipoleTerm_def,
        show n + 1 + 1 = n + 2 from rfl]
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Nat.cast_add, Nat.cast_one]
      rw [show (2 : ℂ) * ((n : ℂ) + 1) + 1 = 2 * (n : ℂ) + 3 by ring,
        show ((n : ℂ) + 1) + 1 = (n : ℂ) + 2 by ring]
      dsimp only [P] at hbonnet hphase
      linear_combination
        -((coulombPhaseFactor (n + 1) γ - 1) / (2 * Complex.I * (k : ℂ))) * hbonnet +
          (((Polynomial.legendre (n + 1)).eval (Real.cos θ) : ℝ) : ℂ) * hphase

private lemma coulombPhaseFactor_succ_sub (m : ℕ) (γ : ℝ) :
    coulombPhaseFactor (m + 1) γ - coulombPhaseFactor m γ =
      coulombPhaseFactor m γ *
        (2 * Complex.I * (γ : ℂ) / ((m : ℂ) + 1 - Complex.I * (γ : ℂ))) := by
  rw [coulombPhaseFactor_succ]; field_simp [nat_add_one_sub_I_ne m γ]; ring

private lemma norm_coulombPhaseFactor_succ_sub_le (m : ℕ) (γ : ℝ) :
    ‖coulombPhaseFactor (m + 1) γ - coulombPhaseFactor m γ‖ ≤ 2 * |γ| / ((m : ℝ) + 1) := by
  rw [coulombPhaseFactor_succ_sub, norm_mul, norm_coulombPhaseFactor, one_mul, norm_div, norm_mul,
    norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hm1 : (m : ℝ) + 1 ≤ ‖(m : ℂ) + 1 - Complex.I * (γ : ℂ)‖ :=
    (le_abs_self ((m : ℝ) + 1)).trans
      (by simpa using Complex.abs_re_le_norm ((m : ℂ) + 1 - Complex.I * (γ : ℂ)))
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm1

private lemma norm_coulombPhaseFactor_sub_one_le (m : ℕ) (γ : ℝ) :
    ‖coulombPhaseFactor m γ - 1‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by rw [norm_coulombPhaseFactor, norm_one]; norm_num)

private lemma exists_abs_legendre_le_div_sqrt {μ : ℝ} (hμ : μ ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃ K > 0, ∀ ℓ : ℕ, 1 ≤ ℓ → |(Polynomial.legendre ℓ).eval μ| ≤ K / Real.sqrt ℓ := by
  let α : ℝ := Real.arccos μ
  have h0 : 0 < α := Real.arccos_pos.mpr hμ.2
  have hpi : α < π := Real.arccos_lt_pi.mpr hμ.1
  have hs : 0 < Real.sqrt (Real.sin α) := Real.sqrt_pos.mpr (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
  refine ⟨(Real.sqrt (Real.sin α))⁻¹, inv_pos.mpr hs, fun ℓ hℓ ↦ ?_⟩
  have hq := Quadrature.sqrt_sin_mul_abs_legendre_le hℓ h0 hpi
  rw [Real.cos_arccos hμ.1.le hμ.2.le, one_div] at hq
  rw [div_eq_mul_inv]; exact (le_inv_mul_iff₀ hs).mpr hq

private lemma tendsto_inv_sqrt_succ_atTop :
    Tendsto (fun n : ℕ ↦ (Real.sqrt ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  exact h.congr fun n ↦ by
    dsimp only [Function.comp_apply]; rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]

private lemma bonnet_boundary_second_diff_eq (γ θ : ℝ) (N : ℕ) :
    let d : ℕ → ℂ := fun m ↦ coulombPhaseFactor m γ - 1
    let P : ℕ → ℂ := fun m ↦ (((Polynomial.legendre m).eval (Real.cos θ) : ℝ) : ℂ)
    let W : ℕ → ℂ := fun N ↦ ((N : ℂ) + 1) * (d (N + 1) * P N - d N * P (N + 1))
    let μ : ℂ := (Real.cos θ : ℂ)
    W (N + 2) - 2 * μ * W (N + 1) + W N =
      d (N + 2) * (P (N + 2) - μ * P (N + 1)) - d (N + 1) * (μ * P (N + 2) - P (N + 1)) +
        (((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2) -
          ((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N) -
        (((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * P (N + 3) -
          ((N : ℂ) + 1) * (d (N + 1) - d N) * P (N + 1)) := by
  intro d P W μ
  have hb0 : ((N : ℂ) + 3) * P (N + 2) - 2 * μ * ((N : ℂ) + 2) * P (N + 1) +
      ((N : ℂ) + 1) * P N = P (N + 2) - μ * P (N + 1) := by
    dsimp only [P, μ]; linear_combination legendre_rec_complex N (Real.cos θ)
  have hb1 : ((N : ℂ) + 3) * P (N + 3) - 2 * μ * ((N : ℂ) + 2) * P (N + 2) +
      ((N : ℂ) + 1) * P (N + 1) = μ * P (N + 2) - P (N + 1) := by
    have hr := legendre_rec_complex (N + 1) (Real.cos θ)
    simp only [Nat.cast_add, Nat.cast_one] at hr
    dsimp only [P, μ]; linear_combination hr
  dsimp only [W]; push_cast; linear_combination d (N + 2) * hb0 - d (N + 1) * hb1

private lemma tendsto_bonnet_boundary_second_diff (γ : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 1) :
    let d : ℕ → ℂ := fun m ↦ coulombPhaseFactor m γ - 1
    let P : ℕ → ℂ := fun m ↦ (((Polynomial.legendre m).eval (Real.cos θ) : ℝ) : ℂ)
    let W : ℕ → ℂ := fun N ↦ ((N : ℂ) + 1) * (d (N + 1) * P N - d N * P (N + 1))
    Tendsto (fun N : ℕ ↦ W (N + 2) - 2 * (Real.cos θ : ℂ) * W (N + 1) + W N) atTop (𝓝 0) := by
  intro d P W
  have hd_step_zero : Tendsto (fun m : ℕ ↦ d (m + 1) - d m) atTop (𝓝 0) :=
    squeeze_zero_norm' (Eventually.of_forall fun m ↦ by
      simpa [d, sub_sub_sub_cancel_right] using norm_coulombPhaseFactor_succ_sub_le m γ)
      ((tendsto_const_nhds (x := 2 * |γ|)).div_atTop
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
  rcases eq_or_lt_of_le (Real.neg_one_le_cos θ) with hneg | hgt
  · let u : ℕ → ℂ := fun m ↦ ((m : ℂ) + 1) * (d (m + 1) - d m)
    have hu_err : Tendsto (fun m : ℕ ↦ u m - 2 * Complex.I * (γ : ℂ) * coulombPhaseFactor m γ)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' (Eventually.of_forall fun m ↦ ?_)
        ((tendsto_const_nhds (x := 2 * γ ^ 2)).div_atTop
          (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
      have hid : u m - 2 * Complex.I * (γ : ℂ) * coulombPhaseFactor m γ =
          coulombPhaseFactor m γ *
            (-(2 : ℂ) * (γ : ℂ) ^ 2 / ((m : ℂ) + 1 - Complex.I * (γ : ℂ))) := by
        dsimp only [u, d]; rw [sub_sub_sub_cancel_right, coulombPhaseFactor_succ_sub]
        field_simp [nat_add_one_sub_I_ne m γ]
        linear_combination coulombPhaseFactor m γ * (γ : ℂ) ^ 2 * Complex.I_sq
      rw [hid, norm_mul, norm_coulombPhaseFactor, one_mul, norm_div, norm_mul, norm_neg,
        Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hm1 : (m : ℝ) + 1 ≤ ‖(m : ℂ) + 1 - Complex.I * (γ : ℂ)‖ :=
        (le_abs_self ((m : ℝ) + 1)).trans
          (by simpa using Complex.abs_re_le_norm ((m : ℂ) + 1 - Complex.I * (γ : ℂ)))
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hm1
    have hu_diff2 : Tendsto (fun N : ℕ ↦ u (N + 2) - u N + 2 * (d (N + 2) - d (N + 1)))
        atTop (𝓝 0) := by
      have ht1 := (Filter.tendsto_add_atTop_iff_nat 2).mpr hu_err
      have ht2 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hd_step_zero
      have hcomb := (((ht1.sub hu_err).add
        ((ht2.add hd_step_zero).const_mul (2 * Complex.I * (γ : ℂ)))).add (ht2.const_mul 2))
      simp only [sub_zero, add_zero, mul_zero] at hcomb
      exact hcomb.congr fun N ↦ by dsimp only [d]; ring
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_)
      (tendsto_zero_iff_norm_tendsto_zero.mp hu_diff2)
    have hbon := bonnet_boundary_second_diff_eq γ θ N
    dsimp only at hbon
    rw [hbon]
    have hP_val (m : ℕ) : (((Polynomial.legendre m).eval (Real.cos θ) : ℝ) : ℂ) = (-1 : ℂ) ^ m := by
      rw [← hneg, Polynomial.legendre_eval_neg_one]; push_cast; rfl
    rw [show (Real.cos θ : ℂ) = -1 by rw [← hneg]; push_cast; rfl,
      hP_val N, hP_val (N + 1), hP_val (N + 2), hP_val (N + 3),
      show (-1 : ℂ) ^ (N + 1) = -((-1 : ℂ) ^ N) by rw [pow_succ]; ring,
      show (-1 : ℂ) ^ (N + 2) = (-1 : ℂ) ^ N by rw [pow_add]; norm_num,
      show (-1 : ℂ) ^ (N + 3) = -((-1 : ℂ) ^ N) by rw [pow_add]; norm_num]
    have halg : (coulombPhaseFactor (N + 2) γ - 1) * ((-1 : ℂ) ^ N - -1 * -(-1 : ℂ) ^ N) -
          (coulombPhaseFactor (N + 1) γ - 1) * (-1 * (-1 : ℂ) ^ N - -(-1 : ℂ) ^ N) +
          (((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * (-1 : ℂ) ^ N -
            ((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * (-1 : ℂ) ^ N) -
          (((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * -(-1 : ℂ) ^ N -
            ((N : ℂ) + 1) * (d (N + 1) - d N) * -(-1 : ℂ) ^ N) =
        (-1 : ℂ) ^ N * (u (N + 2) - u N + 2 * (d (N + 2) - d (N + 1))) := by
      dsimp only [u, d]; push_cast; ring
    rw [halg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  · obtain ⟨K, _, hK_le⟩ := exists_abs_legendre_le_div_sqrt
      ⟨hgt, lt_of_le_of_ne (Real.cos_le_one θ) hθ⟩
    have hP0 : Tendsto (fun m : ℕ ↦ ‖P m‖) atTop (𝓝 0) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (by simpa using tendsto_inv_sqrt_succ_atTop.const_mul K)
      dsimp only [P]; rw [Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv, ← Nat.cast_add_one]
      exact hK_le (m + 1) (Nat.le_add_left 1 m)
    have hPs (r : ℕ) : Tendsto (fun N : ℕ ↦ ‖P (N + r)‖) atTop (𝓝 0) :=
      (Filter.tendsto_add_atTop_iff_nat r).mpr hP0
    refine squeeze_zero_norm' (Eventually.of_forall fun N ↦ ?_)
      (by simpa using (((hP0.add (hPs 1)).add (hPs 2)).add (hPs 3)).const_mul (4 + 4 * |γ|))
    rw [bonnet_boundary_second_diff_eq]
    have hμ_le : ‖(Real.cos θ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_cos_le_one θ
    have hsc (a m k : ℕ) (ha : (N : ℝ) + (a : ℝ) ≤ 2 * ((m : ℝ) + 1)) :
        ‖((N : ℂ) + (a : ℂ)) * (d (m + 1) - d m) * P k‖ ≤ 4 * |γ| * ‖P k‖ := by
      rw [norm_mul, norm_mul,
        show ((N : ℂ) + (a : ℂ)) = (((N : ℝ) + (a : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : ‖d (m + 1) - d m‖ ≤ 2 * |γ| / ((m : ℝ) + 1) := by
        simpa [d, sub_sub_sub_cancel_right] using norm_coulombPhaseFactor_succ_sub_le m γ
      have hc : ((N : ℝ) + (a : ℝ)) * ‖d (m + 1) - d m‖ ≤ 4 * |γ| :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg γ, ha])
      exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    have hp1 : ‖d (N + 2) * (P (N + 2) - (Real.cos θ : ℂ) * P (N + 1))‖ ≤
        2 * (‖P (N + 2)‖ + ‖P (N + 1)‖) := by
      rw [norm_mul]
      have hp : ‖P (N + 2) - (Real.cos θ : ℂ) * P (N + 1)‖ ≤ ‖P (N + 2)‖ + ‖P (N + 1)‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul]; linarith [mul_le_of_le_one_left (norm_nonneg (P (N + 1))) hμ_le])
      exact mul_le_mul (norm_coulombPhaseFactor_sub_one_le (N + 2) γ) hp (norm_nonneg _) zero_le_two
    have hp2 : ‖d (N + 1) * ((Real.cos θ : ℂ) * P (N + 2) - P (N + 1))‖ ≤
        2 * (‖P (N + 2)‖ + ‖P (N + 1)‖) := by
      rw [norm_mul]
      have hp : ‖(Real.cos θ : ℂ) * P (N + 2) - P (N + 1)‖ ≤ ‖P (N + 2)‖ + ‖P (N + 1)‖ :=
        (norm_sub_le _ _).trans (by
          rw [norm_mul]; linarith [mul_le_of_le_one_left (norm_nonneg (P (N + 2))) hμ_le])
      exact mul_le_mul (norm_coulombPhaseFactor_sub_one_le (N + 1) γ) hp (norm_nonneg _) zero_le_two
    have htri : ‖d (N + 2) * (P (N + 2) - (Real.cos θ : ℂ) * P (N + 1)) -
          d (N + 1) * ((Real.cos θ : ℂ) * P (N + 2) - P (N + 1)) +
          (((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2) -
            ((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N) -
          (((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * P (N + 3) -
            ((N : ℂ) + 1) * (d (N + 1) - d N) * P (N + 1))‖ ≤
        ‖d (N + 2) * (P (N + 2) - (Real.cos θ : ℂ) * P (N + 1))‖ +
          ‖d (N + 1) * ((Real.cos θ : ℂ) * P (N + 2) - P (N + 1))‖ +
          ‖((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2)‖ +
          ‖((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N‖ +
          ‖((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * P (N + 3)‖ +
          ‖((N : ℂ) + 1) * (d (N + 1) - d N) * P (N + 1)‖ := by
      have h1 := norm_sub_le (d (N + 2) * (P (N + 2) - (Real.cos θ : ℂ) * P (N + 1)) -
          d (N + 1) * ((Real.cos θ : ℂ) * P (N + 2) - P (N + 1)) +
          (((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2) -
            ((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N))
        (((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * P (N + 3) -
          ((N : ℂ) + 1) * (d (N + 1) - d N) * P (N + 1))
      have h2 := norm_add_le (d (N + 2) * (P (N + 2) - (Real.cos θ : ℂ) * P (N + 1)) -
          d (N + 1) * ((Real.cos θ : ℂ) * P (N + 2) - P (N + 1)))
        (((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2) -
          ((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N)
      have h3 := norm_sub_le (d (N + 2) * (P (N + 2) - (Real.cos θ : ℂ) * P (N + 1)))
        (d (N + 1) * ((Real.cos θ : ℂ) * P (N + 2) - P (N + 1)))
      have h4 := norm_sub_le (((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2))
        (((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N)
      have h5 := norm_sub_le (((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * P (N + 3))
        (((N : ℂ) + 1) * (d (N + 1) - d N) * P (N + 1))
      linarith
    have hc1 : ‖((N : ℂ) + 3) * (d (N + 3) - d (N + 2)) * P (N + 2)‖ ≤
        4 * |γ| * ‖P (N + 2)‖ := by
      simpa only [Nat.cast_ofNat] using
        hsc 3 (N + 2) (N + 2) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hc2 : ‖((N : ℂ) + 1) * (d (N + 2) - d (N + 1)) * P N‖ ≤ 4 * |γ| * ‖P N‖ := by
      simpa only [Nat.cast_one] using
        hsc 1 (N + 1) N (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hc3 : ‖((N : ℂ) + 3) * (d (N + 2) - d (N + 1)) * P (N + 3)‖ ≤
        4 * |γ| * ‖P (N + 3)‖ := by
      simpa only [Nat.cast_ofNat] using
        hsc 3 (N + 1) (N + 3) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
    have hc4 : ‖((N : ℂ) + 1) * (d (N + 1) - d N) * P (N + 1)‖ ≤
        4 * |γ| * ‖P (N + 1)‖ := by
      simpa only [Nat.cast_one] using
        hsc 1 N (N + 1) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])
    linarith [abs_nonneg γ, norm_nonneg (P N), norm_nonneg (P (N + 1)), norm_nonneg (P (N + 2)),
      norm_nonneg (P (N + 3))]

/-- Uniqueness of the generalized multipole sum: for **every** regular, linear, and stable
summation method `M`, wave number $k \neq 0$, coupling $\gamma \in \mathbb{R}$, and non-forward
angle $\cos\theta \neq 1$ (including $\theta = \pi$), if `rutherfordMultipoleTerm k γ θ` is
`M`-summable, its `M`-sum equals `rutherfordAmplitudePhased k γ θ`. -/
theorem SummationMethod.sum_rutherfordMultipoleTerm_eq (M : SummationMethod) {k : ℝ} (hk : k ≠ 0)
    (γ : ℝ) {θ : ℝ} (hθ : Real.cos θ ≠ 1)
    (hsum : M.summable (rutherfordMultipoleTerm k γ θ)) :
    M.sum (rutherfordMultipoleTerm k γ θ) = rutherfordAmplitudePhased k γ θ := by
  have hzero : M.summable (fun _ ↦ (0 : ℂ)) ∧ M.sum (fun _ ↦ (0 : ℂ)) = 0 := M.regular (by simp)
  have hsmul (c : ℂ) {u : ℕ → ℂ} (hu : M.summable u) :
      M.summable (fun ℓ ↦ c * u ℓ) ∧ M.sum (fun ℓ ↦ c * u ℓ) = c * M.sum u := by
    have h := M.linear c hu hzero.1; simp only [add_zero] at h
    exact ⟨h.1, by rw [h.2, hzero.2, add_zero]⟩
  let s : ℂ := ((angularVar θ : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (angularVar_pos_of_cos_ne_one hθ).ne'
  have hr := M.regular (tendsto_sum_resummedMultipoleTerm hk γ hθ)
  have hmr := hsmul (-1) hr.1
  let b : ℕ → ℂ := fun ℓ ↦ s * rutherfordMultipoleTerm k γ θ ℓ +
    (-1 : ℂ) * resummedMultipoleTerm k γ θ ℓ
  have hb : M.summable b ∧ M.sum b = s * M.sum (rutherfordMultipoleTerm k γ θ) +
      M.sum (fun ℓ ↦ (-1 : ℂ) * resummedMultipoleTerm k γ θ ℓ) := M.linear s hsum hmr.1
  have hb_sum : M.sum b = s * M.sum (rutherfordMultipoleTerm k γ θ) -
      s * rutherfordAmplitudePhased k γ θ := by rw [hb.2, hmr.2, hr.2]; ring
  let b₁ : ℕ → ℂ := fun ℓ ↦ b (ℓ + 1); let b₂ : ℕ → ℂ := fun ℓ ↦ b (ℓ + 2)
  have hb₁_s : M.summable b₁ := (M.stable (a := b)).1.mp hb.1
  have hb₁_v : M.sum b₁ = M.sum b - b 0 := by linear_combination -((M.stable (a := b)).2 hb.1)
  have hb₂_s : M.summable b₂ := (M.stable (a := b₁)).1.mp hb₁_s
  have hb₂_v : M.sum b₂ = M.sum b - b 0 - b 1 := by
    have h2 := (M.stable (a := b₁)).2 hb₁_s; change M.sum b₁ = b 1 + M.sum b₂ at h2
    linear_combination -h2 + hb₁_v
  let μ : ℂ := (Real.cos θ : ℂ)
  have hc₁ := M.linear (-2 * μ) hb₁_s hb₂_s
  let c : ℕ → ℂ := fun ℓ ↦ (1 : ℂ) * b ℓ + ((-2 * μ) * b₁ ℓ + b₂ ℓ)
  have hc : M.summable c ∧ M.sum c = (1 : ℂ) * M.sum b + M.sum (fun ℓ ↦ (-2 * μ) * b₁ ℓ + b₂ ℓ) :=
    M.linear 1 hb.1 hc₁.1
  have hc_sum : M.sum c = 2 * s * M.sum b + (2 * μ - 1) * b 0 - b 1 := by
    rw [hc.2, hc₁.2, hb₁_v, hb₂_v,
      show s = 1 - μ by dsimp [s, μ]; rw [angularVar_def]; push_cast; rfl]
    ring
  let B : ℕ → ℂ := fun N ↦ ((N : ℂ) + 1) *
    ((coulombPhaseFactor (N + 1) γ - 1) * (((Polynomial.legendre N).eval (Real.cos θ) : ℝ) : ℂ) -
      (coulombPhaseFactor N γ - 1) * (((Polynomial.legendre (N + 1)).eval (Real.cos θ) : ℝ) : ℂ)) /
    (2 * Complex.I * (k : ℂ))
  have hB_eq (N : ℕ) : ∑ ℓ ∈ Finset.range (N + 1), b ℓ = B N := by
    have hid := angularVar_mul_sum_rutherfordMultipoleTerm hk γ θ N
    have hsum_b : ∑ ℓ ∈ Finset.range (N + 1), b ℓ =
        s * (∑ ℓ ∈ Finset.range (N + 1), rutherfordMultipoleTerm k γ θ ℓ) -
          ∑ ℓ ∈ Finset.range (N + 1), resummedMultipoleTerm k γ θ ℓ := by
      dsimp only [b]; simp [Finset.sum_add_distrib, ← Finset.mul_sum, sub_eq_add_neg]
    rw [hsum_b]; dsimp only [s, B] at hid ⊢; linear_combination hid
  have hc_part (N : ℕ) : ∑ ℓ ∈ Finset.range (N + 1), c ℓ =
      (B (N + 2) - 2 * μ * B (N + 1) + B N) + (2 * μ - 1) * b 0 - b 1 := by
    have hs1 : ∑ ℓ ∈ Finset.range (N + 1), b₁ ℓ = B (N + 1) - b 0 := by
      have h := Finset.sum_range_succ' b (N + 1); rw [hB_eq (N + 1)] at h
      exact eq_sub_of_add_eq h.symm
    have hs2 : ∑ ℓ ∈ Finset.range (N + 1), b₂ ℓ = B (N + 2) - b 0 - b 1 := by
      have h := Finset.sum_range_succ' b₁ (N + 1)
      change ∑ k ∈ Finset.range ((N + 1) + 1), b₁ k = (∑ ℓ ∈ Finset.range (N + 1), b₂ ℓ) + b 1 at h
      have h1 := Finset.sum_range_succ' b (N + 2); rw [hB_eq (N + 2)] at h1
      change B (N + 2) = (∑ k ∈ Finset.range ((N + 1) + 1), b₁ k) + b 0 at h1
      rw [h, add_assoc] at h1
      exact (eq_sub_of_add_eq h1.symm).trans (by rw [add_comm (b 1) (b 0), sub_sub])
    have hlin : ∑ ℓ ∈ Finset.range (N + 1), c ℓ = (∑ ℓ ∈ Finset.range (N + 1), b ℓ) -
        2 * μ * (∑ ℓ ∈ Finset.range (N + 1), b₁ ℓ) + ∑ ℓ ∈ Finset.range (N + 1), b₂ ℓ := by
      dsimp only [c]; simp only [one_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    rw [hlin, hB_eq N, hs1, hs2]; ring
  have hB_diff0 : Tendsto (fun N : ℕ ↦ B (N + 2) - 2 * μ * B (N + 1) + B N) atTop (𝓝 0) := by
    have hw := (tendsto_bonnet_boundary_second_diff γ hθ).div_const (2 * Complex.I * (k : ℂ))
    rw [zero_div] at hw; exact hw.congr fun N ↦ by dsimp only [B, μ]; ring
  have hc_conv : Tendsto (fun N : ℕ ↦ ∑ ℓ ∈ Finset.range N, c ℓ)
      atTop (𝓝 ((2 * μ - 1) * b 0 - b 1)) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have h := hB_diff0.add (tendsto_const_nhds (x := (2 * μ - 1) * b 0 - b 1)); rw [zero_add] at h
    exact h.congr fun N ↦ by rw [hc_part N]; ring
  have hc_reg := (M.regular hc_conv).2
  have hb0 : M.sum b = 0 :=
    (mul_eq_zero.mp (by linear_combination hc_reg - hc_sum : 2 * s * M.sum b = 0)).resolve_left
      (mul_ne_zero two_ne_zero hs_ne)
  exact mul_left_cancel₀ hs_ne (by linear_combination -hb_sum + hb0)

private noncomputable def cesaroSumVal (a : ℕ → ℂ) : ℂ := by
  classical
  exact if h : ∃ L : ℂ, Tendsto (cesaroPartialSum a) atTop (𝓝 L) then h.choose else 0

private lemma cesaroSumVal_eq {a : ℕ → ℂ} {L : ℂ}
    (hL : Tendsto (cesaroPartialSum a) atTop (𝓝 L)) : cesaroSumVal a = L := by
  classical
  change (if h : ∃ L' : ℂ, Tendsto (cesaroPartialSum a) atTop (𝓝 L') then h.choose else 0) = L
  split_ifs with h
  · exact tendsto_nhds_unique h.choose_spec hL
  · exact False.elim (h ⟨L, hL⟩)

private lemma tendsto_nat_add_div_nat_add (a b : ℂ) (hb : ∀ n : ℕ, (n : ℂ) + b ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((n : ℂ) + a) / ((n : ℂ) + b)) atTop (𝓝 1) := by
  have hsub : Tendsto (fun n : ℕ ↦ (a - b) / ((n : ℂ) + b)) atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat (⌈|b.re|⌉₊ + 1)]
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_)
      ((tendsto_const_nhds (x := ‖a - b‖)).div_atTop
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop))
    rw [norm_div]
    have hre : (n : ℝ) + 1 ≤ ‖((n + (⌈|b.re|⌉₊ + 1) : ℕ) : ℂ) + b‖ := by
      have h1 : (⌈|b.re|⌉₊ : ℝ) ≥ -b.re := (neg_le_abs b.re).trans (Nat.le_ceil _)
      have h2 : (n : ℝ) + 1 ≤ (((n + (⌈|b.re|⌉₊ + 1) : ℕ) : ℂ) + b).re := by simp; linarith
      exact h2.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hre
  have h1 := hsub.add (tendsto_const_nhds (x := (1 : ℂ))); rw [zero_add] at h1
  exact h1.congr fun n ↦ by field_simp [hb n]; ring

private lemma cesaroPartialSum_succ_eq_shift (a : ℕ → ℂ) (n : ℕ) :
    cesaroPartialSum a (n + 1) =
      a 0 + (((n : ℂ) + 1) / ((n : ℂ) + 2)) * cesaroPartialSum (fun ℓ ↦ a (ℓ + 1)) n := by
  rw [cesaroPartialSum_def, cesaroPartialSum_def, Finset.sum_range_succ' _ (n + 1)]
  simp only [zero_add, Finset.range_one, Finset.sum_singleton]
  have hinner : ∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 2), a ℓ =
      ((n : ℂ) + 1) * a 0 +
        ∑ k ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (k + 1), a (ℓ + 1) := by
    simp_rw [Finset.sum_range_succ' a (_ + 1)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  rw [hinner, Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
  field_simp [nat_add_one_ne n, nat_add_two_ne n]; ring

/-- Concrete Cesàro `(C, 1)` `SummationMethod` whose summable series are those with convergent
Cesàro partial sums `cesaroPartialSum a` and whose generalized sum is their limit. -/
noncomputable def cesaroSummationMethod : SummationMethod where
  summable a := ∃ L : ℂ, Tendsto (cesaroPartialSum a) atTop (𝓝 L)
  sum := cesaroSumVal
  regular {a L} hL := by
    have h1 := (Filter.tendsto_add_atTop_iff_nat 1).mpr hL
    have hces : Tendsto (cesaroPartialSum a) atTop (𝓝 L) :=
      ((Filter.tendsto_add_atTop_iff_nat 1).mpr h1.cesaro_smul).congr fun n ↦ by
        rw [cesaroPartialSum_def, Complex.real_smul, Complex.ofReal_inv, Nat.cast_add,
          Nat.cast_one, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
    exact ⟨⟨L, hces⟩, cesaroSumVal_eq hces⟩
  linear {a b} lam ha hb := by
    obtain ⟨La, hLa⟩ := ha; obtain ⟨Lb, hLb⟩ := hb
    have hlin : Tendsto (cesaroPartialSum fun ℓ ↦ lam * a ℓ + b ℓ)
        atTop (𝓝 (lam * La + Lb)) :=
      ((hLa.const_mul lam).add hLb).congr fun n ↦ by
        simp only [cesaroPartialSum_def, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    exact ⟨⟨lam * La + Lb, hlin⟩,
      by rw [cesaroSumVal_eq hlin, cesaroSumVal_eq hLa, cesaroSumVal_eq hLb]⟩
  stable {a} := by
    have hr12 := tendsto_nat_add_div_nat_add 1 2 nat_add_two_ne
    have hr21 := tendsto_nat_add_div_nat_add 2 1 nat_add_one_ne
    have hfwd {L : ℂ} (hL : Tendsto (cesaroPartialSum a) atTop (𝓝 L)) :
        Tendsto (cesaroPartialSum fun ℓ ↦ a (ℓ + 1)) atTop (𝓝 (L - a 0)) := by
      have hm := hr21.mul (((Filter.tendsto_add_atTop_iff_nat 1).mpr hL).sub
        (tendsto_const_nhds (x := a 0))); rw [one_mul] at hm
      exact hm.congr fun n ↦ by
        rw [cesaroPartialSum_succ_eq_shift a n]
        field_simp [nat_add_one_ne n, nat_add_two_ne n]; ring
    have hbwd {L' : ℂ} (hL' : Tendsto (cesaroPartialSum fun ℓ ↦ a (ℓ + 1)) atTop (𝓝 L')) :
        Tendsto (cesaroPartialSum a) atTop (𝓝 (a 0 + L')) := by
      rw [← Filter.tendsto_add_atTop_iff_nat 1]
      have hm := (tendsto_const_nhds (x := a 0)).add (hr12.mul hL'); rw [one_mul] at hm
      exact hm.congr fun n ↦ (cesaroPartialSum_succ_eq_shift a n).symm
    refine ⟨⟨fun ⟨L, hL⟩ ↦ ⟨L - a 0, hfwd hL⟩, fun ⟨L', hL'⟩ ↦ ⟨a 0 + L', hbwd hL'⟩⟩, ?_⟩
    rintro ⟨L, hL⟩; rw [cesaroSumVal_eq hL, cesaroSumVal_eq (hfwd hL)]; ring

/-- Characterization of `(C, 1)` summability under `cesaroSummationMethod`. -/
@[simp] theorem cesaroSummationMethod_summable_iff (a : ℕ → ℂ) :
    cesaroSummationMethod.summable a ↔ ∃ L : ℂ, Tendsto (cesaroPartialSum a) atTop (𝓝 L) :=
  Iff.rfl

/-- Identification of `cesaroSummationMethod.sum a` with the limit of `cesaroPartialSum a`. -/
theorem cesaroSummationMethod_sum_eq {a : ℕ → ℂ} {L : ℂ}
    (hL : Tendsto (cesaroPartialSum a) atTop (𝓝 L)) :
    cesaroSummationMethod.sum a = L :=
  cesaroSumVal_eq hL

private lemma sum_inv_sqrt_succ_le :
    ∀ n : ℕ, ∑ m ∈ Finset.range n, (Real.sqrt ((m : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt n
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      have ih := sum_inv_sqrt_succ_le n
      have hs1 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hstep : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≤
          2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
        rw [inv_eq_one_div, div_le_iff₀ hs1]
        have hmul : 2 * (Real.sqrt n * Real.sqrt ((n : ℝ) + 1)) ≤ 2 * (n : ℝ) + 1 := by
          have hsq : (2 * (Real.sqrt n * Real.sqrt ((n : ℝ) + 1))) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) n]
          nlinarith [mul_nonneg (Real.sqrt_nonneg n) (Real.sqrt_nonneg ((n : ℝ) + 1)),
            Nat.cast_nonneg (α := ℝ) n]
        nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
      linarith

private lemma cesaro_bonnet_rem_reind (d P : ℕ → ℂ) (n : ℕ) :
    (∑ N ∈ Finset.range (n + 1),
        (((N : ℂ) + 1) * d (N + 1) * P N - ((N : ℂ) + 1) * d N * P (N + 1))) =
      d 1 * P 0 +
        (∑ m ∈ Finset.range n, (((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m) * P (m + 1)) -
        ((n : ℂ) + 1) * d n * P (n + 1) := by
  rw [Finset.sum_sub_distrib, Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
  simp only [Nat.cast_zero, zero_add, one_mul, Nat.cast_add, Nat.cast_one]
  have hsum_eq : (∑ x ∈ Finset.range n, ((x : ℂ) + 1 + 1) * d (x + 1 + 1) * P (x + 1)) -
      (∑ x ∈ Finset.range n, ((x : ℂ) + 1) * d x * P (x + 1)) =
      ∑ m ∈ Finset.range n, (((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m) * P (m + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [show m + 1 + 1 = m + 2 from rfl]; ring
  linear_combination hsum_eq

private lemma norm_bonnet_diff_coeff_le (γ : ℝ) (m : ℕ) :
    ‖((m : ℂ) + 2) * (coulombPhaseFactor (m + 2) γ - 1) -
        ((m : ℂ) + 1) * (coulombPhaseFactor m γ - 1)‖ ≤
      2 + 4 * |γ| := by
  let d : ℕ → ℂ := fun k ↦ coulombPhaseFactor k γ - 1
  have hid : ((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m =
      d (m + 2) + ((m : ℂ) + 1) * (coulombPhaseFactor (m + 2) γ - coulombPhaseFactor (m + 1) γ) +
        ((m : ℂ) + 1) * (coulombPhaseFactor (m + 1) γ - coulombPhaseFactor m γ) := by
    dsimp only [d]; ring
  have hsc (k : ℕ) (hk : m ≤ k) :
      ‖((m : ℂ) + 1) * (coulombPhaseFactor (k + 1) γ - coulombPhaseFactor k γ)‖ ≤ 2 * |γ| := by
    rw [norm_mul, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hmk : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    exact (mul_le_mul_of_nonneg_left (norm_coulombPhaseFactor_succ_sub_le k γ)
      (by positivity)).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg γ])
  change ‖((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m‖ ≤ _
  rw [hid]
  have htri : ‖d (m + 2) + ((m : ℂ) + 1) *
        (coulombPhaseFactor (m + 2) γ - coulombPhaseFactor (m + 1) γ) +
        ((m : ℂ) + 1) * (coulombPhaseFactor (m + 1) γ - coulombPhaseFactor m γ)‖ ≤
      ‖d (m + 2)‖ + ‖((m : ℂ) + 1) *
        (coulombPhaseFactor (m + 2) γ - coulombPhaseFactor (m + 1) γ)‖ +
        ‖((m : ℂ) + 1) * (coulombPhaseFactor (m + 1) γ - coulombPhaseFactor m γ)‖ :=
    (norm_add_le (d (m + 2) + _) _).trans (add_le_add (norm_add_le (d (m + 2)) _) le_rfl)
  linarith [norm_coulombPhaseFactor_sub_one_le (m + 2) γ, hsc (m + 1) (Nat.le_succ m), hsc m le_rfl]

/-- Convergence of the Cesàro `(C, 1)` partial sums of `rutherfordMultipoleTerm k γ θ` to
`rutherfordAmplitudePhased k γ θ` for all $k \neq 0$, $\gamma \in \mathbb{R}$, and interior angles
$\cos\theta \in (-1, 1)$. -/
theorem tendsto_cesaroPartialSum_rutherfordMultipoleTerm {k : ℝ} (hk : k ≠ 0) (γ : ℝ) {θ : ℝ}
    (hθ : Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1) :
    Tendsto (cesaroPartialSum (rutherfordMultipoleTerm k γ θ))
      atTop (𝓝 (rutherfordAmplitudePhased k γ θ)) := by
  let s : ℂ := ((angularVar θ : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (angularVar_pos_of_cos_ne_one hθ.2.ne).ne'
  have hr_ces : Tendsto (cesaroPartialSum (resummedMultipoleTerm k γ θ))
      atTop (𝓝 (s * rutherfordAmplitudePhased k γ θ)) := by
    obtain ⟨⟨L, hL⟩, heq⟩ :=
      cesaroSummationMethod.regular (tendsto_sum_resummedMultipoleTerm hk γ hθ.2.ne)
    rwa [show L = s * rutherfordAmplitudePhased k γ θ by rw [← cesaroSumVal_eq hL]; exact heq] at hL
  let d : ℕ → ℂ := fun m ↦ coulombPhaseFactor m γ - 1
  let P : ℕ → ℂ := fun m ↦ (((Polynomial.legendre m).eval (Real.cos θ) : ℝ) : ℂ)
  let T : ℕ → ℂ := fun n ↦
    ∑ N ∈ Finset.range (n + 1), (((N : ℂ) + 1) * d (N + 1) * P N - ((N : ℂ) + 1) * d N * P (N + 1))
  obtain ⟨K, _, hK_le⟩ := exists_abs_legendre_le_div_sqrt hθ
  have hrem0 : Tendsto (fun n : ℕ ↦ ((n : ℂ) + 1)⁻¹ * (T n / (2 * Complex.I * (k : ℂ))))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ((2 + (4 + 8 * |γ|) * K + 2 * K) / (2 * |k|)) * (Real.sqrt ((n : ℝ) + 1))⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 + (4 + 8 * |γ|) * K + 2 * K) / (2 * |k|))).mul
        tendsto_inv_sqrt_succ_atTop
    refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hlim
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
    have hPm (m : ℕ) : ‖P (m + 1)‖ ≤ K / Real.sqrt ((m : ℝ) + 1) := by
      dsimp only [P]; rw [Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_add_one]
      exact hK_le (m + 1) (Nat.le_add_left 1 m)
    have hT_le : ‖T n‖ ≤ (2 + (4 + 8 * |γ|) * K + 2 * K) * Real.sqrt ((n : ℝ) + 1) := by
      have hre := cesaro_bonnet_rem_reind d P n
      dsimp only [T]; rw [hre]
      have hp0 : ‖d 1 * P 0‖ ≤ 2 := by
        dsimp only [P]; simp only [Polynomial.legendre_zero, Polynomial.eval_one,
          Complex.ofReal_one, mul_one]; exact norm_coulombPhaseFactor_sub_one_le 1 γ
      have hmid : ‖∑ m ∈ Finset.range n,
          (((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m) * P (m + 1)‖ ≤
          (4 + 8 * |γ|) * K * Real.sqrt ((n : ℝ) + 1) :=
        calc _ ≤ ∑ m ∈ Finset.range n,
              ‖(((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m) * P (m + 1)‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ Finset.range n, (2 + 4 * |γ|) * (K * (Real.sqrt ((m : ℝ) + 1))⁻¹) :=
              Finset.sum_le_sum fun m _ ↦ by
                rw [norm_mul, ← div_eq_mul_inv]
                exact mul_le_mul (norm_bonnet_diff_coeff_le γ m) (hPm m) (norm_nonneg _)
                  (by positivity)
          _ = (2 + 4 * |γ|) * K * ∑ m ∈ Finset.range n, (Real.sqrt ((m : ℝ) + 1))⁻¹ := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]
          _ ≤ (2 + 4 * |γ|) * K * (2 * Real.sqrt n) :=
              mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le n) (by positivity)
          _ ≤ (4 + 8 * |γ|) * K * Real.sqrt ((n : ℝ) + 1) := by
              rw [show (2 + 4 * |γ|) * K * (2 * Real.sqrt n) =
                (4 + 8 * |γ|) * K * Real.sqrt n by ring]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
      have hlast : ‖((n : ℂ) + 1) * d n * P (n + 1)‖ ≤ 2 * K * Real.sqrt ((n : ℝ) + 1) := by
        rw [norm_mul, norm_mul, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos]
        calc ((n : ℝ) + 1) * ‖d n‖ * ‖P (n + 1)‖
            ≤ ((n : ℝ) + 1) * 2 * (K / Real.sqrt ((n : ℝ) + 1)) := by
              gcongr
              · exact norm_coulombPhaseFactor_sub_one_le n γ
              · exact hPm n
          _ = 2 * K * (((n : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)) := by ring
          _ = 2 * K * Real.sqrt ((n : ℝ) + 1) := by
              rw [(div_eq_iff hsq_pos.ne').mpr (Real.mul_self_sqrt hn1_pos.le).symm]
      have hsq_ge1 : 1 ≤ Real.sqrt ((n : ℝ) + 1) := by simp [Nat.cast_nonneg (α := ℝ) n]
      have htri : ‖d 1 * P 0 + (∑ m ∈ Finset.range n,
            (((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m) * P (m + 1)) -
            ((n : ℂ) + 1) * d n * P (n + 1)‖ ≤
          ‖d 1 * P 0‖ + ‖∑ m ∈ Finset.range n,
            (((m : ℂ) + 2) * d (m + 2) - ((m : ℂ) + 1) * d m) * P (m + 1)‖ +
            ‖((n : ℂ) + 1) * d n * P (n + 1)‖ :=
        (norm_sub_le (d 1 * P 0 + _) _).trans (add_le_add (norm_add_le (d 1 * P 0) _) le_rfl)
      nlinarith
    rw [norm_mul, norm_inv, show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn1_pos, norm_div, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hk_pos : 0 < 2 * |k| := mul_pos two_pos (abs_pos.mpr hk)
    have hinv_sq : ((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1) = (Real.sqrt ((n : ℝ) + 1))⁻¹ :=
      mul_left_cancel₀ hsq_pos.ne' (by
        rw [← mul_assoc, mul_comm (Real.sqrt _), mul_assoc, Real.mul_self_sqrt hn1_pos.le,
          inv_mul_cancel₀ hn1_pos.ne', mul_inv_cancel₀ hsq_pos.ne'])
    calc ((n : ℝ) + 1)⁻¹ * (‖T n‖ / (2 * |k|))
        ≤ ((n : ℝ) + 1)⁻¹ *
            (((2 + (4 + 8 * |γ|) * K + 2 * K) * Real.sqrt ((n : ℝ) + 1)) / (2 * |k|)) := by gcongr
      _ = (2 + (4 + 8 * |γ|) * K + 2 * K) / (2 * |k|) * (Real.sqrt ((n : ℝ) + 1))⁻¹ := by
            rw [← hinv_sq]; ring
  have hs_ces : Tendsto (fun n : ℕ ↦ s * cesaroPartialSum (rutherfordMultipoleTerm k γ θ) n)
      atTop (𝓝 (s * rutherfordAmplitudePhased k γ θ)) := by
    have hsum := hr_ces.add hrem0; rw [add_zero] at hsum
    refine hsum.congr fun n ↦ ?_
    have hbon : ∑ N ∈ Finset.range (n + 1),
          s * ∑ ℓ ∈ Finset.range (N + 1), rutherfordMultipoleTerm k γ θ ℓ =
        (∑ N ∈ Finset.range (n + 1), ∑ ℓ ∈ Finset.range (N + 1), resummedMultipoleTerm k γ θ ℓ) +
          T n / (2 * Complex.I * (k : ℂ)) := by
      dsimp only [s, T]; simp_rw [angularVar_mul_sum_rutherfordMultipoleTerm hk γ θ]
      rw [Finset.sum_add_distrib, Finset.sum_div]
      congr 1; exact Finset.sum_congr rfl fun N _ ↦ by dsimp only [d, P]; ring
    rw [cesaroPartialSum_def, cesaroPartialSum_def, mul_left_comm s, Finset.mul_sum _ _ s, hbon,
      mul_add]
  have hdiv := (tendsto_const_nhds (x := s⁻¹)).mul hs_ces
  rw [inv_mul_cancel_left₀ hs_ne] at hdiv
  exact hdiv.congr fun n ↦ inv_mul_cancel_left₀ hs_ne _

/-- Cesàro `(C, 1)` convergence of `rutherfordMultipoleTerm k γ θ` to
`rutherfordAmplitudePhased k γ θ` for all $k \neq 0$, $\gamma \in \mathbb{R}$, and polar angles
$\theta \in (0, \pi)$. -/
theorem tendsto_cesaroPartialSum_rutherfordMultipoleTerm_of_mem_Ioo {k : ℝ} (hk : k ≠ 0) (γ : ℝ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) π) :
    Tendsto (cesaroPartialSum (rutherfordMultipoleTerm k γ θ))
      atTop (𝓝 (rutherfordAmplitudePhased k γ θ)) :=
  tendsto_cesaroPartialSum_rutherfordMultipoleTerm hk γ
    ⟨by rw [← Real.cos_pi]
        exact Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨pi_pos.le, le_rfl⟩ hθ.2,
      by rw [← Real.cos_zero]
         exact Real.strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1⟩

/-- Divergence of the Cesàro `(C, 1)` partial sums of `rutherfordMultipoleTerm` at the antipodal
angle $\theta = \pi$ whenever $k \neq 0$ and $\gamma \neq 0$. -/
theorem not_exists_tendsto_cesaroPartialSum_rutherfordMultipoleTerm_pi {k γ : ℝ}
    (hk : k ≠ 0) (hγ : γ ≠ 0) :
    ¬ ∃ L : ℂ, Tendsto (cesaroPartialSum (rutherfordMultipoleTerm k γ π)) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let a : ℕ → ℂ := rutherfordMultipoleTerm k γ π
  let S : ℕ → ℂ := fun n ↦ ∑ ℓ ∈ Finset.range (n + 1), a ℓ
  have hr12 := tendsto_nat_add_div_nat_add 1 2 nat_add_two_ne
  have hS_div : Tendsto (fun n : ℕ ↦ S n / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hdiff := ((Filter.tendsto_add_atTop_iff_nat 1).mpr hL).sub (hr12.mul hL)
    rw [one_mul, sub_self] at hdiff
    refine hdiff.congr fun n ↦ ?_
    have hstep : ((n : ℂ) + 2) * cesaroPartialSum a (n + 1) -
        ((n : ℂ) + 1) * cesaroPartialSum a n = S (n + 1) := by
      rw [cesaroPartialSum_def, cesaroPartialSum_def, Nat.cast_add, Nat.cast_one,
        show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring, mul_inv_cancel_left₀ (nat_add_two_ne n),
        mul_inv_cancel_left₀ (nat_add_one_ne n), Finset.sum_range_succ _ (n + 1)]
      dsimp only [S]; ring
    dsimp only [a] at hstep ⊢
    rw [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring]
    field_simp [nat_add_two_ne n]; linear_combination hstep
  have ha_div : Tendsto (fun n : ℕ ↦ a n / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat 1]
    have hdiff := ((Filter.tendsto_add_atTop_iff_nat 1).mpr hS_div).sub (hr12.mul hS_div)
    simp only [mul_zero, sub_zero] at hdiff
    refine hdiff.congr fun n ↦ ?_
    have hSn : S (n + 1) - S n = a (n + 1) := by
      dsimp only [S]; rw [Finset.sum_range_succ _ (n + 1)]; ring
    rw [Nat.cast_add, Nat.cast_one, show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring, ← hSn]
    field_simp [nat_add_one_ne n, nat_add_two_ne n]
  have hk_pos : 0 < |k| := abs_pos.mpr hk
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((tendsto_zero_iff_norm_tendsto_zero.mp ha_div).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (4 * |k|) by positivity)))
  obtain ⟨N, hNM, hdN, _⟩ := exists_coulombPhaseFactor_pair_ge_one hγ M
  have hlt := hM N hNM
  have hge : 1 / (2 * |k|) ≤ ‖a N / ((N : ℂ) + 1)‖ := by
    dsimp only [a]
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [rutherfordMultipoleTerm_def, Real.cos_pi, Polynomial.legendre_eval_neg_one, norm_div,
      norm_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_pow,
      abs_neg, abs_one, one_pow, mul_one, norm_two_mul_nat_add_one,
      show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN1_pos]
    have hN1 : (N : ℝ) + 1 ≤ (2 * (N : ℝ) + 1) * ‖coulombPhaseFactor N γ - 1‖ :=
      calc (N : ℝ) + 1 ≤ (2 * (N : ℝ) + 1) * 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
        _ ≤ (2 * (N : ℝ) + 1) * ‖coulombPhaseFactor N γ - 1‖ :=
            mul_le_mul_of_nonneg_left hdN (by positivity)
    rw [div_le_div_iff₀ (by positivity) hN1_pos]
    calc 1 * ((N : ℝ) + 1) = (2 * |k|) * (((N : ℝ) + 1) / (2 * |k|)) := by field_simp [hk_pos.ne']
      _ ≤ (2 * |k|) * ((2 * (N : ℝ) + 1) * ‖coulombPhaseFactor N γ - 1‖ / (2 * |k|)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hN1 (by positivity)) (by positivity)
      _ = (2 * (N : ℝ) + 1) / (2 * |k|) * ‖coulombPhaseFactor N γ - 1‖ * (2 * |k|) := by ring
  linarith [show 1 / (4 * |k|) < 1 / (2 * |k|) by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith]

end Papers.arxiv_2211_14113
