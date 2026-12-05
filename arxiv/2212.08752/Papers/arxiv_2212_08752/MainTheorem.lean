module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Fang, Anton Mosunov, "A Lower Bound
   for the Area of the Fundamental Region of a Binary Form", arXiv:2212.08752,
   https://arxiv.org/abs/2212.08752. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08752.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2212_08752.Auxiliary

/-!
# Lower Bound for the Fundamental Area of a Complex Binary Form

This module proves the main lower bound of Jason Fang and Anton Mosunov, *A Lower Bound for the
Area of the Fundamental Region of a Binary Form* (`arXiv:2212.08752`), together with sharp
finiteness and divergence criteria for the Lebesgue area of the fundamental region, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_08752.formHeight_rpow_mul_fundamentalArea_eq_polar_integral_pi`: reduced
  polar integral identity for $h_F^{2/n} A_F$ on $[0, \pi]$.
* `Papers.arxiv_2212_08752.log_formHeight_rpow_mul_fundamentalArea_div_pi_ge`: logarithmic lower
  bound $\frac{r}{n} \log 4 + \frac{n - r}{n} \log 2 \le \log(h_F^{2/n} A_F / \pi)$.
* `Papers.arxiv_2212_08752.two_rpow_mul_pi_le_formHeight_mul_fundamentalAreaENNReal`,
  `Papers.arxiv_2212_08752.two_rpow_mul_pi_le_formHeight_mul_fundamentalArea`: unconditional
  $\mathbb{R}_{\ge 0}^\infty$ and finite-area $\mathbb{R}$ forms of the main inequality
  $2^{1 + r/n} \pi \le h_F^{2/n} A_F$, along with corollaries specialized to `realProjRootCount`
  and the universal $2\pi$ lower bound (`two_mul_pi_le_formHeight_mul_fundamentalAreaENNReal`,
  `two_mul_pi_le_formHeight_mul_fundamentalArea`).
* `Papers.arxiv_2212_08752.fundamentalAreaENNReal_ne_top_of_realProjRootCount_eq_zero`,
  `Papers.arxiv_2212_08752.fundamentalAreaENNReal_ne_top_of_binaryFormDiscr_ne_zero`: finiteness
  of $A_F$ when $r = 0$ ($n \ge 1$) or when $D_F \ne 0$ ($n \ge 3$), plus hypothesis-free
  $\mathbb{R}$ corollaries
  (`two_mul_pi_le_formHeight_mul_fundamentalArea_of_realProjRootCount_eq_zero`,
  `two_rpow_mul_pi_le_formHeight_mul_fundamentalArea_of_binaryFormDiscr_ne_zero`).
* `Papers.arxiv_2212_08752.fundamentalAreaENNReal_eq_top_of_le_two_of_pos`: divergence
  $A_F = \infty$ whenever $1 \le n \le 2$ and $r \ge 1$.

## Source correspondence

* Theorem 1.1 (`\label{thm:main}`, `\label{eq:main-inequality}`, lines 150–156 and 591):
  `two_rpow_mul_pi_le_formHeight_mul_fundamentalAreaENNReal`,
  `two_rpow_realProjRootCount_mul_pi_le_formHeight_mul_fundamentalAreaENNReal`,
  `two_rpow_mul_pi_le_formHeight_mul_fundamentalArea`,
  `two_rpow_realProjRootCount_mul_pi_le_formHeight_mul_fundamentalArea`.
* Section 1 universal $2\pi$ bound (line 224):
  `two_mul_pi_le_formHeight_mul_fundamentalAreaENNReal`,
  `two_mul_pi_le_formHeight_mul_fundamentalArea`,
  `two_mul_pi_le_formHeight_mul_fundamentalArea_of_realProjRootCount_eq_zero`.
* Section 3 reduced polar identity and Jensen–logarithmic derivation (lines 483, 488–589):
  `formHeight_rpow_mul_fundamentalArea_eq_polar_integral_pi`,
  `log_formHeight_rpow_mul_fundamentalArea_div_pi_ge`.
* Section 1 and Section 4 finiteness and divergence regimes (lines 136, 164, 218–224, 645):
  `fundamentalAreaENNReal_ne_top_of_realProjRootCount_eq_zero`,
  `fundamentalAreaENNReal_ne_top_of_binaryFormDiscr_ne_zero`,
  `two_rpow_mul_pi_le_formHeight_mul_fundamentalArea_of_binaryFormDiscr_ne_zero`,
  `fundamentalAreaENNReal_eq_top_of_le_two_of_pos`. When $n \in \{1, 2\}$ and $r \ge 1$ (or when a
  real projective root has multiplicity $\ge n/2$), the fundamental area $A_F$ diverges to
  $+\infty$; both the unconditional $\mathbb{R}_{\ge 0}^\infty$ inequality and the finite-area
  $\mathbb{R}$ inequality are proved.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped ENNReal Real

namespace Papers.arxiv_2212_08752

/-! ### Reduced Polar Identity and Logarithmic Lower Bound -/

private lemma ae_sin_sub_ne_zero (a : ℝ) : ∀ᵐ θ ∂volume, Real.sin (θ - a) ≠ 0 := by
  have hsub : {θ : ℝ | Real.sin (θ - a) = 0} ⊆
      Set.range (fun m : ℤ ↦ a + (m : ℝ) * Real.pi) := by
    intro θ hθ
    rw [Set.mem_ofPred_eq, Real.sin_eq_zero_iff] at hθ
    obtain ⟨m, hm⟩ := hθ
    exact ⟨m, by linarith⟩
  have hnull : volume {θ : ℝ | Real.sin (θ - a) = 0} = 0 :=
    ((Set.countable_range _).mono hsub).measure_zero volume
  exact compl_mem_ae_iff.mpr hnull

private lemma ae_forall_sin_sub_ne_zero {ι : Type*} [Finite ι] (α : ι → ℝ) :
    ∀ᵐ θ ∂volume, ∀ j : ι, Real.sin (θ - α j) ≠ 0 :=
  Filter.eventually_all.mpr fun j ↦ ae_sin_sub_ne_zero (α j)

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun θ ↦ ∑ i ∈ s, f i θ) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : (fun θ ↦ ∑ j ∈ insert i s, f j θ) =
        fun θ ↦ f i θ + ∑ j ∈ s, f j θ := by
      ext θ; exact Finset.sum_insert hi
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hsum : (fun θ ↦ ∑ j ∈ insert i s, f j θ) =
        fun θ ↦ f i θ + ∑ j ∈ s, f j θ := by
      ext θ; exact Finset.sum_insert hi
    rw [hsum, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
        (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.sum_insert hi]

/-- Reduced polar integral representation of $h_F^{2/n} A_F$ on $[0, \pi]$ when $A_F < \infty$. -/
theorem formHeight_rpow_mul_fundamentalArea_eq_polar_integral_pi
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F =
      ∫ θ : ℝ in (0 : ℝ)..Real.pi,
        formHeight F ^ (2 / (n : ℝ)) *
          (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹ := by
  rw [intervalIntegral.integral_const_mul, ← fundamentalArea_eq_polar_integral_pi hn hF hfin]

/-- Logarithmic lower bound for $h_F^{2/n} A_F / \pi$ in terms of the number $r$ of projective
roots of $F$ on $\mathbb{R}\mathbb{P}^1$ counting multiplicity. -/
theorem log_formHeight_rpow_mul_fundamentalArea_div_pi_ge
    {n r : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hr : realProjRootCount n F = r)
    (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    ((r : ℝ) / (n : ℝ)) * Real.log 4 + (((n - r : ℕ) : ℝ) / (n : ℝ)) * Real.log 2 ≤
      Real.log (formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F / Real.pi) := by
  subst hr
  obtain ⟨u, α, γ, δ, hu, hnorm, hnz, hF_eq⟩ := exists_trig_decomposition hn hF hF0
  have hhF : 0 < formHeight F := formHeight_pos hF hF0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let g : ℝ → ℝ := fun θ ↦
    formHeight F ^ (2 / (n : ℝ)) *
      (‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (2 / (n : ℝ)))⁻¹
  let L : ℝ → ℝ := fun θ ↦
    (1 / (n : ℝ)) *
      ((∑ j, Real.log (((Real.sin (θ - α j)) ^ 2)⁻¹)) +
        (∑ k, Real.log ((‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ ^ 2)⁻¹)))
  have hg_int : IntervalIntegrable g volume 0 Real.pi :=
    (intervalIntegrable_polar_pi hn hF hfin).const_mul (formHeight F ^ (2 / (n : ℝ)))
  have hsum1_int : IntervalIntegrable
      (fun θ ↦ ∑ j, Real.log (((Real.sin (θ - α j)) ^ 2)⁻¹)) volume 0 Real.pi :=
    intervalIntegrable_finset_sum Finset.univ fun j _ ↦
      intervalIntegrable_log_inv_sin_sq_sub (α j)
  have hsum2_int : IntervalIntegrable
      (fun θ ↦ ∑ k, Real.log ((‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ ^ 2)⁻¹))
      volume 0 Real.pi :=
    intervalIntegrable_finset_sum Finset.univ fun k _ ↦
      intervalIntegrable_log_inv_norm_sq (hnorm k)
  have hL_int : IntervalIntegrable L volume 0 Real.pi :=
    (hsum1_int.add hsum2_int).const_mul (1 / (n : ℝ))
  have hae_sin : ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi),
      ∀ j, Real.sin (θ - α j) ≠ 0 :=
    ae_restrict_of_ae (ae_forall_sin_sub_ne_zero α)
  have hg_pos_and_log : ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi),
      0 < g θ ∧ L θ = Real.log (g θ) := by
    filter_upwards [hae_sin] with θ hsin
    have hP1 : 0 < ∏ j, |Real.sin (θ - α j)| :=
      Finset.prod_pos fun j _ ↦ abs_pos.mpr (hsin j)
    have hP2 : 0 < ∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ :=
      Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr (hnz k θ)
    have hnorm_eq := norm_evalReal_cos_sin_of_trig_decomposition hu hF_eq θ
    have hnorm_pos : 0 < ‖evalReal F (Real.cos θ, Real.sin θ)‖ := by
      rw [hnorm_eq]; positivity
    have hhF_rpow : 0 < formHeight F ^ (2 / (n : ℝ)) := Real.rpow_pos_of_pos hhF _
    have hg_eq : g θ =
        (((∏ j, |Real.sin (θ - α j)|) *
          (∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖)) ^ (2 / (n : ℝ)))⁻¹ := by
      dsimp [g]
      rw [hnorm_eq, mul_assoc (formHeight F), Real.mul_rpow hhF.le (mul_pos hP1 hP2).le,
        mul_inv, ← mul_assoc, mul_inv_cancel₀ hhF_rpow.ne', one_mul]
    refine ⟨?_, ?_⟩
    · dsimp [g]; positivity
    · rw [hg_eq, Real.log_inv, Real.log_rpow (mul_pos hP1 hP2),
        Real.log_mul hP1.ne' hP2.ne',
        Real.log_prod (fun j _ ↦ (abs_pos.mpr (hsin j)).ne'),
        Real.log_prod (fun k _ ↦ (norm_pos_iff.mpr (hnz k θ)).ne')]
      have hterm1 : ∀ j, Real.log (((Real.sin (θ - α j)) ^ 2)⁻¹) =
          -2 * Real.log |Real.sin (θ - α j)| := fun j ↦ by
        rw [← sq_abs, Real.log_inv, Real.log_pow]; push_cast; ring
      have hterm2 : ∀ k,
          Real.log ((‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ ^ 2)⁻¹) =
            -2 * Real.log ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ := fun k ↦ by
        rw [Real.log_inv, Real.log_pow]; push_cast; ring
      dsimp [L]
      simp_rw [hterm1, hterm2, ← Finset.mul_sum]
      ring
  have hg_pos : ∀ᵐ θ ∂volume.restrict (Ioc 0 Real.pi), 0 < g θ :=
    hg_pos_and_log.mono fun _ h ↦ h.1
  have hL_ae_eq : L =ᵐ[volume.restrict (Ioc 0 Real.pi)] fun θ ↦ Real.log (g θ) :=
    hg_pos_and_log.mono fun _ h ↦ h.2
  have hlogg_int : IntervalIntegrable (fun θ ↦ Real.log (g θ)) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hL_int).congr hL_ae_eq
  have hjensen := integral_log_le_log_integral_average Real.pi_pos hg_pos hg_int hlogg_int
  have hint_g : (1 / (Real.pi - 0)) * (∫ θ in (0 : ℝ)..Real.pi, g θ) =
      formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F / Real.pi := by
    dsimp [g]
    rw [sub_zero, ← formHeight_rpow_mul_fundamentalArea_eq_polar_integral_pi hn hF hfin]
    ring
  have hint_log : ∫ θ in (0 : ℝ)..Real.pi, Real.log (g θ) = ∫ θ in (0 : ℝ)..Real.pi, L θ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_of_le Real.pi_pos.le]
    exact integral_congr_ae hL_ae_eq.symm
  have hint_L : Real.pi * (((realProjRootCount n F : ℝ) / (n : ℝ)) * Real.log 4 +
      (((n - realProjRootCount n F : ℕ) : ℝ) / (n : ℝ)) * Real.log 2) ≤
      ∫ θ in (0 : ℝ)..Real.pi, L θ := by
    dsimp [L]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hsum1_int hsum2_int,
      intervalIntegral_finset_sum Finset.univ
        (fun j _ ↦ intervalIntegrable_log_inv_sin_sq_sub (α j)),
      intervalIntegral_finset_sum Finset.univ
        (fun k _ ↦ intervalIntegrable_log_inv_norm_sq (hnorm k))]
    simp_rw [integral_log_inv_sin_sq_sub]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum2_ge : ((n - realProjRootCount n F : ℕ) : ℝ) * (Real.pi * Real.log 2) ≤
        ∑ k, ∫ θ in (0 : ℝ)..Real.pi,
          Real.log ((‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ ^ 2)⁻¹) := by
      calc
        ((n - realProjRootCount n F : ℕ) : ℝ) * (Real.pi * Real.log 2)
          = ∑ _k : Fin (n - realProjRootCount n F), (Real.pi * Real.log 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k, ∫ θ in (0 : ℝ)..Real.pi,
              Real.log ((‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ ^ 2)⁻¹) :=
            Finset.sum_le_sum fun k _ ↦ pi_mul_log_two_le_integral_log_inv_norm_sq (hnorm k)
    have hcomb : (realProjRootCount n F : ℝ) * (Real.pi * Real.log 4) +
        ((n - realProjRootCount n F : ℕ) : ℝ) * (Real.pi * Real.log 2) ≤
        (realProjRootCount n F : ℝ) * (Real.pi * Real.log 4) +
          ∑ k, ∫ θ in (0 : ℝ)..Real.pi,
            Real.log ((‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ ^ 2)⁻¹) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.mpr hn_pos.le)
    refine le_trans (le_of_eq ?_) hmul
    field_simp [hn_pos.ne']
  rw [hint_g, hint_log, sub_zero] at hjensen
  have hdiv : ((realProjRootCount n F : ℝ) / (n : ℝ)) * Real.log 4 +
      (((n - realProjRootCount n F : ℕ) : ℝ) / (n : ℝ)) * Real.log 2 ≤
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, L θ := by
    have hmul := mul_le_mul_of_nonneg_left hint_L (one_div_nonneg.mpr Real.pi_pos.le)
    calc
      ((realProjRootCount n F : ℝ) / (n : ℝ)) * Real.log 4 +
          (((n - realProjRootCount n F : ℕ) : ℝ) / (n : ℝ)) * Real.log 2
        = (1 / Real.pi) * (Real.pi * (((realProjRootCount n F : ℝ) / (n : ℝ)) * Real.log 4 +
            (((n - realProjRootCount n F : ℕ) : ℝ) / (n : ℝ)) * Real.log 2)) := by
          field_simp [Real.pi_pos.ne']
      _ ≤ (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, L θ := hmul
  exact hdiv.trans hjensen

/-! ### Main Lower Bound for the Fundamental Area -/

/-- Finite-area real lower bound $2^{1 + r/n} \pi \le h_F^{2/n} A_F$ for a nonzero complex binary
form $F$ of degree $n \ge 1$ with $r$ roots on $\mathbb{R}\mathbb{P}^1$ counting multiplicity. -/
theorem two_rpow_mul_pi_le_formHeight_mul_fundamentalArea
    {n r : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hr : realProjRootCount n F = r)
    (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    (2 : ℝ) ^ (1 + (r : ℝ) / (n : ℝ)) * Real.pi ≤
      formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F := by
  have hlog := log_formHeight_rpow_mul_fundamentalArea_div_pi_ge hn hF hF0 hr hfin
  have hr_le : r ≤ n := hr ▸ realProjRootCount_le_degree hF
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlhs : ((r : ℝ) / (n : ℝ)) * Real.log 4 + (((n - r : ℕ) : ℝ) / (n : ℝ)) * Real.log 2 =
      Real.log ((2 : ℝ) ^ (1 + (r : ℝ) / (n : ℝ))) := by
    rw [Nat.cast_sub hr_le, hlog4, Real.log_rpow zero_lt_two]
    field_simp [hn_pos.ne']
    ring
  rw [hlhs] at hlog
  have hpos_lhs : 0 < (2 : ℝ) ^ (1 + (r : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hpos_rhs : 0 < formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F / Real.pi :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (formHeight_pos hF hF0) _)
      (fundamentalArea_pos hn hF hfin)) Real.pi_pos
  exact (le_div_iff₀ Real.pi_pos).mp ((Real.log_le_log_iff hpos_lhs hpos_rhs).mp hlog)

/-- Finite-area real lower bound $2^{1 + r/n} \pi \le h_F^{2/n} A_F$ written directly in terms of
`realProjRootCount n F`. -/
theorem two_rpow_realProjRootCount_mul_pi_le_formHeight_mul_fundamentalArea
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    (2 : ℝ) ^ (1 + (realProjRootCount n F : ℝ) / (n : ℝ)) * Real.pi ≤
      formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F :=
  two_rpow_mul_pi_le_formHeight_mul_fundamentalArea hn hF hF0 rfl hfin

/-- Unconditional $\mathbb{R}_{\ge 0}^\infty$ lower bound $2^{1 + r/n} \pi \le h_F^{2/n} A_F$ for
every nonzero complex binary form $F$ of degree $n \ge 1$ with $r$ roots on
$\mathbb{R}\mathbb{P}^1$ counting multiplicity, including divergent-area cases. -/
theorem two_rpow_mul_pi_le_formHeight_mul_fundamentalAreaENNReal
    {n r : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hr : realProjRootCount n F = r) :
    ENNReal.ofReal ((2 : ℝ) ^ (1 + (r : ℝ) / (n : ℝ)) * Real.pi) ≤
      ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F := by
  by_cases hfin : fundamentalAreaENNReal F = ⊤
  · have hhF_pos : 0 < formHeight F ^ (2 / (n : ℝ)) :=
      Real.rpow_pos_of_pos (formHeight_pos hF hF0) _
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hhF_pos).ne']
    exact le_top
  · have harea : fundamentalAreaENNReal F = ENNReal.ofReal (fundamentalArea F) := by
      rw [fundamentalArea_def, ENNReal.ofReal_toReal hfin]
    rw [harea, ← ENNReal.ofReal_mul (Real.rpow_nonneg (formHeight_nonneg F) _)]
    exact ENNReal.ofReal_le_ofReal
      (two_rpow_mul_pi_le_formHeight_mul_fundamentalArea hn hF hF0 hr hfin)

/-- Unconditional $\mathbb{R}_{\ge 0}^\infty$ lower bound $2^{1 + r/n} \pi \le h_F^{2/n} A_F$
written directly in terms of `realProjRootCount n F`. -/
theorem two_rpow_realProjRootCount_mul_pi_le_formHeight_mul_fundamentalAreaENNReal
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) :
    ENNReal.ofReal ((2 : ℝ) ^ (1 + (realProjRootCount n F : ℝ) / (n : ℝ)) * Real.pi) ≤
      ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F :=
  two_rpow_mul_pi_le_formHeight_mul_fundamentalAreaENNReal hn hF hF0 rfl

/-- Universal $\mathbb{R}_{\ge 0}^\infty$ lower bound $2\pi \le h_F^{2/n} A_F$ over all nonzero
complex binary forms $F$ of degree $n \ge 1$. -/
theorem two_mul_pi_le_formHeight_mul_fundamentalAreaENNReal
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) :
    ENNReal.ofReal (2 * Real.pi) ≤
      ENNReal.ofReal (formHeight F ^ (2 / (n : ℝ))) * fundamentalAreaENNReal F := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + (realProjRootCount n F : ℝ) / (n : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (le_add_of_nonneg_right (by positivity))
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hpow Real.pi_pos.le)).trans
    (two_rpow_realProjRootCount_mul_pi_le_formHeight_mul_fundamentalAreaENNReal hn hF hF0)

/-- Universal finite-area real lower bound $2\pi \le h_F^{2/n} A_F$ over all nonzero complex binary
forms $F$ of degree $n \ge 1$ with finite fundamental area. -/
theorem two_mul_pi_le_formHeight_mul_fundamentalArea
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hfin : fundamentalAreaENNReal F ≠ ⊤) :
    2 * Real.pi ≤ formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (1 + (realProjRootCount n F : ℝ) / (n : ℝ)) := by
    conv_lhs => rw [← Real.rpow_one 2]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two
      (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_right hpow Real.pi_pos.le).trans
    (two_rpow_realProjRootCount_mul_pi_le_formHeight_mul_fundamentalArea hn hF hF0 hfin)

/-! ### Area Finiteness and Divergence Criteria -/

/-- Any nonzero homogeneous complex binary form $F$ of degree $n \ge 1$ with no roots on
$\mathbb{R}\mathbb{P}^1$ has finite fundamental area. -/
theorem fundamentalAreaENNReal_ne_top_of_realProjRootCount_eq_zero
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hr : realProjRootCount n F = 0) :
    fundamentalAreaENNReal F ≠ ⊤ := by
  obtain ⟨u, α, γ, δ, hu, -, hnz, hF_eq⟩ := exists_trig_decomposition hn hF hF0
  have hhF : 0 < formHeight F := formHeight_pos hF hF0
  have hf_pos : ∀ θ : ℝ, 0 < ‖evalReal F (Real.cos θ, Real.sin θ)‖ := fun θ ↦ by
    rw [norm_evalReal_cos_sin_of_trig_decomposition hu hF_eq θ]
    have hprod_real : (∏ j, |Real.sin (θ - α j)|) = 1 :=
      Finset.prod_eq_one fun j _ ↦ False.elim (by have := j.isLt; omega)
    have hprod_cplx : 0 < ∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖ :=
      Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr (hnz k θ)
    rw [hprod_real, mul_one]
    exact mul_pos hhF hprod_cplx
  let φ : ℝ → ℝ := fun θ ↦ ‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (-(2 / (n : ℝ)))
  have hφ_cont : Continuous φ :=
    (((continuous_evalReal F).comp
      (Real.continuous_cos.prodMk Real.continuous_sin)).norm).rpow_const
      fun θ ↦ Or.inl (hf_pos θ).ne'
  have hφ_int : IntegrableOn φ (Ioo 0 Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp
      (hφ_cont.intervalIntegrable 0 Real.pi)
  rw [fundamentalAreaENNReal_eq_lintegral_polar_pi hn hF]
  have hcongr : (∫⁻ θ in Ioo (0 : ℝ) Real.pi,
      (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-(2 / (n : ℝ)))) =
      ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ‖φ θ‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_pos (hf_pos θ),
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf_pos θ).le _)]
  rw [hcongr]
  exact hφ_int.hasFiniteIntegral.ne

/-- Real lower bound $2\pi \le h_F^{2/n} A_F$ for any nonzero complex binary form $F$ of degree
$n \ge 1$ with no projective roots on $\mathbb{R}\mathbb{P}^1$, without an auxiliary finiteness
hypothesis. -/
theorem two_mul_pi_le_formHeight_mul_fundamentalArea_of_realProjRootCount_eq_zero
    {n : ℕ} (hn : 1 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0) (hr : realProjRootCount n F = 0) :
    2 * Real.pi ≤ formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F :=
  two_mul_pi_le_formHeight_mul_fundamentalArea hn hF hF0
    (fundamentalAreaENNReal_ne_top_of_realProjRootCount_eq_zero hn hF hF0 hr)

private lemma intervalIntegrable_abs_sin_sub_rpow {p : ℝ} (hp : -1 < p) (a : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ |Real.sin (θ - a)| ^ p) volume 0 Real.pi := by
  have h_half : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ p) volume 0 (Real.pi / 2) := by
    have h0 := intervalIntegrable_sin_rpow_zero_pi_div_two hp
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_div_two_pos.le] at h0 ⊢
    refine h0.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
    have hsin_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith [hθ.2, Real.pi_pos])
    rw [abs_of_nonneg hsin_nn]
  have h_top : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ p) volume
      (Real.pi / 2) Real.pi := by
    have hcomp := (h_half.comp_sub_left Real.pi).symm
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    exact hcomp.congr fun θ _ ↦ by simp [Real.sin_pi_sub]
  have h_pi : IntervalIntegrable (fun θ : ℝ ↦ |Real.sin θ| ^ p) volume 0 Real.pi :=
    h_half.trans h_top
  have hper : Function.Periodic (fun x : ℝ ↦ |Real.sin x| ^ p) Real.pi := fun x ↦ by
    simp [Real.sin_add_pi]
  have hshift := hper.intervalIntegrable₀ Real.pi_pos.ne' h_pi (-a) (Real.pi - a)
  simpa [sub_eq_add_neg] using hshift.comp_sub_right a

private lemma continuous_finset_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ ↦ ∏ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hprod : (fun θ ↦ ∏ j ∈ insert i s, f j θ) =
        fun θ ↦ f i θ * ∏ j ∈ s, f j θ := by
      ext θ; exact Finset.prod_insert hi
    rw [hprod]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (q : ℝ) :
    (∏ i ∈ s, f i) ^ q = ∏ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), Finset.prod_insert hi]

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have hfi : 0 ≤ f i := hf i (Finset.mem_insert_self i s)
    have hgi : 0 ≤ g i := hfi.trans (hfg i (Finset.mem_insert_self i s))
    exact mul_le_mul (hfg i (Finset.mem_insert_self i s))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hgi

private lemma binaryForm_ne_zero_of_binaryFormDiscr_ne_zero {n : ℕ} (hn : 2 ≤ n)
    {F : MvPolynomial (Fin 2) ℂ} (hD : binaryFormDiscr n F ≠ 0) : F ≠ 0 := by
  rintro rfl
  apply hD
  rw [binaryFormDiscr_def]
  simp [show ¬ n ≤ 1 by omega, show (0 : ℕ) ≠ n by omega, show (0 : ℕ) + 1 ≠ n by omega]

/-- Any homogeneous complex binary form $F$ of degree $n \ge 3$ with nonzero discriminant $D_F$
has finite fundamental area. -/
theorem fundamentalAreaENNReal_ne_top_of_binaryFormDiscr_ne_zero
    {n : ℕ} (hn : 3 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hD : binaryFormDiscr n F ≠ 0) :
    fundamentalAreaENNReal F ≠ ⊤ := by
  classical
  have hF0 : F ≠ 0 := binaryForm_ne_zero_of_binaryFormDiscr_ne_zero (by omega) hD
  let r : ℕ := realProjRootCount n F
  have hr_le : r ≤ n := realProjRootCount_le_degree hF
  obtain ⟨u, α, γ, δ, hu, -, hnz, hF_eq⟩ := exists_trig_decomposition (by omega) hF hF0
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr_le))
  let Γ : Fin n → ℂ := fun i ↦ Sum.elim (fun j ↦ (Real.cos (α j) : ℂ)) γ (e.symm i)
  let Δ : Fin n → ℂ := fun i ↦ Sum.elim (fun j ↦ (Real.sin (α j) : ℂ)) δ (e.symm i)
  have hF_prod : F = (u * (formHeight F : ℂ)) • ∏ i : Fin n, linearForm (Γ i) (Δ i) := by
    have hcomb : (∏ i : Fin n, linearForm (Γ i) (Δ i)) =
        (∏ j : Fin r, linearForm (Real.cos (α j)) (Real.sin (α j))) *
          (∏ k : Fin (n - r), linearForm (γ k) (δ k)) := by
      rw [← Fintype.prod_equiv e
        (fun s ↦ linearForm (Sum.elim (fun j ↦ (Real.cos (α j) : ℂ)) γ s)
          (Sum.elim (fun j ↦ (Real.sin (α j) : ℂ)) δ s))
        (fun i ↦ linearForm (Γ i) (Δ i)) (fun s ↦ by simp [Γ, Δ]), Fintype.prod_sum_type]
      simp
    rw [MvPolynomial.smul_eq_C_mul, hcomb, ← mul_assoc]
    exact hF_eq
  have hsin_sep : ∀ {j₁ j₂ : Fin r}, j₁ ≠ j₂ → Real.sin (α j₁ - α j₂) ≠ 0 := by
    intro j₁ j₂ hne hsin0
    apply hD
    rw [hF_prod, binaryFormDiscr_smul (by omega) (isHomogeneous_prod_linearForm Γ Δ),
      binaryFormDiscr_prod_linearForm]
    let i₁ : Fin n := e (Sum.inl j₁)
    let i₂ : Fin n := e (Sum.inl j₂)
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (Sum.inl_injective (e.injective h))
    have hdet12 : Δ i₁ * Γ i₂ - Δ i₂ * Γ i₁ = 0 := by
      have hreal : Real.sin (α j₁) * Real.cos (α j₂) - Real.sin (α j₂) * Real.cos (α j₁) = 0 := by
        calc
          Real.sin (α j₁) * Real.cos (α j₂) - Real.sin (α j₂) * Real.cos (α j₁)
            = Real.sin (α j₁ - α j₂) := by rw [Real.sin_sub]; ring
          _ = 0 := hsin0
      simpa [i₁, i₂, Γ, Δ] using congrArg Complex.ofReal hreal
    have hprod0 : (∏ a : Fin n, ∏ b ∈ Finset.Ioi a, (Δ a * Γ b - Δ b * Γ a) ^ 2) = 0 := by
      rcases lt_or_gt_of_ne hi_ne with hlt | hlt
      · exact Finset.prod_eq_zero (Finset.mem_univ i₁)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hdet12, zero_pow two_ne_zero]))
      · have hdet21 : Δ i₂ * Γ i₁ - Δ i₁ * Γ i₂ = 0 := by linear_combination -hdet12
        exact Finset.prod_eq_zero (Finset.mem_univ i₂)
          (Finset.prod_eq_zero (Finset.mem_Ioi.mpr hlt) (by rw [hdet21, zero_pow two_ne_zero]))
    rw [hprod0, mul_zero]
  let S : Finset (Fin r × Fin r) :=
    (Finset.univ ×ˢ Finset.univ).filter fun q : Fin r × Fin r ↦ q.1 ≠ q.2
  let m : ℝ := if hS : S.Nonempty then
    min 1 (S.inf' hS fun q ↦ |Real.sin (α q.1 - α q.2)| / 2) else 1
  have hm_pos : 0 < m := by
    dsimp [m]; split_ifs with hS
    · refine lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr fun q hq ↦ ?_)
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      exact half_pos (abs_pos.mpr (hsin_sep hne))
    · exact zero_lt_one
  have hm_le_one : m ≤ 1 := by
    dsimp [m]; split_ifs with hS
    · exact min_le_left _ _
    · exact le_rfl
  have hpair_ge : ∀ θ : ℝ, ∀ {j₁ j₂ : Fin r}, j₁ ≠ j₂ →
      |Real.sin (θ - α j₁)| < m → m ≤ |Real.sin (θ - α j₂)| := by
    intro θ j₁ j₂ hne hlt
    by_contra! hlt2
    have hq_mem : (j₁, j₂) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩
    have hm_le_pair : m ≤ |Real.sin (α j₁ - α j₂)| / 2 := by
      dsimp [m]
      split_ifs with hS
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hq_mem)
      · exact absurd ⟨(j₁, j₂), hq_mem⟩ hS
    have hdiff : α j₁ - α j₂ = (θ - α j₂) - (θ - α j₁) := by ring
    have htri : |Real.sin (α j₁ - α j₂)| ≤
        |Real.sin (θ - α j₁)| + |Real.sin (θ - α j₂)| := by
      rw [hdiff, Real.sin_sub]
      calc
        |Real.sin (θ - α j₂) * Real.cos (θ - α j₁) -
            Real.cos (θ - α j₂) * Real.sin (θ - α j₁)|
          ≤ |Real.sin (θ - α j₂) * Real.cos (θ - α j₁)| +
              |Real.cos (θ - α j₂) * Real.sin (θ - α j₁)| := abs_sub _ _
        _ = |Real.sin (θ - α j₂)| * |Real.cos (θ - α j₁)| +
              |Real.cos (θ - α j₂)| * |Real.sin (θ - α j₁)| := by rw [abs_mul, abs_mul]
        _ ≤ |Real.sin (θ - α j₂)| * 1 + 1 * |Real.sin (θ - α j₁)| :=
            add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
        _ = |Real.sin (θ - α j₁)| + |Real.sin (θ - α j₂)| := by ring
    linarith
  let Cpart : ℝ → ℝ := fun θ ↦
    formHeight F * ∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖
  have hC_cont : Continuous Cpart :=
    continuous_const.mul
      (continuous_finset_prod_real Finset.univ fun k _ ↦ by fun_prop)
  have hC_pos : ∀ θ : ℝ, 0 < Cpart θ := fun θ ↦
    mul_pos (formHeight_pos hF hF0)
      (Finset.prod_pos fun k _ ↦ norm_pos_iff.mpr (hnz k θ))
  obtain ⟨θ_min, -, hθ_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr Real.pi_pos.le) hC_cont.continuousOn
  let c₀ : ℝ := Cpart θ_min
  have hc₀_pos : 0 < c₀ := hC_pos θ_min
  let p : ℝ := 2 / (n : ℝ)
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_lt_one : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by exact_mod_cast (by omega : 0 < n))]
    exact_mod_cast (by omega : 2 < n)
  let B : ℝ → ℝ := fun θ ↦
    c₀ ^ (-p) * (m ^ (-p)) ^ r * (1 + ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p))
  have hB_int : IntegrableOn B (Ioo 0 Real.pi) volume := by
    have hsum : IntervalIntegrable
        (fun θ ↦ ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p)) volume 0 Real.pi :=
      intervalIntegrable_finset_sum Finset.univ fun j _ ↦
        intervalIntegrable_abs_sin_sub_rpow (by linarith) (α j)
    have hB_ii : IntervalIntegrable B volume 0 Real.pi :=
      (intervalIntegrable_const.add hsum).const_mul (c₀ ^ (-p) * (m ^ (-p)) ^ r)
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le).mp hB_ii
  have hm_rpow_ge_one : 1 ≤ m ^ (-p) := by
    calc
      (1 : ℝ) = 1 ^ (-p) := (Real.one_rpow (-p)).symm
      _ ≤ m ^ (-p) := Real.rpow_le_rpow_of_nonpos hm_pos hm_le_one (by linarith)
  have hae_sin : ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
      ∀ j : Fin r, Real.sin (θ - α j) ≠ 0 :=
    ae_restrict_of_ae (ae_forall_sin_sub_ne_zero α)
  have hae_bound : ∀ᵐ θ ∂volume.restrict (Ioo 0 Real.pi),
      (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-p) ≤ ‖B θ‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sin] with θ hθ hsin
    have hC_ge : c₀ ≤ Cpart θ := hθ_min ⟨hθ.1.le, hθ.2.le⟩
    have hC_rpow : Cpart θ ^ (-p) ≤ c₀ ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hc₀_pos hC_ge (by linarith)
    have hP_pos : 0 < ∏ j : Fin r, |Real.sin (θ - α j)| :=
      Finset.prod_pos fun j _ ↦ abs_pos.mpr (hsin j)
    have hnorm_eq : ‖evalReal F (Real.cos θ, Real.sin θ)‖ =
        Cpart θ * ∏ j : Fin r, |Real.sin (θ - α j)| := by
      rw [norm_evalReal_cos_sin_of_trig_decomposition hu hF_eq θ]
      dsimp [Cpart]; ring
    have hnorm_pos : 0 < ‖evalReal F (Real.cos θ, Real.sin θ)‖ := by
      rw [hnorm_eq]; exact mul_pos (hC_pos θ) hP_pos
    have hprod_rpow : (∏ j : Fin r, |Real.sin (θ - α j)|) ^ (-p) ≤
        (m ^ (-p)) ^ r * (1 + ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p)) := by
      rw [finset_prod_rpow Finset.univ _ (fun j _ ↦ abs_nonneg _) (-p)]
      by_cases hex : ∃ j₀ : Fin r, |Real.sin (θ - α j₀)| < m
      · obtain ⟨j₀, hj₀⟩ := hex
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        have herase_le : (∏ j ∈ Finset.univ.erase j₀, |Real.sin (θ - α j)| ^ (-p)) ≤
            (m ^ (-p)) ^ r := by
          calc
            (∏ j ∈ Finset.univ.erase j₀, |Real.sin (θ - α j)| ^ (-p))
              ≤ ∏ _j ∈ Finset.univ.erase j₀, m ^ (-p) :=
                finset_prod_le_prod_real (Finset.univ.erase j₀)
                  (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun j hj ↦
                  Real.rpow_le_rpow_of_nonpos hm_pos
                    (hpair_ge θ (Finset.ne_of_mem_erase hj).symm hj₀) (by linarith)
            _ = (m ^ (-p)) ^ (Finset.univ.erase j₀).card := by rw [Finset.prod_const]
            _ ≤ (m ^ (-p)) ^ r :=
                pow_le_pow_right₀ hm_rpow_ge_one (by simp [r])
        have hj₀_le : |Real.sin (θ - α j₀)| ^ (-p) ≤
            1 + ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p) := by
          have hle_sum : |Real.sin (θ - α j₀)| ^ (-p) ≤
              ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p) :=
            Finset.single_le_sum (f := fun j : Fin r ↦ |Real.sin (θ - α j)| ^ (-p))
              (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ j₀)
          linarith
        calc
          |Real.sin (θ - α j₀)| ^ (-p) *
              (∏ j ∈ Finset.univ.erase j₀, |Real.sin (θ - α j)| ^ (-p))
            ≤ (1 + ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p)) * (m ^ (-p)) ^ r :=
              mul_le_mul hj₀_le herase_le (by positivity) (by positivity)
          _ = (m ^ (-p)) ^ r * (1 + ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p)) := mul_comm _ _
      · push Not at hex
        have hall_le : (∏ j : Fin r, |Real.sin (θ - α j)| ^ (-p)) ≤ (m ^ (-p)) ^ r := by
          calc
            (∏ j : Fin r, |Real.sin (θ - α j)| ^ (-p))
              ≤ ∏ _j : Fin r, m ^ (-p) :=
                finset_prod_le_prod_real Finset.univ
                  (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun j _ ↦
                  Real.rpow_le_rpow_of_nonpos hm_pos (hex j) (by linarith)
            _ = (m ^ (-p)) ^ r := by simp [r]
        have hsum_nn : 0 ≤ ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p) :=
          Finset.sum_nonneg fun j _ ↦ by positivity
        calc
          (∏ j : Fin r, |Real.sin (θ - α j)| ^ (-p))
            ≤ (m ^ (-p)) ^ r * 1 := by rw [mul_one]; exact hall_le
          _ ≤ (m ^ (-p)) ^ r * (1 + ∑ j : Fin r, |Real.sin (θ - α j)| ^ (-p)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hreal_le : ‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (-p) ≤ B θ := by
      rw [hnorm_eq, Real.mul_rpow (hC_pos θ).le hP_pos.le]
      dsimp [B]
      rw [mul_assoc]
      exact mul_le_mul hC_rpow hprod_rpow (by positivity) (by positivity)
    have hB_nn : 0 ≤ B θ := le_trans (by positivity) hreal_le
    rw [ENNReal.ofReal_rpow_of_pos hnorm_pos, Real.eNorm_eq_ofReal hB_nn]
    exact ENNReal.ofReal_le_ofReal hreal_le
  rw [fundamentalAreaENNReal_eq_lintegral_polar_pi (by omega) hF]
  exact ((lintegral_mono_ae hae_bound).trans_lt hB_int.hasFiniteIntegral).ne

/-- Real lower bound $2^{1 + r/n} \pi \le h_F^{2/n} A_F$ for any complex binary form $F$ of degree
$n \ge 3$ with nonzero discriminant $D_F$ and $r$ projective roots on $\mathbb{R}\mathbb{P}^1$
counting multiplicity, without an auxiliary finiteness hypothesis. -/
theorem two_rpow_mul_pi_le_formHeight_mul_fundamentalArea_of_binaryFormDiscr_ne_zero
    {n r : ℕ} (hn : 3 ≤ n) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hD : binaryFormDiscr n F ≠ 0)
    (hr : realProjRootCount n F = r) :
    (2 : ℝ) ^ (1 + (r : ℝ) / (n : ℝ)) * Real.pi ≤
      formHeight F ^ (2 / (n : ℝ)) * fundamentalArea F :=
  two_rpow_mul_pi_le_formHeight_mul_fundamentalArea (by omega) hF
    (binaryForm_ne_zero_of_binaryFormDiscr_ne_zero (by omega) hD) hr
    (fundamentalAreaENNReal_ne_top_of_binaryFormDiscr_ne_zero hn hF hD)

private lemma norm_linear_trig_le_one {γ δ : ℂ} (hnorm : ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1) (θ : ℝ) :
    ‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ ≤ 1 := by
  have htri : ‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖ ≤
      ‖δ‖ * |Real.cos θ| + ‖γ‖ * |Real.sin θ| := by
    calc
      ‖δ * (Real.cos θ : ℂ) - γ * (Real.sin θ : ℂ)‖
        ≤ ‖δ * (Real.cos θ : ℂ)‖ + ‖γ * (Real.sin θ : ℂ)‖ := norm_sub_le _ _
      _ = ‖δ‖ * |Real.cos θ| + ‖γ‖ * |Real.sin θ| := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
  have hcs : |Real.cos θ| ^ 2 + |Real.sin θ| ^ 2 = 1 := by
    rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  have hid : (‖δ‖ * |Real.cos θ| + ‖γ‖ * |Real.sin θ|) ^ 2 +
      (‖δ‖ * |Real.sin θ| - ‖γ‖ * |Real.cos θ|) ^ 2 = 1 := by
    calc
      (‖δ‖ * |Real.cos θ| + ‖γ‖ * |Real.sin θ|) ^ 2 +
          (‖δ‖ * |Real.sin θ| - ‖γ‖ * |Real.cos θ|) ^ 2
        = (‖γ‖ ^ 2 + ‖δ‖ ^ 2) * (|Real.cos θ| ^ 2 + |Real.sin θ| ^ 2) := by ring
      _ = 1 := by rw [hnorm, hcs, mul_one]
  have hle1 : ‖δ‖ * |Real.cos θ| + ‖γ‖ * |Real.sin θ| ≤ 1 := by
    nlinarith [sq_nonneg (‖δ‖ * |Real.sin θ| - ‖γ‖ * |Real.cos θ|),
      mul_nonneg (norm_nonneg δ) (abs_nonneg (Real.cos θ)),
      mul_nonneg (norm_nonneg γ) (abs_nonneg (Real.sin θ))]
  exact htri.trans hle1

/-- Divergence of the fundamental area $A_F = \infty$ for any nonzero homogeneous complex binary
form $F$ of degree $1 \le n \le 2$ having at least one root on $\mathbb{R}\mathbb{P}^1$. -/
theorem fundamentalAreaENNReal_eq_top_of_le_two_of_pos
    {n r : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) {F : MvPolynomial (Fin 2) ℂ}
    (hF : F.IsHomogeneous n) (hF0 : F ≠ 0)
    (hr : realProjRootCount n F = r) (hr1 : 1 ≤ r) :
    fundamentalAreaENNReal F = ⊤ := by
  subst hr
  obtain ⟨u, α, γ, δ, hu, hnorm, -, hF_eq⟩ := exists_trig_decomposition hn1 hF hF0
  have hhF : 0 < formHeight F := formHeight_pos hF hF0
  let j₀ : Fin (realProjRootCount n F) := ⟨0, hr1⟩
  have hmod_le : ∀ θ : ℝ,
      ‖evalReal F (Real.cos θ, Real.sin θ)‖ ≤ formHeight F * |Real.sin (θ - α j₀)| := fun θ ↦ by
    rw [norm_evalReal_cos_sin_of_trig_decomposition hu hF_eq θ]
    have hprod_sin : (∏ j, |Real.sin (θ - α j)|) ≤ |Real.sin (θ - α j₀)| := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      exact (finset_prod_le_prod_real (Finset.univ.erase j₀) (fun _ _ ↦ abs_nonneg _)
        fun _ _ ↦ Real.abs_sin_le_one _).trans_eq Finset.prod_const_one
    have hprod_cplx : (∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖) ≤ 1 :=
      (finset_prod_le_prod_real Finset.univ (fun _ _ ↦ norm_nonneg _)
        fun k _ ↦ norm_linear_trig_le_one (hnorm k) θ).trans_eq Finset.prod_const_one
    calc
      formHeight F * (∏ j, |Real.sin (θ - α j)|) *
          (∏ k, ‖δ k * (Real.cos θ : ℂ) - γ k * (Real.sin θ : ℂ)‖)
        ≤ (formHeight F * |Real.sin (θ - α j₀)|) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hprod_sin hhF.le) hprod_cplx
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
      _ = formHeight F * |Real.sin (θ - α j₀)| := mul_one _
  let m : ℤ := ⌊α j₀ / Real.pi⌋
  let θ₀ : ℝ := α j₀ - (m : ℝ) * Real.pi
  have hθ₀_nonneg : 0 ≤ θ₀ := by
    dsimp [θ₀]
    have hfl : (m : ℝ) * Real.pi ≤ α j₀ :=
      (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (α j₀ / Real.pi))
    linarith
  have hθ₀_lt_pi : θ₀ < Real.pi := by
    dsimp [θ₀]
    have hfl : α j₀ < ((m : ℝ) + 1) * Real.pi :=
      (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (α j₀ / Real.pi))
    linarith
  let b : ℝ := min Real.pi (θ₀ + 1)
  have hθ₀_lt_b : θ₀ < b := lt_min hθ₀_lt_pi (lt_add_one θ₀)
  have hsub_Ioo : Ioo θ₀ b ⊆ Ioo (0 : ℝ) Real.pi :=
    Ioo_subset_Ioo hθ₀_nonneg (min_le_left _ _)
  let p : ℝ := 2 / (n : ℝ)
  have hp_ge_one : 1 ≤ p := by
    dsimp [p]; interval_cases n <;> norm_num
  have hp_neg : -p < 0 := by linarith
  have hnot_int : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo 0 (b - θ₀)) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hθ₀_lt_b)]
    norm_num
  have hlin_zero_top : ∫⁻ x in Ioo 0 (b - θ₀), ENNReal.ofReal (x ^ (-1 : ℝ)) = ⊤ := by
    by_contra hlt
    apply hnot_int
    refine ⟨(measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ x in Ioo 0 (b - θ₀), ‖x ^ (-1 : ℝ)‖ₑ =
        ∫⁻ x in Ioo 0 (b - θ₀), ENNReal.ofReal (x ^ (-1 : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        Real.eNorm_eq_ofReal (Real.rpow_nonneg hx.1.le _)
    rw [hcongr]
    exact lt_top_iff_ne_top.mpr hlt
  have himg : (fun x : ℝ ↦ x + θ₀) '' Ioo 0 (b - θ₀) = Ioo θ₀ b := by
    ext y
    exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hy1, hy2⟩ ↦ ⟨y - θ₀, ⟨by linarith, by linarith⟩, by ring⟩⟩
  have hlin_shift_top : ∫⁻ θ in Ioo θ₀ b, ENNReal.ofReal ((θ - θ₀) ^ (-1 : ℝ)) = ⊤ := by
    rw [← himg, ← (measurePreserving_add_right volume θ₀).setLIntegral_comp_emb
      (Homeomorph.addRight θ₀).measurableEmbedding]
    simpa [add_sub_cancel_right] using hlin_zero_top
  rw [fundamentalAreaENNReal_eq_lintegral_polar_pi hn1 hF]
  refine top_unique ?_
  have hc_ne_zero : ENNReal.ofReal (formHeight F ^ (-p)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hhF _)).ne'
  calc
    (⊤ : ℝ≥0∞)
      = ENNReal.ofReal (formHeight F ^ (-p)) *
          ∫⁻ θ in Ioo θ₀ b, ENNReal.ofReal ((θ - θ₀) ^ (-1 : ℝ)) := by
        rw [hlin_shift_top, ENNReal.mul_top hc_ne_zero]
    _ = ∫⁻ θ in Ioo θ₀ b,
          ENNReal.ofReal (formHeight F ^ (-p)) * ENNReal.ofReal ((θ - θ₀) ^ (-1 : ℝ)) :=
        (lintegral_const_mul _ (by fun_prop)).symm
    _ ≤ ∫⁻ θ in Ioo θ₀ b,
          (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-p) := by
        refine setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_
        rcases eq_or_lt_of_le (norm_nonneg (evalReal F (Real.cos θ, Real.sin θ))) with h0 | hpos
        · rw [← h0, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hp_neg]
          exact le_top
        · have hd_pos : 0 < θ - θ₀ := sub_pos.mpr hθ.1
          have hd_le_one : θ - θ₀ ≤ 1 := by
            have hb_le : b ≤ θ₀ + 1 := min_le_right _ _
            linarith [hθ.2]
          have hsin_eq : |Real.sin (θ - α j₀)| = |Real.sin (θ - θ₀)| := by
            have hrel : θ - α j₀ = (θ - θ₀) + ((-m : ℤ) : ℝ) * Real.pi := by
              dsimp [θ₀]; push_cast; ring
            rw [hrel, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
              one_mul]
          have hupper : ‖evalReal F (Real.cos θ, Real.sin θ)‖ ≤ formHeight F * (θ - θ₀) := by
            refine (hmod_le θ).trans (mul_le_mul_of_nonneg_left ?_ hhF.le)
            rw [hsin_eq]
            exact Real.abs_sin_le_abs.trans (by rw [abs_of_pos hd_pos])
          have hrpow1 : (formHeight F * (θ - θ₀)) ^ (-p) ≤
              ‖evalReal F (Real.cos θ, Real.sin θ)‖ ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos hpos hupper hp_neg.le
          have hrpow2 : (θ - θ₀) ^ (-1 : ℝ) ≤ (θ - θ₀) ^ (-p) :=
            Real.rpow_le_rpow_of_exponent_ge hd_pos hd_le_one (by linarith)
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hhF.le _),
            ENNReal.ofReal_rpow_of_pos hpos]
          refine ENNReal.ofReal_le_ofReal (le_trans ?_ hrpow1)
          rw [Real.mul_rpow hhF.le hd_pos.le]
          exact mul_le_mul_of_nonneg_left hrpow2 (Real.rpow_nonneg hhF.le _)
    _ ≤ ∫⁻ θ in Ioo (0 : ℝ) Real.pi,
          (ENNReal.ofReal ‖evalReal F (Real.cos θ, Real.sin θ)‖) ^ (-p) :=
        lintegral_mono_set hsub_Ioo

end Papers.arxiv_2212_08752
