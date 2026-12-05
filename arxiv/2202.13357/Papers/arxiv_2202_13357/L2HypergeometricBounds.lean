module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Papers.arxiv_2202_13357.L2Estimates

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Section 3 (Part II): Hypergeometric Derivative, Gauss Summation, and Barrier $\mathcal{E}_1$

Formalizes the hypergeometric calculus and second $L_2(\Omega)$ a posteriori error estimator
$\mathcal{R}_1$ from Section 3 (`\label{sec:L2apost}`) of Kopteva and Stynes (`arXiv:2202.13357`,
DOI `10.1007/s10915-022-01936-2`):

1. **Gauss hypergeometric identities** (`\eqref{2F1A}`, `\eqref{2F1B}`):
   - `hypergeometric_2F1_deriv`: $\frac{d}{ds}\bigl(s^{-\beta}{}_2F_1(\alpha_i, -\beta;
     \alpha_1; s)\bigr) = -\beta s^{-\beta - 1}(1 - s)^{-\alpha_i}$ on $(0, 1)$ for
     $\beta = 1 - \alpha_1 \in (0, 1)$.
   - `hypergeometric_2F1_one`: ${}_2F_1(\alpha_i, -\beta; \alpha_1; 1) =
     \frac{\Gamma(\alpha_1)\Gamma(1 - \alpha_i)}{\Gamma(\alpha_1 - \alpha_i)}$.
2. **Hypergeometric remainder $\rho_i$** (`\eqref{rho_i}`): integral representation on $(s, 1)$,
   nonnegativity, exact $i = 1$ reduction $\rho_1(s) = ((1 - s)^+)^{1 - \alpha_1}$, and sharp bound
   $\rho_i(s) \le (1 - s)^{1 - \alpha_i} < 1$ on $(0, 1)$.
3. **Barrier $\mathcal{E}_1$, estimator $\mathcal{R}_1$, and Corollary 3.4**
   (`\ref{cor:L2boundEE1}`, `\eqref{R1bound}`): proved both in `ENNReal` (`⨆`) and `ℝ` (`sSup`),
   together with both the $\mathcal{E}_1(t)$ and $t^{\alpha_1 - 1}$ front factors.

## Main declarations

- `Papers.«arxiv-2202.13357».hypergeometric_2F1_deriv`,
  `Papers.«arxiv-2202.13357».hypergeometric_2F1_one`
- `Papers.«arxiv-2202.13357».rhoI`, `Papers.«arxiv-2202.13357».rhoI_integral_eq`,
  `Papers.«arxiv-2202.13357».rhoI_nonneg`, `Papers.«arxiv-2202.13357».rhoI_head_eq`,
  `Papers.«arxiv-2202.13357».rhoI_le_rpow`, `Papers.«arxiv-2202.13357».rhoI_lt_one`
- `Papers.«arxiv-2202.13357».EE1`, `Papers.«arxiv-2202.13357».R1`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE1_ennreal_barrier`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE1_ennreal`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE1_barrier`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE1`,
  `Papers.«arxiv-2202.13357».EE1_alpha_one_eq_EE0`,
  `Papers.«arxiv-2202.13357».rhoI_alpha_one_eq_zero`,
  `Papers.«arxiv-2202.13357».R1_alpha_one_eq_R0`,
  `Papers.«arxiv-2202.13357».cor_L2boundEE1_of_alpha_one`

## Source correspondence & formalization notes

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L479–559`): Eq. (3.4)
  (`hypergeometric_2F1_deriv`), Eq. (3.5) (`hypergeometric_2F1_one`), Eq. (3.7)
  (`rhoI`, `rhoI_integral_eq`, `rhoI_nonneg`, `rhoI_le_rpow`, `rhoI_lt_one`, `rhoI_head_eq`),
  Corollary 3.4 / Eq. (3.6) (`EE1`, `R1`, `cor_L2boundEE1_ennreal_barrier`,
  `cor_L2boundEE1_ennreal`, `cor_L2boundEE1_barrier`, `cor_L2boundEE1`), and the $\alpha_1 = 1$
  equivalence note at `L555` (`EE1_alpha_one_eq_EE0`, `rhoI_alpha_one_eq_zero`,
  `R1_alpha_one_eq_R0`, `cor_L2boundEE1_of_alpha_one`).
* Formalization note: In the proof of Corollary 3.4 (`MultitermL1_apostR3.tex:543, 546`), the
  simplified exponent is printed as $(1 - \hat\tau)^{\alpha_i}$, whereas the product $(1 -
  \hat\tau)^{\alpha_1 - \alpha_i} (1 - \hat\tau)^{1 - \alpha_1}$ equals $(1 - \hat\tau)^{1 -
  \alpha_i}$ as stated in Eq. (3.7) (`L509`) and proved in `rhoI_le_rpow`.
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Polynomial Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Nat Topology

section HypergeometricIdentities

private lemma ascPochhammer_eval_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 := ascPochhammer_succ_eval n a
  have h2 := ascPochhammer_eval_succ (S := ℝ) n a
  linarith

private lemma coeff_shift_identity (αᵢ α₁ : ℝ) (hα₁0 : α₁ ≠ 0) (hα₁_all : ∀ k : ℕ, α₁ + k ≠ 0)
    (hβ_all : ∀ k : ℕ, (-(1 - α₁) : ℝ) + k ≠ 0) (n : ℕ) :
    ordinaryHypergeometricCoefficient αᵢ (-(1 - α₁)) α₁ (n + 1) +
      (αᵢ / α₁) * ordinaryHypergeometricCoefficient (αᵢ + 1) α₁ (α₁ + 1) n =
      ordinaryHypergeometricCoefficient αᵢ (-(1 - α₁)) (-(1 - α₁)) (n + 1) := by
  let β : ℝ := 1 - α₁
  have hP_a1 : (ascPochhammer ℝ (n + 1)).eval α₁ ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hα₁_all k (by linear_combination hk)
  have hP_b : (ascPochhammer ℝ (n + 1)).eval (-β) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hβ_all k (by linear_combination hk)
  have hP_a1_n : (ascPochhammer ℝ n).eval α₁ ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hα₁_all k (by linear_combination hk)
  have hP_a11_n : (ascPochhammer ℝ n).eval (α₁ + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hα₁_all (k + 1) (by push_cast; linear_combination hk)
  have hfac_n : ((n !) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hα₁n : α₁ + n ≠ 0 := hα₁_all n
  have h1 : (ascPochhammer ℝ (n + 1)).eval αᵢ = αᵢ * (ascPochhammer ℝ n).eval (αᵢ + 1) :=
    ascPochhammer_eval_succ_left_real n αᵢ
  have h2 : (ascPochhammer ℝ (n + 1)).eval α₁ = α₁ * (ascPochhammer ℝ n).eval (α₁ + 1) :=
    ascPochhammer_eval_succ_left_real n α₁
  have h3 : (ascPochhammer ℝ (n + 1)).eval α₁ = (ascPochhammer ℝ n).eval α₁ * (α₁ + n) :=
    ascPochhammer_succ_eval n α₁
  have h4 : (ascPochhammer ℝ (n + 1)).eval (-β) = (-β) * (ascPochhammer ℝ n).eval α₁ := by
    rw [ascPochhammer_eval_succ_left_real, show -β + 1 = α₁ by dsimp only [β]; ring]
  simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  change (((n : ℝ) + 1) * ((n ! : ℕ) : ℝ))⁻¹ * (ascPochhammer ℝ (n + 1)).eval αᵢ *
      (ascPochhammer ℝ (n + 1)).eval (-β) * ((ascPochhammer ℝ (n + 1)).eval α₁)⁻¹ +
    αᵢ / α₁ * (((n ! : ℕ) : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (αᵢ + 1) *
      (ascPochhammer ℝ n).eval α₁ * ((ascPochhammer ℝ n).eval (α₁ + 1))⁻¹) =
    (((n : ℝ) + 1) * ((n ! : ℕ) : ℝ))⁻¹ * (ascPochhammer ℝ (n + 1)).eval αᵢ *
      (ascPochhammer ℝ (n + 1)).eval (-β) * ((ascPochhammer ℝ (n + 1)).eval (-β))⁻¹
  rw [mul_assoc _ ((ascPochhammer ℝ (n + 1)).eval (-β))
    ((ascPochhammer ℝ (n + 1)).eval (-β))⁻¹, mul_inv_cancel₀ hP_b, mul_one, h1, h4]
  have hsub : (ascPochhammer ℝ n).eval (α₁ + 1) = (ascPochhammer ℝ (n + 1)).eval α₁ / α₁ := by
    rw [h2, mul_div_cancel_left₀ _ hα₁0]
  rw [hsub]
  field_simp [hP_a1, hP_a1_n, hfac_n, hn1, hα₁0, hα₁n]
  have hmul : -β + ((n : ℝ) + 1) = α₁ + n := by dsimp only [β]; ring
  rw [hmul, h3]
  ring

private lemma ordinaryHypergeometric_zero_param (a c s : ℝ) (hs : |s| < 1) :
    ordinaryHypergeometric a 0 c s = 1 := by
  have hsum := hasSum_ordinaryHypergeometric a 0 c (by simpa [Real.norm_eq_abs] using hs)
  have hterm : ∀ n : ℕ, n ≠ 0 → ordinaryHypergeometricCoefficient a 0 c n * s ^ n = 0 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have h0 : (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 := by
      rw [ascPochhammer_eval_succ_left_real, zero_mul]
    simp [ordinaryHypergeometricCoefficient, h0]
  have h1 : HasSum (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a 0 c n * s ^ n) 1 := by
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp [ordinaryHypergeometricCoefficient]
    · simp [hn, hterm n hn]
  exact hsum.unique h1

/-- **Hypergeometric derivative identity** (`\eqref{2F1A}`): for $0 < \alpha_1 < 1$,
$\beta = 1 - \alpha_1$, $\alpha_i \in \mathbb{R}$, and $s \in (0, 1)$,
$$\frac{d}{ds}\Bigl(s^{-\beta}{}_2F_1(\alpha_i, -\beta; \alpha_1; s)\Bigr) =
-\beta\, s^{-\beta - 1}(1 - s)^{-\alpha_i}.$$ -/
theorem hypergeometric_2F1_deriv (αᵢ : ℝ) {α₁ s : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hs : s ∈ Ioo 0 1) :
    HasDerivAt
      (fun u : ℝ ↦ u ^ (-(1 - α₁)) * ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ u)
      (-(1 - α₁) * s ^ (-(1 - α₁) - 1) * (1 - s) ^ (-αᵢ)) s := by
  let β : ℝ := 1 - α₁
  have hα₁_all : ∀ k : ℕ, α₁ + k ≠ 0 := fun k ↦ by positivity
  have hβ_all : ∀ k : ℕ, (-β : ℝ) + k ≠ 0 := fun k ↦ by
    cases k with
    | zero => dsimp only [β]; simp; linarith
    | succ m => dsimp only [β]; push_cast; linarith
  have hs_norm : ‖s‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
  have hs_abs : |s| < 1 := by rw [abs_of_pos hs.1]; exact hs.2
  have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (-β)) (-β * s ^ (-β - 1)) s :=
    (Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')).congr_deriv (by ring)
  have hd_F : HasDerivAt (ordinaryHypergeometric αᵢ (-β) α₁)
      (αᵢ * (-β) / α₁ * ordinaryHypergeometric (αᵢ + 1) (-β + 1) (α₁ + 1) s) s :=
    hasDerivAt_ordinaryHypergeometric αᵢ (-β) hα₁_all hs_norm
  have hprod := hd_pow.mul hd_F
  have hsum1 := hasSum_ordinaryHypergeometric αᵢ (-β) α₁ hs_norm
  have hsum2_raw := (hasSum_ordinaryHypergeometric (αᵢ + 1) α₁ (α₁ + 1) hs_norm).mul_left
    ((αᵢ / α₁) * s)
  have hsum2 : HasSum (fun n : ℕ ↦
      if n = 0 then 0 else (αᵢ / α₁) *
        ordinaryHypergeometricCoefficient (αᵢ + 1) α₁ (α₁ + 1) (n - 1) * s ^ n)
      ((αᵢ / α₁) * s * ordinaryHypergeometric (αᵢ + 1) α₁ (α₁ + 1) s) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, ↓reduceIte, sub_zero, Nat.add_one_ne_zero,
      Nat.add_sub_cancel]
    refine hsum2_raw.congr_fun fun m ↦ ?_
    rw [pow_succ]; ring
  have hsum_add := hsum1.add hsum2
  have hsum_target := hasSum_ordinaryHypergeometric αᵢ (-β) (-β) hs_norm
  have hbracket :
      ordinaryHypergeometric αᵢ (-β) α₁ s +
        (αᵢ / α₁) * s * ordinaryHypergeometric (αᵢ + 1) α₁ (α₁ + 1) s =
      ordinaryHypergeometric αᵢ (-β) (-β) s := by
    refine hsum_add.unique (hsum_target.congr_fun fun n ↦ ?_)
    cases n with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← add_mul]
      exact congrArg (· * s ^ (m + 1))
        (by simpa only [β] using coeff_shift_identity αᵢ α₁ hα₁0.ne' hα₁_all hβ_all m)
  have heuler : ordinaryHypergeometric αᵢ (-β) (-β) s = (1 - s) ^ (-αᵢ) := by
    rw [Real.ordinaryHypergeometric_euler_transform αᵢ (-β) hβ_all hs_abs,
      show (-β) - αᵢ - (-β) = -αᵢ by ring, show (-β) - (-β) = 0 by ring,
      ordinaryHypergeometric_zero_param (-β - αᵢ) (-β) s hs_abs, mul_one]
  refine hprod.congr_deriv ?_
  have hpow_split : s ^ (-β) = s ^ (-β - 1) * s := by
    nth_rw 1 [show -β = (-β - 1) + 1 by ring]
    rw [Real.rpow_add hs.1, Real.rpow_one]
  calc (-β * s ^ (-β - 1)) * ordinaryHypergeometric αᵢ (-β) α₁ s +
        s ^ (-β) * (αᵢ * (-β) / α₁ * ordinaryHypergeometric (αᵢ + 1) (-β + 1) (α₁ + 1) s)
      = (-β * s ^ (-β - 1)) * (ordinaryHypergeometric αᵢ (-β) α₁ s +
          (αᵢ / α₁) * s * ordinaryHypergeometric (αᵢ + 1) α₁ (α₁ + 1) s) := by
        rw [hpow_split, show -β + 1 = α₁ by dsimp only [β]; ring]; ring
    _ = -β * s ^ (-β - 1) * (1 - s) ^ (-αᵢ) := by rw [hbracket, heuler]

/-- **Hypergeometric boundary evaluation at $s = 1$** (`\eqref{2F1B}`): for $0 < \alpha_1$ and
$\alpha_i < 1$ with $\beta = 1 - \alpha_1$,
$${}_2F_1(\alpha_i, -\beta; \alpha_1; 1) =
\frac{\Gamma(\alpha_1)\Gamma(1 - \alpha_i)}{\Gamma(\alpha_1 - \alpha_i)}.$$ -/
theorem hypergeometric_2F1_one (αᵢ : ℝ) {α₁ : ℝ} (hα₁ : 0 < α₁) (hαᵢ : αᵢ < 1) :
    ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ 1 =
      Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ) := by
  rw [ordinaryHypergeometric_eq_tsum]
  simp only [one_pow, smul_eq_mul, mul_one]
  rw [Real.tsum_ordinaryHypergeometricCoefficient (fun k ↦ by positivity) (by linarith),
    show α₁ - -(1 - α₁) = 1 by ring, Real.Gamma_one, mul_one,
    show α₁ - αᵢ - -(1 - α₁) = 1 - αᵢ by ring]

end HypergeometricIdentities

section RhoIAndBounds

/-- Hypergeometric remainder function `\eqref{rho_i}`:
$\rho_i(s) := {}_2F_1(\alpha_i, -(1 - \alpha_1); \alpha_1; s) -
\frac{\Gamma(\alpha_1)\Gamma(1 - \alpha_i)}{\Gamma(\alpha_1 - \alpha_i)} s^{1 - \alpha_1}$ for
$s \in (0, 1)$, and $0$ otherwise. -/
noncomputable def rhoI (αᵢ α₁ s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then
    ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ s -
      (Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ)) * s ^ (1 - α₁)
  else 0

/-- Definitional unfolding of `rhoI`. -/
lemma rhoI_def (αᵢ α₁ : ℝ) :
    rhoI αᵢ α₁ = fun s ↦
      if 0 < s ∧ s < 1 then
        ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ s -
          (Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ)) * s ^ (1 - α₁)
      else 0 := by
  unfold rhoI; rfl

@[simp, grind =] theorem rhoI_apply (αᵢ α₁ s : ℝ) :
    rhoI αᵢ α₁ s =
      if 0 < s ∧ s < 1 then
        ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ s -
          (Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ)) * s ^ (1 - α₁)
      else 0 := by
  unfold rhoI; rfl

/-- Outside $(0, 1)$, `rhoI` vanishes for $s \ge 1$. -/
theorem rhoI_of_one_le (αᵢ α₁ : ℝ) {s : ℝ} (hs : 1 ≤ s) : rhoI αᵢ α₁ s = 0 := by
  simp [rhoI_apply, not_lt_of_ge hs]

/-- Outside $(0, 1)$, `rhoI` vanishes for $s \le 0$. -/
theorem rhoI_of_le_zero (αᵢ α₁ : ℝ) {s : ℝ} (hs : s ≤ 0) : rhoI αᵢ α₁ s = 0 := by
  simp [rhoI_apply, not_lt_of_ge hs]

private lemma continuousOn_ordinaryHypergeometric_unit (αᵢ : ℝ) {α₁ : ℝ} (hα₁ : 0 < α₁)
    (hαᵢ : αᵢ < 1) :
    ContinuousOn (ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁) (Icc (0 : ℝ) 1) := by
  have hsum : Summable (fun n : ℕ ↦ |ordinaryHypergeometricCoefficient αᵢ (-(1 - α₁)) α₁ n|) :=
    Real.summable_ordinaryHypergeometricCoefficient (fun k ↦ by positivity) (by linarith)
  have heq : ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ =
      fun x : ℝ ↦ ∑' n : ℕ, ordinaryHypergeometricCoefficient αᵢ (-(1 - α₁)) α₁ n * x ^ n := by
    ext x; simp [ordinaryHypergeometric_eq_tsum]
  rw [heq]
  refine continuousOn_tsum (fun n ↦ continuousOn_const.mul (continuousOn_pow n)) hsum ?_
  intro n x hx
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)

private lemma integrableOn_rpow_mul_one_sub_rpow_Ioo {a αᵢ s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hαᵢ : αᵢ < 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ a * (1 - u) ^ (-αᵢ)) (Ioo s 1) := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ (-αᵢ)) volume s 1 := by
    simpa [sub_self] using
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -αᵢ) (a := 0)
        (b := 1 - s)).comp_sub_left 1).symm
  have h1_int : IntegrableOn (fun u : ℝ ↦ (1 - u) ^ (-αᵢ)) (Ioo s 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs1.le).mp h1
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ a) (Icc s 1) :=
    ContinuousOn.rpow_const continuousOn_id fun u hu ↦ Or.inl (hs0.trans_le hu.1).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ a * (1 - u) ^ (-αᵢ))
      (volume.restrict (Ioo s 1)) :=
    ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      h1_int.aestronglyMeasurable
  refine (h1_int.const_mul M).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)]
  have hbd := hM u (Ioo_subset_Icc_self hu)
  rw [Real.norm_eq_abs] at hbd
  exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)

/-- **Exact integral representation of `rhoI`** (`MultitermL1_apostR3.tex:539`): for
$0 < \alpha_1 < 1$, $\alpha_i < 1$, $\beta = 1 - \alpha_1$, and $s \in (0, 1)$,
$$\beta \int_s^1 \hat s^{-\beta - 1}(1 - \hat s)^{-\alpha_i}\,d\hat s =
s^{-\beta}\,\rho_i(s).$$ -/
theorem rhoI_integral_eq {αᵢ α₁ s : ℝ} (hαᵢ : αᵢ < 1) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hs : s ∈ Ioo 0 1) :
    (1 - α₁) * ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-αᵢ) =
      s ^ (-(1 - α₁)) * rhoI αᵢ α₁ s := by
  let β : ℝ := 1 - α₁
  let G : ℝ → ℝ := fun u ↦ u ^ (-β) * ordinaryHypergeometric αᵢ (-β) α₁ u
  let F : ℝ → ℝ := fun u ↦ β * (u ^ (-β - 1) * (1 - u) ^ (-αᵢ))
  have hF_int : IntegrableOn F (Ioo s 1) :=
    (integrableOn_rpow_mul_one_sub_rpow_Ioo hs.1 hs.2 hαᵢ).const_mul β
  have hF_ii : IntervalIntegrable F volume s 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2.le).mpr hF_int
  have hderiv : ∀ u ∈ Ioo s 1, HasDerivAt (fun r ↦ -G r) (F u) u := fun u hu ↦ by
    have hu_mem : u ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hu.1, hu.2⟩
    exact ((hypergeometric_2F1_deriv αᵢ hα₁0 hα₁1 hu_mem).neg).congr_deriv (by
      dsimp only [F, β]; ring)
  have hcont_F_unit : ContinuousOn (ordinaryHypergeometric αᵢ (-β) α₁) (Icc (0 : ℝ) 1) :=
    continuousOn_ordinaryHypergeometric_unit αᵢ hα₁0 hαᵢ
  have hs_mem : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hs_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[>] s := mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)) self_mem_nhdsWithin)
    fun r ⟨hr1, hr0⟩ ↦ ⟨(hs.1.trans hr0).le, hr1.le⟩
  have ha : Tendsto (fun r ↦ -G r) (𝓝[>] s) (𝓝 (-G s)) := by
    have hp : ContinuousAt (fun u : ℝ ↦ u ^ (-β)) s :=
      Real.continuousAt_rpow_const s (-β) (Or.inl hs.1.ne')
    exact ((hp.continuousWithinAt.mul
      ((hcont_F_unit s hs_mem).mono_of_mem_nhdsWithin hs_nhds)).neg).tendsto
  have hb_nhds : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := mem_of_superset
    (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin)
    fun r ⟨hr0, hr1⟩ ↦ ⟨hr0.le, hr1.le⟩
  have hb : Tendsto (fun r ↦ -G r) (𝓝[<] (1 : ℝ))
      (𝓝 (-(Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ)))) := by
    have hp : ContinuousAt (fun u : ℝ ↦ u ^ (-β)) 1 :=
      Real.continuousAt_rpow_const 1 (-β) (Or.inl one_ne_zero)
    have h1 : G 1 = Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ) := by
      dsimp only [G, β]
      rw [Real.one_rpow, one_mul, hypergeometric_2F1_one αᵢ hα₁0 hαᵢ]
    rw [← h1]
    exact ((hp.continuousWithinAt.mul
      ((hcont_F_unit 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
        hb_nhds)).neg).tendsto
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hs.2 hderiv hF_ii ha hb
  rw [intervalIntegral.integral_of_le hs.2.le, integral_Ioc_eq_integral_Ioo] at hftc
  have hF_eq : ∫ u in Ioo s 1, F u =
      (1 - α₁) * ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-αᵢ) := by
    simp only [F, β, ← integral_const_mul]
  rw [hF_eq] at hftc
  rw [hftc, rhoI_apply]
  simp only [hs.1, hs.2, and_self, ↓reduceIte]
  have hpow : s ^ (-(1 - α₁)) * s ^ (1 - α₁) = 1 := by
    rw [← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero]
  dsimp only [G, β]
  calc -(Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ)) -
        -(s ^ (-(1 - α₁)) * ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ s)
      = s ^ (-(1 - α₁)) * ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ s -
          (Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ)) *
            (s ^ (-(1 - α₁)) * s ^ (1 - α₁)) := by rw [hpow]; ring
    _ = s ^ (-(1 - α₁)) * (ordinaryHypergeometric αᵢ (-(1 - α₁)) α₁ s -
          Real.Gamma α₁ * Real.Gamma (1 - αᵢ) / Real.Gamma (α₁ - αᵢ) * s ^ (1 - α₁)) := by ring

/-- Pointwise nonnegativity of `rhoI` for $0 < \alpha_1 < 1$ and $\alpha_i < 1$. -/
theorem rhoI_nonneg {αᵢ α₁ : ℝ} (hαᵢ : αᵢ < 1) (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (s : ℝ) :
    0 ≤ rhoI αᵢ α₁ s := by
  by_cases hs : 0 < s ∧ s < 1
  · have hint : 0 ≤ (1 - α₁) * ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-αᵢ) := by
      refine mul_nonneg (sub_nonneg.mpr hα₁1.le)
        (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_)
      exact mul_nonneg (Real.rpow_nonneg (hs.1.trans hu.1).le _)
        (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
    rw [rhoI_integral_eq hαᵢ hα₁0 hα₁1 hs] at hint
    exact nonneg_of_mul_nonneg_right hint (Real.rpow_pos_of_pos hs.1 _)
  · simp [rhoI_apply, hs]

/-- Exact $i = 1$ reduction (`MultitermL1_apostR3.tex:557–559`): for $0 < \alpha_1 < 1$ and
$s > 0$, $\rho_1(s) = ((1 - s)^+)^{1 - \alpha_1}$. -/
theorem rhoI_head_eq {α₁ s : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hs0 : 0 < s) :
    rhoI α₁ α₁ s = posPart (fun r ↦ 1 - r) s ^ (1 - α₁) := by
  by_cases hs1 : s < 1
  · have hpos : 0 < 1 - s := sub_pos.mpr hs1
    simp only [rhoI_apply, hs0, hs1, and_self, ↓reduceIte, posPart_apply,
      max_eq_right hpos.le, sub_self, Real.Gamma_zero, div_zero, zero_mul, sub_zero]
    have hα₁_all : ∀ k : ℕ, α₁ + k ≠ 0 := fun k ↦ by positivity
    rw [Real.ordinaryHypergeometric_euler_transform α₁ (-(1 - α₁)) hα₁_all
      (by rw [abs_of_pos hs0]; exact hs1), show α₁ - α₁ - -(1 - α₁) = 1 - α₁ by ring,
      show α₁ - α₁ = 0 by ring]
    have hsum0 : ordinaryHypergeometric 0 (α₁ - -(1 - α₁)) α₁ s = 1 := by
      rw [ordinaryHypergeometric_eq_tsum]
      dsimp only
      rw [tsum_eq_single 0]
      · simp
      · intro n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
        have h0 : (ascPochhammer ℝ (m + 1)).eval (0 : ℝ) = 0 := by
          rw [ascPochhammer_eval_succ_left_real, zero_mul]
        simp [h0]
    rw [hsum0, mul_one]
  · have hle : 1 - s ≤ 0 := sub_nonpos.mpr (not_lt.mp hs1)
    rw [rhoI_of_one_le α₁ α₁ (not_lt.mp hs1), posPart_apply, max_eq_left hle,
      Real.zero_rpow (sub_ne_zero.mpr hα₁1.ne')]

/-- Exact integral of the $i = 1$ kernel factor on $(s, 1)$. -/
private lemma integral_head_rho_kernel {α₁ s : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1)
    (hs : s ∈ Ioo 0 1) :
    (1 - α₁) * ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-α₁) =
      s ^ (-(1 - α₁)) * (1 - s) ^ (1 - α₁) := by
  have h1 := rhoI_integral_eq hα₁1 hα₁0 hα₁1 hs
  rw [rhoI_head_eq hα₁0 hα₁1 hs.1, posPart_apply, max_eq_right (sub_pos.mpr hs.2).le] at h1
  exact h1

/-- **Sharp hypergeometric bound on $\rho_i$** (`\eqref{rho_i}`): for $0 < \alpha_1 < 1$,
$\alpha_i \le \alpha_1$, and $s \in (0, 1)$,
$$\rho_i(s) \le (1 - s)^{1 - \alpha_i}.$$ -/
theorem rhoI_le_rpow {αᵢ α₁ s : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα_le : αᵢ ≤ α₁)
    (hs : s ∈ Ioo 0 1) :
    rhoI αᵢ α₁ s ≤ (1 - s) ^ (1 - αᵢ) := by
  have hαᵢ1 : αᵢ < 1 := hα_le.trans_lt hα₁1
  have hβ : 0 < 1 - α₁ := sub_pos.mpr hα₁1
  have hint_i : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-αᵢ)) (Ioo s 1) :=
    integrableOn_rpow_mul_one_sub_rpow_Ioo hs.1 hs.2 hαᵢ1
  have hint_1 : IntegrableOn (fun u : ℝ ↦ u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-α₁)) (Ioo s 1) :=
    integrableOn_rpow_mul_one_sub_rpow_Ioo hs.1 hs.2 hα₁1
  have hmono : ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-αᵢ) ≤
      (1 - s) ^ (α₁ - αᵢ) * ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-α₁) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_i (hint_1.const_mul _) measurableSet_Ioo fun u hu ↦ ?_
    have hu_pos : 0 < u := hs.1.trans hu.1
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have h1u_le : 1 - u ≤ 1 - s := sub_le_sub_left hu.1.le 1
    have hpow_le : (1 - u) ^ (α₁ - αᵢ) ≤ (1 - s) ^ (α₁ - αᵢ) :=
      Real.rpow_le_rpow h1u.le h1u_le (sub_nonneg.mpr hα_le)
    have hsplit : (1 - u) ^ (-αᵢ) = (1 - u) ^ (α₁ - αᵢ) * (1 - u) ^ (-α₁) := by
      rw [← Real.rpow_add h1u, show α₁ - αᵢ + -α₁ = -αᵢ by ring]
    rw [hsplit]
    calc u ^ (-(1 - α₁) - 1) * ((1 - u) ^ (α₁ - αᵢ) * (1 - u) ^ (-α₁))
        = (1 - u) ^ (α₁ - αᵢ) * (u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-α₁)) := by ring
      _ ≤ (1 - s) ^ (α₁ - αᵢ) * (u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-α₁)) :=
          mul_le_mul_of_nonneg_right hpow_le
            (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (Real.rpow_nonneg h1u.le _))
  have hmul : (1 - α₁) * ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-αᵢ) ≤
      (1 - s) ^ (α₁ - αᵢ) * ((1 - α₁) *
        ∫ u in Ioo s 1, u ^ (-(1 - α₁) - 1) * (1 - u) ^ (-α₁)) := by
    nlinarith [mul_le_mul_of_nonneg_left hmono hβ.le]
  rw [rhoI_integral_eq hαᵢ1 hα₁0 hα₁1 hs, integral_head_rho_kernel hα₁0 hα₁1 hs] at hmul
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  have hrhs : (1 - s) ^ (α₁ - αᵢ) * (s ^ (-(1 - α₁)) * (1 - s) ^ (1 - α₁)) =
      s ^ (-(1 - α₁)) * (1 - s) ^ (1 - αᵢ) := by
    rw [mul_left_comm, ← Real.rpow_add h1s, show α₁ - αᵢ + (1 - α₁) = 1 - αᵢ by ring]
  rw [hrhs] at hmul
  exact le_of_mul_le_mul_left hmul (Real.rpow_pos_of_pos hs.1 _)

/-- Strict unit bound $\rho_i(s) < 1$ (`\eqref{rho_i}`) for $0 < \alpha_1 < 1$,
$\alpha_i \le \alpha_1$, and $s \in (0, 1)$. -/
theorem rhoI_lt_one {αᵢ α₁ s : ℝ} (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hα_le : αᵢ ≤ α₁)
    (hs : s ∈ Ioo 0 1) :
    rhoI αᵢ α₁ s < 1 := by
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs.2
  have h1s_lt : 1 - s < 1 := by linarith [hs.1]
  have hpow_lt : (1 - s) ^ (1 - αᵢ) < 1 :=
    Real.rpow_lt_one h1s_pos.le h1s_lt (sub_pos.mpr (hα_le.trans_lt hα₁1))
  exact (rhoI_le_rpow hα₁0 hα₁1 hα_le hs).trans_lt hpow_lt

end RhoIAndBounds

section BarrierEE1AndR1

/-- Second barrier function `\eqref{R1bound}`:
$\mathcal{E}_1(t) := (\max\{\tau, t\})^{\alpha_1 - 1}$ for $t > 0$, and $\mathcal{E}_1(0) := 0$. -/
@[expose] noncomputable def EE1 (τ α₁ t : ℝ) : ℝ :=
  if 0 < t then (max τ t) ^ (α₁ - 1) else 0

lemma EE1_def (τ α₁ : ℝ) : EE1 τ α₁ = fun t ↦ if 0 < t then (max τ t) ^ (α₁ - 1) else 0 := rfl

@[simp, grind =] theorem EE1_apply (τ α₁ t : ℝ) :
    EE1 τ α₁ t = if 0 < t then (max τ t) ^ (α₁ - 1) else 0 := rfl

@[grind =] theorem EE1_zero (τ α₁ : ℝ) : EE1 τ α₁ 0 = 0 := by simp

/-- Pointwise nonnegativity of `EE1`. -/
theorem EE1_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (α₁ t : ℝ) : 0 ≤ EE1 τ α₁ t := by
  rw [EE1_apply]
  split_ifs with ht
  · exact Real.rpow_nonneg (le_max_of_le_left hτ) _
  · exact le_rfl

/-- Dominance $\mathcal{E}_1(t) \le t^{\alpha_1 - 1}$ for $\alpha_1 \le 1$, $\tau > 0$, $t > 0$. -/
theorem EE1_le_rpow {τ α₁ t : ℝ} (hα₁ : α₁ ≤ 1) (ht : 0 < t) :
    EE1 τ α₁ t ≤ t ^ (α₁ - 1) := by
  simp only [EE1_apply, ht, ↓reduceIte]
  exact Real.rpow_le_rpow_of_nonpos ht (le_max_right τ t) (sub_nonpos.mpr hα₁)

/-- On $(0, \tau]$, `EE1 τ α₁` coincides with $\tau^{\alpha_1 - 1} \cdot \mathcal{E}_0$. -/
theorem EE1_eq_const_of_le {τ α₁ t : ℝ} (ht0 : 0 < t) (htτ : t ≤ τ) :
    EE1 τ α₁ t = τ ^ (α₁ - 1) := by
  simp only [EE1_apply, ht0, ↓reduceIte, max_eq_left htτ]

/-- `EE1 τ α₁` satisfies `TimeLimZeroLipOn T α₁` whenever $0 < \tau$. -/
theorem EE1_timeLimZeroLipOn {τ : ℝ} (hτ : 0 < τ) (T α₁ : ℝ) :
    TimeLimZeroLipOn T α₁ (EE1 τ α₁) := by
  let β : ℝ := 1 - α₁
  have heq : EqOn (EE1 τ α₁) (fun s ↦ (max τ s) ^ (-β)) (Ioi 0) := fun s hs ↦ by
    simp [EE1_apply, mem_Ioi.mp hs, β]
  have hmax_pos : ∀ s : ℝ, 0 < max τ s := fun s ↦ lt_max_of_lt_left hτ
  have hcont_pos : Continuous (fun s : ℝ ↦ (max τ s) ^ (-β)) :=
    (continuous_const.max continuous_id).rpow_const fun s ↦ Or.inl (hmax_pos s).ne'
  have hlim : Tendsto (EE1 τ α₁) (𝓝[>] 0) (𝓝 (τ ^ (-β))) := by
    have hc : Tendsto (fun s : ℝ ↦ (max τ s) ^ (-β)) (𝓝[>] 0) (𝓝 (τ ^ (-β))) := by
      simpa [max_eq_left hτ.le] using
        (hcont_pos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    exact hc.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ (heq hs).symm)
  have hLip : ∀ ε r : ℝ, 0 < ε → ε < r → r ≤ T →
      ∃ K : ℝ≥0, LipschitzOnWith K (EE1 τ α₁) (Icc ε r) := fun ε r hε _ _ ↦ by
    have hcd1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ s ^ (-β)) (Icc τ (max τ r)) := fun s hs ↦
      (Real.contDiffAt_rpow_const_of_ne (hτ.trans_le hs.1).ne').contDiffWithinAt
    obtain ⟨K, hK⟩ := hcd1.exists_lipschitzOnWith one_ne_zero (convex_Icc τ (max τ r))
      isCompact_Icc
    refine ⟨K, fun x hx y hy ↦ ?_⟩
    have hx' : x ∈ Ioi (0 : ℝ) := hε.trans_le hx.1
    have hy' : y ∈ Ioi (0 : ℝ) := hε.trans_le hy.1
    rw [heq hx', heq hy']
    have hmx : max τ x ∈ Icc τ (max τ r) :=
      ⟨le_max_left _ _, max_le (le_max_left _ _) (hx.2.trans (le_max_right _ _))⟩
    have hmy : max τ y ∈ Icc τ (max τ r) :=
      ⟨le_max_left _ _, max_le (le_max_left _ _) (hy.2.trans (le_max_right _ _))⟩
    have hdist_max : edist (max τ x) (max τ y) ≤ edist x y := by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total τ x with htx | hxt <;> rcases le_total τ y with hty | hyt
      · simp [max_eq_right htx, max_eq_right hty]
      · rw [max_eq_right htx, max_eq_left hyt, abs_of_nonneg (sub_nonneg.mpr htx),
          abs_of_nonneg (sub_nonneg.mpr (hyt.trans htx))]; linarith
      · rw [max_eq_left hxt, max_eq_right hty, abs_of_nonpos (sub_nonpos.mpr hty),
          abs_of_nonpos (sub_nonpos.mpr (hxt.trans hty))]; linarith
      · simp [max_eq_left hxt, max_eq_left hyt]
    exact (hK hmx hmy).trans (mul_le_mul_of_nonneg_left hdist_max bot_le)
  rw [timeLimZeroLipOn_iff]
  refine ⟨⟨τ ^ (-β), hlim⟩, hLip, fun hα1 ↦ ?_⟩
  subst hα1
  have h1 : ∀ s ∈ Ioi (0 : ℝ), EE1 τ 1 s = 1 := fun s hs ↦ by
    simp [EE1_apply, mem_Ioi.mp hs]
  refine ⟨0, hasLeftContWeakDerivOn_iff.mpr ⟨fun ε r hε _ _ ↦ ?_,
    fun _ _ ↦ continuousWithinAt_const⟩⟩
  exact (TauCeti.hasWeakLineDerivOn_const (1 : ℝ)).congr_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun s hs ↦ (h1 s (hε.trans hs.1)).symm))

private lemma tailEE1_lipschitzOnWith {α₁ τ ε r t : ℝ} (hτ : 0 < τ)
    (hε : 0 < ε) (hεr : ε < r) (hrt : r ≤ t) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun s : ℝ ↦ if s ≤ τ then 0 else τ ^ (-(1 - α₁)) - s ^ (-(1 - α₁))) (Icc ε r) := by
  let β : ℝ := 1 - α₁
  let g : ℝ → ℝ := fun s ↦ if s ≤ τ then 0 else τ ^ (-β) - s ^ (-β)
  obtain ⟨K, hK⟩ := (timeLimZeroLipOn_iff.mp (EE1_timeLimZeroLipOn hτ t α₁)).2.1 ε r hε hεr hrt
  refine ⟨K, fun x hx y hy ↦ ?_⟩
  have hval : ∀ z : ℝ, 0 < z → g z = τ ^ (-β) - EE1 τ α₁ z := fun z hz0 ↦ by
    dsimp only [g, β]
    rw [EE1_apply]
    simp only [hz0, ↓reduceIte, show α₁ - 1 = -β by dsimp only [β]; ring]
    split_ifs with hzτ
    · rw [max_eq_left hzτ, sub_self]
    · rw [max_eq_right (not_le.mp hzτ).le]
  change edist (g x) (g y) ≤ ↑K * edist x y
  rw [hval x (hε.trans_le hx.1), hval y (hε.trans_le hy.1), edist_dist, Real.dist_eq,
    show (τ ^ (-β) - EE1 τ α₁ x) - (τ ^ (-β) - EE1 τ α₁ y) = -(EE1 τ α₁ x - EE1 τ α₁ y) by ring,
    abs_neg, ← Real.dist_eq, ← edist_dist]
  exact hK hx hy

private lemma marchaudCaputoZeroDeriv_tail_EE1 {αᵢ α₁ τ t : ℝ} (hαᵢ0 : 0 < αᵢ) (hαᵢ1 : αᵢ < 1)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hτ0 : 0 < τ) (hτt : τ < t) :
    let β : ℝ := 1 - α₁
    let g : ℝ → ℝ := fun s ↦ if s ≤ τ then 0 else τ ^ (-β) - s ^ (-β)
    marchaudCaputoZeroDeriv αᵢ g t =
      (Real.Gamma (1 - αᵢ))⁻¹ * (τ ^ (-β) * t ^ (-αᵢ) * rhoI αᵢ α₁ (τ / t)) := by
  intro β g
  have hβ : 0 < β := sub_pos.mpr hα₁1
  have hg0 : g 0 = 0 := by simp [g, hτ0.le]
  have hgt : g t = τ ^ (-β) - t ^ (-β) := by simp [g, not_le_of_gt hτt]
  have hg_cont_t : ContinuousOn g (Icc 0 t) := by
    have hc : Continuous (fun s : ℝ ↦ if s ≤ τ then (0 : ℝ) else τ ^ (-β) - s ^ (-β)) := by
      refine continuous_if_le continuous_id continuous_const continuousOn_const
        (ContinuousOn.sub continuousOn_const (ContinuousOn.rpow_const continuousOn_id fun s hs ↦
          Or.inl (lt_of_lt_of_le hτ0 hs).ne')) ?_
      intro s hs; subst hs; simp
    exact hc.continuousOn
  obtain ⟨K, hK⟩ := tailEE1_lipschitzOnWith (α₁ := α₁) hτ0 (half_pos (hτ0.trans hτt))
    (half_lt_self (hτ0.trans hτt)) le_rfl
  have hmc_int : MarchaudCaputoZeroIntegrable αᵢ g t :=
    marchaudCaputoZeroIntegrable_of_continuousOn_of_lipschitzOnWith hαᵢ0 hαᵢ1 (hτ0.trans hτt)
      hg_cont_t hK
  have hfull_int : IntegrableOn (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s)) (Ioo 0 t) := by
    simpa [smul_eq_mul] using hmc_int
  have hleft_int : IntegrableOn (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s)) (Ioo 0 τ) :=
    hfull_int.mono_set (Ioo_subset_Ioo_right hτt.le)
  have hright_int : IntegrableOn (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s)) (Ioo τ t) :=
    hfull_int.mono_set (Ioo_subset_Ioo_left hτ0.le)
  have hsplit : (∫ s in Ioo 0 t, αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s)) =
      (∫ s in Ioo 0 τ, αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s)) +
        ∫ s in Ioo τ t, αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s) := by
    rw [← Ioo_union_Ico_eq_Ioo hτ0 hτt.le] at hfull_int ⊢
    rw [setIntegral_union
      (disjoint_left.mpr fun s (h1 : s ∈ Ioo 0 τ) (h2 : s ∈ Ico τ t) ↦ not_lt_of_ge h2.1 h1.2)
      measurableSet_Ico hleft_int (hfull_int.mono_set subset_union_right)]
    congr 1
    rw [IntegrableOn] at *
    exact setIntegral_congr_set Ioo_ae_eq_Ico.symm
  have hleft_val : ∫ s in Ioo 0 τ, αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s) =
      g t * ((t - τ) ^ (-αᵢ) - t ^ (-αᵢ)) := by
    have heq : EqOn (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s))
        (fun s ↦ g t * (αᵢ * (t - s) ^ (-αᵢ - 1))) (Ioo 0 τ) := fun s hs ↦ by
      simp only [g, hs.2.le, ↓reduceIte, sub_zero]; ring
    rw [setIntegral_congr_fun measurableSet_Ioo heq, integral_const_mul]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ0.le]
    have hderiv : ∀ s ∈ uIcc 0 τ,
        HasDerivAt (fun x ↦ (t - x) ^ (-αᵢ)) (αᵢ * (t - s) ^ (-αᵢ - 1)) s := by
      intro s hs
      rw [uIcc_of_le hτ0.le] at hs
      refine (((hasDerivAt_id' s).const_sub t).rpow_const (p := -αᵢ)
        (Or.inl (sub_ne_zero.mpr (hs.2.trans_lt hτt).ne'))).congr_deriv (by ring)
    have hf'_int : IntervalIntegrable (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1)) volume 0 τ :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hτ0.le]
        exact continuousOn_const.mul (ContinuousOn.rpow_const
          (continuousOn_const.sub continuousOn_id)
          fun s hs ↦ Or.inl (sub_ne_zero.mpr (hs.2.trans_lt hτt).ne')))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hf'_int
    simpa [sub_zero] using hftc
  have hright_val : ∫ s in Ioo τ t, αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s) =
      -g t * (t - τ) ^ (-αᵢ) +
        β * ∫ s in Ioo τ t, s ^ (-β - 1) * (t - s) ^ (-αᵢ) := by
    have hbeta_int : IntegrableOn (fun r : ℝ ↦ β * r ^ (-β - 1) * (t - r) ^ (-αᵢ)) (Ioo τ t) := by
      have hsub : IntervalIntegrable (fun r : ℝ ↦ (t - r) ^ (-αᵢ)) volume τ t := by
        simpa [sub_self] using
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -αᵢ) (a := 0)
            (b := t - τ)).comp_sub_left t).symm
      have hsub_int : IntegrableOn (fun r : ℝ ↦ (t - r) ^ (-αᵢ)) (Ioo τ t) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hτt.le).mp hsub
      have hcont : ContinuousOn (fun r : ℝ ↦ β * r ^ (-β - 1)) (Icc τ t) :=
        continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun r hr ↦ Or.inl (hτ0.trans_le hr.1).ne')
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      have hmeas : AEStronglyMeasurable (fun r : ℝ ↦ β * r ^ (-β - 1) * (t - r) ^ (-αᵢ))
          (volume.restrict (Ioo τ t)) :=
        ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
          hsub_int.aestronglyMeasurable
      refine (hsub_int.const_mul M).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)]
      have hbd := hM r (Ioo_subset_Icc_self hr)
      rw [Real.norm_eq_abs] at hbd
      exact mul_le_mul_of_nonneg_right hbd (Real.rpow_nonneg (sub_pos.mpr hr.2).le _)
    have hright_eq : EqOn (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s))
        (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - (τ ^ (-β) - s ^ (-β)))) (Ioo τ t) :=
      fun s hs ↦ by simp only [g, not_le_of_gt hs.1, ↓reduceIte]
    rw [setIntegral_congr_fun measurableSet_Ioo hright_eq]
    have hderiv : ∀ s ∈ Ioo τ t,
        HasDerivAt (fun x ↦ (t - x) ^ (-αᵢ) * (g t - (τ ^ (-β) - x ^ (-β))))
          (αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - (τ ^ (-β) - s ^ (-β))) -
            β * s ^ (-β - 1) * (t - s) ^ (-αᵢ)) s := fun s hs ↦ by
      have hu : HasDerivAt (fun x : ℝ ↦ (t - x) ^ (-αᵢ)) (αᵢ * (t - s) ^ (-αᵢ - 1)) s :=
        (((hasDerivAt_id' s).const_sub t).rpow_const (p := -αᵢ)
          (Or.inl (sub_ne_zero.mpr hs.2.ne'))).congr_deriv (by ring)
      have hv : HasDerivAt (fun x : ℝ ↦ g t - (τ ^ (-β) - x ^ (-β)))
          (-β * s ^ (-β - 1)) s := by
        have hx : HasDerivAt (fun x : ℝ ↦ x ^ (-β)) (-β * s ^ (-β - 1)) s :=
          Real.hasDerivAt_rpow_const (Or.inl (hτ0.trans hs.1).ne')
        exact ((hx.const_sub (τ ^ (-β))).const_sub (g t)).congr_deriv (by ring)
      convert hu.mul hv using 1
      ring
    have hprod_int : IntegrableOn
        (fun s ↦ αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - (τ ^ (-β) - s ^ (-β))) -
          β * s ^ (-β - 1) * (t - s) ^ (-αᵢ)) (Ioo τ t) :=
      (hright_int.congr_fun hright_eq measurableSet_Ioo).sub hbeta_int
    have ha : Tendsto (fun x : ℝ ↦ (t - x) ^ (-αᵢ) * (g t - (τ ^ (-β) - x ^ (-β))))
        (𝓝[>] τ) (𝓝 ((t - τ) ^ (-αᵢ) * g t)) := by
      have hc1 : ContinuousAt (fun x : ℝ ↦ (t - x) ^ (-αᵢ)) τ :=
        (Real.continuousAt_rpow_const (t - τ) (-αᵢ) (Or.inl (sub_pos.mpr hτt).ne')).comp
          (continuousAt_const.sub continuousAt_id)
      have hc2 : ContinuousAt (fun x : ℝ ↦ g t - (τ ^ (-β) - x ^ (-β))) τ :=
        continuousAt_const.sub (continuousAt_const.sub
          (Real.continuousAt_rpow_const τ (-β) (Or.inl hτ0.ne')))
      have hprod : ContinuousAt
          (fun x : ℝ ↦ (t - x) ^ (-αᵢ) * (g t - (τ ^ (-β) - x ^ (-β)))) τ := hc1.mul hc2
      simpa [sub_self, sub_zero] using hprod.tendsto.mono_left nhdsWithin_le_nhds
    have hb : Tendsto (fun x : ℝ ↦ (t - x) ^ (-αᵢ) * (g t - (τ ^ (-β) - x ^ (-β))))
        (𝓝[<] t) (𝓝 0) := by
      have hev : ∀ᶠ x in 𝓝[<] t,
          |(t - x) ^ (-αᵢ) * (g t - (τ ^ (-β) - x ^ (-β)))| ≤ (K : ℝ) * (t - x) ^ (1 - αᵢ) := by
        filter_upwards [Ioo_mem_nhdsLT (max_lt (half_lt_self (hτ0.trans hτt)) hτt)] with x hx
        have hxt : x < t := hx.2
        have hxτ : τ < x := (le_max_right _ _).trans_lt hx.1
        have hx_half : t / 2 ≤ x := (le_max_left _ _).trans hx.1.le
        have htx_pos : 0 < t - x := sub_pos.mpr hxt
        have hd := hK.dist_le_mul t (⟨by linarith [hτ0.trans hτt], le_rfl⟩)
          x (⟨hx_half, hxt.le⟩)
        have hgx : g x = τ ^ (-β) - x ^ (-β) := by simp [g, not_le_of_gt hxτ]
        rw [Real.dist_eq, Real.dist_eq, abs_of_pos htx_pos] at hd
        change |g t - g x| ≤ (K : ℝ) * (t - x) at hd
        rw [hgt, hgx] at hd
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos htx_pos _), hgt]
        calc (t - x) ^ (-αᵢ) * |(τ ^ (-β) - t ^ (-β)) - (τ ^ (-β) - x ^ (-β))|
            ≤ (t - x) ^ (-αᵢ) * ((K : ℝ) * (t - x)) :=
              mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg htx_pos.le _)
          _ = (K : ℝ) * (t - x) ^ (1 - αᵢ) := by
              nth_rw 2 [← Real.rpow_one (t - x)]
              rw [mul_left_comm, ← Real.rpow_add htx_pos, show -αᵢ + 1 = 1 - αᵢ by ring]
      have hlim0 : Tendsto (fun x : ℝ ↦ (K : ℝ) * (t - x) ^ (1 - αᵢ)) (𝓝[<] t) (𝓝 0) := by
        have hsub : Tendsto (fun x : ℝ ↦ t - x) (𝓝[<] t) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
          · simpa [sub_self] using (tendsto_const_nhds (x := t)).sub
              ((tendsto_id : Tendsto id (𝓝 t) (𝓝 t)).mono_left nhdsWithin_le_nhds)
          · filter_upwards [self_mem_nhdsWithin] with x hx; exact sub_pos.mpr hx
        have hc : ContinuousAt (fun u : ℝ ↦ u ^ (1 - αᵢ)) 0 :=
          Real.continuousAt_rpow_const 0 (1 - αᵢ) (Or.inr (sub_pos.mpr hαᵢ1).le)
        have hpow : Tendsto (fun u : ℝ ↦ u ^ (1 - αᵢ)) (𝓝[>] 0) (𝓝 0) := by
          simpa [Real.zero_rpow (sub_pos.mpr hαᵢ1).ne'] using
            hc.tendsto.mono_left nhdsWithin_le_nhds
        simpa using (hpow.comp hsub).const_mul (K : ℝ)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim0 (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hτt hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hτt.le).mpr hprod_int) ha hb
    rw [intervalIntegral.integral_of_le hτt.le, integral_Ioc_eq_integral_Ioo,
      integral_sub (hright_int.congr_fun hright_eq measurableSet_Ioo) hbeta_int,
      zero_sub] at hftc
    have hbeta_eq : (∫ a in Ioo τ t, β * a ^ (-β - 1) * (t - a) ^ (-αᵢ)) =
        β * ∫ a in Ioo τ t, a ^ (-β - 1) * (t - a) ^ (-αᵢ) := by
      simp_rw [mul_assoc]; exact integral_const_mul _ _
    rw [hbeta_eq] at hftc
    linarith [hftc]
  have hcomb : t ^ (-αᵢ) * (g t - g 0) +
      ∫ s in Ioo 0 t, αᵢ * (t - s) ^ (-αᵢ - 1) * (g t - g s) =
      β * ∫ s in Ioo τ t, s ^ (-β - 1) * (t - s) ^ (-αᵢ) := by
    rw [hg0, sub_zero, hsplit, hleft_val, hright_val]
    ring
  have hrescale : ∫ s in Ioo τ t, s ^ (-β - 1) * (t - s) ^ (-αᵢ) =
      t ^ (-β - αᵢ) * ∫ u in Ioo (τ / t) 1, u ^ (-β - 1) * (1 - u) ^ (-αᵢ) := by
    have ht_pos : 0 < t := hτ0.trans hτt
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hτt.le,
      ← intervalIntegral.integral_of_le ((div_le_one ht_pos).mpr hτt.le)]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun s ↦ s ^ (-β - 1) * (t - s) ^ (-αᵢ)) ht_pos.ne' (a := τ / t) (b := 1)
    rw [mul_div_cancel₀ _ ht_pos.ne', mul_one, smul_eq_mul] at hcomp
    have hinner : ∫ x in (τ / t)..1, (t * x) ^ (-β - 1) * (t - t * x) ^ (-αᵢ) =
        t ^ (-β - 1 - αᵢ) * ∫ x in (τ / t)..1, x ^ (-β - 1) * (1 - x) ^ (-αᵢ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le ((div_le_one ht_pos).mpr hτt.le)] at hx
      have hx_nn : 0 ≤ x := (div_pos hτ0 ht_pos).le.trans hx.1
      have h1x_nn : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
      rw [Real.mul_rpow ht_pos.le hx_nn, show t - t * x = t * (1 - x) by ring,
        Real.mul_rpow ht_pos.le h1x_nn, show (-β - 1 - αᵢ) = (-β - 1) + (-αᵢ) by ring,
        Real.rpow_add ht_pos]
      ring
    have h1 : ∫ s in τ..t, s ^ (-β - 1) * (t - s) ^ (-αᵢ) =
        t * ∫ x in (τ / t)..1, (t * x) ^ (-β - 1) * (t - t * x) ^ (-αᵢ) := by
      rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
    calc ∫ s in τ..t, s ^ (-β - 1) * (t - s) ^ (-αᵢ)
        = t * ∫ x in (τ / t)..1, (t * x) ^ (-β - 1) * (t - t * x) ^ (-αᵢ) := h1
      _ = t * (t ^ (-β - 1 - αᵢ) * ∫ x in (τ / t)..1, x ^ (-β - 1) * (1 - x) ^ (-αᵢ)) := by
          rw [hinner]
      _ = t ^ (-β - αᵢ) * ∫ x in (τ / t)..1, x ^ (-β - 1) * (1 - x) ^ (-αᵢ) := by
          rw [← mul_assoc]; congr 1
          nth_rw 1 [← Real.rpow_one t]
          rw [← Real.rpow_add ht_pos, show 1 + (-β - 1 - αᵢ) = -β - αᵢ by ring]
  rw [marchaudCaputoZeroDeriv_def, smul_eq_mul, smul_eq_mul]
  simp only [smul_eq_mul]
  rw [hcomb, hrescale]
  have hrho := rhoI_integral_eq hαᵢ1 hα₁0 hα₁1
    ⟨div_pos hτ0 (hτ0.trans hτt), (div_lt_one (hτ0.trans hτt)).mpr hτt⟩
  dsimp only [β] at hrho ⊢
  congr 1
  have ht_pos : 0 < t := hτ0.trans hτt
  have ht_ne : t ^ (1 - α₁) ≠ 0 := (Real.rpow_pos_of_pos ht_pos _).ne'
  rw [mul_left_comm, hrho, Real.div_rpow hτ0.le ht_pos.le, Real.rpow_neg hτ0.le,
    Real.rpow_neg ht_pos.le, div_eq_mul_inv, inv_inv,
    show -(1 - α₁) - αᵢ = -(1 - α₁) + -αᵢ by ring, Real.rpow_add ht_pos,
    Real.rpow_neg ht_pos.le]
  field_simp [ht_ne]

/-- Exact Caputo fractional derivative of `EE1 τ α₁` (`MultitermL1_apostR3.tex:524–533`):
for $0 < \alpha_i < 1$, $0 < \alpha_1 < 1$, $\tau > 0$, and $t > 0$,
$$D_t^{\alpha_i} \mathcal{E}_1(t) =
\tau^{-(1 - \alpha_1)}\,\frac{t^{-\alpha_i}}{\Gamma(1 - \alpha_i)}\,
\bigl[1 - \rho_i(\tau / t)\bigr].$$ -/
theorem timeFracDeriv_EE1 {αᵢ α₁ τ t : ℝ} (hαᵢ0 : 0 < αᵢ) (hαᵢ1 : αᵢ < 1)
    (hα₁0 : 0 < α₁) (hα₁1 : α₁ < 1) (hτ : 0 < τ) (ht : 0 < t) :
    timeFracDeriv αᵢ (EE1 τ α₁) t =
      τ ^ (-(1 - α₁)) * (t ^ (-αᵢ) / Real.Gamma (1 - αᵢ)) * (1 - rhoI αᵢ α₁ (τ / t)) := by
  let β : ℝ := 1 - α₁
  rw [timeFracDeriv_of_ne_one hαᵢ1.ne]
  rcases le_or_gt t τ with htτ | hτt
  · have heq : EqOn (EE1 τ α₁) (τ ^ (-β) • EE0) (Ioo 0 t) := fun s hs ↦ by
      simp [EE1_apply, EE0_apply, hs.1, max_eq_left (hs.2.le.trans htτ), β]
    have hm := marchaudCaputoZeroDeriv_congr (α := αᵢ) (t := t)
      (by simp)
      (by simp [EE1_apply, EE0_apply, ht, max_eq_left htτ, β]) heq
    rw [hm, marchaudCaputoZeroDeriv_smul, EE0_def,
      marchaudCaputoZeroDeriv_indicator_Ioi_const hαᵢ1 ht (1 : ℝ), smul_eq_mul, smul_eq_mul,
      mul_one, rhoI_of_one_le αᵢ α₁ ((one_le_div ht).mpr htτ), sub_zero, mul_one]
  · let g : ℝ → ℝ := fun s ↦ if s ≤ τ then 0 else τ ^ (-β) - s ^ (-β)
    have hEE_eq : EqOn (EE1 τ α₁) (τ ^ (-β) • EE0 - g) (Ioo 0 t) := fun s hs ↦ by
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g]
      simp only [EE1_apply, hs.1, ↓reduceIte, EE0_apply, mul_one,
        show α₁ - 1 = -β by dsimp only [β]; ring]
      split_ifs with hsτ
      · rw [max_eq_left hsτ, sub_zero]
      · rw [max_eq_right (not_le.mp hsτ).le]; ring
    have hEE0_eq : EE1 τ α₁ 0 = (τ ^ (-β) • EE0 - g) 0 := by
      simp [g, hτ.le]
    have hEEt_eq : EE1 τ α₁ t = (τ ^ (-β) • EE0 - g) t := by
      dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g]
      simp only [EE1_apply, ht, ↓reduceIte, EE0_apply, mul_one, max_eq_right hτt.le,
        not_le_of_gt hτt, show α₁ - 1 = -β by dsimp only [β]; ring]
      ring
    have hg_cont : ContinuousOn g (Icc 0 t) := by
      have hc : Continuous (fun s : ℝ ↦ if s ≤ τ then (0 : ℝ) else τ ^ (-β) - s ^ (-β)) := by
        refine continuous_if_le continuous_id continuous_const continuousOn_const
          (ContinuousOn.sub continuousOn_const (ContinuousOn.rpow_const continuousOn_id
            fun s hs ↦ Or.inl (lt_of_lt_of_le hτ hs).ne')) ?_
        intro s hs; subst hs; simp
      exact hc.continuousOn
    have hg_int : MarchaudCaputoZeroIntegrable αᵢ g t :=
      let ⟨K, hK⟩ := tailEE1_lipschitzOnWith (α₁ := α₁) hτ (half_pos ht) (half_lt_self ht) le_rfl
      marchaudCaputoZeroIntegrable_of_continuousOn_of_lipschitzOnWith hαᵢ0 hαᵢ1 ht hg_cont hK
    have hE0_int : MarchaudCaputoZeroIntegrable αᵢ (τ ^ (-β) • EE0) t := by
      rw [marchaudCaputoZeroIntegrable_iff]
      refine IntegrableOn.congr_fun integrableOn_zero (fun s hs ↦ ?_) measurableSet_Ioo
      simp [EE0_apply, ht, hs.1]
    rw [marchaudCaputoZeroDeriv_congr hEE0_eq hEEt_eq hEE_eq,
      marchaudCaputoZeroDeriv_sub hE0_int hg_int, marchaudCaputoZeroDeriv_smul,
      EE0_def, marchaudCaputoZeroDeriv_indicator_Ioi_const hαᵢ1 ht (1 : ℝ),
      marchaudCaputoZeroDeriv_tail_EE1 hαᵢ0 hαᵢ1 hα₁0 hα₁1 hτ hτt]
    simp only [smul_eq_mul, mul_one, β]
    ring

/-- Second a posteriori estimator weight function `\eqref{R1bound}`:
$\mathcal{R}_1(t) := \lambda \mathcal{E}_1(t) + \tau^{-(1 - \alpha_1)}
\sum_{i=1}^{\ell} \frac{q_i(t) t^{-\alpha_i}}{\Gamma(1 - \alpha_i)}
\bigl[1 - \rho_i(\tau / t)\bigr]$. -/
noncomputable def R1 {n : ℕ} (α : Fin (n + 1) → ℝ) (q : Fin (n + 1) → ℝ → ℝ)
    (lam τ t : ℝ) : ℝ :=
  lam * EE1 τ (α 0) t +
    τ ^ (-(1 - α 0)) * ∑ i : Fin (n + 1),
      (q i t * t ^ (-α i) / Real.Gamma (1 - α i)) * (1 - rhoI (α i) (α 0) (τ / t))

lemma R1_def {n : ℕ} (α : Fin (n + 1) → ℝ) (q : Fin (n + 1) → ℝ → ℝ) (lam τ : ℝ) :
    R1 α q lam τ = fun t ↦
      lam * EE1 τ (α 0) t +
        τ ^ (-(1 - α 0)) * ∑ i : Fin (n + 1),
          (q i t * t ^ (-α i) / Real.Gamma (1 - α i)) * (1 - rhoI (α i) (α 0) (τ / t)) := by
  unfold R1; rfl

@[simp, grind =] theorem R1_apply {n : ℕ} (α : Fin (n + 1) → ℝ) (q : Fin (n + 1) → ℝ → ℝ)
    (lam τ t : ℝ) :
    R1 α q lam τ t =
      lam * EE1 τ (α 0) t +
        τ ^ (-(1 - α 0)) * ∑ i : Fin (n + 1),
          (q i t * t ^ (-α i) / Real.Gamma (1 - α i)) * (1 - rhoI (α i) (α 0) (τ / t)) := by
  unfold R1; rfl

/-- Pointwise nonnegativity of `R1` on $(0, T]$ when $\alpha_1 < 1$, $\lambda \ge 0$, $q_i \ge 0$,
and $\tau > 0$. -/
theorem R1_nonneg {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    0 ≤ R1 α q lam τ t := by
  rw [R1_apply]
  refine add_nonneg (mul_nonneg hlam (EE1_nonneg hτ.le _ _))
    (mul_nonneg (Real.rpow_nonneg hτ.le _) (Finset.sum_nonneg fun i _ ↦ ?_))
  have hαi_le : α i ≤ α 0 := hα_anti.antitone (Fin.zero_le i)
  have hαi_lt : α i < 1 := hαi_le.trans_lt hα0
  have hrho_le : rhoI (α i) (α 0) (τ / t) ≤ 1 := by
    by_cases hmem : 0 < τ / t ∧ τ / t < 1
    · exact (rhoI_lt_one (hα_pos 0) hα0 hαi_le hmem).le
    · simp only [rhoI_apply, hmem, ite_false]; norm_num
  exact mul_nonneg
    (div_nonneg (mul_nonneg (hq_nn i t ht) (Real.rpow_nonneg ht.1.le _))
      (Real.Gamma_pos_of_pos (sub_pos.mpr hαi_lt)).le)
    (sub_nonneg.mpr hrho_le)

/-- Exact operator evaluation $(D_t^{\bar\alpha} + \lambda)\mathcal{E}_1(t) = \mathcal{R}_1(t)$
for $\alpha_1 < 1$, $\tau > 0$, and $t > 0$. -/
theorem multitermCaputoDeriv_EE1 {n : ℕ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    (q : Fin (n + 1) → ℝ → ℝ) (lam τ : ℝ) {t : ℝ} (hτ : 0 < τ) (ht : 0 < t) :
    multitermCaputoDeriv α q (EE1 τ (α 0)) t + lam * EE1 τ (α 0) t = R1 α q lam τ t := by
  rw [multitermCaputoDeriv_apply, R1_apply, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hαi_lt : α i < 1 := (hα_anti.antitone (Fin.zero_le i)).trans_lt hα0
  rw [timeFracDeriv_EE1 (hα_pos i) hαi_lt (hα_pos 0) hα0 hτ ht, smul_eq_mul]
  ring

/-- **`ENNReal` form of Corollary 3.4 with $\mathcal{E}_1(t)$ front factor**
(`\ref{cor:L2boundEE1}`, L505): for $\alpha_1 < 1$, $\tau > 0$, and every $t \in (0, T]$,
$$\|(u_h - u)(\cdot, t)\|_{L_2(\Omega)} \le \mathcal{E}_1(t) \sup_{0 < s \le t}
\frac{\|R_h(\cdot, s)\|_{L_2(\Omega)}}{\mathcal{R}_1(s)}$$
in $[0, \infty]$. -/
theorem cor_L2boundEE1_ennreal_barrier {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) :
    ENNReal.ofReal ‖(uh - u) t‖ ≤ ENNReal.ofReal (EE1 τ (α 0) t) *
      ⨆ s ∈ Ioc 0 t,
        ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R1 α q lam τ s) := by
  let κ : ℝ≥0∞ := ⨆ s ∈ Ioc 0 t, ENNReal.ofReal ‖pdeResidual α q uh
    (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ / ENNReal.ofReal (R1 α q lam τ s)
  have hEE1_pos : 0 < EE1 τ (α 0) t := by
    simp only [EE1_apply, ht.1, ↓reduceIte]
    exact Real.rpow_pos_of_pos (lt_max_of_lt_left hτ) _
  by_cases hκ_top : κ = ⊤
  · change ENNReal.ofReal ‖(uh - u) t‖ ≤ ENNReal.ofReal (EE1 τ (α 0) t) * κ
    rw [hκ_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hEE1_pos).ne']
    exact le_top
  · let κℝ : ℝ := κ.toReal
    let EE : ℝ → ℝ := fun s ↦ κℝ * EE1 τ (α 0) s
    have hEE_base := EE1_timeLimZeroLipOn hτ t (α 0)
    obtain ⟨L1, hL1⟩ := (timeLimZeroLipOn_iff.mp hEE_base).1
    have hEE_lim : ∃ L_EE ≥ 0, Tendsto EE (𝓝[>] 0) (𝓝 L_EE) := by
      have hL1_eq : L1 = τ ^ (α 0 - 1) := by
        have hconst : Tendsto (EE1 τ (α 0)) (𝓝[>] 0) (𝓝 (τ ^ (α 0 - 1))) :=
          (tendsto_const_nhds (x := τ ^ (α 0 - 1))).congr'
            (eventuallyEq_of_mem (Ioc_mem_nhdsGT hτ) fun s hs ↦
              (EE1_eq_const_of_le hs.1 hs.2).symm)
        exact tendsto_nhds_unique hL1 hconst
      rw [hL1_eq] at hL1
      exact ⟨κℝ * τ ^ (α 0 - 1), mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg hτ.le _),
        hL1.const_mul κℝ⟩
    have hEE_reg : TimeLimZeroLipOn t (α 0) EE := by
      have h1 := timeLimZeroLipOn_iff.mp hEE_base
      rw [timeLimZeroLipOn_iff]
      refine ⟨⟨κℝ * L1, hL1.const_mul κℝ⟩,
        fun ε r hε hεr hr ↦ let ⟨K, hK⟩ := h1.2.1 ε r hε hεr hr; ⟨‖κℝ‖₊ * K, fun x hx y hy ↦ by
          dsimp only [EE]
          calc edist (κℝ * EE1 τ (α 0) x) (κℝ * EE1 τ (α 0) y)
              = (‖κℝ‖₊ : ℝ≥0∞) * edist (EE1 τ (α 0) x) (EE1 τ (α 0) y) := by
                simpa only [smul_eq_mul, ENNReal.smul_def] using
                  edist_smul₀ κℝ (EE1 τ (α 0) x) (EE1 τ (α 0) y)
            _ ≤ (‖κℝ‖₊ : ℝ≥0∞) * (↑K * edist x y) :=
                mul_le_mul_of_nonneg_left (hK hx hy) bot_le
            _ = ↑(‖κℝ‖₊ * K) * edist x y := by rw [ENNReal.coe_mul, mul_assoc]⟩,
        fun hα1 ↦ absurd hα1 hα0.ne⟩
    have hEE_res : ∀ s ∈ Ioc 0 t, ‖pdeResidual α q uh
        (fun r ↦ if hr : r ∈ Ioc 0 t then L (uhDom r ⟨hr.1, hr.2.trans ht.2⟩) else 0) f s‖ ≤
        multitermCaputoDeriv α q EE s + lam * EE s := fun s hs ↦ by
      have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hif : (if hr : s ∈ Ioc 0 t then L (uhDom s ⟨hr.1, hr.2.trans ht.2⟩) else 0) =
          if hr : s ∈ Ioc 0 T then L (uhDom s hr) else 0 := by
        rw [dite_eq_left_of_eq_true (eq_true hs), dite_eq_left_of_eq_true (eq_true hsT)]
      have hcongr : pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 t then L (uhDom r ⟨hr.1, hr.2.trans ht.2⟩) else 0) f s =
          pdeResidual α q uh (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s := by
        rw [pdeResidual_apply, pdeResidual_apply, hif]
      rw [hcongr]
      have hle_κ : ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R1 α q lam τ s) ≤ κ :=
        le_iSup₂ (f := fun s _ ↦ ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R1 α q lam τ s)) s hs
      have hmul_enn : ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ ≤
          κ * ENNReal.ofReal (R1 α q lam τ s) :=
        (ENNReal.div_le_iff_le_mul (Or.inr hκ_top) (Or.inl ENNReal.ofReal_ne_top)).mp hle_κ
      have hR1_nn : 0 ≤ R1 α q lam τ s :=
        R1_nonneg hα_anti hα_pos hα0 hq_nn hlam hτ hsT
      have hmul_real : ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ ≤
          κℝ * R1 α q lam τ s := by
        have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top hκ_top ENNReal.ofReal_ne_top) hmul_enn
        rwa [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hR1_nn] at h1
      have hEE_op : multitermCaputoDeriv α q EE s + lam * EE s = κℝ * R1 α q lam τ s := by
        have hm : EE = κℝ • EE1 τ (α 0) := by ext r; simp [EE]
        rw [hm, multitermCaputoDeriv_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm lam κℝ, ← mul_add,
          multitermCaputoDeriv_EE1 hα_anti hα_pos hα0 q lam τ hτ hs.1]
      exact hEE_op ▸ hmul_real
    have hbound := the_L2_of_timeLimZeroLipOn (T := t) hα_anti hα_pos hα0.le
      (fun i s hs ↦ hq_nn i s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hq_sum s ⟨hs.1, hs.2.trans ht.2⟩) L hlam hL_coercive
      (hu.mono ht.2) (huh.mono ht.2) hinit (fun s hs ↦ uDom s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ uhDom s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hu_eq s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ huh_eq s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hpde s ⟨hs.1, hs.2.trans ht.2⟩) hEE_reg (by simp [EE]) hEE_lim
      hEE_res t ⟨ht.1.le, le_rfl⟩
    have hbound' : ‖(uh - u) t‖ ≤ EE1 τ (α 0) t * κℝ := by
      dsimp only [EE] at hbound; linarith
    refine (ENNReal.ofReal_le_ofReal hbound').trans ?_
    rw [ENNReal.ofReal_mul (EE1_nonneg hτ.le _ _), ENNReal.ofReal_toReal hκ_top]

/-- **`ENNReal` form of Corollary 3.4** (`\ref{cor:L2boundEE1}`, `\eqref{R1bound}`): for
$\alpha_1 < 1$, $\tau > 0$, and every $t \in (0, T]$,
$$\|(u_h - u)(\cdot, t)\|_{L_2(\Omega)} \le t^{\alpha_1 - 1} \sup_{0 < s \le t}
\frac{\|R_h(\cdot, s)\|_{L_2(\Omega)}}{\mathcal{R}_1(s)}$$
in $[0, \infty]$. -/
theorem cor_L2boundEE1_ennreal {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) :
    ENNReal.ofReal ‖(uh - u) t‖ ≤ ENNReal.ofReal (t ^ (α 0 - 1)) *
      ⨆ s ∈ Ioc 0 t,
        ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R1 α q lam τ s) := by
  have h1 := cor_L2boundEE1_ennreal_barrier hα_anti hα_pos hα0 hq_nn hq_sum L hlam hL_coercive
    hu huh hinit uDom uhDom hu_eq huh_eq hpde hτ ht
  exact h1.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (EE1_le_rpow hα0.le ht.1)) bot_le)

/-- **Real `sSup` form of Corollary 3.4 with $\mathcal{E}_1(t)$ front factor**
(`\ref{cor:L2boundEE1}`, L505). -/
theorem cor_L2boundEE1_barrier {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) (hR1_pos : ∀ s ∈ Ioc 0 t, 0 < R1 α q lam τ s)
    (hbdd : BddAbove ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R1 α q lam τ s) '' Ioc 0 t)) :
    ‖(uh - u) t‖ ≤ EE1 τ (α 0) t * sSup ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R1 α q lam τ s) '' Ioc 0 t) := by
  let M : ℝ := sSup ((fun s ↦ ‖pdeResidual α q uh
    (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ / R1 α q lam τ s) '' Ioc 0 t)
  have hM_nn : 0 ≤ M :=
    (div_nonneg (norm_nonneg _) (hR1_pos t ⟨ht.1, le_rfl⟩).le).trans
      (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  have henn := cor_L2boundEE1_ennreal_barrier hα_anti hα_pos hα0 hq_nn hq_sum L hlam hL_coercive
    hu huh hinit uDom uhDom hu_eq huh_eq hpde hτ ht
  have hsup_le : (⨆ s ∈ Ioc 0 t, ENNReal.ofReal ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      ENNReal.ofReal (R1 α q lam τ s)) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun s hs ↦ ?_
    rw [← ENNReal.ofReal_div_of_pos (hR1_pos s hs)]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨s, hs, rfl⟩)
  have hprod : ENNReal.ofReal ‖(uh - u) t‖ ≤ ENNReal.ofReal (EE1 τ (α 0) t * M) := by
    rw [ENNReal.ofReal_mul (EE1_nonneg hτ.le _ _)]
    exact henn.trans (mul_le_mul_of_nonneg_left hsup_le bot_le)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (EE1_nonneg hτ.le _ _) hM_nn)).mp hprod

/-- **Real `sSup` form of Corollary 3.4** (`\ref{cor:L2boundEE1}`, `\eqref{R1bound}`): when
$\alpha_1 < 1$, $\tau > 0$, $\mathcal{R}_1(s) > 0$ on $(0, t]$, and the ratio is bounded above,
$$\|(u_h - u)(\cdot, t)\|_{L_2(\Omega)} \le t^{\alpha_1 - 1} \sup_{s \in (0, t]}
\frac{\|R_h(\cdot, s)\|_{L_2(\Omega)}}{\mathcal{R}_1(s)}.$$ -/
theorem cor_L2boundEE1 {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 < 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {τ t : ℝ} (hτ : 0 < τ) (ht : t ∈ Ioc 0 T) (hR1_pos : ∀ s ∈ Ioc 0 t, 0 < R1 α q lam τ s)
    (hbdd : BddAbove ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R1 α q lam τ s) '' Ioc 0 t)) :
    ‖(uh - u) t‖ ≤ t ^ (α 0 - 1) * sSup ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R1 α q lam τ s) '' Ioc 0 t) := by
  have h1 := cor_L2boundEE1_barrier hα_anti hα_pos hα0 hq_nn hq_sum L hlam hL_coercive
    hu huh hinit uDom uhDom hu_eq huh_eq hpde hτ ht hR1_pos hbdd
  have hM_nn : 0 ≤ sSup ((fun s ↦ ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
      R1 α q lam τ s) '' Ioc 0 t) :=
    (div_nonneg (norm_nonneg _) (hR1_pos t ⟨ht.1, le_rfl⟩).le).trans
      (le_csSup hbdd ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩)
  exact h1.trans (mul_le_mul_of_nonneg_right (EE1_le_rpow hα0.le ht.1) hM_nn)

/-- When $\alpha_1 = 1$, $\mathcal{E}_1(t)$ reduces to $\mathcal{E}_0(t)$ (`L548`). -/
theorem EE1_alpha_one_eq_EE0 (τ t : ℝ) : EE1 τ 1 t = EE0 t := by
  simp [EE1_apply, EE0_apply]

/-- When $\alpha_1 = 1$ and $\alpha_i < 1$, $\rho_i(s)$ vanishes identically (`L548`). -/
theorem rhoI_alpha_one_eq_zero {αᵢ : ℝ} (hαᵢ : αᵢ < 1) (s : ℝ) : rhoI αᵢ 1 s = 0 := by
  by_cases hs : 0 < s ∧ s < 1
  · have hG : Real.Gamma (1 - αᵢ) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hαᵢ)).ne'
    have habs : |s| < 1 := abs_lt.mpr ⟨by linarith [hs.1], hs.2⟩
    simp only [rhoI_apply, hs, and_self, ↓reduceIte, sub_self, neg_zero, Real.Gamma_one, one_mul,
      Real.rpow_zero, mul_one]
    rw [ordinaryHypergeometric_zero_param αᵢ 1 s habs, div_self hG, sub_self]
  · simp only [rhoI_apply, hs, ite_false]

/-- When $\alpha_1 = 1$, the estimator $\mathcal{R}_1(t)$ coincides with $\mathcal{R}_0(t)$
on $(0, \infty)$ (`MultitermL1_apostR3.tex:555`). -/
theorem R1_alpha_one_eq_R0 {n : ℕ} {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α)
    (hα0 : α 0 = 1) (q : Fin (n + 1) → ℝ → ℝ) (lam τ : ℝ) {t : ℝ} (ht : 0 < t) :
    R1 α q lam τ t = R0 α q lam t := by
  rw [R1_apply, R0_of_eq_one hα_anti hα0, hα0, EE1_alpha_one_eq_EE0, EE0_apply]
  simp only [ht, ↓reduceIte, mul_one, sub_self, neg_zero, Real.rpow_zero, one_mul]
  rw [Fin.sum_univ_succ]
  simp only [hα0, sub_self, Real.Gamma_zero, div_zero, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hαi : α i.succ < 1 := hα0 ▸ hα_anti (Fin.succ_pos i)
  rw [rhoI_alpha_one_eq_zero hαi, sub_zero, mul_one]

/-- When $\alpha_1 = 1$, Corollary 3.4 reduces verbatim to Corollary 3.3
(`MultitermL1_apostR3.tex:555`). -/
theorem cor_L2boundEE1_of_alpha_one {n d : ℕ} {T : ℝ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα0 : α 0 = 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    (L : TauCeti.W1p0 volume Ω 2 →ₗ.[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {lam : ℝ} (hlam : 0 ≤ lam) (hL_coercive : ∀ r : L.domain,
      lam * ‖TauCeti.W1p0.valueL r.1‖ ^ 2 ≤ ⟪L r, TauCeti.W1p0.valueL r.1⟫_ℝ)
    {u uh f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hu : TimeContLipOn T (α 0) u) (huh : TimeContLipOn T (α 0) uh) (hinit : uh 0 = u 0)
    (uDom uhDom : ∀ t ∈ Ioc 0 T, L.domain)
    (hu_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uDom t ht).1 = u t)
    (huh_eq : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), TauCeti.W1p0.valueL (uhDom t ht).1 = uh t)
    (hpde : ∀ (t : ℝ) (ht : t ∈ Ioc 0 T), multitermCaputoDeriv α q u t + L (uDom t ht) = f t)
    {τ t : ℝ} (ht : t ∈ Ioc 0 T) :
    ENNReal.ofReal ‖(uh - u) t‖ ≤ ENNReal.ofReal (t ^ (α 0 - 1)) *
      ⨆ s ∈ Ioc 0 t,
        ENNReal.ofReal ‖pdeResidual α q uh
          (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R1 α q lam τ s) := by
  have h0 := cor_L2boundEE0_ennreal hα_anti hα_pos hα0.le hq_nn hq_sum L hlam hL_coercive
    hu huh hinit uDom uhDom hu_eq huh_eq hpde ht
  have hsup : (⨆ s ∈ Ioc 0 t, ENNReal.ofReal ‖pdeResidual α q uh
      (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
        ENNReal.ofReal (R1 α q lam τ s)) =
      ⨆ s ∈ Ioc 0 t, ENNReal.ofReal ‖pdeResidual α q uh
        (fun r ↦ if hr : r ∈ Ioc 0 T then L (uhDom r hr) else 0) f s‖ /
          ENNReal.ofReal (R0 α q lam s) := by
    refine iSup_congr fun s ↦ iSup_congr fun hs ↦ ?_
    rw [R1_alpha_one_eq_R0 hα_anti hα0 q lam τ hs.1]
  rw [hα0, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hsup]
  exact h0

end BarrierEE1AndR1

end Papers.arxiv_2202_13357
