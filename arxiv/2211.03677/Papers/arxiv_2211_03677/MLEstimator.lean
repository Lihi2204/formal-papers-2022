module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Wu, "Impedance Variation Detection
   at MISO Receivers", arXiv:2211.03677 (v1), https://arxiv.org/abs/2211.03677v1, DOI:
   https://doi.org/10.1109/LCOMM.2022.3208875. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03677.AppendixPDF
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.Compact

/-!
# MISO Impedance Variation Detection: Maximum-Likelihood Estimators

This module formalizes Section III-A (`\label{eq_theta}`–`\label{eq_mle_iid}`) and the
single-group gradient sign analysis (Section III-A.2) of Shaohan Wu, *"Impedance Variation
Detection at MISO Receivers"* (`arXiv:2211.03677v1`). Multiple-root and Algorithm 1 binary-search
results are formalized in `Papers.arxiv_2211_03677.BinarySearch`.

## Main declarations

- `Papers.arxiv_2211_03677.log_obsPdfSufficientStat_eq_singleGroupLLF`,
  `Papers.arxiv_2211_03677.log_obsPdfVec_eq_singleGroupLLF`,
  `Papers.arxiv_2211_03677.singleGroupLLF_continuousOn`,
  `Papers.arxiv_2211_03677.exists_isSingleGroupMLE`: single-group log-likelihood equivalence
  $\mathcal{L}(\theta; \mathbf{s}) = \ln p(\mathbf{y}; \theta)$ and unconditional existence of
  a global maximizer $\hat{\theta}_{\mathrm{ML}} \in [0, \infty)$.
- `Papers.arxiv_2211_03677.hasDerivAt_singleGroupLLF`,
  `Papers.arxiv_2211_03677.deriv_singleGroupLLF`,
  `Papers.arxiv_2211_03677.deriv_singleGroupLLF_ne_llfGrad`,
  `Papers.arxiv_2211_03677.llfGrad_continuousOn`,
  `Papers.arxiv_2211_03677.llfGrad_eq_zero_of_isSingleGroupMLE_of_pos`: exact derivative
  $N \cdot \nabla \mathcal{L}(\theta)$, documentation of the omitted factor $N$ in (18),
  continuity of $\nabla \mathcal{L}$ on $[0, \infty)$, and Fermat's necessary condition.
- `Papers.arxiv_2211_03677.isSingleGroupMLE_mleIid`,
  `Papers.arxiv_2211_03677.singleGroupLLF_eq_at_mleIid_iff`,
  `Papers.arxiv_2211_03677.isSingleGroupMLE_iff_eq_mleIid`: global optimality and uniqueness
  of $\hat{\theta}_{\mathrm{ML,iid}} = \max(\bar{s} - \sigma_n^2, 0)$.
- `Papers.arxiv_2211_03677.llfGrad_zero_pos_iff`,
  `Papers.arxiv_2211_03677.llfGrad_isotropic_sign`,
  `Papers.arxiv_2211_03677.llfGrad_neg_of_large`,
  `Papers.arxiv_2211_03677.llfGrad_zero_neg_counterexample`: gradient sign characterizations
  and counterexample to unconditional positivity of $\nabla \mathcal{L}(0)$.

## Source correspondence

- `\label{eq_theta}`–`\label{eq_grad_hess}` (`MISOdet_v10_11_7_2022.tex:365-390`):
  `log_obsPdfSufficientStat_eq_singleGroupLLF`, `log_obsPdfVec_eq_singleGroupLLF`,
  `exists_isSingleGroupMLE`, `hasDerivAt_singleGroupLLF`, `deriv_singleGroupLLF`,
  `deriv_singleGroupLLF_ne_llfGrad`, `llfGrad_eq_zero_of_isSingleGroupMLE_of_pos`.
- `\label{eq_mle_iid}` (`MISOdet_v10_11_7_2022.tex:399-403`): `isSingleGroupMLE_mleIid`,
  `singleGroupLLF_eq_at_mleIid_iff`, `isSingleGroupMLE_iff_eq_mleIid`.
- Section III-A.2 gradient sign (`MISOdet_v10_11_7_2022.tex:407-409`):
  `llfGrad_zero_pos_iff`, `llfGrad_isotropic_sign`, `llfGrad_neg_of_large`,
  `llfGrad_zero_neg_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for the omitted positive factor $N > 1$ in (18) and
the Section III-A.2 sign and multiple-root claims.
-/

public section

namespace Papers.arxiv_2211_03677

open Matrix Complex
open scoped Matrix ComplexConjugate ComplexOrder

/-! ### Section III-A: Single-Group Log-Likelihood, Existence, and Gradient -/

section SingleGroupLLF

variable {N L : ℕ}

/-- When $\lambda_k \theta + \sigma_n^2 > 0$ for all $k$, $\ln p(\mathbf{s}; \theta)$ equals
`singleGroupLLF (singleGroupLLFConst N L) N lam s σ_n_sq θ`. -/
theorem log_obsPdfSufficientStat_eq_singleGroupLLF (N : ℕ) (s lam : Fin L → ℝ)
    (σ_n_sq θ : ℝ) (hβ : ∀ k : Fin L, 0 < lam k * θ + σ_n_sq) :
    Real.log (obsPdfSufficientStat N s lam θ σ_n_sq) =
      singleGroupLLF (singleGroupLLFConst N L) N lam s σ_n_sq θ := by
  rw [obsPdfSufficientStat_def]
  simp_rw [eigenCovScale_apply]
  rw [singleGroupLLF_def, singleGroupLLFConst_def]
  have hpi_pos : 0 < Real.pi ^ (-((N * L : ℕ) : ℤ)) :=
    zpow_pos Real.pi_pos _
  have hprod_pos : 0 < ∏ k : Fin L, (lam k * θ + σ_n_sq) ^ (-(N : ℤ)) :=
    Finset.prod_pos fun k _ ↦ zpow_pos (hβ k) _
  have hexp_pos : 0 < Real.exp (-(N : ℝ) * ∑ k : Fin L, s k / (lam k * θ + σ_n_sq)) :=
    Real.exp_pos _
  rw [Real.log_mul (ne_of_gt (mul_pos hpi_pos hprod_pos)) (ne_of_gt hexp_pos),
    Real.log_mul (ne_of_gt hpi_pos) (ne_of_gt hprod_pos),
    Real.log_zpow, Real.log_exp, Real.log_prod (fun k _ ↦ ne_of_gt (zpow_pos (hβ k) _))]
  have hsum_log :
      (∑ k : Fin L, Real.log ((lam k * θ + σ_n_sq) ^ (-(N : ℤ)))) =
        -(N : ℝ) * ∑ k : Fin L, Real.log (lam k * θ + σ_n_sq) := by
    simp_rw [Real.log_zpow, Int.cast_neg, Int.cast_natCast, ← Finset.mul_sum]
  rw [hsum_log]
  simp only [Int.cast_neg, Int.cast_natCast, Finset.sum_add_distrib]
  ring

/-- Under a unitary eigendecomposition $\mathbf{C} = \mathbf{Q}\mathbf{\Lambda}\mathbf{Q}^H$ with
$\lambda_k \theta + \sigma_n^2 > 0$ and $N \neq 0$, $\ln p(\mathbf{y}; \theta)$ equals
`singleGroupLLF (singleGroupLLFConst N L) N lam (decorrelatedSampleCov Q Y) σ_n_sq θ`. -/
theorem log_obsPdfVec_eq_singleGroupLLF {C Q : Matrix (Fin L) (Fin L) ℂ} {lam : Fin L → ℝ}
    (hC : IsUnitaryEigenDecomp C Q lam) (Y : Matrix (Fin N) (Fin L) ℂ)
    (σ_n_sq θ : ℝ) (hN : N ≠ 0) (hβ : ∀ k : Fin L, 0 < lam k * θ + σ_n_sq) :
    Real.log (obsPdfVec Y C θ σ_n_sq) =
      singleGroupLLF (singleGroupLLFConst N L) N lam (decorrelatedSampleCov Q Y) σ_n_sq θ := by
  rw [obsPdfVec_eq_obsPdfSufficientStat hC Y θ σ_n_sq hN
      (fun k ↦ by rw [eigenCovScale_apply]; exact ne_of_gt (hβ k)),
    log_obsPdfSufficientStat_eq_singleGroupLLF N (decorrelatedSampleCov Q Y) lam σ_n_sq θ hβ]

/-- Changing the additive constant $c$ does not alter the set of maximum-likelihood estimators. -/
theorem isSingleGroupMLE_iff_of_const (c₁ c₂ : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    (σ_n_sq θ_hat : ℝ) :
    IsSingleGroupMLE c₁ N lam s σ_n_sq θ_hat ↔ IsSingleGroupMLE c₂ N lam s σ_n_sq θ_hat := by
  simp only [isSingleGroupMLE_iff, singleGroupLLF_def]
  constructor <;>
  · rintro ⟨h0, hmax⟩
    refine ⟨h0, fun θ hθ ↦ ?_⟩
    have h := hmax θ hθ
    linarith

private noncomputable def llfHess (lam s : Fin L → ℝ) (σ_n_sq θ : ℝ) : ℝ :=
  ∑ k : Fin L,
    (lam k ^ 2 / (lam k * θ + σ_n_sq) ^ 2 - 2 * s k * lam k ^ 2 / (lam k * θ + σ_n_sq) ^ 3)

private lemma hasDerivAt_shifted_linear (lam_k σ_n_sq θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ lam_k * x + σ_n_sq) lam_k θ := by
  simpa using (hasDerivAt_id θ).const_mul lam_k |>.add_const σ_n_sq

/-- Derivative of `singleGroupLLF c N lam s σ_n_sq` at $\theta$:
$\frac{d}{d\theta}\mathcal{L}(\theta) = N \cdot \nabla \mathcal{L}(\theta)$. -/
theorem hasDerivAt_singleGroupLLF (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    (σ_n_sq θ : ℝ) (hβ : ∀ k : Fin L, lam k * θ + σ_n_sq ≠ 0) :
    HasDerivAt (singleGroupLLF c N lam s σ_n_sq)
      ((N : ℝ) * llfGrad lam s σ_n_sq θ) θ := by
  have hfun : singleGroupLLF c N lam s σ_n_sq = fun x : ℝ ↦
      c - (N : ℝ) * ∑ k : Fin L, (Real.log (lam k * x + σ_n_sq) + s k / (lam k * x + σ_n_sq)) := by
    ext x
    exact singleGroupLLF_def c N lam s σ_n_sq x
  rw [hfun, llfGrad_def]
  have hsum :
      HasDerivAt
        (fun x : ℝ ↦ ∑ k : Fin L, (Real.log (lam k * x + σ_n_sq) + s k / (lam k * x + σ_n_sq)))
        (∑ k : Fin L,
          (lam k / (lam k * θ + σ_n_sq) - s k * lam k / (lam k * θ + σ_n_sq) ^ 2)) θ := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hlin := hasDerivAt_shifted_linear (lam k) σ_n_sq θ
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (lam k * x + σ_n_sq))
        (lam k / (lam k * θ + σ_n_sq)) θ := hlin.log (hβ k)
    have hdiv : HasDerivAt (fun x : ℝ ↦ s k / (lam k * x + σ_n_sq))
        (-(s k * lam k) / (lam k * θ + σ_n_sq) ^ 2) θ := by
      simpa using (hasDerivAt_const θ (s k)).fun_div hlin (hβ k)
    convert hlog.add hdiv using 1
    ring
  have hscaled := (hasDerivAt_const θ c).sub (hsum.const_mul (N : ℝ))
  have hval :
      (N : ℝ) * ∑ k : Fin L,
          (s k * lam k / (lam k * θ + σ_n_sq) ^ 2 - lam k / (lam k * θ + σ_n_sq)) =
        0 - (N : ℝ) * ∑ k : Fin L,
          (lam k / (lam k * θ + σ_n_sq) - s k * lam k / (lam k * θ + σ_n_sq) ^ 2) := by
    rw [zero_sub, ← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hval]
  exact hscaled

/-- Scalar `deriv` formula for `singleGroupLLF`:
$\frac{d}{d\theta} \mathcal{L}(\theta; \mathbf{s}) = N \cdot \nabla \mathcal{L}(\theta)$. -/
theorem deriv_singleGroupLLF (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    (σ_n_sq θ : ℝ) (hβ : ∀ k : Fin L, lam k * θ + σ_n_sq ≠ 0) :
    deriv (singleGroupLLF c N lam s σ_n_sq) θ =
      (N : ℝ) * llfGrad lam s σ_n_sq θ :=
  (hasDerivAt_singleGroupLLF c N lam s σ_n_sq θ hβ).deriv

/-- Because Equation (18) omits the positive prefactor $N > 1$ present in the log-likelihood (16),
the true derivative $\frac{d}{d\theta}\mathcal{L}(\theta)$ differs from `llfGrad` whenever
$N > 1$ and $\nabla \mathcal{L}(\theta) \neq 0$. -/
theorem deriv_singleGroupLLF_ne_llfGrad (c : ℝ) {N : ℕ} (lam s : Fin L → ℝ)
    (σ_n_sq θ : ℝ) (hN : 1 < N) (hβ : ∀ k : Fin L, lam k * θ + σ_n_sq ≠ 0)
    (hg : llfGrad lam s σ_n_sq θ ≠ 0) :
    deriv (singleGroupLLF c N lam s σ_n_sq) θ ≠ llfGrad lam s σ_n_sq θ := by
  rw [deriv_singleGroupLLF c N lam s σ_n_sq θ hβ]
  intro heq
  have hN_gt : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hmul : ((N : ℝ) - 1) * llfGrad lam s σ_n_sq θ = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · linarith
  · exact hg h2

/-- Continuity of `singleGroupLLF c N lam s σ_n_sq` on $[0, \infty)$ when $\lambda_k \ge 0$ and
$\sigma_n^2 > 0$. -/
theorem singleGroupLLF_continuousOn (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    {σ_n_sq : ℝ} (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq) :
    ContinuousOn (singleGroupLLF c N lam s σ_n_sq) (Set.Ici 0) := by
  intro θ hθ
  have hβ : ∀ k : Fin L, lam k * θ + σ_n_sq ≠ 0 := fun k ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (hlam k) hθ) hσ)
  exact (hasDerivAt_singleGroupLLF c N lam s σ_n_sq θ hβ).continuousAt.continuousWithinAt

/-- Existence of a global maximum-likelihood estimator $\hat{\theta}_{\mathrm{ML}} \in [0, \infty)$
for arbitrary non-negative eigenvalues $\lambda_k \ge 0$, sufficient statistics $s_k \ge 0$, and
$\sigma_n^2 > 0$. -/
theorem exists_isSingleGroupMLE (c : ℝ) (N : ℕ) (lam s : Fin L → ℝ)
    {σ_n_sq : ℝ} (hlam : ∀ k : Fin L, 0 ≤ lam k) (hs : ∀ k : Fin L, 0 ≤ s k)
    (hσ : 0 < σ_n_sq) :
    ∃ θ_hat : ℝ, IsSingleGroupMLE c N lam s σ_n_sq θ_hat := by
  by_cases hzero : ∀ k : Fin L, lam k = 0
  · refine ⟨0, (isSingleGroupMLE_iff c N lam s σ_n_sq 0).mpr ⟨le_rfl, fun θ _ ↦ ?_⟩⟩
    rw [singleGroupLLF_def, singleGroupLLF_def]
    have hsum : (∑ k : Fin L, (Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq))) =
        ∑ k : Fin L, (Real.log (lam k * 0 + σ_n_sq) + s k / (lam k * 0 + σ_n_sq)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hzero k, zero_mul, zero_mul]
    rw [hsum]
  · push Not at hzero
    rcases hzero with ⟨k₀, hk₀_ne⟩
    have hk₀ : 0 < lam k₀ := lt_of_le_of_ne (hlam k₀) (Ne.symm hk₀_ne)
    let B : ℝ := ∑ k : Fin L, s k / σ_n_sq
    have hB : 0 ≤ B := Finset.sum_nonneg fun k _ ↦ div_nonneg (hs k) (le_of_lt hσ)
    let R : ℝ := σ_n_sq * Real.exp B / lam k₀
    have hR : 0 < R := by positivity
    have hcont : ContinuousOn (singleGroupLLF c N lam s σ_n_sq) (Set.Icc 0 R) :=
      (singleGroupLLF_continuousOn c N lam s hlam hσ).mono Set.Icc_subset_Ici_self
    rcases isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr (le_of_lt hR)⟩ hcont with
      ⟨θ_hat, hθ_mem, hmax⟩
    refine ⟨θ_hat, (isSingleGroupMLE_iff c N lam s σ_n_sq θ_hat).mpr ⟨hθ_mem.1, fun θ hθ ↦ ?_⟩⟩
    by_cases hle : θ ≤ R
    · exact hmax ⟨hθ, hle⟩
    · push Not at hle
      have hterm_lb : ∀ k : Fin L, Real.log σ_n_sq ≤
          Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq) := by
        intro k
        have hβ : σ_n_sq ≤ lam k * θ + σ_n_sq := le_add_of_nonneg_left (mul_nonneg (hlam k) hθ)
        have hlog : Real.log σ_n_sq ≤ Real.log (lam k * θ + σ_n_sq) :=
          Real.log_le_log hσ hβ
        have hdiv : 0 ≤ s k / (lam k * θ + σ_n_sq) :=
          div_nonneg (hs k) (le_of_lt (lt_of_lt_of_le hσ hβ))
        linarith
      have hk₀_lb : Real.log σ_n_sq + B ≤
          Real.log (lam k₀ * θ + σ_n_sq) + s k₀ / (lam k₀ * θ + σ_n_sq) := by
        have h1 : σ_n_sq * Real.exp B ≤ lam k₀ * θ := by
          have := mul_le_mul_of_nonneg_left (le_of_lt hle) (le_of_lt hk₀)
          dsimp only [R] at this
          rwa [mul_div_cancel₀ _ (ne_of_gt hk₀)] at this
        have h2 : σ_n_sq * Real.exp B ≤ lam k₀ * θ + σ_n_sq :=
          le_trans h1 (le_add_of_nonneg_right (le_of_lt hσ))
        have hlog : Real.log (σ_n_sq * Real.exp B) ≤ Real.log (lam k₀ * θ + σ_n_sq) :=
          Real.log_le_log (by positivity) h2
        rw [Real.log_mul (ne_of_gt hσ) (ne_of_gt (Real.exp_pos B)), Real.log_exp] at hlog
        have hdiv : 0 ≤ s k₀ / (lam k₀ * θ + σ_n_sq) :=
          div_nonneg (hs k₀) (by positivity)
        linarith
      have hsum_cmp :
          (∑ k : Fin L, (Real.log (lam k * 0 + σ_n_sq) + s k / (lam k * 0 + σ_n_sq))) ≤
            ∑ k : Fin L, (Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq)) := by
        have h0_eq :
            (∑ k : Fin L, (Real.log (lam k * 0 + σ_n_sq) + s k / (lam k * 0 + σ_n_sq))) =
              (Fintype.card (Fin L) : ℝ) * Real.log σ_n_sq + B := by
          simp [B, Finset.sum_add_distrib]
        have hθ_lb :
            (Fintype.card (Fin L) : ℝ) * Real.log σ_n_sq + B ≤
              ∑ k : Fin L, (Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)]
          have hrest :
              ((Finset.univ.erase k₀).card : ℝ) * Real.log σ_n_sq ≤
                ∑ k ∈ Finset.univ.erase k₀,
                  (Real.log (lam k * θ + σ_n_sq) + s k / (lam k * θ + σ_n_sq)) := by
            calc
              ((Finset.univ.erase k₀).card : ℝ) * Real.log σ_n_sq
                  = ∑ _k ∈ Finset.univ.erase k₀, Real.log σ_n_sq := by simp
              _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hterm_lb k
          have hcard : ((Finset.univ.erase k₀).card : ℝ) + 1 = (Fintype.card (Fin L) : ℝ) := by
            have hc := Finset.card_erase_add_one (Finset.mem_univ k₀)
            exact_mod_cast hc
          have hsplit : (Fintype.card (Fin L) : ℝ) * Real.log σ_n_sq =
              ((Finset.univ.erase k₀).card : ℝ) * Real.log σ_n_sq + Real.log σ_n_sq := by
            rw [← hcard]
            ring
          linarith
        linarith
      have hllf_le_zero :
          singleGroupLLF c N lam s σ_n_sq θ ≤ singleGroupLLF c N lam s σ_n_sq 0 := by
        rw [singleGroupLLF_def, singleGroupLLF_def]
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith [mul_le_mul_of_nonneg_left hsum_cmp hN0]
      exact le_trans hllf_le_zero (hmax ⟨le_rfl, le_of_lt hR⟩)

private lemma hasDerivAt_llfGrad (lam s : Fin L → ℝ) (σ_n_sq θ : ℝ)
    (hβ : ∀ k : Fin L, lam k * θ + σ_n_sq ≠ 0) :
    HasDerivAt (llfGrad lam s σ_n_sq) (llfHess lam s σ_n_sq θ) θ := by
  have hfun : llfGrad lam s σ_n_sq = fun x : ℝ ↦
      ∑ k : Fin L, (s k * lam k / (lam k * x + σ_n_sq) ^ 2 - lam k / (lam k * x + σ_n_sq)) := by
    ext x
    exact llfGrad_def lam s σ_n_sq x
  rw [hfun, llfHess]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hlin := hasDerivAt_shifted_linear (lam k) σ_n_sq θ
  have hsq : HasDerivAt (fun x : ℝ ↦ (lam k * x + σ_n_sq) ^ 2)
      (2 * (lam k * θ + σ_n_sq) * lam k) θ := by
    simpa [pow_one] using hlin.fun_pow 2
  have h1 : HasDerivAt (fun x : ℝ ↦ s k * lam k / (lam k * x + σ_n_sq) ^ 2)
      (-(s k * lam k * (2 * (lam k * θ + σ_n_sq) * lam k)) / ((lam k * θ + σ_n_sq) ^ 2) ^ 2) θ := by
    simpa using (hasDerivAt_const θ (s k * lam k)).fun_div hsq (pow_ne_zero 2 (hβ k))
  have h2 : HasDerivAt (fun x : ℝ ↦ lam k / (lam k * x + σ_n_sq))
      (-(lam k * lam k) / (lam k * θ + σ_n_sq) ^ 2) θ := by
    simpa using (hasDerivAt_const θ (lam k)).fun_div hlin (hβ k)
  convert h1.sub h2 using 1
  have hne := hβ k
  field_simp [hne]
  ring

/-- Continuity of the normalized gradient `llfGrad lam s σ_n_sq` on $[0, \infty)$ when
$\lambda_k \ge 0$ and $\sigma_n^2 > 0$. -/
theorem llfGrad_continuousOn (lam s : Fin L → ℝ) {σ_n_sq : ℝ}
    (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq) :
    ContinuousOn (llfGrad lam s σ_n_sq) (Set.Ici 0) := by
  intro θ hθ
  have hβ : ∀ k : Fin L, lam k * θ + σ_n_sq ≠ 0 := fun k ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (hlam k) hθ) hσ)
  exact (hasDerivAt_llfGrad lam s σ_n_sq θ hβ).continuousAt.continuousWithinAt

/-- Fermat's necessary condition at an interior maximizer: if $\hat{\theta}_{\mathrm{ML}} > 0$
maximizes $\mathcal{L}(\theta; \mathbf{s})$ on $[0, \infty)$ with $N > 0$, $\sigma_n^2 > 0$, and
$\lambda_k \ge 0$, then $\nabla \mathcal{L}(\hat{\theta}_{\mathrm{ML}}) = 0$. -/
theorem llfGrad_eq_zero_of_isSingleGroupMLE_of_pos {c : ℝ} {N : ℕ} {lam s : Fin L → ℝ}
    {σ_n_sq θ_hat : ℝ} (hmle : IsSingleGroupMLE c N lam s σ_n_sq θ_hat)
    (hN : 0 < N) (hθ : 0 < θ_hat) (hlam : ∀ k : Fin L, 0 ≤ lam k) (hσ : 0 < σ_n_sq) :
    llfGrad lam s σ_n_sq θ_hat = 0 := by
  have hloc : IsLocalMax (singleGroupLLF c N lam s σ_n_sq) θ_hat := by
    filter_upwards [Ioi_mem_nhds hθ] with θ hθ_mem
    exact ((isSingleGroupMLE_iff c N lam s σ_n_sq θ_hat).mp hmle).2 θ (le_of_lt hθ_mem)
  have hβ : ∀ k : Fin L, lam k * θ_hat + σ_n_sq ≠ 0 := fun k ↦
    ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (hlam k) (le_of_lt hθ)) hσ)
  have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_singleGroupLLF c N lam s σ_n_sq θ_hat hβ)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  exact (mul_eq_zero.mp hzero).resolve_left hN_ne

end SingleGroupLLF

/-! ### Section III-A.1: Closed-Form MLE under i.i.d. Fading -/

section MLEIid

variable {N L : ℕ}

/-- Under i.i.d. fading ($\lambda_k = 1$) with $L \neq 0$,
$\mathcal{L}(\theta; \mathbf{s}) = c - N L \left(\ln(\theta + \sigma_n^2) +
\frac{\bar{s}}{\theta + \sigma_n^2}\right)$. -/
theorem singleGroupLLF_iid_eq (c : ℝ) (N : ℕ) (s : Fin L → ℝ) (σ_n_sq θ : ℝ) (hL : L ≠ 0) :
    singleGroupLLF c N (fun _ ↦ 1) s σ_n_sq θ =
      c - (N : ℝ) * (L : ℝ) * (Real.log (θ + σ_n_sq) + sampleMean s / (θ + σ_n_sq)) := by
  rw [singleGroupLLF_def, sampleMean_def]
  simp only [one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, ← Finset.sum_mul]
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  field_simp [hL']

private lemma log_add_div_ge_self {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log u + 1 ≤ Real.log v + u / v := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)] at hlog
  linarith

private lemma log_add_div_eq_self_iff {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.log v + u / v = Real.log u + 1 ↔ v = u := by
  have hquot : 0 < u / v := div_pos hu hv
  constructor
  · intro h
    have hlog_eq : Real.log (u / v) = u / v - 1 := by
      rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv)]
      linarith
    have h1 : u / v = 1 := by
      by_contra hne
      exact ne_of_lt (Real.log_lt_sub_one_of_pos hquot hne) hlog_eq
    exact ((div_eq_one_iff_eq (ne_of_gt hv)).mp h1).symm
  · rintro rfl
    rw [div_self (ne_of_gt hu)]

private lemma log_add_div_ge_at_boundary {u σ v : ℝ}
    (hu : u ≤ σ) (hσ : 0 < σ) (hv : σ ≤ v) :
    Real.log σ + u / σ ≤ Real.log v + u / v := by
  have hv_pos : 0 < v := lt_of_lt_of_le hσ hv
  have hlog := Real.log_le_sub_one_of_pos (div_pos hσ hv_pos)
  rw [Real.log_div (ne_of_gt hσ) (ne_of_gt hv_pos)] at hlog
  have hdiff_nonneg : 0 ≤ (v - σ) / (v * σ) :=
    div_nonneg (sub_nonneg.mpr hv) (le_of_lt (mul_pos hv_pos hσ))
  have hmul : u * ((v - σ) / (v * σ)) ≤ σ * ((v - σ) / (v * σ)) :=
    mul_le_mul_of_nonneg_right hu hdiff_nonneg
  have h1 : u * ((v - σ) / (v * σ)) = u / σ - u / v := by
    field_simp [ne_of_gt hσ, ne_of_gt hv_pos]
  have h2 : σ * ((v - σ) / (v * σ)) = 1 - σ / v := by
    field_simp [ne_of_gt hσ, ne_of_gt hv_pos]
  linarith

private lemma log_add_div_eq_at_boundary_iff {u σ v : ℝ}
    (hu : u ≤ σ) (hσ : 0 < σ) (hv : σ ≤ v) :
    Real.log v + u / v = Real.log σ + u / σ ↔ v = σ := by
  have hv_pos : 0 < v := lt_of_lt_of_le hσ hv
  have hquot : 0 < σ / v := div_pos hσ hv_pos
  constructor
  · intro h
    have hlog := Real.log_le_sub_one_of_pos hquot
    rw [Real.log_div (ne_of_gt hσ) (ne_of_gt hv_pos)] at hlog
    have hdiff_nonneg : 0 ≤ (v - σ) / (v * σ) :=
      div_nonneg (sub_nonneg.mpr hv) (le_of_lt (mul_pos hv_pos hσ))
    have hmul : u * ((v - σ) / (v * σ)) ≤ σ * ((v - σ) / (v * σ)) :=
      mul_le_mul_of_nonneg_right hu hdiff_nonneg
    have h1 : u * ((v - σ) / (v * σ)) = u / σ - u / v := by
      field_simp [ne_of_gt hσ, ne_of_gt hv_pos]
    have h2 : σ * ((v - σ) / (v * σ)) = 1 - σ / v := by
      field_simp [ne_of_gt hσ, ne_of_gt hv_pos]
    have hlog_eq : Real.log (σ / v) = σ / v - 1 := by
      rw [Real.log_div (ne_of_gt hσ) (ne_of_gt hv_pos)]
      linarith
    have h3 : σ / v = 1 := by
      by_contra hne
      exact ne_of_lt (Real.log_lt_sub_one_of_pos hquot hne) hlog_eq
    exact ((div_eq_one_iff_eq (ne_of_gt hv_pos)).mp h3).symm
  · rintro rfl
    rfl

/-- Under i.i.d. fading ($\lambda_k = 1$) with $\sigma_n^2 > 0$, `mleIid s σ_n_sq` maximizes
$\mathcal{L}(\theta; \mathbf{s})$ over $\theta \in [0, \infty)$. -/
theorem isSingleGroupMLE_mleIid (c : ℝ) (N : ℕ) (s : Fin L → ℝ)
    (σ_n_sq : ℝ) (hσ : 0 < σ_n_sq) :
    IsSingleGroupMLE c N (fun _ ↦ 1) s σ_n_sq (mleIid s σ_n_sq) := by
  refine (isSingleGroupMLE_iff _ _ _ _ _ _).mpr ⟨mleIid_nonneg s σ_n_sq, fun θ hθ ↦ ?_⟩
  by_cases hL : L = 0
  · subst hL
    simp [singleGroupLLF_def]
  · rw [singleGroupLLF_iid_eq c N s σ_n_sq θ hL,
      singleGroupLLF_iid_eq c N s σ_n_sq (mleIid s σ_n_sq) hL]
    have hNL : 0 ≤ (N : ℝ) * (L : ℝ) := by positivity
    have hcore :
        Real.log (mleIid s σ_n_sq + σ_n_sq) + sampleMean s / (mleIid s σ_n_sq + σ_n_sq) ≤
          Real.log (θ + σ_n_sq) + sampleMean s / (θ + σ_n_sq) := by
      rw [mleIid_def]
      by_cases hs : σ_n_sq ≤ sampleMean s
      · have hmax : max (sampleMean s - σ_n_sq) 0 = sampleMean s - σ_n_sq :=
          max_eq_left (sub_nonneg.mpr hs)
        rw [hmax, sub_add_cancel]
        have hu : 0 < sampleMean s := lt_of_lt_of_le hσ hs
        rw [div_self (ne_of_gt hu)]
        exact log_add_div_ge_self hu (add_pos_of_nonneg_of_pos hθ hσ)
      · push Not at hs
        have hmax : max (sampleMean s - σ_n_sq) 0 = 0 :=
          max_eq_right (le_of_lt (sub_neg.mpr hs))
        rw [hmax, zero_add]
        exact log_add_div_ge_at_boundary (le_of_lt hs) hσ (le_add_of_nonneg_left hθ)
    nlinarith

/-- Under i.i.d. fading with $N > 0$, $L > 0$, and $\sigma_n^2 > 0$, $\theta \ge 0$ attains the
maximum log-likelihood if and only if $\theta = \hat{\theta}_{\mathrm{ML,iid}}$. -/
theorem singleGroupLLF_eq_at_mleIid_iff (c : ℝ) {N : ℕ} (s : Fin L → ℝ)
    {σ_n_sq θ : ℝ} (hN : 0 < N) (hL : 0 < L) (hσ : 0 < σ_n_sq) (hθ : 0 ≤ θ) :
    singleGroupLLF c N (fun _ ↦ 1) s σ_n_sq θ =
      singleGroupLLF c N (fun _ ↦ 1) s σ_n_sq (mleIid s σ_n_sq) ↔
      θ = mleIid s σ_n_sq := by
  constructor
  · intro heq
    have hL_ne : L ≠ 0 := Nat.ne_of_gt hL
    rw [singleGroupLLF_iid_eq c N s σ_n_sq θ hL_ne,
      singleGroupLLF_iid_eq c N s σ_n_sq (mleIid s σ_n_sq) hL_ne] at heq
    have hNL : 0 < (N : ℝ) * (L : ℝ) := by positivity
    have hcore :
        Real.log (θ + σ_n_sq) + sampleMean s / (θ + σ_n_sq) =
          Real.log (mleIid s σ_n_sq + σ_n_sq) + sampleMean s / (mleIid s σ_n_sq + σ_n_sq) := by
      nlinarith
    rw [mleIid_def] at hcore ⊢
    by_cases hs : σ_n_sq ≤ sampleMean s
    · have hmax : max (sampleMean s - σ_n_sq) 0 = sampleMean s - σ_n_sq :=
        max_eq_left (sub_nonneg.mpr hs)
      rw [hmax] at hcore ⊢
      rw [sub_add_cancel] at hcore
      have hu : 0 < sampleMean s := lt_of_lt_of_le hσ hs
      rw [div_self (ne_of_gt hu)] at hcore
      have h_eq := (log_add_div_eq_self_iff hu (add_pos_of_nonneg_of_pos hθ hσ)).mp hcore
      linarith
    · push Not at hs
      have hmax : max (sampleMean s - σ_n_sq) 0 = 0 :=
        max_eq_right (le_of_lt (sub_neg.mpr hs))
      rw [hmax] at hcore ⊢
      rw [zero_add] at hcore
      have h_eq :=
        (log_add_div_eq_at_boundary_iff (le_of_lt hs) hσ (le_add_of_nonneg_left hθ)).mp hcore
      linarith
  · rintro rfl
    rfl

/-- Under i.i.d. fading with $N > 0$, $L > 0$, and $\sigma_n^2 > 0$, `mleIid s σ_n_sq` is the
unique maximum-likelihood estimator on $[0, \infty)$. -/
theorem isSingleGroupMLE_iff_eq_mleIid (c : ℝ) {N : ℕ} (s : Fin L → ℝ)
    {σ_n_sq θ : ℝ} (hN : 0 < N) (hL : 0 < L) (hσ : 0 < σ_n_sq) :
    IsSingleGroupMLE c N (fun _ ↦ 1) s σ_n_sq θ ↔ θ = mleIid s σ_n_sq := by
  constructor
  · intro hmle
    have hmle' := (isSingleGroupMLE_iff _ _ _ _ _ _).mp hmle
    have hmle_iid := (isSingleGroupMLE_iff _ _ _ _ _ _).mp
      (isSingleGroupMLE_mleIid c N s σ_n_sq hσ)
    have h1 := hmle'.2 (mleIid s σ_n_sq) (mleIid_nonneg s σ_n_sq)
    have h2 := hmle_iid.2 θ hmle'.1
    have heq : singleGroupLLF c N (fun _ ↦ 1) s σ_n_sq θ =
        singleGroupLLF c N (fun _ ↦ 1) s σ_n_sq (mleIid s σ_n_sq) := le_antisymm h2 h1
    exact (singleGroupLLF_eq_at_mleIid_iff c s hN hL hσ hmle'.1).mp heq
  · rintro rfl
    exact isSingleGroupMLE_mleIid c N s σ_n_sq hσ

end MLEIid

/-! ### Section III-A.2: Gradient Analysis, Repaired Theorems, and Unit-Diagonal Counterexamples -/

section GradientAnalysisAndErrata

variable {L : ℕ}

/-- Evaluation of $\nabla \mathcal{L}(0) = \frac{1}{\sigma_n^4}\sum_{k=1}^L \lambda_k
(s_k - \sigma_n^2)$. -/
theorem llfGrad_zero_eq (lam s : Fin L → ℝ) (σ_n_sq : ℝ) (hσ : σ_n_sq ≠ 0) :
    llfGrad lam s σ_n_sq 0 =
      (∑ k : Fin L, lam k * (s k - σ_n_sq)) / σ_n_sq ^ 2 := by
  rw [llfGrad_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [mul_zero, zero_add]
  field_simp [hσ]

/-- Sharp condition for $\nabla \mathcal{L}(0) > 0$: for $\sigma_n^2 > 0$,
$\nabla \mathcal{L}(0) > 0 \iff \sigma_n^2 \sum_{k=1}^L \lambda_k < \sum_{k=1}^L s_k \lambda_k$. -/
theorem llfGrad_zero_pos_iff (lam s : Fin L → ℝ) {σ_n_sq : ℝ} (hσ : 0 < σ_n_sq) :
    0 < llfGrad lam s σ_n_sq 0 ↔
      σ_n_sq * (∑ k : Fin L, lam k) < ∑ k : Fin L, s k * lam k := by
  rw [llfGrad_zero_eq lam s σ_n_sq (ne_of_gt hσ), div_pos_iff_of_pos_right (sq_pos_of_pos hσ)]
  have hsum :
      (∑ k : Fin L, lam k * (s k - σ_n_sq)) =
        (∑ k : Fin L, s k * lam k) - σ_n_sq * (∑ k : Fin L, lam k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, sub_pos]

/-- Under an isotropic spectrum $\lambda_k = \lambda_0 > 0$ with $L > 0$, $\sigma_n^2 > 0$, and
$\bar{s} > \sigma_n^2$, $\nabla \mathcal{L}(\theta)$ is positive on $[0, \theta^*)$, vanishes at
the unique root $\theta^* = (\bar{s} - \sigma_n^2)/\lambda_0 > 0$, and is negative on
$(\theta^*, \infty)$. -/
theorem llfGrad_isotropic_sign {lam₀ σ_n_sq : ℝ} (s : Fin L → ℝ)
    (hL : 0 < L) (hlam : 0 < lam₀) (hσ : 0 < σ_n_sq) (hs : σ_n_sq < sampleMean s) :
    let θ_star := (sampleMean s - σ_n_sq) / lam₀
    0 < θ_star ∧
      llfGrad (fun _ ↦ lam₀) s σ_n_sq θ_star = 0 ∧
      (∀ θ : ℝ, 0 ≤ θ → θ < θ_star → 0 < llfGrad (fun _ ↦ lam₀) s σ_n_sq θ) ∧
      (∀ θ : ℝ, θ_star < θ → llfGrad (fun _ ↦ lam₀) s σ_n_sq θ < 0) := by
  intro θ_star
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
  have hform : ∀ θ : ℝ, 0 ≤ θ →
      llfGrad (fun _ ↦ lam₀) s σ_n_sq θ =
        (L : ℝ) * lam₀ ^ 2 * (θ_star - θ) / (lam₀ * θ + σ_n_sq) ^ 2 := by
    intro θ hθ
    have hdenom : lam₀ * θ + σ_n_sq ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hlam) hθ) hσ)
    rw [llfGrad_def]
    have hsum :
        (∑ k : Fin L,
            (s k * lam₀ / (lam₀ * θ + σ_n_sq) ^ 2 - lam₀ / (lam₀ * θ + σ_n_sq))) =
          ((∑ k : Fin L, s k) * lam₀ - (L : ℝ) * lam₀ * (lam₀ * θ + σ_n_sq)) /
            (lam₀ * θ + σ_n_sq) ^ 2 := by
      rw [Finset.sum_sub_distrib]
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv]
      field_simp [hdenom]
    rw [hsum]
    congr 1
    dsimp [θ_star]
    rw [sampleMean_def]
    field_simp [hL_ne, ne_of_gt hlam]
    ring
  have hθ_star_pos : 0 < θ_star := div_pos (sub_pos.mpr hs) hlam
  refine ⟨hθ_star_pos, ?_, ?_, ?_⟩
  · rw [hform θ_star (le_of_lt hθ_star_pos), sub_self, mul_zero, zero_div]
  · intro θ hθ hlt
    rw [hform θ hθ]
    have hdenom : 0 < lam₀ * θ + σ_n_sq :=
      add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hlam) hθ) hσ
    have hsub : 0 < θ_star - θ := sub_pos.mpr hlt
    positivity
  · intro θ hgt
    have hθ : 0 ≤ θ := le_of_lt (lt_trans hθ_star_pos hgt)
    rw [hform θ hθ]
    have hdenom : 0 < (lam₀ * θ + σ_n_sq) ^ 2 :=
      sq_pos_of_pos (add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt hlam) hθ) hσ)
    have hnum : (L : ℝ) * lam₀ ^ 2 * (θ_star - θ) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hgt)
    exact div_neg_of_neg_of_pos hnum hdenom

/-- For any positive spectrum $\lambda_k > 0$ with $L > 0$ and $\sigma_n^2 > 0$, if
$\theta \ge 0$ satisfies $s_k < \lambda_k \theta + \sigma_n^2$ for all $k$, then
$\nabla \mathcal{L}(\theta) < 0$. -/
theorem llfGrad_neg_of_large {lam s : Fin L → ℝ} {σ_n_sq θ : ℝ}
    (hL : 0 < L) (hlam : ∀ k : Fin L, 0 < lam k) (hσ : 0 < σ_n_sq) (hθ : 0 ≤ θ)
    (hlarge : ∀ k : Fin L, s k < lam k * θ + σ_n_sq) :
    llfGrad lam s σ_n_sq θ < 0 := by
  have : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [llfGrad_def]
  refine Finset.sum_neg (fun k _ ↦ ?_) Finset.univ_nonempty
  have hβ : 0 < lam k * θ + σ_n_sq :=
    add_pos_of_nonneg_of_pos (mul_nonneg (le_of_lt (hlam k)) hθ) hσ
  have hterm :
      s k * lam k / (lam k * θ + σ_n_sq) ^ 2 - lam k / (lam k * θ + σ_n_sq) =
        lam k * (s k - (lam k * θ + σ_n_sq)) / (lam k * θ + σ_n_sq) ^ 2 := by
    field_simp [ne_of_gt hβ]
  rw [hterm]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (hlam k) (sub_neg.mpr (hlarge k))) (sq_pos_of_pos hβ)

/-- Counterexample to unconditional positivity of $\nabla \mathcal{L}(0)$: on genuine carriers
with $N = 2 > 1$, $L = 2$, unit-diagonal i.i.d. correlation $\mathbf{C} = \mathbf{I}_2$,
noise variance $\sigma_n^2 = 1$, and $s_k = \frac{1}{2} > 0$, $\nabla \mathcal{L}(0) = -1 < 0$. -/
theorem llfGrad_zero_neg_counterexample :
    let C : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1
    let lam : Fin 2 → ℝ := fun _ ↦ 1
    let s : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Y : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun (_ : Fin 2) (k : Fin 2) ↦ ((Real.sqrt (s k) : ℝ) : ℂ)
    C.PosDef ∧
      (∀ i : Fin 2, C i i = 1) ∧
      IsUnitaryEigenDecomp C Q lam ∧
      decorrelatedSampleCov Q Y = s ∧
      (∀ k : Fin 2, 0 < s k) ∧
      llfGrad lam s 1 0 = -1 ∧
      llfGrad lam s 1 0 < 0 := by
  intro C Q lam s Y
  have hdecomp : IsUnitaryEigenDecomp C Q lam := by
    refine ⟨?_, by simp [Q], by simp [Q]⟩
    ext i j
    by_cases hij : i = j <;> simp [C, Q, lam, hij]
  have hs_pos : ∀ k : Fin 2, 0 < s k := fun _ ↦ by simp [s]
  have hs_eq : decorrelatedSampleCov Q Y = s := by
    ext k
    have hsk_nonneg : 0 ≤ s k := le_of_lt (hs_pos k)
    rw [decorrelatedSampleCov_apply, decorrelatedSampleCovComplex_def]
    simp only [Q, Y, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.diag_apply,
      Matrix.smul_apply, Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply,
      Complex.star_def, Complex.conj_ofReal, Fin.sum_univ_two, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.ofReal_re]
    rw [Real.mul_self_sqrt hsk_nonneg]
    ring
  refine ⟨Matrix.PosDef.one, fun i ↦ by simp [C], hdecomp, hs_eq, hs_pos, ?_, ?_⟩
  · simp [llfGrad_def, lam, s]
    norm_num
  · simp [llfGrad_def, lam, s]

end GradientAnalysisAndErrata

end Papers.arxiv_2211_03677
