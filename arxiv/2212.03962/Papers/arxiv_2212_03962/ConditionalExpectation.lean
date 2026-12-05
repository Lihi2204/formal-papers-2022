module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erin George, Yotam Yaniv, Deanna Needell, "Multi-Randomized Kaczmarz for Latent Class
Regression", arXiv:2212.03962v1 (2022-12-07), https://arxiv.org/abs/2212.03962. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_03962.Uniqueness
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.ConditionalProbability

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Conditional Expected Convergence of Multi-Randomized Kaczmarz

Formalizes Theorem 1 (`thm:cond_exp_conv`) of Erin George, Yotam Yaniv, and Deanna Needell,
*"Multi-Randomized Kaczmarz for Latent Class Regression"* (`arXiv:2212.03962`,
`AsilomarArxivVersion.tex`), together with the staying-event almost sure convergence corollary and
the general arbitrary-step `k` Markov-shift version:

1. **One-step conditional expectation contraction (`exists_mrk_local_contraction_rate`)**: combining
   the separation threshold `ε_sep > 0` and spanning pure-class RK contraction from
   `Uniqueness.lean` and `PaperLib.NumericalAnalysis.LinearAlgebra.KaczmarzSequence.Basic`,
   for `r ∈ [0, r₀)` there exists `C₀ ∈ (0, 1)` such that whenever `mrkSqError x_star x < ε_sep`,
   `∫ y, mrkSqError x_star y ∂mrkKernel M b D r hr0 hr1 x ≤ C₀ * mrkSqError x_star x`.
2. **Staying-event exponential expectation decay (`mrk_stayPrefix_integral_le`)**: by induction
   and the Markov property (`condExp_shift_iterate_markovChainLaw`), on the prefix event
   `stayPrefix b := {ω | ∀ j < b, mrkSqError x_star (ω j) < ε_sep}`,
   `∫ ω in stayPrefix b, mrkSqError x_star (ω b) ∂μ ≤ C₀ ^ b * mrkSqError x_star x₀`.
3. **Theorem 1 (`condExp_mrk_convergence`)**: for `r ∈ [0, r₀)`, `c ∈ (C₀, 1)`, and `δ > 0`,
   there exists `ε > 0` such that whenever `mrkSqError x_star x₀ < ε`, the staying event
   `A_δ := {ω | ∀ a, mrkSqError x_star (ω a) < ε_sep}` has probability at least `1 - δ`, satisfies
   `𝔼[e_b | A_δ] ≤ c ^ b * e_0` for all `b : ℕ`, and satisfies `e_b → 0` almost surely on `A_δ`.
4. **Arbitrary time `k` (`condExp_mrk_convergence_at_step`) and permutation-basin entry
   (`exists_mrk_perm_basin_prob`)**: conditioned on any positive-probability history event
   `B ∈ Filtration.piLE k` reaching a state `x_k` with `mrkSqError x_star x_k < ε`, the shifted
   staying event `A_δ` satisfies the same `1 - δ` probability bound, conditional expectation decay
   `c ^ b * e_k` for all `b : ℕ`, and a.s. convergence; moreover, whenever the permutation-
   invariant error `mrkPermSqError x_star x < ε_basin`, the trajectory converges to a relabeled
   solution with probability at least `1 / 2`.

## Main declarations

- `Papers.arxiv_2212_03962.exists_mrk_local_contraction_rate`
- `Papers.arxiv_2212_03962.exists_mrk_basin_staying_prob`
- `Papers.arxiv_2212_03962.condExp_mrk_convergence`
- `Papers.arxiv_2212_03962.condExp_mrk_convergence_at_step`
- `Papers.arxiv_2212_03962.exists_mrk_perm_basin_prob`

## Source correspondence

- `AsilomarArxivVersion.tex`:
  - Section 2 / Section 3.1, Theorem 1 (`thm:cond_exp_conv`):
    `condExp_mrk_convergence`, `condExp_mrk_convergence_at_step`.
-/

@[expose] public section

namespace Papers.arxiv_2212_03962

open MeasureTheory ProbabilityTheory TauCeti.Probability Filter
open scoped ENNReal NNReal Topology InnerProductSpace

section OneStepContraction

variable {n d m : ℕ}

private lemma sum_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  have hne : ∀ a : α, p a ≠ ⊤ := fun a ↦ p.apply_ne_top a
  have hsum : ∑ a : α, p a = 1 := by simpa [tsum_fintype] using p.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ hne a), hsum, ENNReal.toReal_one]

private lemma mrkSqError_update_self_pure {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x x_star : MRKState n d} {ℓ : Fin m} (hM : M ℓ ≠ 0) {s : Fin (n + 1)}
    (hs : IsInClass M b x_star ℓ s) :
    mrkSqError x_star (mrkUpdate M b x ℓ s s) =
      mrkSqError x_star x - mrkResidual M b x ℓ s ^ 2 := by
  simp only [mrkSqError_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ ‖mrkUpdate M b x ℓ s s j - x_star j‖ ^ 2) (Finset.mem_univ s)
  have hsplit0 := Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ ‖x j - x_star j‖ ^ 2) (Finset.mem_univ s)
  have hrest :
      ∑ j ∈ Finset.univ.erase s, ‖mrkUpdate M b x ℓ s s j - x_star j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase s, ‖x j - x_star j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mrkUpdate_apply_ne M b x ℓ s s j (Finset.ne_of_mem_erase hj)]
  rw [← hsplit, ← hsplit0, hrest, mrkUpdate_apply_self, ← mrkUpdate_apply_self,
    norm_sq_mrkUpdate_self_of_isInClass hM hs]
  ring

private lemma mrkSqError_update_swap_le {M : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {x x_star : MRKState n d} {ℓ : Fin m} {s t : Fin (n + 1)}
    (hs : IsInClass M b x_star ℓ s) :
    mrkSqError x_star (mrkUpdate M b x ℓ s t) ≤
      mrkSqError x_star x + ‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2 := by
  simp only [mrkSqError_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ ‖mrkUpdate M b x ℓ s t j - x_star j‖ ^ 2) (Finset.mem_univ t)
  have hsplit0 := Finset.add_sum_erase Finset.univ
    (fun j : Fin (n + 1) ↦ ‖x j - x_star j‖ ^ 2) (Finset.mem_univ t)
  have hrest :
      ∑ j ∈ Finset.univ.erase t, ‖mrkUpdate M b x ℓ s t j - x_star j‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase t, ‖x j - x_star j‖ ^ 2 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [mrkUpdate_apply_ne M b x ℓ s t j (Finset.ne_of_mem_erase hj)]
  have hswap := norm_sq_mrkUpdate_swap_le (x := x) (j := t) hs
  rw [← hsplit, ← hsplit0, hrest]
  linarith

private lemma kaczmarzStep_norm_sq_eq_sub_residual {M : Matrix (Fin m) (Fin d) ℝ}
    {b : Fin m → ℝ} {x x_star : MRKState n d} {ℓ : Fin m} (hM : M ℓ ≠ 0) {i : Fin (n + 1)}
    (hi : IsInClass M b x_star ℓ i) :
    ‖WithLp.toLp 2 (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x i).ofLp) - x_star i‖ ^ 2 =
      ‖x i - x_star i‖ ^ 2 - mrkResidual M b x ℓ i ^ 2 := by
  have h := norm_sq_mrkUpdate_self_of_isInClass hM hi (x := x)
  rwa [mrkUpdate_apply_self_eq_kaczmarzStep] at h

private lemma mrkKernel_row_sqError_sum_le {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x_star x : MRKState n d}
    (hclass_all : ∀ ℓ : Fin m, IsInClass M b x_star ℓ (mrkSelectMin M b x ℓ)) :
    ∫ y, mrkSqError x_star y ∂mrkKernel M b D r hr0 hr1 x ≤
      (1 + 2 * r) * mrkSqError x_star x -
        (1 - r) * ∑ ℓ : Fin m, (D ℓ).toReal *
          mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 := by
  rw [integral_mrkKernel]
  have hrow_bound : ∀ ℓ : Fin m,
      ∑ t : Fin (n + 1),
        (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t).toReal •
          mrkSqError x_star (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) ≤
        (1 + 2 * r) * mrkSqError x_star x -
          (1 - r) * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 := fun ℓ ↦ by
    let s := mrkSelectMin M b x ℓ
    have hs_in : IsInClass M b x_star ℓ s := hclass_all ℓ
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun t : Fin (n + 1) ↦ (swapChoicePMF r hr0 hr1 s t).toReal *
        mrkSqError x_star (mrkUpdate M b x ℓ s t)) (Finset.mem_univ s)
    simp only [smul_eq_mul]
    rw [← hsplit, mrkSqError_update_self_pure (hM ℓ) hs_in, swapChoicePMF_toReal_self]
    have herase_le :
        ∑ t ∈ Finset.univ.erase s, (swapChoicePMF r hr0 hr1 s t).toReal *
            mrkSqError x_star (mrkUpdate M b x ℓ s t) ≤
          ∑ t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) *
            (mrkSqError x_star x + ‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rw [swapChoicePMF_toReal_ne r hr0 hr1 (Finset.ne_of_mem_erase ht)]
      exact mul_le_mul_of_nonneg_left (mrkSqError_update_swap_le hs_in) (by positivity)
    have hsum_w :
        (1 - r + r / (n + 1 : ℝ)) + ∑ _t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.add_sub_cancel]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      calc 1 - r + r / (n + 1 : ℝ) + (n : ℝ) * (r / (n + 1 : ℝ))
          = 1 - r + ((n : ℝ) + 1) * (r / (n + 1 : ℝ)) := by ring
        _ = 1 - r + r := by rw [mul_div_cancel₀ _ hne]
        _ = 1 := by ring
    have hswap_extra :
        ∑ t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) *
            (‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2) ≤
          2 * r * mrkSqError x_star x := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.add_sub_cancel]
      have h1 : ∑ t ∈ Finset.univ.erase s, ‖x t - x_star t‖ ^ 2 ≤ mrkSqError x_star x := by
        rw [mrkSqError_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset s _)
          fun _ _ _ ↦ sq_nonneg _
      have h2 : ‖x s - x_star s‖ ^ 2 ≤ mrkSqError x_star x := by
        rw [mrkSqError_def]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j - x_star j‖) (Finset.mem_univ s)
      have h3 : (∑ t ∈ Finset.univ.erase s, ‖x t - x_star t‖ ^ 2) +
            (n : ℝ) * (2 * ‖x s - x_star s‖ ^ 2) ≤
          (2 * (n : ℝ) + 1) * mrkSqError x_star x := by
        have : (n : ℝ) * (2 * ‖x s - x_star s‖ ^ 2) ≤ (n : ℝ) * (2 * mrkSqError x_star x) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
        linarith
      have hdiv_le : (r / (n + 1 : ℝ)) * ((2 * (n : ℝ) + 1) * mrkSqError x_star x) ≤
          2 * r * mrkSqError x_star x := by
        have hnum : (2 * (n : ℝ) + 1) / (n + 1 : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (by positivity)]; linarith
        calc (r / (n + 1 : ℝ)) * ((2 * (n : ℝ) + 1) * mrkSqError x_star x)
            = r * ((2 * (n : ℝ) + 1) / (n + 1 : ℝ)) * mrkSqError x_star x := by ring
          _ ≤ r * 2 * mrkSqError x_star x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hr0)
                (mrkSqError_nonneg x_star x)
          _ = 2 * r * mrkSqError x_star x := by ring
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans hdiv_le
    have hcoeff_s : 1 - r ≤ 1 - r + r / (n + 1 : ℝ) := by
      linarith [div_nonneg hr0 (by positivity : (0 : ℝ) ≤ n + 1)]
    have hres_le : (1 - r) * mrkResidual M b x ℓ s ^ 2 ≤
        (1 - r + r / (n + 1 : ℝ)) * mrkResidual M b x ℓ s ^ 2 :=
      mul_le_mul_of_nonneg_right hcoeff_s (sq_nonneg _)
    have hrhs_eq :
        ∑ t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) *
            (mrkSqError x_star x + ‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2) =
          (∑ _t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ))) * mrkSqError x_star x +
            ∑ t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) *
              (‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
    calc (1 - r + r / (n + 1 : ℝ)) * (mrkSqError x_star x - mrkResidual M b x ℓ s ^ 2) +
          ∑ t ∈ Finset.univ.erase s, (swapChoicePMF r hr0 hr1 s t).toReal *
            mrkSqError x_star (mrkUpdate M b x ℓ s t)
        ≤ (1 - r + r / (n + 1 : ℝ)) * mrkSqError x_star x -
            (1 - r + r / (n + 1 : ℝ)) * mrkResidual M b x ℓ s ^ 2 +
            ((∑ _t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ))) * mrkSqError x_star x +
              ∑ t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) *
                (‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2)) := by
            linarith [herase_le, hrhs_eq]
      _ = mrkSqError x_star x - (1 - r + r / (n + 1 : ℝ)) * mrkResidual M b x ℓ s ^ 2 +
            ∑ t ∈ Finset.univ.erase s, (r / (n + 1 : ℝ)) *
              (‖x t - x_star t‖ ^ 2 + 2 * ‖x s - x_star s‖ ^ 2) := by
            have := congr_arg (· * mrkSqError x_star x) hsum_w; linarith
      _ ≤ (1 + 2 * r) * mrkSqError x_star x - (1 - r) * mrkResidual M b x ℓ s ^ 2 := by linarith
  have hrewrite :
      ∑ ℓ : Fin m, ∑ t : Fin (n + 1),
          ((D ℓ).toReal * (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t).toReal) •
            mrkSqError x_star (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) =
        ∑ ℓ : Fin m, (D ℓ).toReal * ∑ t : Fin (n + 1),
          (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t).toReal •
            mrkSqError x_star (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) := by
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [smul_eq_mul, mul_assoc]
  rw [hrewrite]
  have hle :
      ∑ ℓ : Fin m, (D ℓ).toReal * ∑ t : Fin (n + 1),
          (swapChoicePMF r hr0 hr1 (mrkSelectMin M b x ℓ) t).toReal •
            mrkSqError x_star (mrkUpdate M b x ℓ (mrkSelectMin M b x ℓ) t) ≤
        ∑ ℓ : Fin m, (D ℓ).toReal * ((1 + 2 * r) * mrkSqError x_star x -
          (1 - r) * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2) :=
    Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_left (hrow_bound ℓ) ENNReal.toReal_nonneg
  have hrhs :
      ∑ ℓ : Fin m, (D ℓ).toReal * ((1 + 2 * r) * mrkSqError x_star x -
          (1 - r) * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2) =
        (1 + 2 * r) * mrkSqError x_star x -
          (1 - r) * ∑ ℓ : Fin m, (D ℓ).toReal *
            mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hterm1 : ∑ ℓ : Fin m, (D ℓ).toReal * ((1 + 2 * r) * mrkSqError x_star x) =
        (1 + 2 * r) * mrkSqError x_star x := by rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
    have hterm2 : ∑ ℓ : Fin m, (D ℓ).toReal *
          ((1 - r) * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2) =
        (1 - r) * ∑ ℓ : Fin m, (D ℓ).toReal * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hterm1, hterm2]
  exact hle.trans_eq hrhs

/-- **Local expected squared-error contraction**: under `0 < d`, nonzero rows, full-support row
sampling `D`, `IsConsistentMultiSystem`, and `IsUniqueUpToRelabeling`, there exist a swap
threshold `r₀ ∈ (0, 1]` and basin radius `ε_sep > 0` such that for every `r ∈ [0, r₀)` there is
`C₀ ∈ (0, 1)` giving
`∫ y, mrkSqError x_star y ∂mrkKernel M b D r hr0 hr1 x ≤ C₀ * mrkSqError x_star x`
whenever `mrkSqError x_star x < ε_sep`. -/
theorem exists_mrk_local_contraction_rate (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b : Fin m → ℝ} {D : PMF (Fin m)} (hD : ∀ ℓ : Fin m, 0 < D ℓ)
    {x_star : MRKState n d} (hcons : IsConsistentMultiSystem M b x_star)
    (huniq : IsUniqueUpToRelabeling M b x_star) :
    ∃ (r₀ ε_sep : ℝ), 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < ε_sep ∧
      ∀ (r : ℝ) (hr0 : 0 ≤ r), r < r₀ →
        ∃ C₀ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ (hr1 : r ≤ 1) (x : MRKState n d), mrkSqError x_star x < ε_sep →
            ∫ y, mrkSqError x_star y ∂mrkKernel M b D r hr0 hr1 x ≤ C₀ * mrkSqError x_star x := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨ε_sep, hε_pos, hsep⟩ := exists_mrk_sep_threshold hM hcons
  have hlam_exists : ∀ i : Fin (n + 1), ∃ lam_i : ℝ, 0 < lam_i ∧
      lam_i ≤ ∑ ℓ ∈ pureClassRows M b x_star i, (D ℓ).toReal ∧
      ∀ x : MRKState n d,
        lam_i * ‖x i - x_star i‖ ^ 2 ≤
          ∑ ℓ ∈ pureClassRows M b x_star i, (D ℓ).toReal * mrkResidual M b x ℓ i ^ 2 := by
    intro i
    have hspan := span_pureClassRows_eq_top hcons huniq i
    obtain ⟨lam_i, hlam_pos, hlam_le, hcontr⟩ :=
      Matrix.exists_rk_contraction_const_of_span_eq_top (M := M) (D := D)
        (S := pureClassRows M b x_star i) (fun ℓ _ ↦ hM ℓ) (fun ℓ _ ↦ hD ℓ) hspan
    refine ⟨lam_i, hlam_pos, hlam_le, fun x ↦ ?_⟩
    have hcons_i : ∀ ℓ ∈ pureClassRows M b x_star i, M ℓ ⬝ᵥ (x_star i).ofLp = b ℓ :=
      fun ℓ hℓ ↦ (isInClass_iff M b x_star ℓ i).mp (mem_pureClassRows.mp hℓ).1
    have hc := hcontr b (x i) (x_star i) hcons_i
    have hsum_eq :
        ∑ ℓ ∈ pureClassRows M b x_star i, (D ℓ).toReal *
            ‖WithLp.toLp 2 (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x i).ofLp) - x_star i‖ ^ 2 =
          (∑ ℓ ∈ pureClassRows M b x_star i, (D ℓ).toReal) * ‖x i - x_star i‖ ^ 2 -
            ∑ ℓ ∈ pureClassRows M b x_star i, (D ℓ).toReal * mrkResidual M b x ℓ i ^ 2 := by
      have hterm : ∀ ℓ ∈ pureClassRows M b x_star i,
          (D ℓ).toReal *
              ‖WithLp.toLp 2 (Matrix.kaczmarzStep (M ℓ) (b ℓ) (x i).ofLp) - x_star i‖ ^ 2 =
            (D ℓ).toReal * ‖x i - x_star i‖ ^ 2 -
              (D ℓ).toReal * mrkResidual M b x ℓ i ^ 2 := fun ℓ hℓ ↦ by
        rw [kaczmarzStep_norm_sq_eq_sub_residual (hM ℓ) (mem_pureClassRows.mp hℓ).1]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    linarith
  let lamOf : Fin (n + 1) → ℝ := fun i ↦ Classical.choose (hlam_exists i)
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty lamOf
  have hlamMin_pos : 0 < lamMin := by
    rw [Finset.lt_inf'_iff]; exact fun i _ ↦ (Classical.choose_spec (hlam_exists i)).1
  have hlamMin_le_one : lamMin ≤ 1 := by
    have h0 := Finset.inf'_le lamOf (Finset.mem_univ (0 : Fin (n + 1)))
    have h0_le : lamOf 0 ≤ ∑ ℓ ∈ pureClassRows M b x_star 0, (D ℓ).toReal :=
      (Classical.choose_spec (hlam_exists 0)).2.1
    have hsum_le : ∑ ℓ ∈ pureClassRows M b x_star 0, (D ℓ).toReal ≤ ∑ ℓ : Fin m, (D ℓ).toReal :=
      Finset.sum_le_univ_sum_of_nonneg fun ℓ ↦ ENNReal.toReal_nonneg
    rw [sum_pmf_toReal] at hsum_le; linarith
  let r₀ : ℝ := lamMin / (lamMin + 2)
  have hr₀_pos : 0 < r₀ := div_pos hlamMin_pos (by linarith)
  have hr₀_le : r₀ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  refine ⟨r₀, ε_sep, hr₀_pos, hr₀_le, hε_pos, fun r hr0 hr_lt ↦ ?_⟩
  let rawC₀ : ℝ := 1 - lamMin + r * (lamMin + 2)
  have hrawC₀_lt : rawC₀ < 1 := by
    have hr_mul : r * (lamMin + 2) < lamMin := by
      have hlt := mul_lt_mul_of_pos_right hr_lt (by linarith : 0 < lamMin + 2)
      rwa [div_mul_cancel₀ _ (by linarith)] at hlt
    dsimp only [rawC₀]; linarith
  let C₀ : ℝ := max rawC₀ (1 / 2)
  refine ⟨C₀, ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _), max_lt hrawC₀_lt (by norm_num)⟩,
    fun hr1 x hx ↦ ?_⟩
  obtain ⟨hclass_all, hpure_all⟩ := hsep x hx
  have hsum_rows := mrkKernel_row_sqError_sum_le hM b D r hr0 hr1 hclass_all
  have hpure_lower :
      lamMin * mrkSqError x_star x ≤
        ∑ ℓ : Fin m, (D ℓ).toReal * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 := by
    have hdisj :
        (Finset.univ.biUnion fun i : Fin (n + 1) ↦ pureClassRows M b x_star i) ⊆ Finset.univ :=
      Finset.subset_univ _
    have h1 :
        ∑ ℓ ∈ Finset.univ.biUnion (fun i : Fin (n + 1) ↦ pureClassRows M b x_star i),
            (D ℓ).toReal * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 ≤
          ∑ ℓ : Fin m, (D ℓ).toReal * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hdisj fun _ _ _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    have h2 :
        ∑ ℓ ∈ Finset.univ.biUnion (fun i : Fin (n + 1) ↦ pureClassRows M b x_star i),
            (D ℓ).toReal * mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 =
          ∑ i : Fin (n + 1), ∑ ℓ ∈ pureClassRows M b x_star i,
            (D ℓ).toReal * mrkResidual M b x ℓ i ^ 2 := by
      rw [Finset.sum_biUnion (fun i _ j _ hij ↦ pureClassRows_disjoint M b x_star hij)]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      rw [hpure_all i ℓ hℓ]
    have h3 : lamMin * mrkSqError x_star x ≤
        ∑ i : Fin (n + 1), ∑ ℓ ∈ pureClassRows M b x_star i,
          (D ℓ).toReal * mrkResidual M b x ℓ i ^ 2 := by
      rw [mrkSqError_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hlam_i := Finset.inf'_le lamOf (Finset.mem_univ i)
      have hle_i := (Classical.choose_spec (hlam_exists i)).2.2 x
      exact (mul_le_mul_of_nonneg_right hlam_i (sq_nonneg _)).trans hle_i
    linarith
  have h1r_nn : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hfinal_raw :
      (1 + 2 * r) * mrkSqError x_star x -
          (1 - r) * ∑ ℓ : Fin m, (D ℓ).toReal *
            mrkResidual M b x ℓ (mrkSelectMin M b x ℓ) ^ 2 ≤
        rawC₀ * mrkSqError x_star x := by
    have hm := mul_le_mul_of_nonneg_left hpure_lower h1r_nn
    dsimp only [rawC₀]
    linarith
  have hfinal_C₀ : rawC₀ * mrkSqError x_star x ≤ C₀ * mrkSqError x_star x :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mrkSqError_nonneg x_star x)
  exact hsum_rows.trans (hfinal_raw.trans hfinal_C₀)

end OneStepContraction

section ConditionalExpectationTheorem

variable {n d m : ℕ}

private def mrkStayPrefix (x_star : MRKState n d) (ε_sep : ℝ) (b : ℕ) :
    Set (ℕ → MRKState n d) :=
  {ω : ℕ → MRKState n d | ∀ j : ℕ, j < b → mrkSqError x_star (ω j) < ε_sep}

private lemma measurableSet_mrkStayPrefix_piLE (x_star : MRKState n d) (ε_sep : ℝ) :
    ∀ b : ℕ, MeasurableSet[Filtration.piLE b] (mrkStayPrefix x_star ε_sep (b + 1)) := by
  intro b
  have heq : mrkStayPrefix x_star ε_sep (b + 1) =
      ⋂ j : Fin (b + 1), {ω : ℕ → MRKState n d | mrkSqError x_star (ω j) < ε_sep} := by
    ext ω
    simp only [mrkStayPrefix, Set.mem_ofPred_eq, Set.mem_iInter, Fin.forall_iff]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ ?_
  have hj_meas : Measurable[Filtration.piLE b] (fun ω : ℕ → MRKState n d ↦ ω j) := by
    have hj_le : (j : ℕ) ≤ b := Nat.lt_succ_iff.mp j.2
    have hcomp : (fun ω : ℕ → MRKState n d ↦ ω j) =
        (fun u : Set.Iic b → MRKState n d ↦ u ⟨j, Set.mem_Iic.2 hj_le⟩) ∘
          Preorder.restrictLe b := rfl
    rw [hcomp]
    exact (measurable_pi_apply _).comp (comap_measurable _)
  exact measurableSet_lt ((measurable_mrkSqError x_star).comp hj_meas) measurable_const

private lemma measurableSet_mrkStayPrefix (x_star : MRKState n d) (ε_sep : ℝ) (b : ℕ) :
    MeasurableSet (mrkStayPrefix x_star ε_sep b) := by
  rcases b with _ | b
  · have : mrkStayPrefix x_star ε_sep 0 = Set.univ := by ext ω; simp [mrkStayPrefix]
    rw [this]; exact MeasurableSet.univ
  · exact Filtration.le _ b _ (measurableSet_mrkStayPrefix_piLE x_star ε_sep b)

private lemma mrk_stayPrefix_integral_le {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b_vec : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x_star : MRKState n d} {ε_sep C₀ : ℝ}
    (hC₀ : 0 ≤ C₀)
    (hstep : ∀ x : MRKState n d, mrkSqError x_star x < ε_sep →
      ∫ y, mrkSqError x_star y ∂mrkKernel M b_vec D r hr0 hr1 x ≤ C₀ * mrkSqError x_star x)
    (x₀ : MRKState n d) (b : ℕ) :
    ∫ ω in mrkStayPrefix x_star ε_sep b, mrkSqError x_star (ω b)
        ∂mrkPathLaw M b_vec D r hr0 hr1 x₀ ≤
      C₀ ^ b * mrkSqError x_star x₀ := by
  set μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
  induction b with
  | zero =>
    have huniv : mrkStayPrefix x_star ε_sep 0 = Set.univ := by ext ω; simp [mrkStayPrefix]
    rw [huniv, setIntegral_univ, pow_zero, one_mul]
    have hae : (fun ω : ℕ → MRKState n d ↦ mrkSqError x_star (ω 0)) =ᵐ[μ]
        fun _ ↦ mrkSqError x_star x₀ := by
      filter_upwards [markovChainLaw_dirac_ae_apply_zero (mrkKernel M b_vec D r hr0 hr1) x₀] with
        ω hω
      rw [hω]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_mul]
  | succ b ih =>
    have hInt_succ : Integrable (fun ω ↦ mrkSqError x_star (ω (b + 1))) μ :=
      integrable_mrkSqError_mrkPathLaw hM b_vec D r hr0 hr1 x_star x₀ (b + 1)
    let f : (ℕ → MRKState n d) → ℝ := fun y ↦ mrkSqError x_star (y 1)
    have hf_shift : (fun ω : ℕ → MRKState n d ↦ f ((shift (MRKState n d))^[b] ω)) =
        fun ω ↦ mrkSqError x_star (ω (b + 1)) := by
      ext ω
      simp [f, shift_iterate_apply, Nat.add_comm]
    have hshift_law :
        μ.map (shift (MRKState n d))^[b] =
          markovChainLaw (((mrkKernel M b_vec D r hr0 hr1) ^ b :
            Kernel (MRKState n d) (MRKState n d)) ∘ₘ Measure.dirac x₀)
            (mrkKernel M b_vec D r hr0 hr1) := by
      dsimp only [μ]
      rw [mrkPathLaw_def]
      exact Measure.markovChainLaw_map_shift_iterate (Measure.dirac x₀)
        (mrkKernel M b_vec D r hr0 hr1) b
    have hf_int : Integrable f
        (markovChainLaw (((mrkKernel M b_vec D r hr0 hr1) ^ b :
          Kernel (MRKState n d) (MRKState n d)) ∘ₘ Measure.dirac x₀)
          (mrkKernel M b_vec D r hr0 hr1)) := by
      rw [← hshift_law]
      refine (integrable_map_measure ?_ (measurable_shift_iterate b).aemeasurable).mpr ?_
      · exact ((measurable_mrkSqError x_star).comp (measurable_pi_apply 1)).aestronglyMeasurable
      · simpa [Function.comp_def, f, shift_iterate_apply, Nat.add_comm] using hInt_succ
    have hcond := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x₀)
      (mrkKernel M b_vec D r hr0 hr1) b hf_int
    have hcond_eval : ∀ x : MRKState n d,
        ∫ y, f y ∂markovChainLaw (Measure.dirac x) (mrkKernel M b_vec D r hr0 hr1) =
          ∫ z, mrkSqError x_star z ∂mrkKernel M b_vec D r hr0 hr1 x := fun x ↦ by
      have hmap1 :
          (markovChainLaw (Measure.dirac x) (mrkKernel M b_vec D r hr0 hr1)).map
              (fun y : ℕ → MRKState n d ↦ y 1) =
            mrkKernel M b_vec D r hr0 hr1 x := by
        rw [markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero,
          Measure.dirac_bind (Kernel.measurable _)]
      have hmeas1 : Measurable (fun y : ℕ → MRKState n d ↦ y 1) := measurable_pi_apply 1
      have hm_err : AEStronglyMeasurable (mrkSqError x_star) (mrkKernel M b_vec D r hr0 hr1 x) :=
        (measurable_mrkSqError x_star).aestronglyMeasurable
      rw [← hmap1] at hm_err
      have eq1 : ∫ y, f y ∂markovChainLaw (Measure.dirac x) (mrkKernel M b_vec D r hr0 hr1) =
          ∫ y, mrkSqError x_star (y 1)
            ∂markovChainLaw (Measure.dirac x) (mrkKernel M b_vec D r hr0 hr1) := rfl
      rw [eq1, ← integral_map hmeas1.aemeasurable hm_err, hmap1]
    simp_rw [hcond_eval, hf_shift] at hcond
    have hB_piLE : MeasurableSet[Filtration.piLE b] (mrkStayPrefix x_star ε_sep (b + 1)) :=
      measurableSet_mrkStayPrefix_piLE x_star ε_sep b
    have hB_meas : MeasurableSet (mrkStayPrefix x_star ε_sep (b + 1)) :=
      Filtration.le _ b _ hB_piLE
    have hset_eq :
        ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), mrkSqError x_star (ω (b + 1)) ∂μ =
          ∫ ω in mrkStayPrefix x_star ε_sep (b + 1),
            ∫ z, mrkSqError x_star z ∂mrkKernel M b_vec D r hr0 hr1 (ω b) ∂μ := by
      rw [← setIntegral_condExp (Filtration.le _ b) hInt_succ hB_piLE]
      exact setIntegral_congr_ae hB_meas (hcond.mono fun ω hω _ ↦ hω)
    have hpt_le : ∀ ω ∈ mrkStayPrefix x_star ε_sep (b + 1),
        ∫ z, mrkSqError x_star z ∂mrkKernel M b_vec D r hr0 hr1 (ω b) ≤
          C₀ * mrkSqError x_star (ω b) := fun ω hω ↦ hstep (ω b) (hω b (Nat.lt_succ_self b))
    have hInt_b : Integrable (fun ω ↦ mrkSqError x_star (ω b)) μ :=
      integrable_mrkSqError_mrkPathLaw hM b_vec D r hr0 hr1 x_star x₀ b
    have hInt_cond : Integrable (fun ω ↦
        ∫ z, mrkSqError x_star z ∂mrkKernel M b_vec D r hr0 hr1 (ω b)) μ := by
      have hi_cond := integrable_condExp (μ := μ)
        (m := Filtration.piLE b) (f := fun ω ↦ mrkSqError x_star (ω (b + 1)))
      exact hi_cond.congr hcond
    have hmono1 :
        ∫ ω in mrkStayPrefix x_star ε_sep (b + 1),
            ∫ z, mrkSqError x_star z ∂mrkKernel M b_vec D r hr0 hr1 (ω b) ∂μ ≤
          ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), C₀ * mrkSqError x_star (ω b) ∂μ := by
      refine setIntegral_mono_on hInt_cond.integrableOn (hInt_b.const_mul C₀).integrableOn
        hB_meas hpt_le
    have hsub : mrkStayPrefix x_star ε_sep (b + 1) ⊆ mrkStayPrefix x_star ε_sep b :=
      fun ω hω j hj ↦ hω j (Nat.lt_succ_of_lt hj)
    have hmono2 :
        ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), mrkSqError x_star (ω b) ∂μ ≤
          ∫ ω in mrkStayPrefix x_star ε_sep b, mrkSqError x_star (ω b) ∂μ :=
      setIntegral_mono_set hInt_b.integrableOn
        (ae_of_all _ fun ω ↦ mrkSqError_nonneg x_star (ω b))
        (Eventually.of_forall hsub)
    calc ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), mrkSqError x_star (ω (b + 1)) ∂μ
        = ∫ ω in mrkStayPrefix x_star ε_sep (b + 1),
            ∫ z, mrkSqError x_star z ∂mrkKernel M b_vec D r hr0 hr1 (ω b) ∂μ := hset_eq
      _ ≤ ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), C₀ * mrkSqError x_star (ω b) ∂μ := hmono1
      _ = C₀ * ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), mrkSqError x_star (ω b) ∂μ :=
          integral_const_mul C₀ _
      _ ≤ C₀ * ∫ ω in mrkStayPrefix x_star ε_sep b, mrkSqError x_star (ω b) ∂μ :=
          mul_le_mul_of_nonneg_left hmono2 hC₀
      _ ≤ C₀ * (C₀ ^ b * mrkSqError x_star x₀) := mul_le_mul_of_nonneg_left ih hC₀
      _ = C₀ ^ (b + 1) * mrkSqError x_star x₀ := by ring

private lemma mrk_exit_event_prob_le {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b_vec : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x_star : MRKState n d} {ε_sep C₀ ε : ℝ}
    (hε_sep : 0 < ε_sep) (hC₀ : C₀ ∈ Set.Ioo (0 : ℝ) 1) (hε_pos : 0 < ε)
    (hstep : ∀ x : MRKState n d, mrkSqError x_star x < ε_sep →
      ∫ y, mrkSqError x_star y ∂mrkKernel M b_vec D r hr0 hr1 x ≤ C₀ * mrkSqError x_star x)
    (x₀ : MRKState n d) (hx₀ : mrkSqError x_star x₀ < ε) :
    (mrkPathLaw M b_vec D r hr0 hr1 x₀).real
        ({ω | ∀ a : ℕ, mrkSqError x_star (ω a) < ε_sep}ᶜ) ≤
      (1 - C₀)⁻¹ * (ε / ε_sep) := by
  set μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
  let A_δ : Set (ℕ → MRKState n d) := {ω | ∀ a : ℕ, mrkSqError x_star (ω a) < ε_sep}
  let E : ℕ → Set (ℕ → MRKState n d) := fun a ↦
    mrkStayPrefix x_star ε_sep a ∩ {ω | ε_sep ≤ mrkSqError x_star (ω a)}
  have hcompl_sub : A_δᶜ ⊆ ⋃ a : ℕ, E a := fun ω hω ↦ by
    simp only [A_δ, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    let a := Nat.find hω
    refine Set.mem_iUnion.mpr ⟨a, fun j hj ↦ ?_, Nat.find_spec hω⟩
    by_contra hnot
    push Not at hnot
    exact Nat.find_min hω hj hnot
  have hE_prob : ∀ a : ℕ, μ (E a) ≤ ENNReal.ofReal (C₀ ^ a * ε / ε_sep) := fun a ↦ by
    have hInt_ind : Integrable
        ((mrkStayPrefix x_star ε_sep a).indicator fun ω ↦ mrkSqError x_star (ω a)) μ :=
      (integrable_mrkSqError_mrkPathLaw hM b_vec D r hr0 hr1 x_star x₀ a).indicator
        (measurableSet_mrkStayPrefix x_star ε_sep a)
    have hnn_ind : 0 ≤ᵐ[μ]
        ((mrkStayPrefix x_star ε_sep a).indicator fun ω ↦ mrkSqError x_star (ω a)) :=
      ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ mrkSqError_nonneg _ _) _
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hnn_ind hInt_ind ε_sep
    have hsub_ge : E a ⊆ {ω | ε_sep ≤
        ((mrkStayPrefix x_star ε_sep a).indicator fun ω ↦ mrkSqError x_star (ω a)) ω} := by
      intro ω ⟨hpre, hge⟩
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hpre]
      exact hge
    have hreal_le : ε_sep * μ.real (E a) ≤
        ∫ ω in mrkStayPrefix x_star ε_sep a, mrkSqError x_star (ω a) ∂μ := by
      have hm1 := measureReal_mono (μ := μ) hsub_ge
      rw [← integral_indicator (measurableSet_mrkStayPrefix x_star ε_sep a)]
      exact (mul_le_mul_of_nonneg_left hm1 hε_sep.le).trans hmarkov
    have hstay := mrk_stayPrefix_integral_le hM b_vec D r hr0 hr1 hC₀.1.le hstep x₀ a
    have herr_le := mul_le_mul_of_nonneg_left hx₀.le (pow_nonneg hC₀.1.le a)
    have hreal_bd : μ.real (E a) ≤ C₀ ^ a * ε / ε_sep := by
      rw [le_div_iff₀ hε_sep, mul_comm]; linarith
    rw [← ofReal_measureReal (μ := μ) (s := E a)]
    exact ENNReal.ofReal_le_ofReal hreal_bd
  have hsumm : Summable (fun a : ℕ ↦ C₀ ^ a * ε / ε_sep) := by
    have heq : (fun a : ℕ ↦ C₀ ^ a * ε / ε_sep) = fun a ↦ C₀ ^ a * (ε / ε_sep) :=
      funext fun a ↦ by ring
    rw [heq]; exact (summable_geometric_of_lt_one hC₀.1.le hC₀.2).mul_right (ε / ε_sep)
  have htsum_eq : ∑' a : ℕ, C₀ ^ a * ε / ε_sep = (1 - C₀)⁻¹ * (ε / ε_sep) := by
    have heq : (fun a : ℕ ↦ C₀ ^ a * ε / ε_sep) = fun a ↦ C₀ ^ a * (ε / ε_sep) :=
      funext fun a ↦ by ring
    rw [heq, tsum_mul_right, tsum_geometric_of_lt_one hC₀.1.le hC₀.2]
  have h1 : μ A_δᶜ ≤ ENNReal.ofReal ((1 - C₀)⁻¹ * (ε / ε_sep)) := by
    calc μ A_δᶜ ≤ ∑' a : ℕ, μ (E a) := (measure_mono hcompl_sub).trans (measure_iUnion_le E)
      _ ≤ ∑' a : ℕ, ENNReal.ofReal (C₀ ^ a * ε / ε_sep) := tsum_le_tsum hE_prob
      _ = ENNReal.ofReal ((1 - C₀)⁻¹ * (ε / ε_sep)) := by
          rw [← htsum_eq]
          exact (ENNReal.ofReal_tsum_of_nonneg (fun a ↦ div_nonneg
            (mul_nonneg (pow_nonneg hC₀.1.le a) hε_pos.le) hε_sep.le) hsumm).symm
  have hnn : 0 ≤ (1 - C₀)⁻¹ * (ε / ε_sep) :=
    mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hC₀.2).le) (div_nonneg hε_pos.le hε_sep.le)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq (ENNReal.toReal_ofReal hnn)

private lemma ae_tendsto_mrkSqError_zero_of_cond_geom {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b_vec : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x_star x₀ : MRKState n d} {A_δ : Set (ℕ → MRKState n d)}
    (hA_ne_zero : (mrkPathLaw M b_vec D r hr0 hr1 x₀) A_δ ≠ 0) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hcond_bd : ∀ b : ℕ,
      ∫ ω, mrkSqError x_star (ω b) ∂((mrkPathLaw M b_vec D r hr0 hr1 x₀)[|A_δ]) ≤
        c ^ b * mrkSqError x_star x₀) :
    ∀ᵐ ω ∂((mrkPathLaw M b_vec D r hr0 hr1 x₀)[|A_δ]),
      Tendsto (fun b : ℕ ↦ mrkSqError x_star (ω b)) atTop (𝓝 0) := by
  set μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
  have hlintegral_b : ∀ b : ℕ,
      ∫⁻ ω, ENNReal.ofReal (mrkSqError x_star (ω b)) ∂(μ[|A_δ]) ≤
        ENNReal.ofReal (c ^ b * mrkSqError x_star x₀) := fun b ↦ by
    have hInt_cond : Integrable (fun ω ↦ mrkSqError x_star (ω b)) (μ[|A_δ]) := by
      have hInt_b := integrable_mrkSqError_mrkPathLaw hM b_vec D r hr0 hr1 x_star x₀ b
      have hEq : μ[|A_δ] = (μ A_δ)⁻¹ • μ.restrict A_δ := rfl
      rw [hEq]
      exact (hInt_b.restrict).smul_measure (ENNReal.inv_ne_top.mpr hA_ne_zero)
    rw [← ofReal_integral_eq_lintegral_ofReal hInt_cond
      (ae_of_all _ fun ω ↦ mrkSqError_nonneg x_star (ω b))]
    exact ENNReal.ofReal_le_ofReal (hcond_bd b)
  have hm_b : ∀ b : ℕ, Measurable fun ω : ℕ → MRKState n d ↦
      ENNReal.ofReal (mrkSqError x_star (ω b)) := fun b ↦
    ENNReal.measurable_ofReal.comp ((measurable_mrkSqError x_star).comp (measurable_pi_apply b))
  have htsum_lt :
      ∫⁻ ω, ∑' b : ℕ, ENNReal.ofReal (mrkSqError x_star (ω b)) ∂(μ[|A_δ]) < ⊤ := by
    rw [lintegral_tsum fun b ↦ (hm_b b).aemeasurable]
    have hsum_le := tsum_le_tsum hlintegral_b
    have hsum_real : Summable (fun b : ℕ ↦ c ^ b * mrkSqError x_star x₀) :=
      (summable_geometric_of_lt_one hc0.le hc1).mul_right _
    have hfin : ∑' b : ℕ, ENNReal.ofReal (c ^ b * mrkSqError x_star x₀) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun b ↦ mul_nonneg (pow_nonneg hc0.le b) (mrkSqError_nonneg x_star x₀)) hsum_real]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hsum_le hfin
  have hae_fin : ∀ᵐ ω ∂(μ[|A_δ]), ∑' b : ℕ, ENNReal.ofReal (mrkSqError x_star (ω b)) ≠ ⊤ := by
    filter_upwards [ae_lt_top (Measurable.tsum hm_b) htsum_lt.ne] with ω hω
    exact hω.ne
  filter_upwards [hae_fin] with ω hω
  have hsumm : Summable (fun b : ℕ ↦ mrkSqError x_star (ω b)) :=
    (ENNReal.summable_toReal hω).congr fun b ↦
      ENNReal.toReal_ofReal (mrkSqError_nonneg x_star (ω b))
  exact hsumm.tendsto_atTop_zero

/-- Staying-event construction: given one-step contraction rate `C₀ ∈ (0, 1)` on `{e < ε_sep}`,
target rate `c ∈ (C₀, 1)`, and failure tolerance `δ > 0`, there exists `ε > 0` such that
whenever `mrkSqError x_star x₀ < ε`, the global staying event
`A_δ := {ω | ∀ a, mrkSqError x_star (ω a) < ε_sep}` has probability at least `1 - δ`, satisfies
`𝔼[e_b | A_δ] ≤ c ^ b * e_0` for all `b : ℕ`, and satisfies `e_b → 0` almost surely under the
conditioned law `(mrkPathLaw M b D r hr0 hr1 x₀)[|A_δ]`. -/
theorem exists_mrk_basin_staying_prob {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) (b_vec : Fin m → ℝ) (D : PMF (Fin m)) (r : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {x_star : MRKState n d} {ε_sep C₀ : ℝ}
    (hε_sep : 0 < ε_sep) (hC₀ : C₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hstep : ∀ x : MRKState n d, mrkSqError x_star x < ε_sep →
      ∫ y, mrkSqError x_star y ∂mrkKernel M b_vec D r hr0 hr1 x ≤ C₀ * mrkSqError x_star x)
    {c : ℝ} (hc : c ∈ Set.Ioo C₀ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε_sep ∧
      ∀ x₀ : MRKState n d, mrkSqError x_star x₀ < ε →
        let μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
        let A_δ : Set (ℕ → MRKState n d) := {ω | ∀ a : ℕ, mrkSqError x_star (ω a) < ε_sep}
        MeasurableSet A_δ ∧ 1 - δ ≤ μ.real A_δ ∧ 1 / 2 ≤ μ.real A_δ ∧
          (∀ b : ℕ, ∫ ω, mrkSqError x_star (ω b) ∂(μ[|A_δ]) ≤ c ^ b * mrkSqError x_star x₀) ∧
          (∀ᵐ ω ∂(μ[|A_δ]), Tendsto (fun b : ℕ ↦ mrkSqError x_star (ω b)) atTop (𝓝 0)) := by
  let η : ℝ := min δ (min (1 - C₀ / c) (1 / 2))
  have hc_pos : 0 < c := lt_trans hC₀.1 hc.1
  have h1_sub_div : 0 < 1 - C₀ / c := sub_pos.mpr ((div_lt_one hc_pos).mpr hc.1)
  have hη_pos : 0 < η := lt_min hδ (lt_min h1_sub_div (by norm_num))
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_c : η ≤ 1 - C₀ / c := (min_le_right _ _).trans (min_le_left _ _)
  have hη_le_half : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let ε : ℝ := min ε_sep (η * (1 - C₀) * ε_sep)
  have hε_pos : 0 < ε := lt_min hε_sep (mul_pos (mul_pos hη_pos (sub_pos.mpr hC₀.2)) hε_sep)
  refine ⟨ε, hε_pos, min_le_left _ _, fun x₀ hx₀ ↦ ?_⟩
  dsimp only
  set μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
  let A_δ : Set (ℕ → MRKState n d) := {ω | ∀ a : ℕ, mrkSqError x_star (ω a) < ε_sep}
  have hA_meas : MeasurableSet A_δ := by
    have heq : A_δ = ⋂ a : ℕ, {ω | mrkSqError x_star (ω a) < ε_sep} := by ext ω; simp [A_δ]
    rw [heq]
    exact MeasurableSet.iInter fun a ↦
      measurableSet_lt ((measurable_mrkSqError x_star).comp (measurable_pi_apply a))
        measurable_const
  have hcompl_le_real : μ.real A_δᶜ ≤ η := by
    have hbd := mrk_exit_event_prob_le hM b_vec D r hr0 hr1 hε_sep hC₀ hε_pos hstep x₀ hx₀
    have hε_bd : ε ≤ η * (1 - C₀) * ε_sep := min_le_right _ _
    have h1C₀ : 0 < 1 - C₀ := sub_pos.mpr hC₀.2
    have h6 : (1 - C₀)⁻¹ * (ε / ε_sep) ≤ η := by
      calc (1 - C₀)⁻¹ * (ε / ε_sep)
          ≤ (1 - C₀)⁻¹ * ((η * (1 - C₀) * ε_sep) / ε_sep) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hε_bd hε_sep.le)
                (inv_nonneg.mpr h1C₀.le)
        _ = η := by field_simp [h1C₀.ne', hε_sep.ne']
    exact hbd.trans h6
  have hA_prob : 1 - η ≤ μ.real A_δ := by
    have := probReal_compl_eq_one_sub (μ := μ) hA_meas; linarith
  have hA_ge_delta : 1 - δ ≤ μ.real A_δ := by linarith
  have hA_ge_half : 1 / 2 ≤ μ.real A_δ := by linarith
  have hA_ne_zero : μ A_δ ≠ 0 := fun h0 ↦ by
    have hreal0 : μ.real A_δ = 0 := by simp [measureReal_def, h0]
    linarith
  have hcond_bd : ∀ b : ℕ,
      ∫ ω, mrkSqError x_star (ω b) ∂(μ[|A_δ]) ≤ c ^ b * mrkSqError x_star x₀ := by
    intro b
    rcases b with _ | b
    · have : IsProbabilityMeasure (μ[|A_δ]) := cond_isProbabilityMeasure hA_ne_zero
      have hae_cond : ∀ᵐ ω ∂(μ[|A_δ]), ω 0 = x₀ := cond_absolutelyContinuous
        (markovChainLaw_dirac_ae_apply_zero (mrkKernel M b_vec D r hr0 hr1) x₀)
      have hconst : (fun ω : ℕ → MRKState n d ↦ mrkSqError x_star (ω 0)) =ᵐ[μ[|A_δ]]
          fun _ ↦ mrkSqError x_star x₀ := hae_cond.mono fun ω hω ↦ by dsimp only; rw [hω]
      rw [integral_congr_ae hconst, integral_const, smul_eq_mul, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_mul, pow_zero, one_mul]
    · have hInt_b := integrable_mrkSqError_mrkPathLaw hM b_vec D r hr0 hr1 x_star x₀ (b + 1)
      have hset_mono :
          ∫ ω in A_δ, mrkSqError x_star (ω (b + 1)) ∂μ ≤
            ∫ ω in mrkStayPrefix x_star ε_sep (b + 1), mrkSqError x_star (ω (b + 1)) ∂μ :=
        setIntegral_mono_set hInt_b.integrableOn
          (ae_of_all _ fun ω ↦ mrkSqError_nonneg x_star (ω (b + 1)))
          (Eventually.of_forall fun ω hω j _ ↦ hω j)
      have hstay_b := mrk_stayPrefix_integral_le hM b_vec D r hr0 hr1 hC₀.1.le hstep x₀ (b + 1)
      have hscaled := Measure.toNNReal_smul_integral_cond_eq_setIntegral μ A_δ
        (fun ω ↦ mrkSqError x_star (ω (b + 1))) (measure_ne_top μ A_δ)
      have hreal_mul :
          μ.real A_δ * ∫ ω, mrkSqError x_star (ω (b + 1)) ∂(μ[|A_δ]) =
            ∫ ω in A_δ, mrkSqError x_star (ω (b + 1)) ∂μ := by
        simpa [NNReal.smul_def, smul_eq_mul, measureReal_def, ENNReal.coe_toNNReal_eq_toReal]
          using hscaled
      have hA_pos : 0 < μ.real A_δ := by linarith
      have hC₀_div_le : C₀ ^ (b + 1) / μ.real A_δ ≤ c ^ (b + 1) := by
        have h1_c : C₀ / c ≤ μ.real A_δ := by linarith
        calc C₀ ^ (b + 1) / μ.real A_δ
            ≤ C₀ ^ (b + 1) / (C₀ / c) :=
                div_le_div_of_nonneg_left (pow_nonneg hC₀.1.le _) (div_pos hC₀.1 hc_pos) h1_c
          _ = C₀ ^ b * c := by rw [pow_succ]; field_simp [hC₀.1.ne', hc_pos.ne']
          _ ≤ c ^ b * c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀.1.le hc.1.le b)
              hc_pos.le
          _ = c ^ (b + 1) := by rw [pow_succ]
      calc ∫ ω, mrkSqError x_star (ω (b + 1)) ∂(μ[|A_δ])
          = (∫ ω in A_δ, mrkSqError x_star (ω (b + 1)) ∂μ) / μ.real A_δ := by
              rw [← hreal_mul, mul_div_cancel_left₀ _ hA_pos.ne']
        _ ≤ (C₀ ^ (b + 1) * mrkSqError x_star x₀) / μ.real A_δ :=
              div_le_div_of_nonneg_right (hset_mono.trans hstay_b) hA_pos.le
        _ = (C₀ ^ (b + 1) / μ.real A_δ) * mrkSqError x_star x₀ := by ring
        _ ≤ c ^ (b + 1) * mrkSqError x_star x₀ :=
              mul_le_mul_of_nonneg_right hC₀_div_le (mrkSqError_nonneg x_star x₀)
  exact ⟨hA_meas, hA_ge_delta, hA_ge_half, hcond_bd,
    ae_tendsto_mrkSqError_zero_of_cond_geom hM b_vec D r hr0 hr1 hA_ne_zero hc_pos hc.2 hcond_bd⟩

/-- **Conditional expected MRK convergence**: under `0 < d`, nonzero rows, full-support row
sampling `D`, `IsConsistentMultiSystem`, and `IsUniqueUpToRelabeling`, for sufficiently small
`r ≥ 0` there exists `C₀ ∈ (0, 1)` (depending on `M, b, D, x_star, n, r`) such that for any
chosen `c ∈ (C₀, 1)` and `δ > 0`, there exists `ε > 0` so that whenever `mrkSqError x_star x₀ < ε`,
there is a measurable event `A_δ` occurring with probability at least `1 - δ` such that
`𝔼[e_b | A_δ] ≤ c ^ b * e_0` for all `b : ℕ` (and `e_b → 0` almost surely under `A_δ`). -/
theorem condExp_mrk_convergence (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b_vec : Fin m → ℝ} {D : PMF (Fin m)}
    (hD : ∀ ℓ : Fin m, 0 < D ℓ) {x_star : MRKState n d}
    (hcons : IsConsistentMultiSystem M b_vec x_star)
    (huniq : IsUniqueUpToRelabeling M b_vec x_star) :
    ∃ r₀, ∃ hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr_lt : r < r₀),
        let hr1 : r ≤ 1 := (hr_lt.trans hr₀.2).le
        ∃ C₀ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ c ∈ Set.Ioo C₀ 1, ∀ δ : ℝ, 0 < δ →
            ∃ ε : ℝ, 0 < ε ∧
              ∀ x₀ : MRKState n d, mrkSqError x_star x₀ < ε →
                let μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
                ∃ A_δ : Set (ℕ → MRKState n d),
                  MeasurableSet A_δ ∧ 1 - δ ≤ μ.real A_δ ∧
                    (∀ b : ℕ,
                      ∫ ω, mrkSqError x_star (ω b) ∂(μ[|A_δ]) ≤ c ^ b * mrkSqError x_star x₀) ∧
                    (∀ᵐ ω ∂(μ[|A_δ]),
                      Tendsto (fun b : ℕ ↦ mrkSqError x_star (ω b)) atTop (𝓝 0)) := by
  obtain ⟨r₀, ε_sep, hr₀_pos, hr₀_le, hε_sep, hrate⟩ :=
    exists_mrk_local_contraction_rate hd hM hD hcons huniq
  let r₀' : ℝ := min r₀ (1 / 2)
  have hr₀'_mem : r₀' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hr₀_pos (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine ⟨r₀', hr₀'_mem, fun r hr0 hr_lt ↦ ?_⟩
  have hr_lt' : r < r₀ := lt_of_lt_of_le hr_lt (min_le_left _ _)
  obtain ⟨C₀, hC₀_mem, hstep⟩ := hrate r hr0 hr_lt'
  have hr1 : r ≤ 1 := (hr_lt.trans hr₀'_mem.2).le
  refine ⟨C₀, hC₀_mem, fun c hc δ hδ ↦ ?_⟩
  obtain ⟨ε, hε_pos, _, hres⟩ :=
    exists_mrk_basin_staying_prob hM b_vec D r hr0 hr1 hε_sep hC₀_mem (hstep hr1) hc hδ
  refine ⟨ε, hε_pos, fun x₀ hx₀ ↦ ?_⟩
  have h := hres x₀ hx₀
  exact ⟨_, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

private lemma measurableSet_tendsto_mrkSqError_zero (x_star : MRKState n d) :
    MeasurableSet {y : ℕ → MRKState n d |
      Tendsto (fun b : ℕ ↦ mrkSqError x_star (y b)) atTop (𝓝 0)} := by
  have heq :
      {y : ℕ → MRKState n d | Tendsto (fun b : ℕ ↦ mrkSqError x_star (y b)) atTop (𝓝 0)} =
        ⋂ q : ℕ, ⋃ N : ℕ, ⋂ b : ℕ, ⋂ (_ : N ≤ b),
          {y : ℕ → MRKState n d | mrkSqError x_star (y b) < (q + 1 : ℝ)⁻¹} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iInter, Set.mem_iUnion,
      Metric.tendsto_atTop, Real.dist_eq, sub_zero]
    constructor
    · intro ht q
      obtain ⟨N, hN⟩ := ht ((q + 1 : ℝ)⁻¹) (by positivity)
      exact ⟨N, fun b hb ↦ by
        have hlt := hN b hb
        rwa [abs_of_nonneg (mrkSqError_nonneg x_star (y b))] at hlt⟩
    · intro h ε hε
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h q
      refine ⟨N, fun b hb ↦ ?_⟩
      rw [abs_of_nonneg (mrkSqError_nonneg x_star (y b))]
      exact (hN b hb).trans (by simpa [one_div] using hq)
  rw [heq]
  exact MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun N ↦
    MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt ((measurable_mrkSqError x_star).comp (measurable_pi_apply b))
        measurable_const

/-- Arbitrary-step `k` Markov-shift conditional expected convergence: along a trajectory starting
from any `x₀ : MRKState n d`, conditioned on any positive-probability history event
`B ∈ Filtration.piLE k` whose time-`k` value equals `x_k` with `mrkSqError x_star x_k < ε`
(for example `{ω | ω k = x_k}`), the shifted staying event `A_δ` occurs with conditional
probability at least `1 - δ`, satisfies `𝔼[e_{k+b} | B ∩ A_δ] ≤ c ^ b * e_k` for all `b : ℕ`,
and satisfies `e_{k+b} → 0` almost surely on `B ∩ A_δ`. -/
theorem condExp_mrk_convergence_at_step (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b_vec : Fin m → ℝ} {D : PMF (Fin m)}
    (hD : ∀ ℓ : Fin m, 0 < D ℓ) {x_star : MRKState n d}
    (hcons : IsConsistentMultiSystem M b_vec x_star)
    (huniq : IsUniqueUpToRelabeling M b_vec x_star) :
    ∃ r₀, ∃ hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr_lt : r < r₀),
        let hr1 : r ≤ 1 := (hr_lt.trans hr₀.2).le
        ∃ C₀ ∈ Set.Ioo (0 : ℝ) 1,
          ∀ c ∈ Set.Ioo C₀ 1, ∀ δ : ℝ, 0 < δ →
            ∃ ε : ℝ, 0 < ε ∧
              ∀ (x₀ : MRKState n d) (k : ℕ) (x_k : MRKState n d)
                {B : Set (ℕ → MRKState n d)},
                MeasurableSet[Filtration.piLE k] B →
                (mrkPathLaw M b_vec D r hr0 hr1 x₀) B ≠ 0 →
                (∀ ω ∈ B, ω k = x_k) →
                mrkSqError x_star x_k < ε →
                ∃ A_δ : Set (ℕ → MRKState n d),
                  MeasurableSet A_δ ∧
                    1 - δ ≤ ((mrkPathLaw M b_vec D r hr0 hr1 x₀)[|B]).real A_δ ∧
                    (∀ b : ℕ,
                      ∫ ω, mrkSqError x_star (ω (k + b))
                          ∂((mrkPathLaw M b_vec D r hr0 hr1 x₀)[|B ∩ A_δ]) ≤
                        c ^ b * mrkSqError x_star x_k) ∧
                    (∀ᵐ ω ∂((mrkPathLaw M b_vec D r hr0 hr1 x₀)[|B ∩ A_δ]),
                      Tendsto (fun b : ℕ ↦ mrkSqError x_star (ω (k + b))) atTop (𝓝 0)) := by
  obtain ⟨r₀, ε_sep, hr₀_pos, hr₀_le, hε_sep, hrate⟩ :=
    exists_mrk_local_contraction_rate hd hM hD hcons huniq
  let r₀' : ℝ := min r₀ (1 / 2)
  have hr₀'_mem : r₀' ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min hr₀_pos (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine ⟨r₀', hr₀'_mem, fun r hr0 hr_lt ↦ ?_⟩
  have hr_lt' : r < r₀ := lt_of_lt_of_le hr_lt (min_le_left _ _)
  obtain ⟨C₀, hC₀_mem, hstep⟩ := hrate r hr0 hr_lt'
  have hr1 : r ≤ 1 := (hr_lt.trans hr₀'_mem.2).le
  refine ⟨C₀, hC₀_mem, fun c hc δ hδ ↦ ?_⟩
  obtain ⟨ε, hε_pos, _, hres⟩ :=
    exists_mrk_basin_staying_prob hM b_vec D r hr0 hr1 hε_sep hC₀_mem (hstep hr1) hc hδ
  refine ⟨ε, hε_pos, fun x₀ k x_k {B} hB_piLE hB_ne hB_val hxk ↦ ?_⟩
  set μ := mrkPathLaw M b_vec D r hr0 hr1 x₀
  have hB_meas : MeasurableSet B := Filtration.le _ k _ hB_piLE
  let A₀ : Set (ℕ → MRKState n d) := {y | ∀ a : ℕ, mrkSqError x_star (y a) < ε_sep}
  let A_δ : Set (ℕ → MRKState n d) := {ω | ∀ a : ℕ, mrkSqError x_star (ω (k + a)) < ε_sep}
  obtain ⟨hA₀_meas, hA₀_prob, _, hA₀_cond, hA₀_ae⟩ := hres x_k hxk
  have hA_shift : A_δ = (shift (MRKState n d))^[k] ⁻¹' A₀ := by
    ext ω
    simp [A_δ, A₀, shift_iterate_apply, Nat.add_comm]
  have hA_meas : MeasurableSet A_δ := by
    rw [hA_shift]
    exact hA₀_meas.preimage (measurable_shift_iterate k)
  rw [Filtration.piLE_eq_comap_prefix] at hB_piLE
  obtain ⟨B_pre, hB_pre, rfl⟩ := hB_piLE
  set B_evt := (fun (ω : ℕ → MRKState n d) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' B_pre
  have hshift_eq :
      (μ.restrict B_evt).map (shift (MRKState n d))^[k] =
        markovChainLaw ((μ.restrict B_evt).map fun ω ↦ ω k)
          (mrkKernel M b_vec D r hr0 hr1) := by
    dsimp only [μ]
    rw [mrkPathLaw_def]
    exact Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x₀)
      (mrkKernel M b_vec D r hr0 hr1) k hB_pre
  have hmap_k :
      (μ.restrict B_evt).map (fun ω : ℕ → MRKState n d ↦ ω k) = μ B_evt • Measure.dirac x_k := by
    ext S hS
    rw [Measure.map_apply (measurable_pi_apply k) hS,
      Measure.restrict_apply (hS.preimage (measurable_pi_apply k)),
      smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS]
    by_cases hx : x_k ∈ S
    · have hinter : (fun ω : ℕ → MRKState n d ↦ ω k) ⁻¹' S ∩ B_evt = B_evt := by
        ext ω
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simpa [hB_val ω h] using hx, h⟩⟩
      rw [hinter, Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    · have hinter : (fun ω : ℕ → MRKState n d ↦ ω k) ⁻¹' S ∩ B_evt = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hSmem hBmem
        exact hx (hB_val ω hBmem ▸ hSmem)
      rw [hinter, measure_empty, Set.indicator_of_notMem hx, mul_zero]
  have hchain_smul :
      markovChainLaw (μ B_evt • Measure.dirac x_k) (mrkKernel M b_vec D r hr0 hr1) =
        μ B_evt • mrkPathLaw M b_vec D r hr0 hr1 x_k := by
    rw [mrkPathLaw_def, Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp]
    ext S hS
    rw [smul_apply, smul_eq_mul, Measure.bind_apply hS (Kernel.aemeasurable _),
      Measure.bind_apply hS (Kernel.aemeasurable _), lintegral_smul_measure, smul_eq_mul]
  have hcond_map :
      (μ[|B_evt]).map (shift (MRKState n d))^[k] = mrkPathLaw M b_vec D r hr0 hr1 x_k := by
    rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_shift_iterate k).aemeasurable,
      hshift_eq, hmap_k, hchain_smul, smul_smul,
      ENNReal.inv_mul_cancel hB_ne (measure_ne_top μ B_evt), one_smul]
  have hreal_A : (μ[|B_evt]).real A_δ = (mrkPathLaw M b_vec D r hr0 hr1 x_k).real A₀ := by
    rw [measureReal_def, measureReal_def, hA_shift,
      ← Measure.map_apply (measurable_shift_iterate k) hA₀_meas, hcond_map]
  have hcond_inter : μ[|B_evt ∩ A_δ] = (μ[|B_evt])[|A_δ] :=
    (ProbabilityTheory.cond_cond_eq_cond_inter hB_meas hA_meas μ).symm
  have hcond_shift_map :
      (μ[|B_evt ∩ A_δ]).map (shift (MRKState n d))^[k] =
        (mrkPathLaw M b_vec D r hr0 hr1 x_k)[|A₀] := by
    rw [hcond_inter]
    ext S hS
    rw [Measure.map_apply (measurable_shift_iterate k) hS,
      cond_apply hA_meas, cond_apply hA₀_meas, hA_shift, ← Set.preimage_inter,
      ← Measure.map_apply (measurable_shift_iterate k) hA₀_meas,
      ← Measure.map_apply (measurable_shift_iterate k) (hA₀_meas.inter hS), hcond_map]
  refine ⟨A_δ, hA_meas, ?_, fun b ↦ ?_, ?_⟩
  · rw [hreal_A]; exact hA₀_prob
  · have hm_err : AEStronglyMeasurable (fun y : ℕ → MRKState n d ↦ mrkSqError x_star (y b))
        ((mrkPathLaw M b_vec D r hr0 hr1 x_k)[|A₀]) :=
      ((measurable_mrkSqError x_star).comp (measurable_pi_apply b)).aestronglyMeasurable
    rw [← hcond_shift_map] at hm_err
    have hint_eq :
        ∫ ω, mrkSqError x_star (ω (k + b)) ∂(μ[|B_evt ∩ A_δ]) =
          ∫ y, mrkSqError x_star (y b) ∂((mrkPathLaw M b_vec D r hr0 hr1 x_k)[|A₀]) := by
      rw [← hcond_shift_map, integral_map (measurable_shift_iterate k).aemeasurable hm_err]
      simp [shift_iterate_apply, Nat.add_comm]
    rw [hint_eq]
    exact hA₀_cond b
  · have hE₀_meas := measurableSet_tendsto_mrkSqError_zero x_star
    have hae_shift :
        ∀ᵐ ω ∂(μ[|B_evt ∩ A_δ]),
          Tendsto (fun b : ℕ ↦ mrkSqError x_star (((shift (MRKState n d))^[k] ω) b)) atTop
            (𝓝 0) :=
      (ae_map_iff (measurable_shift_iterate k).aemeasurable hE₀_meas).mp
        (by rw [hcond_shift_map]; exact hA₀_ae)
    filter_upwards [hae_shift] with ω hω
    simpa [shift_iterate_apply, Nat.add_comm] using hω

/-- **Permutation-basin convergence probability**: for `r ∈ [0, r')`, there exists a uniform
permutation-invariant threshold `ε_basin > 0` such that starting from any state `x` with
`mrkPermSqError x_star x < ε_basin`, the MRK trajectory converges to some relabeled solution
`x_star ∘ σ` with probability at least `1 / 2`. -/
theorem exists_mrk_perm_basin_prob (hd : 0 < d) {M : Matrix (Fin m) (Fin d) ℝ}
    (hM : ∀ ℓ : Fin m, M ℓ ≠ 0) {b_vec : Fin m → ℝ} {D : PMF (Fin m)}
    (hD : ∀ ℓ : Fin m, 0 < D ℓ) {x_star : MRKState n d}
    (hcons : IsConsistentMultiSystem M b_vec x_star)
    (huniq : IsUniqueUpToRelabeling M b_vec x_star) :
    ∃ r', ∃ hr' : r' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr_lt : r < r'),
        let hr1 : r ≤ 1 := (hr_lt.trans hr'.2).le
        ∃ ε_basin : ℝ, 0 < ε_basin ∧
          ∀ x : MRKState n d, mrkPermSqError x_star x < ε_basin →
            1 / 2 ≤ (mrkPathLaw M b_vec D r hr0 hr1 x).real
              {ω : ℕ → MRKState n d |
                ∃ σ : Equiv.Perm (Fin (n + 1)),
                  Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ σ))} := by
  classical
  have hconv_σ : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∃ rσ, ∃ hrσ : rσ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ (r : ℝ) (hr0 : 0 ≤ r) (hr_lt : r < rσ),
          let hr1 : r ≤ 1 := (hr_lt.trans hrσ.2).le
          ∃ εσ : ℝ, 0 < εσ ∧
            ∀ x : MRKState n d, mrkSqError (x_star ∘ σ) x < εσ →
              let μ := mrkPathLaw M b_vec D r hr0 hr1 x
              ∃ A : Set (ℕ → MRKState n d),
                MeasurableSet A ∧ 1 / 2 ≤ μ.real A ∧
                  (∀ᵐ ω ∂(μ[|A]),
                    Tendsto (fun b : ℕ ↦ mrkSqError (x_star ∘ σ) (ω b)) atTop (𝓝 0)) := by
    intro σ
    obtain ⟨rσ, hrσ_mem, hconv⟩ :=
      condExp_mrk_convergence hd hM hD (hcons.comp_perm σ) (huniq.comp_perm σ)
    refine ⟨rσ, hrσ_mem, fun r hr0 hr_lt ↦ ?_⟩
    obtain ⟨C₀, hC₀_mem, hbody⟩ := hconv r hr0 hr_lt
    let c : ℝ := (C₀ + 1) / 2
    have hc_mem : c ∈ Set.Ioo C₀ 1 :=
      ⟨by dsimp only [c]; linarith [hC₀_mem.2], by dsimp only [c]; linarith [hC₀_mem.2]⟩
    obtain ⟨εσ, hεσ_pos, hx⟩ := hbody c hc_mem (1 / 2) (by norm_num)
    refine ⟨εσ, hεσ_pos, fun x hx_err ↦ ?_⟩
    obtain ⟨A, hA_meas, hA_prob, _, hae⟩ := hx x hx_err
    refine ⟨A, hA_meas, by linarith, hae⟩
  let rOf : Equiv.Perm (Fin (n + 1)) → ℝ := fun σ ↦ Classical.choose (hconv_σ σ)
  let r' : ℝ := Finset.univ.inf' Finset.univ_nonempty rOf
  have hr'_pos : 0 < r' := by
    rw [Finset.lt_inf'_iff]
    exact fun σ _ ↦ (Classical.choose_spec (hconv_σ σ)).1.1
  have hr'_lt : r' < 1 :=
    (Finset.inf'_le rOf (Finset.mem_univ (Equiv.refl _))).trans_lt
      (Classical.choose_spec (hconv_σ (Equiv.refl _))).1.2
  refine ⟨r', ⟨hr'_pos, hr'_lt⟩, fun r hr0 hr_lt ↦ ?_⟩
  have hrate_σ : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ∃ εσ : ℝ, 0 < εσ ∧
        ∀ x : MRKState n d, mrkSqError (x_star ∘ σ) x < εσ →
          let μ := mrkPathLaw M b_vec D r hr0 (hr_lt.trans hr'_lt).le x
          ∃ A : Set (ℕ → MRKState n d),
            MeasurableSet A ∧ 1 / 2 ≤ μ.real A ∧
              (∀ᵐ ω ∂(μ[|A]),
                Tendsto (fun b : ℕ ↦ mrkSqError (x_star ∘ σ) (ω b)) atTop (𝓝 0)) := fun σ ↦ by
    have hr_lt_σ : r < rOf σ := hr_lt.trans_le (Finset.inf'_le rOf (Finset.mem_univ σ))
    exact (Classical.choose_spec (hconv_σ σ)).2 r hr0 hr_lt_σ
  let epsOf : Equiv.Perm (Fin (n + 1)) → ℝ := fun σ ↦ Classical.choose (hrate_σ σ)
  let ε_basin : ℝ := Finset.univ.inf' Finset.univ_nonempty epsOf
  have hε_pos : 0 < ε_basin := by
    rw [Finset.lt_inf'_iff]
    exact fun σ _ ↦ (Classical.choose_spec (hrate_σ σ)).1
  refine ⟨ε_basin, hε_pos, fun x hx ↦ ?_⟩
  rw [mrkPermSqError_def] at hx
  obtain ⟨σ, _, hσ_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin (n + 1)) ↦ mrkSqError (x_star ∘ τ) x)
  have hlt_σ : mrkSqError (x_star ∘ σ) x < epsOf σ := by
    have hle : ε_basin ≤ epsOf σ := Finset.inf'_le epsOf (Finset.mem_univ σ)
    linarith
  obtain ⟨A, hA_meas, hA_prob, hae⟩ := (Classical.choose_spec (hrate_σ σ)).2 x hlt_σ
  set μ := mrkPathLaw M b_vec D r hr0 (hr_lt.trans hr'_lt).le x
  let E_conv : Set (ℕ → MRKState n d) :=
    {ω | ∃ τ : Equiv.Perm (Fin (n + 1)), Tendsto (fun k ↦ ω k) atTop (𝓝 (x_star ∘ τ))}
  have hE_meas : MeasurableSet E_conv := by
    have hset : E_conv = ⋃ τ : Equiv.Perm (Fin (n + 1)), ⋂ i : Fin (n + 1),
        ⋂ q : ℕ, ⋃ N : ℕ, ⋂ k : ℕ, ⋂ (_ : N ≤ k),
          {ω : ℕ → MRKState n d | ‖ω k i - x_star (τ i)‖ < (q + 1 : ℝ)⁻¹} := by
      ext ω
      simp only [E_conv, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      simp_rw [tendsto_pi_nhds, Metric.tendsto_atTop, dist_eq_norm]
      constructor
      · rintro ⟨τ, hτ⟩
        refine ⟨τ, fun i q ↦ ?_⟩
        obtain ⟨N, hN⟩ := hτ i ((q + 1 : ℝ)⁻¹) (by positivity)
        exact ⟨N, hN⟩
      · rintro ⟨τ, hτ⟩
        refine ⟨τ, fun i ε hε ↦ ?_⟩
        obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := hτ i q
        exact ⟨N, fun k hk ↦ (hN k hk).trans (by simpa [one_div] using hq)⟩
    rw [hset]
    exact MeasurableSet.iUnion fun τ ↦ MeasurableSet.iInter fun i ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun N ↦
        MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
          let hmeas_ki : Measurable (fun ω : ℕ → MRKState n d ↦ ω k i) :=
            (measurable_pi_apply i).comp (measurable_pi_apply k)
          measurableSet_lt (hmeas_ki.sub measurable_const).norm measurable_const
  have hae_E : ∀ᵐ ω ∂(μ[|A]), ω ∈ E_conv := by
    filter_upwards [hae] with ω hω
    refine ⟨σ, tendsto_pi_nhds.mpr fun i ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hsq0 : Tendsto (fun b : ℕ ↦ ‖ω b i - x_star (σ i)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
        (fun _ ↦ sq_nonneg _) (fun b ↦ ?_)
      rw [mrkSqError_def]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ω b j - (x_star ∘ σ) j‖) (Finset.mem_univ i)
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hA_ne : μ A ≠ 0 := by
    intro h0
    have hr0' : μ.real A = 0 := by simp [measureReal_def, h0]
    linarith
  have hcond_full : (μ[|A]) E_conv = 1 := by
    have : IsProbabilityMeasure (μ[|A]) := cond_isProbabilityMeasure hA_ne
    have hnull : (μ[|A]) E_convᶜ = 0 := ae_iff.mp hae_E
    have hadd := measure_add_measure_compl hE_meas (μ := μ[|A])
    rw [hnull, add_zero, measure_univ] at hadd
    exact hadd
  have hE_ge_A : μ A ≤ μ E_conv := by
    have h1 : μ (A ∩ E_conv) = μ A := by
      have hca := cond_apply' (μ := μ) (s := A) hE_meas
      rw [hcond_full] at hca
      have hne_top : μ A ≠ ⊤ := measure_ne_top μ A
      have hmul := congr_arg (μ A * ·) hca.symm
      rw [mul_one, ← mul_assoc, ENNReal.mul_inv_cancel hA_ne hne_top, one_mul] at hmul
      exact hmul
    rw [← h1]
    exact measure_mono Set.inter_subset_right
  exact hA_prob.trans (ENNReal.toReal_mono (measure_ne_top μ E_conv) hE_ge_A)

end ConditionalExpectationTheorem

end Papers.arxiv_2212_03962
