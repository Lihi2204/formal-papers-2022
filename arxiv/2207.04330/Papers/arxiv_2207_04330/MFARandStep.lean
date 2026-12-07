module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Sharayu Moharir, Gauri
   Joshi, "Multi-Model Federated Learning with Provable Guarantees", arXiv:2207.04330 (v6),
   https://arxiv.org/abs/2207.04330. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04330.RandSpace

import PaperLib.Optimization.FirstOrder.Smoothness
import PaperLib.Optimization.FirstOrder.StrongSmooth
import PaperLib.Probability.StochasticApproximation.BatchSampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# MFA-Rand Stepsize Schedule, Constants, Variance, and Local Descent

Decaying stepsize schedule `mfaRandStepsize`, Theorem 1 constants (`mfaRandB`, `mfaRandC`,
`mfaRandNu`), pointwise mini-batch gradient variance (`lemma1`), deterministic one-step local
descent, and round-level batch-averaged contraction for Bhuyan, Moharir, and Joshi,
"Multi-Model Federated Learning with Provable Guarantees" (`arXiv:2207.04330v6`, Section 4 and
Appendix A.2), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_04330.mfaRandStepsize`: decaying stepsize `η_t = β / (t + γ)` (`thm1`).
* `Papers.arxiv_2207_04330.mfaRandB`, `Papers.arxiv_2207_04330.mfaRandB_eq`,
  `Papers.arxiv_2207_04330.mfaRandC`, `Papers.arxiv_2207_04330.mfaRandNu`:
  convergence constants `B`, `C`, and `ν` (`eqn12`–`eqn14`).
* `Papers.arxiv_2207_04330.norm_miniBatchGrad_sub_clientGrad_sq_le`:
  per-mini-batch gradient variance bound from Assumptions 3–4 (`lemma1`).
* `Papers.arxiv_2207_04330.avg_localSDGIter_sub_init_sq_le`,
  `Papers.arxiv_2207_04330.avg_local_round_batches_sq_le`:
  expected local SGD drift and batch-averaged one-round contraction.

## Source correspondence

* `samplepaper.tex` (`arXiv:2207.04330v6`), Section 4 (`thm1`), Appendix A.2 (`eqn11`–`eqn16`),
  and Appendix A.3 (`lemma1`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_04330

/-! ### Stepsize schedule and Theorem 1 constants -/

section Constants

/-- Decaying stepsize schedule `η_t = β / (t + γ)` for MFA-Rand (`thm1`). -/
def mfaRandStepsize (β γ : ℝ) (t : ℕ) : ℝ :=
  β / ((t : ℝ) + γ)

/-- Definitional expansion of `mfaRandStepsize`. -/
theorem mfaRandStepsize_def (β γ : ℝ) (t : ℕ) :
    mfaRandStepsize β γ t = β / ((t : ℝ) + γ) := by rfl

/-- Evaluation of `mfaRandStepsize`. -/
@[simp, grind =]
theorem mfaRandStepsize_apply (β γ : ℝ) (t : ℕ) :
    mfaRandStepsize β γ t = β / ((t : ℝ) + γ) := by rfl

/-- Positivity of `mfaRandStepsize` for `1 ≤ t` under `1 / μ < β` and `4 * L * β - 1 < γ`. -/
theorem mfaRandStepsize_pos {μ L β γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hβ : 1 / μ < β) (hγ : 4 * L * β - 1 < γ) {t : ℕ} (ht : 1 ≤ t) :
    0 < mfaRandStepsize β γ t := by
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hμ) hβ
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h4Lβ : 0 < 4 * L * β := by positivity
  rw [mfaRandStepsize_apply]
  exact div_pos hβpos (by linarith)

/-- Stepsize upper bound `mfaRandStepsize β γ t ≤ 1 / (4 * L)` for `1 ≤ t`. -/
theorem mfaRandStepsize_le_inv_four_mul_L {μ L β γ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hβ : 1 / μ < β) (hγ : 4 * L * β - 1 < γ) {t : ℕ} (ht : 1 ≤ t) :
    mfaRandStepsize β γ t ≤ 1 / (4 * L) := by
  have hβpos : 0 < β := lt_trans (one_div_pos.mpr hμ) hβ
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have h4Lβ : 0 < 4 * L * β := by positivity
  have hden : 0 < (t : ℝ) + γ := by linarith
  rw [mfaRandStepsize_apply, div_le_div_iff₀ hden (by positivity)]
  nlinarith

/-- Variance and client-drift constant `B` in Theorem 1 (`eqn13`). -/
def mfaRandB (N E : ℕ) (L Γ β₁ β₂ G : ℝ) : ℝ :=
  6 * L * Γ + ((N : ℝ) ^ 2)⁻¹ * ∑ _k : Fin N, 4 * (β₁ + β₂ * G ^ 2) +
    8 * ((E : ℝ) - 1) ^ 2 * G ^ 2

/-- Definitional expansion of `mfaRandB`. -/
theorem mfaRandB_def (N E : ℕ) (L Γ β₁ β₂ G : ℝ) :
    mfaRandB N E L Γ β₁ β₂ G =
      6 * L * Γ + ((N : ℝ) ^ 2)⁻¹ * ∑ _k : Fin N, 4 * (β₁ + β₂ * G ^ 2) +
        8 * ((E : ℝ) - 1) ^ 2 * G ^ 2 := by rfl

/-- Evaluation of `mfaRandB`. -/
@[simp, grind =]
theorem mfaRandB_apply (N E : ℕ) (L Γ β₁ β₂ G : ℝ) :
    mfaRandB N E L Γ β₁ β₂ G =
      6 * L * Γ + ((N : ℝ) ^ 2)⁻¹ * ∑ _k : Fin N, 4 * (β₁ + β₂ * G ^ 2) +
        8 * ((E : ℝ) - 1) ^ 2 * G ^ 2 := by rfl

/-- Simplified closed form of `mfaRandB` (`samplepaper.tex:342`). -/
theorem mfaRandB_eq (N E : ℕ) (L Γ β₁ β₂ G : ℝ) :
    mfaRandB N E L Γ β₁ β₂ G =
      6 * L * Γ + 4 * (β₁ + β₂ * G ^ 2) / (N : ℝ) + 8 * ((E : ℝ) - 1) ^ 2 * G ^ 2 := by
  rw [mfaRandB_apply]
  by_cases hN : N = 0
  · subst hN; simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Nonnegativity of `mfaRandB`. -/
theorem mfaRandB_nonneg (N E : ℕ) {L Γ β₁ β₂ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (G : ℝ) :
    0 ≤ mfaRandB N E L Γ β₁ β₂ G := by
  rw [mfaRandB_apply]
  have hsum : 0 ≤ ∑ _k : Fin N, 4 * (β₁ + β₂ * G ^ 2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  positivity

/-- Monotonicity of `mfaRandB` in the Assumption 4 constants `β₁` and `β₂`. -/
theorem mfaRandB_mono (N E : ℕ) (L Γ G : ℝ) {β₁ β₁' β₂ β₂' : ℝ}
    (hβ₁ : β₁ ≤ β₁') (hβ₂ : β₂ ≤ β₂') :
    mfaRandB N E L Γ β₁ β₂ G ≤ mfaRandB N E L Γ β₁' β₂' G := by
  rw [mfaRandB_eq, mfaRandB_eq]
  have h1 : 4 * (β₁ + β₂ * G ^ 2) / (N : ℝ) ≤ 4 * (β₁' + β₂' * G ^ 2) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    nlinarith [sq_nonneg G]
  linarith

/-- Client-sampling variance constant `C = ((M - 1) / (N - 1)) * E ^ 2 * G ^ 2` (`eqn14`). -/
def mfaRandC (M N E : ℕ) (G : ℝ) : ℝ :=
  ((M : ℝ) - 1) / ((N : ℝ) - 1) * (E : ℝ) ^ 2 * G ^ 2

/-- Definitional expansion of `mfaRandC`. -/
theorem mfaRandC_def (M N E : ℕ) (G : ℝ) :
    mfaRandC M N E G = ((M : ℝ) - 1) / ((N : ℝ) - 1) * (E : ℝ) ^ 2 * G ^ 2 := by rfl

/-- Evaluation of `mfaRandC`. -/
@[simp, grind =]
theorem mfaRandC_apply (M N E : ℕ) (G : ℝ) :
    mfaRandC M N E G = ((M : ℝ) - 1) / ((N : ℝ) - 1) * (E : ℝ) ^ 2 * G ^ 2 := by rfl

/-- Nonnegativity of `mfaRandC` for `1 ≤ M ≤ N`. -/
theorem mfaRandC_nonneg {M N : ℕ} (E : ℕ) (hM : 1 ≤ M) (hMN : M ≤ N) (G : ℝ) :
    0 ≤ mfaRandC M N E G := by
  rw [mfaRandC_apply]
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hdiv : 0 ≤ ((M : ℝ) - 1) / ((N : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (h1.trans h2))
  positivity

/-- Asymptotic convergence numerator `ν` in Theorem 1 (`eqn12`). -/
def mfaRandNu (M N E : ℕ) (μ L β γ Γ β₁ β₂ G initSq : ℝ) : ℝ :=
  max (β ^ 2 * (mfaRandB N E L Γ β₁ β₂ G + mfaRandC M N E G) / (β * μ - 1))
    (initSq * (1 + γ))

/-- Definitional expansion of `mfaRandNu`. -/
theorem mfaRandNu_def (M N E : ℕ) (μ L β γ Γ β₁ β₂ G initSq : ℝ) :
    mfaRandNu M N E μ L β γ Γ β₁ β₂ G initSq =
      max (β ^ 2 * (mfaRandB N E L Γ β₁ β₂ G + mfaRandC M N E G) / (β * μ - 1))
        (initSq * (1 + γ)) := by rfl

/-- Evaluation of `mfaRandNu`. -/
@[simp, grind =]
theorem mfaRandNu_apply (M N E : ℕ) (μ L β γ Γ β₁ β₂ G initSq : ℝ) :
    mfaRandNu M N E μ L β γ Γ β₁ β₂ G initSq =
      max (β ^ 2 * (mfaRandB N E L Γ β₁ β₂ G + mfaRandC M N E G) / (β * μ - 1))
        (initSq * (1 + γ)) := by rfl

/-- Nonnegativity of `mfaRandNu` whenever `0 ≤ initSq` and `0 ≤ 1 + γ`. -/
theorem mfaRandNu_nonneg (M N E : ℕ) (μ L β γ Γ β₁ β₂ G : ℝ) {initSq : ℝ}
    (hinit : 0 ≤ initSq) (h1γ : 0 ≤ 1 + γ) :
    0 ≤ mfaRandNu M N E μ L β γ Γ β₁ β₂ G initSq := by
  rw [mfaRandNu_apply]
  exact le_max_of_le_right (mul_nonneg hinit h1γ)

/-- Monotonicity of `mfaRandNu` in `β₁` and `β₂` when `1 < β * μ`. -/
theorem mfaRandNu_mono (M N E : ℕ) (μ L β γ Γ G initSq : ℝ) {β₁ β₁' β₂ β₂' : ℝ}
    (hβμ : 1 < β * μ) (hβ₁ : β₁ ≤ β₁') (hβ₂ : β₂ ≤ β₂') :
    mfaRandNu M N E μ L β γ Γ β₁ β₂ G initSq ≤
      mfaRandNu M N E μ L β γ Γ β₁' β₂' G initSq := by
  rw [mfaRandNu_apply, mfaRandNu_apply]
  refine max_le_max ?_ le_rfl
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hβμ).le
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mfaRandB_mono N E L Γ G hβ₁ hβ₂) le_rfl) (sq_nonneg β)

end Constants

/-! ### Per-batch gradient variance bound and coordinate factorization -/

section BatchVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma nonempty_miniBatch {calN sVal : ℕ} (hsN : sVal ≤ calN) :
    Nonempty (MiniBatch calN sVal) := by
  obtain ⟨B₀, hB₀⟩ := Finset.powersetCard_nonempty.mpr
    (by simpa [Finset.card_univ, Fintype.card_fin] using hsN :
      sVal ≤ (Finset.univ : Finset (Fin calN)).card)
  exact ⟨⟨B₀, hB₀⟩⟩

private lemma card_miniBatchFun_ne_zero {N E calN sVal : ℕ} (hsN : sVal ≤ calN) :
    (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ) ≠ 0 := by
  obtain ⟨B₀⟩ := nonempty_miniBatch hsN
  have : Nonempty (Fin N → Fin E → MiniBatch calN sVal) := ⟨fun _ _ ↦ B₀⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Pointwise mini-batch gradient variance bound from Assumption 4 (`lemma1`). -/
theorem norm_miniBatchGrad_sub_clientGrad_sq_of_hasPerSampleGradBound {M N calN sVal : ℕ}
    (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN) {β₁ β₂ : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    (m : Fin M) (k : Fin N) (B : MiniBatch calN sVal) (w : H) :
    ‖miniBatchGrad gradSample m k B.1 w - clientGrad gradSample m k w‖ ^ 2 ≤
      4 * (((calN : ℝ) - sVal) / calN) ^ 2 *
        (β₁ m + β₂ m * ‖clientGrad gradSample m k w‖ ^ 2) := by
  have hcalN : 1 ≤ calN := hs1.trans hsN
  have hBsub : B.1 ⊆ Finset.univ := (Finset.mem_powersetCard.mp B.2).1
  have hBcard : B.1.card = sVal := (Finset.mem_powersetCard.mp B.2).2
  set Sc := (Finset.univ : Finset (Fin calN)) \ B.1
  have hSccard : Sc.card = calN - sVal := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBsub, Finset.card_univ, Fintype.card_fin,
      hBcard]
  have hs_ne : (sVal : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs1).ne'
  have hcalN_ne : (calN : ℝ) ≠ 0 := (Nat.cast_pos.mpr hcalN).ne'
  have hsum_split : ∑ y : Fin calN, gradSample m k y w =
      (∑ y ∈ B.1, gradSample m k y w) + ∑ y ∈ Sc, gradSample m k y w := by
    rw [add_comm]; exact (Finset.sum_sdiff hBsub).symm
  set c₁ : ℝ := ((calN : ℝ) - sVal) / ((calN : ℝ) * sVal)
  set c₂ : ℝ := (calN : ℝ)⁻¹
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hsN)) (by positivity)
  have hc₂_nn : 0 ≤ c₂ := by positivity
  have hcoeff : (sVal : ℝ)⁻¹ - (calN : ℝ)⁻¹ = c₁ := by dsimp only [c₁]; field_simp
  have hdiff : miniBatchGrad gradSample m k B.1 w - clientGrad gradSample m k w =
      c₁ • (∑ y ∈ B.1, gradSample m k y w) - c₂ • (∑ y ∈ Sc, gradSample m k y w) := by
    rw [miniBatchGrad_apply, clientGrad_apply, hBcard, hsum_split, smul_add, sub_add_eq_sub_sub,
      ← sub_smul, hcoeff]
  set A : ℝ := c₁ * ∑ y ∈ B.1, ‖gradSample m k y w‖
  set C : ℝ := c₂ * ∑ y ∈ Sc, ‖gradSample m k y w‖
  have hnorm_le : ‖miniBatchGrad gradSample m k B.1 w - clientGrad gradSample m k w‖ ≤ A + C := by
    rw [hdiff]
    calc
      ‖c₁ • (∑ y ∈ B.1, gradSample m k y w) - c₂ • (∑ y ∈ Sc, gradSample m k y w)‖
        ≤ ‖c₁ • (∑ y ∈ B.1, gradSample m k y w)‖ +
            ‖c₂ • (∑ y ∈ Sc, gradSample m k y w)‖ := norm_sub_le _ _
      _ ≤ A + C := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁_nn, Real.norm_of_nonneg hc₂_nn]
            exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc₁_nn)
              (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc₂_nn)
  have hA_nn : 0 ≤ A := mul_nonneg hc₁_nn (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hC_nn : 0 ≤ C := mul_nonneg hc₂_nn (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hsq : ‖miniBatchGrad gradSample m k B.1 w - clientGrad gradSample m k w‖ ^ 2 ≤
      2 * A ^ 2 + 2 * C ^ 2 := by
    have h1 := (sq_le_sq₀ (norm_nonneg _) (add_nonneg hA_nn hC_nn)).2 hnorm_le
    nlinarith [sq_nonneg (A - C)]
  set U : ℝ := β₁ m + β₂ m * ‖clientGrad gradSample m k w‖ ^ 2
  have hU_per : ∀ y : Fin calN, ‖gradSample m k y w‖ ^ 2 ≤ U := fun y ↦ hper.le m k y w
  have hA2 : A ^ 2 ≤ (((calN : ℝ) - sVal) / calN) ^ 2 * U := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq B.1 (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖gradSample m k y w‖)
    simp only [one_pow, Finset.sum_const, hBcard, nsmul_eq_mul, mul_one, one_mul] at hcs
    have hsumU : ∑ y ∈ B.1, ‖gradSample m k y w‖ ^ 2 ≤ (sVal : ℝ) * U :=
      (Finset.sum_le_sum fun y _ ↦ hU_per y).trans_eq
        (by rw [Finset.sum_const, hBcard, nsmul_eq_mul])
    calc
      A ^ 2 = c₁ ^ 2 * (∑ y ∈ B.1, ‖gradSample m k y w‖) ^ 2 := by dsimp only [A]; ring
      _ ≤ c₁ ^ 2 * ((sVal : ℝ) * ((sVal : ℝ) * U)) := mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hsumU (by positivity))) (sq_nonneg c₁)
      _ = (((calN : ℝ) - sVal) / calN) ^ 2 * U := by dsimp only [c₁]; field_simp
  have hC2 : C ^ 2 ≤ (((calN : ℝ) - sVal) / calN) ^ 2 * U := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Sc (fun _ ↦ (1 : ℝ)) (fun y ↦ ‖gradSample m k y w‖)
    have hcast : ((calN - sVal : ℕ) : ℝ) = (calN : ℝ) - sVal := Nat.cast_sub hsN
    simp only [one_pow, Finset.sum_const, hSccard, nsmul_eq_mul, mul_one, one_mul, hcast] at hcs
    have hsumU : ∑ y ∈ Sc, ‖gradSample m k y w‖ ^ 2 ≤ ((calN : ℝ) - sVal) * U :=
      (Finset.sum_le_sum fun y _ ↦ hU_per y).trans_eq
        (by rw [Finset.sum_const, hSccard, nsmul_eq_mul, hcast])
    have hdiff_nn : 0 ≤ (calN : ℝ) - sVal := sub_nonneg.mpr (by exact_mod_cast hsN)
    calc
      C ^ 2 = c₂ ^ 2 * (∑ y ∈ Sc, ‖gradSample m k y w‖) ^ 2 := by dsimp only [C]; ring
      _ ≤ c₂ ^ 2 * (((calN : ℝ) - sVal) * (((calN : ℝ) - sVal) * U)) := mul_le_mul_of_nonneg_left
            (hcs.trans (mul_le_mul_of_nonneg_left hsumU hdiff_nn)) (sq_nonneg c₂)
      _ = (((calN : ℝ) - sVal) / calN) ^ 2 * U := by dsimp only [c₂]; field_simp
  linarith

/-- Pointwise mini-batch gradient variance bound under Assumptions 3 and 4 (`lemma1`). -/
theorem norm_miniBatchGrad_sub_clientGrad_sq_le {M N calN sVal : ℕ}
    (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN) {β₁ β₂ : Fin M → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {m : Fin M} {k : Fin N} {G : ℝ} {w : H}
    (hG : HasBoundedStochGradAt gradSample m k sVal G w)
    (B : MiniBatch calN sVal) :
    ‖miniBatchGrad gradSample m k B.1 w - clientGrad gradSample m k w‖ ^ 2 ≤
      4 * (β₁ m + β₂ m * G ^ 2) := by
  have h1 := norm_miniBatchGrad_sub_clientGrad_sq_of_hasPerSampleGradBound hs1 hsN hper m k B w
  have hcg := norm_clientGrad_sq_le_of_hasBoundedStochGradAt hs1 hsN hG
  have hβ₁ : 0 ≤ β₁ m := (hper.coeff_bounds m).1
  have hβ₂ : 0 ≤ β₂ m := le_trans zero_le_one (hper.coeff_bounds m).2
  have hU : β₁ m + β₂ m * ‖clientGrad gradSample m k w‖ ^ 2 ≤ β₁ m + β₂ m * G ^ 2 :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hcg hβ₂)
  have hfrac_le : (((calN : ℝ) - sVal) / calN) ^ 2 ≤ 1 := by
    have hcalN : 0 < (calN : ℝ) := Nat.cast_pos.mpr (hs1.trans hsN)
    have hsub_nn : 0 ≤ ((calN : ℝ) - sVal) / calN :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast hsN)) hcalN.le
    have hsub_le : ((calN : ℝ) - sVal) / calN ≤ 1 := by
      rw [div_le_one hcalN]; linarith [Nat.cast_nonneg (α := ℝ) sVal]
    nlinarith
  have hR : 0 ≤ β₁ m + β₂ m * G ^ 2 := by positivity
  calc
    ‖miniBatchGrad gradSample m k B.1 w - clientGrad gradSample m k w‖ ^ 2
      ≤ 4 * (((calN : ℝ) - sVal) / calN) ^ 2 * (β₁ m + β₂ m * G ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left hU (by positivity))
    _ ≤ 4 * 1 * (β₁ m + β₂ m * G ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_le (by norm_num)) hR
    _ = 4 * (β₁ m + β₂ m * G ^ 2) := by ring

private lemma norm_avg_sq_le {N : ℕ} (hN : 1 ≤ N) (u : Fin N → H) :
    ‖(N : ℝ)⁻¹ • ∑ k : Fin N, u k‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖u k‖ ^ 2 := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖u k‖)
  simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, one_mul] at hcs
  have htri : ‖∑ k : Fin N, u k‖ ^ 2 ≤ (∑ k : Fin N, ‖u k‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2 (norm_sum_le _ _)
  calc
    ‖(N : ℝ)⁻¹ • ∑ k : Fin N, u k‖ ^ 2
      = (N : ℝ)⁻¹ ^ 2 * ‖∑ k : Fin N, u k‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    _ ≤ (N : ℝ)⁻¹ ^ 2 * ((N : ℝ) * ∑ k : Fin N, ‖u k‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (htri.trans hcs) (by positivity)
    _ = (N : ℝ)⁻¹ * ∑ k : Fin N, ‖u k‖ ^ 2 := by field_simp

private def batchAtSplitEquiv {N E : ℕ} (α : Type*) (k₀ : Fin N) (p₀ : Fin E) :
    (Fin N → Fin E → α) ≃ α × ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } → α) :=
  (Equiv.curry (Fin N) (Fin E) α).symm.trans (piSplitEquiv α (k₀, p₀))

private lemma batchAtSplitEquiv_symm_self {N E : ℕ} {α : Type*} (k₀ : Fin N) (p₀ : Fin E)
    (B : α) (rest : { x : Fin N × Fin E // x ≠ (k₀, p₀) } → α) :
    (batchAtSplitEquiv α k₀ p₀).symm (B, rest) k₀ p₀ = B := by
  dsimp only [batchAtSplitEquiv]
  rw [Equiv.symm_trans_apply]
  change (piSplitEquiv α (k₀, p₀)).symm (B, rest) (k₀, p₀) = B
  exact piSplitEquiv_symm_self α (k₀, p₀) (B, rest)

private lemma batchAtSplitEquiv_symm_ne {N E : ℕ} {α : Type*} (k₀ : Fin N) (p₀ : Fin E)
    (B : α) (rest : { x : Fin N × Fin E // x ≠ (k₀, p₀) } → α) {k : Fin N} {p : Fin E}
    (hne : k ≠ k₀ ∨ p ≠ p₀) :
    (batchAtSplitEquiv α k₀ p₀).symm (B, rest) k p =
      rest ⟨(k, p), fun h ↦ by cases hne with
        | inl hk => exact hk (congrArg Prod.fst h)
        | inr hp => exact hp (congrArg Prod.snd h)⟩ := by
  have hpair : (k, p) ≠ (k₀, p₀) := fun h ↦ by
    cases hne with
    | inl hk => exact hk (congrArg Prod.fst h)
    | inr hp => exact hp (congrArg Prod.snd h)
  dsimp only [batchAtSplitEquiv]
  rw [Equiv.symm_trans_apply]
  change (piSplitEquiv α (k₀, p₀)).symm (B, rest) (k, p) = _
  exact piSplitEquiv_symm_ne α (k₀, p₀) (B, rest) hpair

private lemma localSDGIter_batchAtSplitEquiv {M N calN E sVal : ℕ}
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M) (η : ℝ) (wInit : H)
    (k₀ : Fin N) (p₀ : Fin E) (k : Fin N) (q : ℕ) (hq : k ≠ k₀ ∨ q ≤ p₀.1)
    (B₁ B₂ : MiniBatch calN sVal)
    (rest : { x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal) :
    localSDGIter gradSample m k η
        (localBatchAt (fun j ↦ ((batchAtSplitEquiv _ k₀ p₀).symm (B₁, rest) k j).1)) wInit q =
      localSDGIter gradSample m k η
        (localBatchAt (fun j ↦ ((batchAtSplitEquiv _ k₀ p₀).symm (B₂, rest) k j).1))
        wInit q := by
  refine localSDGIter_congr_lt gradSample m k η _ _ wInit q fun r hr ↦ ?_
  by_cases hrE : r < E
  · simp only [localBatchAt_of_lt _ hrE]
    have hne : k ≠ k₀ ∨ (⟨r, hrE⟩ : Fin E) ≠ p₀ := by
      cases hq with
      | inl hk => exact Or.inl hk
      | inr hle => exact Or.inr (fun h ↦ by have : r = p₀.1 := congrArg Fin.val h; omega)
    rw [batchAtSplitEquiv_symm_ne k₀ p₀ B₁ rest hne,
      batchAtSplitEquiv_symm_ne k₀ p₀ B₂ rest hne]
  · rw [localBatchAt_of_not_lt _ hrE, localBatchAt_of_not_lt _ hrE]

private lemma sum_inner_miniBatchGrad_sub_eq_zero {M N calN E sVal : ℕ}
    (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M)
    (k₀ : Fin N) (p₀ : Fin E)
    (X u : (Fin N → Fin E → MiniBatch calN sVal) → H)
    (hX : ∀ B₁ B₂ rest,
      X ((batchAtSplitEquiv _ k₀ p₀).symm (B₁, rest)) =
        X ((batchAtSplitEquiv _ k₀ p₀).symm (B₂, rest)))
    (hu : ∀ B₁ B₂ rest,
      u ((batchAtSplitEquiv _ k₀ p₀).symm (B₁, rest)) =
        u ((batchAtSplitEquiv _ k₀ p₀).symm (B₂, rest))) :
    ∑ b : Fin N → Fin E → MiniBatch calN sVal,
        ⟪X b, miniBatchGrad gradSample m k₀ (b k₀ p₀).1 (u b) -
          clientGrad gradSample m k₀ (u b)⟫ = 0 := by
  let e := batchAtSplitEquiv (MiniBatch calN sVal) k₀ p₀
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun rest _ ↦ ?_
  obtain ⟨B₀'⟩ := nonempty_miniBatch hsN
  have hsumB : ∑ B : MiniBatch calN sVal,
      (miniBatchGrad gradSample m k₀ B.1 (u (e.symm (B₀', rest))) -
        clientGrad gradSample m k₀ (u (e.symm (B₀', rest)))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
    have havg := avg_miniBatchGrad_eq_clientGrad hs1 hsN gradSample m k₀ (u (e.symm (B₀', rest)))
    have hcard : (Fintype.card (MiniBatch calN sVal) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨B₀'⟩)).ne'
    have hmul := congrArg (fun v : H ↦ (Fintype.card (MiniBatch calN sVal) : ℝ) • v) havg
    rw [smul_smul, mul_inv_cancel₀ hcard, one_smul] at hmul
    rw [hmul, sub_self]
  calc
    ∑ B : MiniBatch calN sVal,
        ⟪X (e.symm (B, rest)),
          miniBatchGrad gradSample m k₀ (e.symm (B, rest) k₀ p₀).1 (u (e.symm (B, rest))) -
            clientGrad gradSample m k₀ (u (e.symm (B, rest)))⟫
      = ∑ B : MiniBatch calN sVal,
          ⟪X (e.symm (B₀', rest)),
            miniBatchGrad gradSample m k₀ B.1 (u (e.symm (B₀', rest))) -
              clientGrad gradSample m k₀ (u (e.symm (B₀', rest)))⟫ :=
          Finset.sum_congr rfl fun B _ ↦ by
            rw [hX B B₀' rest, hu B B₀' rest, batchAtSplitEquiv_symm_self]
    _ = ⟪X (e.symm (B₀', rest)),
          ∑ B : MiniBatch calN sVal,
            (miniBatchGrad gradSample m k₀ B.1 (u (e.symm (B₀', rest))) -
              clientGrad gradSample m k₀ (u (e.symm (B₀', rest))))⟫ := (inner_sum _ _ _).symm
    _ = 0 := by rw [hsumB, inner_zero_right]

private lemma avg_norm_miniBatchGrad_sq_le_at {M N calN E sVal : ℕ} (hsN : sVal ≤ calN)
    (gradSample : Fin M → Fin N → Fin calN → H → H) (m : Fin M) {G : ℝ}
    (k₀ : Fin N) (p₀ : Fin E) (u : (Fin N → Fin E → MiniBatch calN sVal) → H)
    (hG : ∀ b : Fin N → Fin E → MiniBatch calN sVal,
      HasBoundedStochGradAt gradSample m k₀ sVal G (u b))
    (hu : ∀ B₁ B₂ rest,
      u ((batchAtSplitEquiv _ k₀ p₀).symm (B₁, rest)) =
        u ((batchAtSplitEquiv _ k₀ p₀).symm (B₂, rest))) :
    (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ b : Fin N → Fin E → MiniBatch calN sVal,
          ‖miniBatchGrad gradSample m k₀ (b k₀ p₀).1 (u b)‖ ^ 2 ≤ G ^ 2 := by
  let e := batchAtSplitEquiv (MiniBatch calN sVal) k₀ p₀
  obtain ⟨B₀'⟩ := nonempty_miniBatch hsN
  have hcard : Fintype.card (Fin N → Fin E → MiniBatch calN sVal) =
      Fintype.card (MiniBatch calN sVal) *
        Fintype.card ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal) := by
    rw [Fintype.card_congr e, Fintype.card_prod]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm, hcard]
  push_cast
  rw [mul_inv, Finset.mul_sum]
  calc
    ∑ rest : { x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal,
        (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
          (Fintype.card ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal) : ℝ)⁻¹ *
          ∑ B : MiniBatch calN sVal,
            ‖miniBatchGrad gradSample m k₀ (e.symm (B, rest) k₀ p₀).1
              (u (e.symm (B, rest)))‖ ^ 2
      = (Fintype.card ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal) : ℝ)⁻¹ *
          ∑ rest : { x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal,
            (Fintype.card (MiniBatch calN sVal) : ℝ)⁻¹ *
              ∑ B : MiniBatch calN sVal,
                ‖miniBatchGrad gradSample m k₀ B.1 (u (e.symm (B₀', rest)))‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rest _ ↦ ?_
          rw [mul_left_comm, mul_assoc]
          congr 2
          exact Finset.sum_congr rfl fun B _ ↦ by
            rw [hu B B₀' rest, batchAtSplitEquiv_symm_self]
    _ ≤ (Fintype.card ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal) : ℝ)⁻¹ *
          ∑ _rest : { x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal, G ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun rest _ ↦ avg_norm_miniBatchGrad_sq_le (hG (e.symm (B₀', rest))))
            (by positivity)
    _ = G ^ 2 := by
          have : Nonempty ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } → MiniBatch calN sVal) :=
            ⟨fun _ ↦ B₀'⟩
          have hne_rest : (Fintype.card ({ x : Fin N × Fin E // x ≠ (k₀, p₀) } →
              MiniBatch calN sVal) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hne_rest, one_mul]

end BatchVariance

/-! ### Deterministic one-step descent and local-step unrolling -/

section LocalDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_le_half_mul_add_div_two_mul {η : ℝ} (hη : 0 < η) (a b : H) :
    ⟪a, b⟫ ≤ η / 2 * ‖a‖ ^ 2 + 1 / (2 * η) * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ η ^ 2 * ‖a‖ ^ 2 - 2 * η * ⟪a, b⟫ + ‖b‖ ^ 2 := by
    have h0 : 0 ≤ ‖η • a - b‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη.le, real_inner_smul_left, mul_pow,
      ← mul_assoc] at h0
    exact h0
  have hdiv : 0 ≤ (η ^ 2 * ‖a‖ ^ 2 - 2 * η * ⟪a, b⟫ + ‖b‖ ^ 2) / (2 * η) :=
    div_nonneg hsq (by positivity)
  have halg : (η ^ 2 * ‖a‖ ^ 2 - 2 * η * ⟪a, b⟫ + ‖b‖ ^ 2) / (2 * η) =
      η / 2 * ‖a‖ ^ 2 - ⟪a, b⟫ + 1 / (2 * η) * ‖b‖ ^ 2 := by
    have hηne : η ≠ 0 := hη.ne'; field_simp
  linarith

private lemma det_local_step_term_le [CompleteSpace H] {M N calN : ℕ} {μ L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    (m : Fin M) (k : Fin N) {η : ℝ} (hη0 : 0 < η) (hηL_le : η * L ≤ 1 / 4)
    (vbar vk wStar : H) :
    -2 * η * ⟪vbar - wStar, clientGrad gradSample m k vk⟫ +
      η ^ 2 * ‖clientGrad gradSample m k vk‖ ^ 2 ≤
    -η * μ * ‖vk - wStar‖ ^ 2 + 2 * ‖vbar - vk‖ ^ 2 -
      2 * η * (1 - 3 * η * L) * (clientLoss fSample m k vbar - clientLoss fSample m k wStar) +
      6 * L * η ^ 2 *
        (clientLoss fSample m k wStar -
          clientLoss fSample m k (clientMinimizer fSample m k)) := by
  have hμpos : 0 < μ := hconv.pos
  have hLpos : 0 < L := hsmooth.pos
  let F := clientLoss fSample m k
  let g := clientGrad gradSample m k
  let wk := clientMinimizer fSample m k
  have hwk_min : IsMinOn F univ wk := clientMinimizer_isMinOn hconv hsmooth m k
  have hsm : TauCeti.HasLipschitzGrad L F g := hsmooth.hasLipschitzGrad m k
  have hFvbar_nn : 0 ≤ F vbar - F wk := sub_nonneg.mpr (hwk_min (mem_univ vbar))
  have hgrad_vk : ‖g vk‖ ^ 2 ≤ 2 * L * (F vk - F wk) :=
    hsm.norm_grad_sq_le_two_mul_sub_of_isMin hwk_min vk
  have hgrad_vbar : ‖g vbar‖ ^ 2 ≤ 2 * L * (F vbar - F wk) :=
    hsm.norm_grad_sq_le_two_mul_sub_of_isMin hwk_min vbar
  have hF_conv : ConvexOn ℝ univ F :=
    (hconv.strongConvexOn m k).convexOn (fun r ↦ by positivity)
  have htan_conv : F vbar + ⟪g vbar, vk - vbar⟫ ≤ F vk :=
    hF_conv.add_inner_le_of_hasFDerivAt (hsm.hasFDerivAt vbar) vk
  have hcs_vbar : ⟪g vbar, vbar - vk⟫ ≤ η / 2 * ‖g vbar‖ ^ 2 + 1 / (2 * η) * ‖vbar - vk‖ ^ 2 :=
    inner_le_half_mul_add_div_two_mul hη0 (g vbar) (vbar - vk)
  have hF_low : (1 - η * L) * (F vbar - F wk) - 1 / (2 * η) * ‖vbar - vk‖ ^ 2 ≤ F vk - F wk := by
    have hneg : ⟪g vbar, vk - vbar⟫ = -⟪g vbar, vbar - vk⟫ := by
      rw [show vk - vbar = -(vbar - vk) by abel, inner_neg_right]
    have h1 : η / 2 * ‖g vbar‖ ^ 2 ≤ η * L * (F vbar - F wk) := by
      have := mul_le_mul_of_nonneg_left hgrad_vbar (by positivity : 0 ≤ η / 2); linarith
    linarith
  have hsc : F vk + ⟪g vk, wStar - vk⟫ + μ / 2 * ‖wStar - vk‖ ^ 2 ≤ F wStar :=
    (hconv.strongConvexOn m k).add_inner_add_half_le_of_hasFDerivAt (hsm.hasFDerivAt vk) wStar
  have hpieceB : -2 * η * ⟪vk - wStar, g vk⟫ ≤
      -2 * η * (F vk - F wStar) - η * μ * ‖vk - wStar‖ ^ 2 := by
    rw [norm_sub_rev wStar vk] at hsc
    have hin : ⟪vk - wStar, g vk⟫ = -⟪g vk, wStar - vk⟫ := by
      rw [real_inner_comm, show vk - wStar = -(wStar - vk) by abel, inner_neg_right]
    nlinarith
  have hpieceA : -2 * η * ⟪vbar - vk, g vk⟫ ≤ ‖vbar - vk‖ ^ 2 + η ^ 2 * ‖g vk‖ ^ 2 := by
    have h0 : 0 ≤ ‖(vbar - vk) + η • g vk‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hη0.le, real_inner_smul_right,
      mul_pow] at h0
    linarith
  have hsplit : ⟪vbar - wStar, g vk⟫ = ⟪vbar - vk, g vk⟫ + ⟪vk - wStar, g vk⟫ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  have hcomb1 : -2 * η * ⟪vbar - wStar, g vk⟫ + η ^ 2 * ‖g vk‖ ^ 2 ≤
      ‖vbar - vk‖ ^ 2 + (4 * L * η ^ 2 - 2 * η) * (F vk - F wk) +
        2 * η * (F wStar - F wk) - η * μ * ‖vk - wStar‖ ^ 2 := by
    have hg2 : 2 * η ^ 2 * ‖g vk‖ ^ 2 ≤ 4 * L * η ^ 2 * (F vk - F wk) := by
      have := mul_le_mul_of_nonneg_left hgrad_vk (by positivity : 0 ≤ 2 * η ^ 2); linarith
    rw [hsplit]; linarith
  have h2ηL_nn : 0 ≤ 1 - 2 * η * L := by linarith
  have hmul_low : (4 * L * η ^ 2 - 2 * η) * (F vk - F wk) ≤
      -2 * η * ((1 - 2 * η * L) * (1 - η * L)) * (F vbar - F wk) +
        (1 - 2 * η * L) * ‖vbar - vk‖ ^ 2 := by
    rw [show 4 * L * η ^ 2 - 2 * η = -(2 * η * (1 - 2 * η * L)) by ring]
    have h1 := mul_le_mul_of_nonneg_left hF_low (by positivity : 0 ≤ 2 * η * (1 - 2 * η * L))
    have hid : 2 * η * (1 - 2 * η * L) * (1 / (2 * η) * ‖vbar - vk‖ ^ 2) =
        (1 - 2 * η * L) * ‖vbar - vk‖ ^ 2 := by
      have hηne : η ≠ 0 := hη0.ne'; field_simp
    linarith
  have hpoly : 1 - 3 * η * L ≤ (1 - 2 * η * L) * (1 - η * L) := by
    nlinarith [sq_nonneg (η * L)]
  have hpoly_mul : -2 * η * ((1 - 2 * η * L) * (1 - η * L)) * (F vbar - F wk) ≤
      -2 * η * (1 - 3 * η * L) * (F vbar - F wk) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpoly hFvbar_nn)
      (by positivity : 0 ≤ 2 * η)
    linarith
  have hdrift_coeff : (2 - 2 * η * L) * ‖vbar - vk‖ ^ 2 ≤ 2 * ‖vbar - vk‖ ^ 2 := by
    nlinarith [mul_nonneg hη0.le hLpos.le, sq_nonneg ‖vbar - vk‖]
  have hid2 : -2 * η * (1 - 3 * η * L) * (F vbar - F wk) + 2 * η * (F wStar - F wk) =
      -2 * η * (1 - 3 * η * L) * (F vbar - F wStar) + 6 * L * η ^ 2 * (F wStar - F wk) := by
    ring
  linarith

private lemma sum_collapse_alg {N : ℕ} (η μ L : ℝ) (a b c1 c2 c3 : Fin N → ℝ) :
    (N : ℝ)⁻¹ * ∑ k : Fin N,
        (-η * μ * a k + 2 * b k - 2 * η * (1 - 3 * η * L) * (c1 k - c2 k) +
          6 * L * η ^ 2 * (c2 k - c3 k)) =
      -η * μ * ((N : ℝ)⁻¹ * ∑ k : Fin N, a k) +
        2 * (N : ℝ)⁻¹ * ∑ k : Fin N, b k -
        2 * η * (1 - 3 * η * L) * ((N : ℝ)⁻¹ * ∑ k : Fin N, c1 k - (N : ℝ)⁻¹ * ∑ k : Fin N, c2 k) +
        6 * L * η ^ 2 * ((N : ℝ)⁻¹ * ∑ k : Fin N, c2 k - (N : ℝ)⁻¹ * ∑ k : Fin N, c3 k) := by
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

private lemma det_local_step_descent_le [CompleteSpace H] {M N calN : ℕ} (hN : 1 ≤ N) {μ L : ℝ}
    {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    (m : Fin M) {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / (4 * L)) (v : Fin N → H) :
    let vbar : H := (N : ℝ)⁻¹ • ∑ k : Fin N, v k
    let wStar : H := globalMinimizer fSample m
    let avgGbar : H := (N : ℝ)⁻¹ • ∑ k : Fin N, clientGrad gradSample m k (v k)
    ‖(vbar - η • avgGbar) - wStar‖ ^ 2 ≤
      (1 - η * μ) * ‖vbar - wStar‖ ^ 2 + 6 * L * η ^ 2 * heterogeneityGap fSample m +
        2 * (N : ℝ)⁻¹ * ∑ k : Fin N, ‖vbar - v k‖ ^ 2 := by
  intro vbar wStar avgGbar
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hμpos : 0 < μ := hconv.pos
  have hLpos : 0 < L := hsmooth.pos
  have hηL_le : η * L ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hηL hLpos.le).trans_eq (by field_simp [hLpos.ne'])
  have hvbar_sub : vbar - wStar = (N : ℝ)⁻¹ • ∑ k : Fin N, (v k - wStar) := by
    have hw : wStar = (N : ℝ)⁻¹ • ∑ _k : Fin N, wStar := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hNne, one_smul]
    conv_lhs => rw [hw]
    rw [← smul_sub, Finset.sum_sub_distrib]
  have hnorm_vbar : ‖vbar - wStar‖ ^ 2 ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖v k - wStar‖ ^ 2 := by
    rw [hvbar_sub]; exact norm_avg_sq_le hN (fun k ↦ v k - wStar)
  have hnorm_avgGbar : ‖avgGbar‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ k : Fin N, ‖clientGrad gradSample m k (v k)‖ ^ 2 :=
    norm_avg_sq_le hN (fun k ↦ clientGrad gradSample m k (v k))
  have hexp : ‖(vbar - η • avgGbar) - wStar‖ ^ 2 =
      ‖vbar - wStar‖ ^ 2 - 2 * η * ⟪vbar - wStar, avgGbar⟫ + η ^ 2 * ‖avgGbar‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0.le,
      real_inner_smul_right, mul_pow]; ring
  have hinner_avg : ⟪vbar - wStar, avgGbar⟫ =
      (N : ℝ)⁻¹ * ∑ k : Fin N, ⟪vbar - wStar, clientGrad gradSample m k (v k)⟫ := by
    dsimp only [avgGbar]; rw [real_inner_smul_right, inner_sum]
  have havg_sum : -2 * η * ⟪vbar - wStar, avgGbar⟫ + η ^ 2 * ‖avgGbar‖ ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (-2 * η * ⟪vbar - wStar, clientGrad gradSample m k (v k)⟫ +
          η ^ 2 * ‖clientGrad gradSample m k (v k)‖ ^ 2) := by
    rw [hinner_avg, Finset.sum_add_distrib, mul_add]
    have h1 : -2 * η * ((N : ℝ)⁻¹ * ∑ k : Fin N, ⟪vbar - wStar, clientGrad gradSample m k (v k)⟫) =
        (N : ℝ)⁻¹ * ∑ k : Fin N, (-2 * η * ⟪vbar - wStar, clientGrad gradSample m k (v k)⟫) := by
      rw [← mul_assoc, mul_comm (-2 * η) (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
    have h2 : η ^ 2 * ‖avgGbar‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ k : Fin N, (η ^ 2 * ‖clientGrad gradSample m k (v k)‖ ^ 2) := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((N : ℝ)⁻¹) (η ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left hnorm_avgGbar (sq_nonneg η)
    linarith
  have hsum_le := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
      det_local_step_term_le hconv hsmooth m k hη0 hηL_le vbar (v k) wStar)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hcollapse := sum_collapse_alg η μ L
    (fun k ↦ ‖v k - wStar‖ ^ 2) (fun k ↦ ‖vbar - v k‖ ^ 2)
    (fun k ↦ clientLoss fSample m k vbar) (fun k ↦ clientLoss fSample m k wStar)
    (fun k ↦ clientLoss fSample m k (clientMinimizer fSample m k))
  rw [← globalLoss_apply fSample m vbar, ← globalLoss_apply fSample m wStar,
    ← heterogeneityGap_def fSample m] at hcollapse
  have hmu_bound : -η * μ * ((N : ℝ)⁻¹ * ∑ k : Fin N, ‖v k - wStar‖ ^ 2) ≤
      -η * μ * ‖vbar - wStar‖ ^ 2 := by nlinarith [mul_nonneg hη0.le hμpos.le]
  have hglobal_nn : 0 ≤ globalLoss fSample m vbar - globalLoss fSample m wStar :=
    sub_nonneg.mpr (globalMinimizer_isMinOn hN hconv hsmooth m (mem_univ vbar))
  have hdrop : 0 ≤ 2 * η * (1 - 3 * η * L) *
      (globalLoss fSample m vbar - globalLoss fSample m wStar) := by
    have : 0 ≤ 1 - 3 * η * L := by linarith
    exact mul_nonneg (by positivity) hglobal_nn
  linarith

/-- Expected squared drift of `q ≤ E` local SGD steps from `wInit` over batch trajectories. -/
theorem avg_localSDGIter_sub_init_sq_le {M N calN E sVal : ℕ}
    (hsN : sVal ≤ calN) (gradSample : Fin M → Fin N → Fin calN → H → H)
    (m : Fin M) {G : Fin M → ℝ} (η : ℝ) (wInit : H) (k : Fin N)
    (hG : ∀ (ξ : Fin E → MiniBatch calN sVal) (q : Fin E),
      HasBoundedStochGradAt gradSample m k sVal (G m)
        (localSDGIter gradSample m k η (localBatchAt (fun j ↦ (ξ j).1)) wInit q.1))
    {q : ℕ} (hq : q ≤ E) :
    (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ b : Fin N → Fin E → MiniBatch calN sVal,
          ‖localSDGIter gradSample m k η (localBatchAt (fun j ↦ (b k j).1)) wInit q -
            wInit‖ ^ 2 ≤
      η ^ 2 * (q : ℝ) ^ 2 * (G m) ^ 2 := by
  let S : Finset (Fin E) := Finset.univ.filter (fun j : Fin E ↦ j.1 < q)
  have hScard : S.card = q := by
    have hbij : S.card = (Finset.range q).card := by
      refine Finset.card_bij (fun (j : Fin E) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_)
      have hrq : r < q := Finset.mem_range.mp hr
      exact ⟨⟨r, hrq.trans_le hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrq⟩, rfl⟩
    simpa using hbij
  have hpt : ∀ b : Fin N → Fin E → MiniBatch calN sVal,
      ‖localSDGIter gradSample m k η (localBatchAt (fun j ↦ (b k j).1)) wInit q - wInit‖ ^ 2 ≤
        η ^ 2 * (q : ℝ) *
          ∑ j ∈ S, ‖miniBatchGrad gradSample m k (b k j).1
            (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1))
              wInit j.1)‖ ^ 2 := by
    intro b
    rw [localSDGIter_sub_init]
    let f : ℕ → H := fun r ↦ miniBatchGrad gradSample m k (localBatchAt (fun j ↦ (b k j).1) r)
      (localSDGIter gradSample m k η (localBatchAt (fun j ↦ (b k j).1)) wInit r)
    have hsum_eq : ∑ r ∈ Finset.range q, f r =
        ∑ j ∈ S, miniBatchGrad gradSample m k (b k j).1
          (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1) := by
      symm
      refine Finset.sum_bij (fun (j : Fin E) _ ↦ j.1)
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ ?_) (fun j _ ↦ ?_)
      · have hrq : r < q := Finset.mem_range.mp hr
        exact ⟨⟨r, hrq.trans_le hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrq⟩, rfl⟩
      · dsimp only [f]; rw [localBatchAt_of_lt _ j.2]
    change ‖-(η • ∑ r ∈ Finset.range q, f r)‖ ^ 2 ≤ _
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsum_eq]
    have htri : ‖∑ j ∈ S, miniBatchGrad gradSample m k (b k j).1
          (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1)‖ ^ 2 ≤
        (∑ j ∈ S, ‖miniBatchGrad gradSample m k (b k j).1
          (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1))
            wInit j.1)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).2
        (norm_sum_le _ _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ))
      (fun j ↦ ‖miniBatchGrad gradSample m k (b k j).1
        (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1)‖)
    simp only [one_pow, Finset.sum_const, hScard, nsmul_eq_mul, mul_one, one_mul] at hcs
    calc
      η ^ 2 * ‖∑ j ∈ S, miniBatchGrad gradSample m k (b k j).1
            (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1)‖ ^ 2
        ≤ η ^ 2 * ((q : ℝ) * ∑ j ∈ S, ‖miniBatchGrad gradSample m k (b k j).1
            (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (htri.trans hcs) (sq_nonneg η)
      _ = η ^ 2 * (q : ℝ) * ∑ j ∈ S, _ := by ring
  let cardInv : ℝ := (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ)⁻¹
  calc
    cardInv * ∑ b, ‖localSDGIter gradSample m k η
        (localBatchAt (fun j ↦ (b k j).1)) wInit q - wInit‖ ^ 2
      ≤ cardInv * ∑ b : Fin N → Fin E → MiniBatch calN sVal, η ^ 2 * (q : ℝ) *
          ∑ j ∈ S, ‖miniBatchGrad gradSample m k (b k j).1
            (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hpt b) (by positivity)
    _ = η ^ 2 * (q : ℝ) * ∑ j ∈ S, (cardInv * ∑ b : Fin N → Fin E → MiniBatch calN sVal,
          ‖miniBatchGrad gradSample m k (b k j).1
            (localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1)) wInit j.1)‖ ^ 2)
              := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [Finset.mul_sum, ← mul_assoc]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          ring
    _ ≤ η ^ 2 * (q : ℝ) * ∑ _j ∈ S, (G m) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
          refine avg_norm_miniBatchGrad_sq_le_at hsN gradSample m k j
            (fun b ↦ localSDGIter gradSample m k η (localBatchAt (fun j' ↦ (b k j').1))
              wInit j.1) (fun b ↦ hG (b k) j)
            (fun B₁ B₂ rest ↦ localSDGIter_batchAtSplitEquiv gradSample m η wInit k j k j.1
              (Or.inr le_rfl) B₁ B₂ rest)
    _ = η ^ 2 * (q : ℝ) ^ 2 * (G m) ^ 2 := by rw [Finset.sum_const, hScard, nsmul_eq_mul]; ring

/-- Batch-averaged one-round contraction of the full-client virtual average over `E` local SGD
steps. -/
theorem avg_local_round_batches_sq_le [CompleteSpace H] {M N calN E sVal : ℕ}
    (hN : 1 ≤ N) (hs1 : 1 ≤ sVal) (hsN : sVal ≤ calN)
    {μ L : ℝ} {fSample : Fin M → Fin N → Fin calN → H → ℝ}
    {gradSample : Fin M → Fin N → Fin calN → H → H}
    (hconv : IsStrongConvexClients μ fSample)
    (hsmooth : HasLipschitzGradClients L fSample gradSample)
    (m : Fin M) {G : Fin M → ℝ}
    {β₁ β₂ : Fin M → ℝ} (hper : HasPerSampleGradBound β₁ β₂ gradSample)
    {η : ℝ} (hη0 : 0 < η) (hηL : η ≤ 1 / (4 * L)) (hημ : η * μ ≤ 1) (wInit : H)
    (hG : ∀ (k : Fin N) (ξ : Fin E → MiniBatch calN sVal) (q : Fin E),
      HasBoundedStochGradAt gradSample m k sVal (G m)
        (localSDGIter gradSample m k η (localBatchAt (fun j ↦ (ξ j).1)) wInit q.1)) :
    let vbarE : (Fin N → Fin E → MiniBatch calN sVal) → H := fun b ↦
      (N : ℝ)⁻¹ • ∑ k : Fin N,
        localSDGIter gradSample m k η (localBatchAt (fun j ↦ (b k j).1)) wInit E
    let S_E : ℝ := ∑ p ∈ Finset.range E, (1 - η * μ) ^ p
    (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ)⁻¹ *
        ∑ b, ‖vbarE b - globalMinimizer fSample m‖ ^ 2 ≤
      (1 - η * μ) ^ E * ‖wInit - globalMinimizer fSample m‖ ^ 2 +
        η ^ 2 * S_E * mfaRandB N E L (heterogeneityGap fSample m) (β₁ m) (β₂ m) (G m) := by
  intro vbarE S_E
  let wStar : H := globalMinimizer fSample m
  let B := mfaRandB N E L (heterogeneityGap fSample m) (β₁ m) (β₂ m) (G m)
  let c : ℝ := (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ)⁻¹
  let v : ℕ → (Fin N → Fin E → MiniBatch calN sVal) → Fin N → H := fun q b k ↦
    localSDGIter gradSample m k η (localBatchAt (fun j ↦ (b k j).1)) wInit q
  let vbar : ℕ → (Fin N → Fin E → MiniBatch calN sVal) → H := fun q b ↦
    (N : ℝ)⁻¹ • ∑ k : Fin N, v q b k
  let e : ℕ → ℝ := fun q ↦ c * ∑ b, ‖vbar q b - wStar‖ ^ 2
  have hc_nn : 0 ≤ c := by positivity
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hcard_ne : (Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ) ≠ 0 :=
    card_miniBatchFun_ne_zero hsN
  have hstep : ∀ p : Fin E, e (p.1 + 1) ≤ (1 - η * μ) * e p.1 + η ^ 2 * B := by
    intro p
    let g : Fin N → (Fin N → Fin E → MiniBatch calN sVal) → H := fun k b ↦
      miniBatchGrad gradSample m k (b k p).1 (v p.1 b k)
    let gbar : Fin N → (Fin N → Fin E → MiniBatch calN sVal) → H := fun k b ↦
      clientGrad gradSample m k (v p.1 b k)
    let avgG : (Fin N → Fin E → MiniBatch calN sVal) → H := fun b ↦ (N : ℝ)⁻¹ • ∑ k : Fin N, g k b
    let avgGbar : (Fin N → Fin E → MiniBatch calN sVal) → H := fun b ↦
      (N : ℝ)⁻¹ • ∑ k : Fin N, gbar k b
    have hv_succ : ∀ b, vbar (p.1 + 1) b = vbar p.1 b - η • avgG b := fun b ↦ by
      have hv_k : ∀ k : Fin N, v (p.1 + 1) b k = v p.1 b k - η • g k b := fun k ↦ by
        dsimp only [v, g]; rw [localSDGIter_succ, localBatchAt_of_lt _ p.2]
      dsimp only [vbar, avgG]
      simp_rw [hv_k, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, smul_comm η (N : ℝ)⁻¹]
    have horth_step : ∑ b, ‖vbar (p.1 + 1) b - wStar‖ ^ 2 =
        ∑ b, ‖vbar p.1 b - η • avgGbar b - wStar‖ ^ 2 +
          η ^ 2 * ∑ b, ‖avgG b - avgGbar b‖ ^ 2 := by
      have hexp : ∀ b, ‖vbar (p.1 + 1) b - wStar‖ ^ 2 =
          ‖vbar p.1 b - η • avgGbar b - wStar‖ ^ 2 -
            2 * η * ⟪vbar p.1 b - η • avgGbar b - wStar, avgG b - avgGbar b⟫ +
            η ^ 2 * ‖avgG b - avgGbar b‖ ^ 2 := fun b ↦ by
        have hsub : vbar (p.1 + 1) b - wStar =
            (vbar p.1 b - η • avgGbar b - wStar) - η • (avgG b - avgGbar b) := by
          rw [hv_succ, smul_sub]; abel
        rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hη0.le,
          real_inner_smul_right, mul_pow]; ring
      have hcross : ∑ b, ⟪vbar p.1 b - η • avgGbar b - wStar, avgG b - avgGbar b⟫ = 0 := by
        have havg_diff : ∀ b, avgG b - avgGbar b = (N : ℝ)⁻¹ • ∑ k : Fin N, (g k b - gbar k b) :=
          fun b ↦ by dsimp only [avgG, avgGbar]; rw [← smul_sub, Finset.sum_sub_distrib]
        simp_rw [havg_diff, real_inner_smul_right, inner_sum]
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k₀ _ ↦ ?_)
        refine sum_inner_miniBatchGrad_sub_eq_zero hs1 hsN gradSample m k₀ p
          (fun b ↦ vbar p.1 b - η • avgGbar b - wStar) (fun b ↦ v p.1 b k₀)
          (fun B₁ B₂ rest ↦ ?_)
          (fun B₁ B₂ rest ↦ localSDGIter_batchAtSplitEquiv gradSample m η wInit k₀ p k₀ p.1
            (Or.inr le_rfl) B₁ B₂ rest)
        have hvk : ∀ k : Fin N,
            v p.1 ((batchAtSplitEquiv _ k₀ p).symm (B₁, rest)) k =
              v p.1 ((batchAtSplitEquiv _ k₀ p).symm (B₂, rest)) k := fun k ↦ by
          by_cases hk : k = k₀
          · subst hk
            exact localSDGIter_batchAtSplitEquiv gradSample m η wInit k p k p.1
              (Or.inr le_rfl) B₁ B₂ rest
          · exact localSDGIter_batchAtSplitEquiv gradSample m η wInit k₀ p k p.1
              (Or.inl hk) B₁ B₂ rest
        dsimp only [vbar, avgGbar, gbar]; simp only [hvk]
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcross]
      ring
    have hvar_orth : ∑ b, ‖avgG b - avgGbar b‖ ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ k : Fin N, ∑ b, ‖g k b - gbar k b‖ ^ 2 := by
      have hsq : ∀ b, ‖avgG b - avgGbar b‖ ^ 2 =
          ((N : ℝ) ^ 2)⁻¹ * ∑ k₁ : Fin N, ∑ k₂ : Fin N,
            ⟪g k₁ b - gbar k₁ b, g k₂ b - gbar k₂ b⟫ := fun b ↦ by
        have hdiff : avgG b - avgGbar b = (N : ℝ)⁻¹ • ∑ k : Fin N, (g k b - gbar k b) := by
          dsimp only [avgG, avgGbar]; rw [← smul_sub, Finset.sum_sub_distrib]
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow,
          ← real_inner_self_eq_norm_sq, sum_inner]
        simp_rw [inner_sum]; rw [inv_pow]
      have hoff : ∀ k₁ k₂ : Fin N, k₁ ≠ k₂ →
          ∑ b, ⟪g k₁ b - gbar k₁ b, g k₂ b - gbar k₂ b⟫ = 0 := by
        intro k₁ k₂ hk
        refine sum_inner_miniBatchGrad_sub_eq_zero hs1 hsN gradSample m k₂ p
          (fun b ↦ g k₁ b - gbar k₁ b) (fun b ↦ v p.1 b k₂) (fun B₁ B₂ rest ↦ ?_)
          (fun B₁ B₂ rest ↦ localSDGIter_batchAtSplitEquiv gradSample m η wInit k₂ p k₂ p.1
            (Or.inr le_rfl) B₁ B₂ rest)
        have hv1 := localSDGIter_batchAtSplitEquiv gradSample m η wInit k₂ p k₁ p.1
          (Or.inl hk) B₁ B₂ rest
        dsimp only [g, gbar, v]
        rw [hv1, batchAtSplitEquiv_symm_ne k₂ p B₁ rest (Or.inl hk),
          batchAtSplitEquiv_symm_ne k₂ p B₂ rest (Or.inl hk)]
      simp_rw [hsq]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      calc
        ∑ k₁ : Fin N, ∑ b, ∑ k₂ : Fin N, ⟪g k₁ b - gbar k₁ b, g k₂ b - gbar k₂ b⟫
          = ∑ k₁ : Fin N, ∑ k₂ : Fin N, ∑ b, ⟪g k₁ b - gbar k₁ b, g k₂ b - gbar k₂ b⟫ :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ k₁ : Fin N, ∑ b, ⟪g k₁ b - gbar k₁ b, g k₁ b - gbar k₁ b⟫ :=
              Finset.sum_congr rfl fun k₁ _ ↦
                Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ hoff k₁ k₂ hne.symm)
                  (fun hk ↦ (hk (Finset.mem_univ k₁)).elim)
        _ = ∑ k₁ : Fin N, ∑ b, ‖g k₁ b - gbar k₁ b‖ ^ 2 :=
              Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _
    have hvar_bd : c * ∑ b, ‖avgG b - avgGbar b‖ ^ 2 ≤
        ((N : ℝ) ^ 2)⁻¹ * ∑ _k : Fin N, 4 * (β₁ m + β₂ m * (G m) ^ 2) := by
      rw [hvar_orth, mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
      calc
        c * ∑ b, ‖g k b - gbar k b‖ ^ 2
          ≤ c * ∑ _b : Fin N → Fin E → MiniBatch calN sVal, 4 * (β₁ m + β₂ m * (G m) ^ 2) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦
                norm_miniBatchGrad_sub_clientGrad_sq_le hs1 hsN hper (hG k (b k) p) (b k p)) hc_nn
        _ = 4 * (β₁ m + β₂ m * (G m) ^ 2) := by
              dsimp only [c]
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hcard_ne, one_mul]
    have hdesc : c * ∑ b, ‖vbar p.1 b - η • avgGbar b - wStar‖ ^ 2 ≤
        (1 - η * μ) * e p.1 + 6 * L * η ^ 2 * heterogeneityGap fSample m +
          2 * (N : ℝ)⁻¹ * ∑ k : Fin N, (c * ∑ b, ‖vbar p.1 b - v p.1 b k‖ ^ 2) := by
      have hsum_d := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) ↦
        det_local_step_descent_le hN hconv hsmooth m hη0 hηL (v p.1 b)
      refine (mul_le_mul_of_nonneg_left hsum_d hc_nn).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, mul_add]
      rw [Finset.sum_comm]
      have hc1 : c * ((Fintype.card (Fin N → Fin E → MiniBatch calN sVal) : ℝ) *
          (6 * L * η ^ 2 * heterogeneityGap fSample m)) =
          6 * L * η ^ 2 * heterogeneityGap fSample m := by
        dsimp only [c]; rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
      dsimp only [e]; rw [hc1]; ring
    have hdrift : 2 * (N : ℝ)⁻¹ * ∑ k : Fin N, (c * ∑ b, ‖vbar p.1 b - v p.1 b k‖ ^ 2) ≤
        8 * η ^ 2 * ((E : ℝ) - 1) ^ 2 * (G m) ^ 2 := by
      have hmean_min : ∀ b, ∑ k : Fin N, ‖vbar p.1 b - v p.1 b k‖ ^ 2 ≤
          ∑ k : Fin N, ‖v p.1 b k - wInit‖ ^ 2 := fun b ↦ by
        have havg_w : (N : ℝ)⁻¹ • ∑ k : Fin N, (v p.1 b k - wInit) = vbar p.1 b - wInit := by
          have hw : wInit = (N : ℝ)⁻¹ • ∑ _k : Fin N, wInit := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
              smul_smul, inv_mul_cancel₀ hNne, one_smul]
          conv_rhs => rw [hw]
          dsimp only [vbar]; rw [← smul_sub, Finset.sum_sub_distrib]
        have hmin := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_le
          (Finset.univ : Finset (Fin N)) (fun k ↦ v p.1 b k - wInit)
        simp only [ProbabilityTheory.miniBatchAvg_def, Finset.card_univ, Fintype.card_fin,
          havg_w] at hmin
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).le.trans hmin
        rw [norm_sub_rev, sub_sub_sub_cancel_right]
      have hswap : ∑ k : Fin N, (c * ∑ b, ‖vbar p.1 b - v p.1 b k‖ ^ 2) ≤
          ∑ k : Fin N, (c * ∑ b, ‖v p.1 b k - wInit‖ ^ 2) := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
        nth_rw 2 [Finset.sum_comm]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hmean_min b) hc_nn
      have hclient : ∀ k : Fin N, c * ∑ b, ‖v p.1 b k - wInit‖ ^ 2 ≤
          η ^ 2 * ((E : ℝ) - 1) ^ 2 * (G m) ^ 2 := fun k ↦ by
        have hp1 := avg_localSDGIter_sub_init_sq_le hsN gradSample m η wInit k (hG k) p.2.le
        have hple : (p.1 : ℝ) ^ 2 ≤ ((E : ℝ) - 1) ^ 2 := by
          have : (p.1 : ℝ) + 1 ≤ E := by exact_mod_cast p.2
          nlinarith [Nat.cast_nonneg (α := ℝ) p.1]
        exact hp1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hple (sq_nonneg η)) (sq_nonneg (G m)))
      calc
        2 * (N : ℝ)⁻¹ * ∑ k : Fin N, (c * ∑ b, ‖vbar p.1 b - v p.1 b k‖ ^ 2)
          ≤ 2 * (N : ℝ)⁻¹ * ∑ _k : Fin N, (η ^ 2 * ((E : ℝ) - 1) ^ 2 * (G m) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (hswap.trans (Finset.sum_le_sum fun k _ ↦ hclient k)) (by positivity)
        _ = 2 * η ^ 2 * ((E : ℝ) - 1) ^ 2 * (G m) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
        _ ≤ 8 * η ^ 2 * ((E : ℝ) - 1) ^ 2 * (G m) ^ 2 := by
              nlinarith [sq_nonneg (η * ((E : ℝ) - 1) * (G m))]
    have he_succ : e (p.1 + 1) = c * ∑ b, ‖vbar p.1 b - η • avgGbar b - wStar‖ ^ 2 +
        η ^ 2 * (c * ∑ b, ‖avgG b - avgGbar b‖ ^ 2) := by
      dsimp only [e]; rw [horth_step]; ring
    rw [he_succ]
    have hvar_mul : η ^ 2 * (c * ∑ b, ‖avgG b - avgGbar b‖ ^ 2) ≤
        η ^ 2 * (((N : ℝ) ^ 2)⁻¹ * ∑ _k : Fin N, 4 * (β₁ m + β₂ m * (G m) ^ 2)) :=
      mul_le_mul_of_nonneg_left hvar_bd (sq_nonneg η)
    dsimp only [B]; rw [mfaRandB_apply]; linarith
  have hrec : ∀ q : ℕ, q ≤ E →
      e q ≤ (1 - η * μ) ^ q * e 0 + η ^ 2 * (∑ j ∈ Finset.range q, (1 - η * μ) ^ j) * B := by
    intro q
    induction q with
    | zero => intro _; simp
    | succ q ih =>
      intro hq
      have h1x : 0 ≤ 1 - η * μ := sub_nonneg.mpr hημ
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hq)) h1x
      have hs := hstep ⟨q, hq⟩
      have hsum : (1 - η * μ) * ∑ j ∈ Finset.range q, (1 - η * μ) ^ j + 1 =
          ∑ j ∈ Finset.range (q + 1), (1 - η * μ) ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        refine congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ by ring)
      calc
        e (q + 1) ≤ (1 - η * μ) * e q + η ^ 2 * B := hs
        _ ≤ (1 - η * μ) * ((1 - η * μ) ^ q * e 0 +
              η ^ 2 * (∑ j ∈ Finset.range q, (1 - η * μ) ^ j) * B) + η ^ 2 * B := by linarith
        _ = (1 - η * μ) ^ (q + 1) * e 0 +
              η ^ 2 * ((1 - η * μ) * ∑ j ∈ Finset.range q, (1 - η * μ) ^ j + 1) * B := by ring
        _ = (1 - η * μ) ^ (q + 1) * e 0 +
              η ^ 2 * (∑ j ∈ Finset.range (q + 1), (1 - η * μ) ^ j) * B := by rw [hsum]
  have he0 : e 0 = ‖wInit - wStar‖ ^ 2 := by
    have hv0 : ∀ b, vbar 0 b = wInit := fun b ↦ by
      dsimp only [vbar, v]
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hNne, one_smul]
    dsimp only [e, c]
    simp_rw [hv0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hcard_ne, one_mul]
  simpa only [e, c, vbar, v, wStar, S_E, B, he0, mul_assoc] using hrec E le_rfl

end LocalDescent

end Papers.arxiv_2207_04330
