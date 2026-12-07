module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v2), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00292.GridScaling
public import Papers.arxiv_2211_00292.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Oracle Corollaries of Theorem 1 for Network-Aligned Signals and Elastic Net

Formalizes Corollaries 1–3 and the Elastic Net specialization from `arXiv:2211.00292v2`.

## Source correspondence

- `arXiv:2211.00292v2`, Section 2.1 Corollaries 1–3 (`theory.tex:45-86`,
  `appendix_proofs.tex:203-238`).
- `arXiv:2211.00292v2`, Section 2.2 Elastic Net bound (`theory.tex:87-90`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Connected Positivity & Oracle Bound Packaging -/

/-- Any connected simple graph on `p ≥ 2` vertices has `1 ≤ m` edges and strictly positive
inverse scaling factor `0 < invScalingFactor (graphIncMatrix G e)`. -/
theorem invScalingFactor_graphIncMatrix_pos {p m : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hp : 2 ≤ p) (hG : G.Connected) (e : Fin m ≃ G.edgeFinset) :
    0 < invScalingFactor (graphIncMatrix G e) := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_zero
    have hker : kerDim (graphIncMatrix G e) = p := by
      rw [kerDim_def]
      have htop : LinearMap.ker (graphIncMatrix G e).toEuclideanLin = ⊤ :=
        LinearMap.ker_eq_top.mpr (LinearMap.ext fun _ ↦ by ext i; exact Fin.elim0 i)
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    have h1 := kerDim_graphIncMatrix_eq_one_of_connected hG e
    omega
  have hp_gt : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp; linarith
  exact lt_of_lt_of_le (div_pos hp_gt (mul_pos (Real.sqrt_pos.mpr two_pos)
    (Nat.cast_pos.mpr hm_pos))) (invScalingFactor_ge_of_connected hp hG e)

private lemma graph_min_degree_pos_of_edges {p m d : ℕ} {G : SimpleGraph (Fin p)}
    [DecidableRel G.Adj] (hm : 1 ≤ m) (e : Fin m ≃ G.edgeFinset) (hd : G.maxDegree ≤ d) :
    1 ≤ d := by
  obtain ⟨u, v, _, hadj, _⟩ := exists_eq_sym2_adj G e ⟨0, hm⟩
  have hdu : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
  exact le_trans (hdu.trans (G.degree_le_maxDegree u)) hd

private lemma compatibilityFactor_sq_term_le {p m d : ℕ} (G : SimpleGraph (Fin p))
    [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) (hd : G.maxDegree ≤ d)
    (S : Finset (Fin m)) :
    (S.card : ℝ) * (compatibilityFactor (graphIncMatrix G e) S)⁻¹ ^ 2 ≤
      4 * (Nat.min d S.card : ℝ) * (S.card : ℝ) := by
  by_cases hS : S.Nonempty
  · exact (mul_le_mul_of_nonneg_left
      (inv_compatibilityFactor_graphIncMatrix_sq_le G e hd hS) (Nat.cast_nonneg _)).trans_eq
      (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

/-- High-probability GEN prediction & estimation oracle event with upper bound `B`. -/
def GenErrorEvent {Ω : Type*} {n m p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (covMat : Matrix (Fin p) (Fin p) ℝ)
    (lam1 lam2 B : ℝ) : Set Ω :=
  let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
  {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
    IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
      ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ B ∧
      ‖βHat - βStar‖ ^ 2 ≤ B / (64 * μ)}

theorem genErrorEvent_def {Ω : Type*} {n m p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (Y : Ω → EuclideanSpace ℝ (Fin n)) (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (covMat : Matrix (Fin p) (Fin p) ℝ)
    (lam1 lam2 B : ℝ) :
    GenErrorEvent X Y Γ βStar covMat lam1 lam2 B =
      {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ B ∧
          ‖βHat - βStar‖ ^ 2 ≤
            B / (64 * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))} := by
  unfold GenErrorEvent; rfl

private lemma probReal_genErrorEvent_of_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor Γ *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2) (hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1)
    (S : Finset (Fin m)) {B : ℝ}
    (hReg1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
        (1 / 2 : ℝ) * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    (hReg2 : lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤
      σ ^ 2 / 18)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    (hB : 8192 * (σ ^ 2 * gammaMax covMat /
        gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
      2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 /
        gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) +
      1024 * (lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar))) ≤ B) :
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenErrorEvent X Y Γ βStar covMat lam1 lam2 B) := by
  have : IsProbabilityMeasure P := hModel.isProbability
  rw [genErrorEvent_def]
  refine (hModel.probReal_gen_error Γ hσ hδ hm hmp hn hlam1 hlam2 hlam2_ub S hReg1 hReg2
    hmu_pos).trans (measureReal_mono (fun ω hω βHat hmin ↦ ?_) (measure_ne_top P _))
  obtain ⟨hp_le, he_le⟩ := hω βHat hmin
  refine ⟨hp_le.trans hB, he_le.trans ?_⟩
  have hdiv := div_le_div_of_nonneg_right hB
    (show (0 : ℝ) ≤ 64 * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)) by positivity)
  refine le_trans (le_of_eq ?_) hdiv
  field_simp [hmu_pos.ne']; ring

private lemma two_le_of_two_le_sq {m p : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) : 2 ≤ p := by
  by_contra hp_lt; push Not at hp_lt
  have : p ^ 2 ≤ 1 := by interval_cases p <;> norm_num
  omega

private lemma two_mul_rank_sq_le (n_c : ℕ) (δ : ℝ) :
    (Real.sqrt (n_c : ℝ) + δ) ^ 2 ≤ 2 * ((n_c : ℝ) + δ ^ 2) := by
  have h1 : Real.sqrt (n_c : ℝ) ^ 2 = (n_c : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  nlinarith only [sq_nonneg (Real.sqrt (n_c : ℝ) - δ), h1]

private lemma lam1_sq_eq {m p n : ℕ} (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n)
    (Γ : Matrix (Fin m) (Fin p) ℝ) {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) {σ lam1 : ℝ}
    (hlam1 : lam1 = 32 * σ * invScalingFactor Γ *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))) :
    lam1 ^ 2 = 1024 * σ ^ 2 * invScalingFactor Γ ^ 2 *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hCov
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := two_le_of_two_le_sq hm hmp; omega : 1 ≤ p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [hlam1, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma le_mu_of_reg_main {σ gmax T μ : ℝ} (hσ : 0 < σ) (hmu : 0 < μ)
    (hReg : 8192 * (σ ^ 2 * gmax / μ) * T ≤ σ ^ 2) : 8192 * gmax * T ≤ μ := by
  have hmul := mul_le_mul_of_nonneg_right hReg hmu.le
  rw [show 8192 * (σ ^ 2 * gmax / μ) * T * μ = (8192 * gmax * T) * σ ^ 2 by
      field_simp [hmu.ne'], mul_comm (σ ^ 2) μ] at hmul
  exact le_of_mul_le_mul_right hmul (sq_pos_of_pos hσ)

private lemma div_sq_mul_le {a b σ c : ℝ} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a / σ ^ 2 ≤ (c / σ ^ 2) * b :=
  (mul_le_mul_of_nonneg_left hab (div_nonneg hc (sq_nonneg σ))).trans_eq' (by ring)

/-! ### 2. Hard Jump-Sparsity and `ℓ₁` Network-Alignment Corollaries -/

/-- **Corollary 1 (`\label{eq:16}`, `theory.tex:47-55`).**
Prediction and estimation error bounds under hard jump-sparsity `‖Γ β*‖₀ ≤ s`. -/
theorem IsGaussianDesignModel.probReal_gen_error_jumpSparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p d s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hd : G.maxDegree ≤ d) (hs : IsJumpSparse (graphIncMatrix G e) βStar s)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) *
        (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) / (n : ℝ) +
          1024 * invScalingFactor (graphIncMatrix G e) ^ 2 * (Nat.min d s : ℝ) *
            ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ) +
        1024 * invScalingFactor Γ ^ 2 * (Nat.min d s : ℝ) *
          ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ)))
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ rhs
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ Γ.toEuclideanLin βStar j ≠ 0
  have hS_le : S.card ≤ s := by
    dsimp only [S, Γ]
    rw [← EuclideanSpace.l0Norm_def]
    exact isJumpSparse_iff.mp hs
  have hcompat : (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 ≤
      4 * (Nat.min d s : ℝ) * (s : ℝ) :=
    (compatibilityFactor_sq_term_le G e hd S).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        (Nat.min_le_right _ _).trans hS_le⟩)) (by norm_num))
      (Nat.cast_le.mpr hS_le) (Nat.cast_nonneg _) (by positivity))
  have htail : vecRestrictCompl S (Γ.toEuclideanLin βStar) = 0 :=
    vecRestrictCompl_filter_ne_zero (Γ.toEuclideanLin βStar)
  have hlam1_sq := lam1_sq_eq hm hmp hn Γ hModel.posSemidef_cov hlam1
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := two_le_of_two_le_sq hm hmp; omega : 1 ≤ p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let A : ℝ := ((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)
  let B0 : ℝ :=
    1024 * invScalingFactor Γ ^ 2 * (Nat.min d s : ℝ) * ((s : ℝ) * Real.log (p : ℝ) / (n : ℝ))
  have hA_nn : 0 ≤ gammaMax covMat * A := by dsimp only [A]; positivity
  have hB0_nn : 0 ≤ gammaMax covMat * B0 := by
    dsimp only [B0]; have := invScalingFactor_nonneg Γ; positivity
  have h8192 : 8192 * gammaMax covMat * (A + B0) ≤ μ := le_mu_of_reg_main hσ hmu_pos hReg
  have hterm2_le : lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 ≤
      4 * σ ^ 2 * gammaMax covMat * B0 := by
    rw [hlam1_sq, mul_assoc (1024 * σ ^ 2 * _ * _)]
    exact (mul_le_mul_of_nonneg_left hcompat (by positivity)).trans_eq (by dsimp only [B0]; ring)
  have hReg1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤ (1 / 2 : ℝ) * μ := by
    have hq1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) ≤
        288 * gammaMax covMat * A :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (two_mul_rank_sq_le _ δ)
        (by positivity)) hn_pos.le).trans_eq (by dsimp only [A]; ring)
    have hq2 : 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
        144 * gammaMax covMat * B0 := by
      calc 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2
          = 36 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2) / σ ^ 2 := by ring
        _ ≤ (36 / σ ^ 2) * (4 * σ ^ 2 * gammaMax covMat * B0) :=
            div_sq_mul_le (by norm_num) hterm2_le
        _ = 144 * gammaMax covMat * B0 := by field_simp [hσ.ne']; ring
    have hsum : 288 * gammaMax covMat * A + 144 * gammaMax covMat * B0 ≤ (1 / 2 : ℝ) * μ := by
      linarith only [h8192, hA_nn, hB0_nn]
    linarith only [hq1, hq2, hsum]
  refine probReal_genErrorEvent_of_const Γ hModel hσ hδ hm hmp hn hlam1 hlam2 hlam2_ub S
    hReg1 (by rw [htail, EuclideanSpace.l1Norm_zero, mul_zero]; positivity) hmu_pos (B := rhs) ?_
  rw [htail, EuclideanSpace.l1Norm_zero, mul_zero, mul_zero, add_zero]
  have hB2 : 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / μ) ≤
      8192 * (σ ^ 2 * gammaMax covMat / μ) * B0 := by
    have hdiv : 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2) / μ ≤
        2048 * (4 * σ ^ 2 * gammaMax covMat * B0) / μ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hterm2_le (by norm_num)) hmu_pos.le
    calc 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / μ)
        = 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2) / μ := by ring
      _ ≤ 2048 * (4 * σ ^ 2 * gammaMax covMat * B0) / μ := hdiv
      _ = 8192 * (σ ^ 2 * gammaMax covMat / μ) * B0 := by dsimp only [μ, B0, Γ]; ring
  dsimp only [rhs, μ, B0, Γ] at hB2 ⊢; linarith only [hB2]

/-- **Corollary 2 (`\label{eq:l1-sparse-pred}`, `theory.tex:59-68`).**
Prediction and estimation error bounds when `‖Γ β*‖₁` is small (taking `S = ∅`). -/
theorem IsGaussianDesignModel.probReal_gen_error_l1Sparse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor Γ *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2) (hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat /
        gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) *
        (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
      32768 * σ * invScalingFactor Γ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) ≤ σ ^ 2) :
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
      32768 * σ * invScalingFactor Γ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro μ rhs
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := two_le_of_two_le_sq hm hmp; omega : 1 ≤ p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm1_nn : 0 ≤ 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) := by positivity
  have hterm2_nn : 0 ≤ 32768 * σ * invScalingFactor Γ *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
      EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ.le)
      (invScalingFactor_nonneg Γ)) (Real.sqrt_nonneg _)) (EuclideanSpace.l1Norm_nonneg _)
  have hterm1_le : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) ≤
      σ ^ 2 := by change _ + _ ≤ _ at hReg; linarith only [hReg, hterm2_nn]
  have hterm2_le : 1024 * (lam1 *
      EuclideanSpace.l1Norm (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar))) ≤ σ ^ 2 := by
    rw [vecRestrictCompl_empty, hlam1]
    have heq : 1024 * (32 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar)) =
        32768 * σ * invScalingFactor Γ *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) := by ring
    change _ + _ ≤ _ at hReg; linarith only [hReg, hterm1_nn, heq]
  have hReg1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * ((∅ : Finset (Fin m)).card : ℝ) *
        (compatibilityFactor Γ ∅)⁻¹ ^ 2 / σ ^ 2 ≤ (1 / 2 : ℝ) * μ := by
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    have h8192 := le_mu_of_reg_main hσ hmu_pos hterm1_le
    have hq1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) ≤
        288 * gammaMax covMat * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (two_mul_rank_sq_le _ δ)
        (by positivity)) hn_pos.le).trans_eq (by ring)
    have hnn : 0 ≤ gammaMax covMat * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) := by positivity
    linarith only [hq1, h8192, hnn]
  have hReg2 : lam1 * EuclideanSpace.l1Norm (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar)) ≤
      σ ^ 2 / 18 := by
    have hlam1_nn : 0 ≤ lam1 := by
      rw [hlam1]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ.le)
        (invScalingFactor_nonneg Γ)) (Real.sqrt_nonneg _)
    linarith only [hterm2_le, mul_nonneg hlam1_nn (EuclideanSpace.l1Norm_nonneg
      (vecRestrictCompl ∅ (Γ.toEuclideanLin βStar)))]
  refine probReal_genErrorEvent_of_const Γ hModel hσ hδ hm hmp hn hlam1 hlam2 hlam2_ub ∅
    hReg1 hReg2 hmu_pos (B := rhs) ?_
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero,
    vecRestrictCompl_empty, hlam1]
  dsimp only [rhs]; apply le_of_eq; ring

/-! ### 3. Soft `ℓ_q` Network Alignment Corollary -/

private lemma rpow_sub_div_mul_neg {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a ^ 2 * b / c) * (a * b / c) ^ (-q) = a ^ (2 - q) * b ^ (1 - q) / c ^ (1 - q) := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [Real.div_rpow hab.le hc.le, Real.mul_rpow ha.le hb.le, Real.rpow_neg ha.le,
    Real.rpow_neg hb.le, Real.rpow_neg hc.le]
  have ha2 : a ^ 2 * (a ^ q)⁻¹ = a ^ (2 - q) := by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_neg ha.le, ← Real.rpow_add ha, sub_eq_add_neg]
    norm_num
  have hb1 : b * (b ^ q)⁻¹ = b ^ (1 - q) := by
    conv_lhs => arg 1; rw [← Real.rpow_one b]
    rw [← Real.rpow_neg hb.le, ← Real.rpow_add hb, sub_eq_add_neg]
  have hc1 : c⁻¹ * (c ^ q)⁻¹⁻¹ = (c ^ (1 - q))⁻¹ := by
    rw [inv_inv, ← Real.rpow_neg_one c, ← Real.rpow_add hc, ← Real.rpow_neg hc.le]
    congr 1; ring
  calc (a ^ 2 * b / c) * ((a ^ q)⁻¹ * (b ^ q)⁻¹ / (c ^ q)⁻¹)
      = (a ^ 2 * (a ^ q)⁻¹) * (b * (b ^ q)⁻¹) * (c⁻¹ * (c ^ q)⁻¹⁻¹) := by
        simp only [div_eq_mul_inv]; ring
    _ = a ^ (2 - q) * b ^ (1 - q) / c ^ (1 - q) := by rw [ha2, hb1, hc1, div_eq_mul_inv]

private lemma rpow_one_sub_mul {a b c q : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    a * (a * b / c) ^ (1 - q) = a ^ (2 - q) * b ^ (1 - q) / c ^ (1 - q) := by
  rw [Real.div_rpow (mul_pos ha hb).le hc.le, Real.mul_rpow ha.le hb.le]
  have ha2 : a * a ^ (1 - q) = a ^ (2 - q) := by
    conv_lhs => arg 1; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]; congr 1; ring
  calc a * (a ^ (1 - q) * b ^ (1 - q) / c ^ (1 - q))
      = (a * a ^ (1 - q)) * b ^ (1 - q) / c ^ (1 - q) := by ring
    _ = a ^ (2 - q) * b ^ (1 - q) / c ^ (1 - q) := by rw [ha2]

private lemma rpow_sq_mul_neg_two_q {x c q : ℝ} (hx : 0 < x) (hc : 0 < c) (_hq : 0 < q) :
    (x ^ 2 / c) * ((x / c) ^ (1 / (1 + q))) ^ (-2 * q) =
      x ^ (2 / (1 + q)) / c ^ ((1 - q) / (1 + q)) := by
  have h1q : (1 : ℝ) + q ≠ 0 := by linarith
  rw [← Real.rpow_mul (div_pos hx hc).le, Real.div_rpow hx.le hc.le]
  have hexpx : (2 : ℝ) + (1 / (1 + q)) * (-2 * q) = 2 / (1 + q) := by field_simp [h1q]; ring
  have hexpc : 1 + (1 / (1 + q)) * (-2 * q) = (1 - q) / (1 + q) := by field_simp [h1q]; ring
  have hxpow : x ^ 2 * x ^ (1 / (1 + q) * (-2 * q)) = x ^ (2 / (1 + q)) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx, Nat.cast_ofNat, hexpx]
  have hcpow : (c ^ (1 / (1 + q) * (-2 * q)) * c)⁻¹ = (c ^ ((1 - q) / (1 + q)))⁻¹ := by
    congr 1; conv_lhs => arg 2; rw [← Real.rpow_one c]
    rw [← Real.rpow_add hc, add_comm, hexpc]
  calc (x ^ 2 / c) * (x ^ (1 / (1 + q) * (-2 * q)) / c ^ (1 / (1 + q) * (-2 * q)))
      = (x ^ 2 * x ^ (1 / (1 + q) * (-2 * q))) * (c ^ (1 / (1 + q) * (-2 * q)) * c)⁻¹ := by
        rw [mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
    _ = x ^ (2 / (1 + q)) / c ^ ((1 - q) / (1 + q)) := by
        rw [hxpow, hcpow]; simp only [div_eq_mul_inv]

private lemma rpow_one_mul_one_sub_q {x c q : ℝ} (hx : 0 < x) (hc : 0 < c) (_hq : 0 < q) :
    x * ((x / c) ^ (1 / (1 + q))) ^ (1 - q) = x ^ (2 / (1 + q)) / c ^ ((1 - q) / (1 + q)) := by
  have h1q : (1 : ℝ) + q ≠ 0 := by linarith
  rw [← Real.rpow_mul (div_pos hx hc).le,
    show 1 / (1 + q) * (1 - q) = (1 - q) / (1 + q) by ring, Real.div_rpow hx.le hc.le]
  have hexp : 1 + (1 - q) / (1 + q) = 2 / (1 + q) := by field_simp [h1q]; ring
  calc x * (x ^ ((1 - q) / (1 + q)) / c ^ ((1 - q) / (1 + q)))
      = (x ^ (1 : ℝ) * x ^ ((1 - q) / (1 + q))) / c ^ ((1 - q) / (1 + q)) := by
        rw [Real.rpow_one]; ring
    _ = x ^ (2 / (1 + q)) / c ^ ((1 - q) / (1 + q)) := by rw [← Real.rpow_add hx, hexp]

/-- **Corollary 3 (`\label{cor:5}`, `theory.tex:75-86`,
`appendix_proofs.tex:203-238`).** -/
theorem IsGaussianDesignModel.probReal_gen_error_lqAligned
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p d : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 q Rq : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2)
    (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor (graphIncMatrix G e) *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ lam1)
    (hd : G.maxDegree ≤ d) (hq0 : 0 < q) (hq1 : q < 1)
    (hRq : IsLqAligned (graphIncMatrix G e) βStar q Rq)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat +
      lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat / gammaMin ((1 / 64 : ℝ) • covMat +
        lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) *
        (((kerDim (graphIncMatrix G e) : ℝ) + δ ^ 2) / (n : ℝ)) +
      9437184 * min
        ((σ * invScalingFactor (graphIncMatrix G e)) ^ (2 - q) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
          (d : ℝ) ^ (1 - q) / (gammaMin ((1 / 64 : ℝ) • covMat +
            lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) ^ (1 - q))
        ((σ * invScalingFactor (graphIncMatrix G e)) ^ (2 / (1 + q)) *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
          Rq ^ (2 / (1 + q)) / (gammaMin ((1 / 64 : ℝ) • covMat +
            lam2 • ((graphIncMatrix G e)ᵀ * graphIncMatrix G e))) ^ ((1 - q) / (1 + q))) ≤
        σ ^ 2) :
    let Γ := graphIncMatrix G e
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let term1 := (σ * invScalingFactor Γ) ^ (2 - q) *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) * Rq *
      (d : ℝ) ^ (1 - q) / μ ^ (1 - q)
    let term2 := (σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) *
      Rq ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
      9437184 * min term1 term2
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real (GenErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
  intro Γ μ term1 term2 rhs
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hlog_nn : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by have := two_le_of_two_le_sq hm hmp; omega : 1 ≤ p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hρ_nn : 0 ≤ invScalingFactor Γ := invScalingFactor_nonneg Γ
  have hRq_nn : 0 ≤ Rq := (lqSum_nonneg q (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1pq_pos : 0 < 1 + q := by linarith
  have hlam1_nn : 0 ≤ lam1 := by rw [hlam1]; positivity
  have ht1_nn : 0 ≤ term1 := by
    dsimp only [term1]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (mul_nonneg hσ.le hρ_nn) _) (Real.rpow_nonneg (by positivity) _))
      hRq_nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg hmu_pos.le _)
  have ht2_nn : 0 ≤ term2 := by
    dsimp only [term2]
    exact div_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (mul_nonneg hσ.le hρ_nn) _) (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg hRq_nn _)) (Real.rpow_nonneg hmu_pos.le _)
  have hmin_nn : 0 ≤ min term1 term2 := le_min ht1_nn ht2_nn
  have hfirst_le : 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) ≤
      σ ^ 2 := by
    have h0 : 0 ≤ 9437184 * min term1 term2 := mul_nonneg (by norm_num) hmin_nn
    change _ + _ ≤ _ at hReg; linarith only [hReg, h0]
  have hq_rk_le : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) ≤
      (9 / 256 : ℝ) * μ := by
    have hq_pred : 288 * gammaMax covMat * (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) ≤
        (9 / 256 : ℝ) * μ := by
      linarith only [le_mu_of_reg_main hσ hmu_pos hfirst_le]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (two_mul_rank_sq_le _ δ)
      (by positivity)) hn_pos.le).trans_eq (by ring)).trans hq_pred
  have hfinish : ∀ S : Finset (Fin m), ∀ B_S : ℝ, 0 ≤ B_S → B_S ≤ min term1 term2 →
      lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 ≤ 4096 * μ * B_S →
      lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤ 1024 * B_S →
      1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
        P.real (GenErrorEvent X Y Γ βStar covMat lam1 lam2 rhs) := by
    intro S B_S hBS_nn hB_min hS_bd htail_bd
    have hBS_le : 9437184 * B_S ≤ σ ^ 2 := by
      have hfirst_nn : 0 ≤ 8192 * (σ ^ 2 * gammaMax covMat / μ) *
          (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hB_min (by norm_num : (0 : ℝ) ≤ 9437184)
      change _ + _ ≤ _ at hReg; linarith only [hReg, hfirst_nn, h1]
    have hReg1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) +
        36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
          (1 / 2 : ℝ) * μ := by
      have h36 : 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
          (1 / 64 : ℝ) * μ := by
        calc 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2
            = 36 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2) / σ ^ 2 := by ring
          _ ≤ (36 / σ ^ 2) * (4096 * μ * B_S) := div_sq_mul_le (by norm_num) hS_bd
          _ = (1 / 64 : ℝ) * μ * (9437184 * B_S / σ ^ 2) := by field_simp [hσ.ne']; ring
          _ ≤ (1 / 64 : ℝ) * μ * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (sq_pos_of_pos hσ)).mpr hBS_le) (by positivity)
          _ = (1 / 64 : ℝ) * μ := mul_one _
      linarith only [hq_rk_le, h36, hmu_pos]
    refine probReal_genErrorEvent_of_const Γ hModel hσ hδ hm hmp hn hlam1 hlam2 hlam2_ub S
      hReg1 (htail_bd.trans (by linarith only [hBS_le, hBS_nn])) hmu_pos (B := rhs) ?_
    have h1 : 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / μ) ≤
        8388608 * B_S := by
      have hdiv : 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2) / μ ≤
          2048 * (4096 * μ * B_S) / μ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS_bd (by norm_num)) hmu_pos.le
      calc 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / μ)
          = 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2) / μ := by ring
        _ ≤ 2048 * (4096 * μ * B_S) / μ := hdiv
        _ = 8388608 * B_S := by
            dsimp only [μ, Γ] at hmu_pos ⊢
            field_simp [hmu_pos.ne']; ring
    have h2 : 1024 * (lam1 * EuclideanSpace.l1Norm
        (vecRestrictCompl S (Γ.toEuclideanLin βStar))) ≤ 1048576 * B_S := by
      linarith only [htail_bd]
    have h3 : 9437184 * B_S ≤ 9437184 * min term1 term2 :=
      mul_le_mul_of_nonneg_left hB_min (by norm_num)
    dsimp only [rhs]; linarith only [h1, h2, h3]
  by_cases hzero : lam1 = 0 ∨ Rq = 0
  · refine hfinish ∅ 0 le_rfl hmin_nn (by simp) ?_
    rw [vecRestrictCompl_empty, mul_zero]; rcases hzero with rfl | hRq0
    · simp
    · have hsum0 : lqSum q (Γ.toEuclideanLin βStar) = 0 :=
        le_antisymm (hRq0 ▸ isLqAligned_iff.mp hRq) (lqSum_nonneg _ _)
      rw [lqSum_def] at hsum0
      have hv0 : Γ.toEuclideanLin βStar = 0 := by
        ext j
        have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          Real.rpow_nonneg (abs_nonneg _) q).mp hsum0 j (Finset.mem_univ j)
        exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq0.ne').mp hj)
      simp [hv0]
  push Not at hzero
  obtain ⟨hlam1_ne, hRq_ne⟩ := hzero
  have hlam1_pos : 0 < lam1 := lt_of_le_of_ne hlam1_nn (Ne.symm hlam1_ne)
  have hRq_pos : 0 < Rq := lt_of_le_of_ne hRq_nn (Ne.symm hRq_ne)
  have hd1 : 1 ≤ d := graph_min_degree_pos_of_edges (by omega) e hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  let u : ℝ := σ * invScalingFactor Γ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
  have hlam1_u : lam1 = 32 * u := by rw [hlam1]; dsimp only [u]; ring
  have hu_pos : 0 < u := by linarith only [hlam1_pos, hlam1_u]
  have hrad_nn : 0 ≤ gammaMax covMat * Real.log (p : ℝ) / (n : ℝ) := by positivity
  have hu1 : u ^ (2 - q) = (σ * invScalingFactor Γ) ^ (2 - q) *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) := by
    dsimp only [u]
    rw [Real.mul_rpow (mul_nonneg hσ.le hρ_nn) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hrad_nn, show (1 / 2 : ℝ) * (2 - q) = 1 - q / 2 by ring]
  have hu2 : u ^ (2 / (1 + q)) = (σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) := by
    dsimp only [u]
    rw [Real.mul_rpow (mul_nonneg hσ.le hρ_nn) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hrad_nn, show (1 / 2 : ℝ) * (2 / (1 + q)) = 1 / (1 + q) by ring]
  have hlam_pow1 : lam1 ^ (2 - q) ≤ 1024 * (σ * invScalingFactor Γ) ^ (2 - q) *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 - q / 2) := by
    have h32 : (32 : ℝ) ^ (2 - q) ≤ 1024 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 2 - q ≤ (2 : ℝ))).trans_eq
        (by norm_num)
    rw [hlam1_u, Real.mul_rpow (by norm_num) hu_pos.le, hu1]
    exact (mul_le_mul_of_nonneg_right h32 (by positivity)).trans_eq (by ring)
  have hlam_pow2 : lam1 ^ (2 / (1 + q)) ≤ 1024 * (σ * invScalingFactor Γ) ^ (2 / (1 + q)) *
      (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ^ (1 / (1 + q)) := by
    have h32 : (32 : ℝ) ^ (2 / (1 + q)) ≤ 1024 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        ((div_le_iff₀ h1pq_pos).mpr (by linarith))).trans_eq
        (by norm_num : (32 : ℝ) ^ (2 : ℝ) = 1024)
    rw [hlam1_u, Real.mul_rpow (by norm_num) hu_pos.le, hu2]
    exact (mul_le_mul_of_nonneg_right h32 (by positivity)).trans_eq (by ring)
  have hmu_ne : μ ≠ 0 := hmu_pos.ne'
  rcases le_total term1 term2 with ht12 | ht21
  · let τ : ℝ := lam1 * (d : ℝ) / μ
    let S := aboveThreshold τ (Γ.toEuclideanLin βStar)
    have hτ_pos : 0 < τ := div_pos (mul_pos hlam1_pos hd_pos) hmu_pos
    have hcard_le : (S.card : ℝ) ≤ Rq * τ ^ (-q) := by
      have hc := (card_aboveThreshold_mul_rpow_le_lqSum hq0.le hτ_pos.le
        (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
      have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hτ_pos q)).mpr hc
      rwa [div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le] at h1
    have htail_le :
        EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤ Rq * τ ^ (1 - q) :=
      (l1Norm_vecRestrictCompl_aboveThreshold_le hq0 hq1.le hτ_pos.le _).trans
        (mul_le_mul_of_nonneg_right (isLqAligned_iff.mp hRq) (Real.rpow_nonneg hτ_pos.le _))
    have hpow_alg1 : lam1 ^ 2 * Rq * (d : ℝ) * τ ^ (-q) / μ =
        lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q) := by
      calc lam1 ^ 2 * Rq * (d : ℝ) * τ ^ (-q) / μ
          = Rq * ((lam1 ^ 2 * (d : ℝ) / μ) * (lam1 * (d : ℝ) / μ) ^ (-q)) := by ring
        _ = Rq * (lam1 ^ (2 - q) * (d : ℝ) ^ (1 - q) / μ ^ (1 - q)) := by
            rw [rpow_sub_div_mul_neg hlam1_pos hd_pos hmu_pos]
        _ = lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q) := by ring
    have hpow_alg2 : lam1 * Rq * τ ^ (1 - q) =
        lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q) := by
      calc lam1 * Rq * τ ^ (1 - q) = Rq * (lam1 * (lam1 * (d : ℝ) / μ) ^ (1 - q)) := by ring
        _ = Rq * (lam1 ^ (2 - q) * (d : ℝ) ^ (1 - q) / μ ^ (1 - q)) := by
            rw [rpow_one_sub_mul hlam1_pos hd_pos hmu_pos]
        _ = lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q) := by ring
    have hdom_le : lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q) ≤ 1024 * term1 :=
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlam_pow1 hRq_nn) (Real.rpow_nonneg hd_pos.le (1 - q)))
        (Real.rpow_nonneg hmu_pos.le _)).trans_eq (by dsimp only [term1]; ring)
    refine hfinish S term1 ht1_nn (le_min le_rfl ht12) ?_ ?_
    · calc lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2
          ≤ lam1 ^ 2 * (4 * (Nat.min d S.card : ℝ) * (S.card : ℝ)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (compatibilityFactor_sq_term_le G e hd S) (sq_nonneg _)
        _ ≤ lam1 ^ 2 * (4 * (d : ℝ) * (Rq * τ ^ (-q))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hcard_le (Nat.cast_nonneg _)
              (by positivity)) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.min_le_left _ _)) (by norm_num)
        _ = 4 * μ * (lam1 ^ 2 * Rq * (d : ℝ) * τ ^ (-q) / μ) := by
            dsimp only [μ, Γ] at hmu_ne ⊢; field_simp [hmu_ne]
        _ = 4 * μ * (lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q)) := by rw [hpow_alg1]
        _ ≤ 4 * μ * (1024 * term1) := mul_le_mul_of_nonneg_left hdom_le (by positivity)
        _ = 4096 * μ * term1 := by ring
    · calc lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar))
          ≤ lam1 * (Rq * τ ^ (1 - q)) := mul_le_mul_of_nonneg_left htail_le hlam1_nn
        _ = lam1 ^ (2 - q) * Rq * (d : ℝ) ^ (1 - q) / μ ^ (1 - q) := by
            rw [← mul_assoc, hpow_alg2]
        _ ≤ 1024 * term1 := hdom_le
  · let τ : ℝ := (lam1 * Rq / μ) ^ (1 / (1 + q))
    let S := aboveThreshold τ (Γ.toEuclideanLin βStar)
    have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (div_pos (mul_pos hlam1_pos hRq_pos) hmu_pos) _
    have hcard_le : (S.card : ℝ) ≤ Rq * τ ^ (-q) := by
      have hc := (card_aboveThreshold_mul_rpow_le_lqSum hq0.le hτ_pos.le
        (Γ.toEuclideanLin βStar)).trans (isLqAligned_iff.mp hRq)
      have h1 := (le_div_iff₀ (Real.rpow_pos_of_pos hτ_pos q)).mpr hc
      rwa [div_eq_mul_inv, ← Real.rpow_neg hτ_pos.le] at h1
    have htail_le :
        EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤ Rq * τ ^ (1 - q) :=
      (l1Norm_vecRestrictCompl_aboveThreshold_le hq0 hq1.le hτ_pos.le _).trans
        (mul_le_mul_of_nonneg_right (isLqAligned_iff.mp hRq) (Real.rpow_nonneg hτ_pos.le _))
    have hpow_alg1 : lam1 ^ 2 * Rq ^ 2 * τ ^ (-2 * q) / μ =
        (lam1 * Rq) ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)) := by
      calc lam1 ^ 2 * Rq ^ 2 * τ ^ (-2 * q) / μ
          = ((lam1 * Rq) ^ 2 / μ) * (((lam1 * Rq / μ) ^ (1 / (1 + q))) ^ (-2 * q)) := by
            dsimp only [τ]; ring
        _ = (lam1 * Rq) ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)) :=
            rpow_sq_mul_neg_two_q (mul_pos hlam1_pos hRq_pos) hmu_pos hq0
    have hpow_alg2 : lam1 * Rq * τ ^ (1 - q) =
        (lam1 * Rq) ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)) :=
      rpow_one_mul_one_sub_q (mul_pos hlam1_pos hRq_pos) hmu_pos hq0
    have hdom_le : (lam1 * Rq) ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)) ≤ 1024 * term2 := by
      rw [Real.mul_rpow hlam1_nn hRq_nn]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam_pow2
        (Real.rpow_nonneg hRq_nn _)) (Real.rpow_nonneg hmu_pos.le _)).trans_eq
        (by dsimp only [term2]; ring)
    refine hfinish S term2 ht2_nn (le_min ht21 le_rfl) ?_ ?_
    · have hSc_sq : (Nat.min d S.card : ℝ) * (S.card : ℝ) ≤ (Rq * τ ^ (-q)) ^ 2 := by
        have h1 : (Nat.min d S.card : ℝ) ≤ (S.card : ℝ) :=
          Nat.cast_le.mpr (Nat.min_le_right _ _)
        exact ((mul_le_mul h1 hcard_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hcard_le (by positivity))).trans_eq (sq _).symm
      have hr : (Rq * τ ^ (-q)) ^ 2 = Rq ^ 2 * τ ^ (-2 * q) := by
        rw [mul_pow, ← Real.rpow_two (τ ^ (-q)), ← Real.rpow_mul hτ_pos.le]; ring_nf
      calc lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2
          ≤ lam1 ^ 2 * (4 * (Nat.min d S.card : ℝ) * (S.card : ℝ)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
              (compatibilityFactor_sq_term_le G e hd S) (sq_nonneg _)
        _ ≤ lam1 ^ 2 * (4 * (Rq ^ 2 * τ ^ (-2 * q))) := by
            rw [← hr, mul_assoc (4 : ℝ)]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hSc_sq (by norm_num)) (sq_nonneg _)
        _ = 4 * μ * (lam1 ^ 2 * Rq ^ 2 * τ ^ (-2 * q) / μ) := by
            dsimp only [μ, Γ] at hmu_ne ⊢; field_simp [hmu_ne]
        _ = 4 * μ * ((lam1 * Rq) ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q))) := by rw [hpow_alg1]
        _ ≤ 4 * μ * (1024 * term2) := mul_le_mul_of_nonneg_left hdom_le (by positivity)
        _ = 4096 * μ * term2 := by ring
    · calc lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar))
          ≤ lam1 * (Rq * τ ^ (1 - q)) := mul_le_mul_of_nonneg_left htail_le hlam1_nn
        _ = (lam1 * Rq) ^ (2 / (1 + q)) / μ ^ ((1 - q) / (1 + q)) := by
            rw [← mul_assoc, hpow_alg2]
        _ ≤ 1024 * term2 := hdom_le

/-! ### 4. Elastic Net Specialization -/

private lemma kerDim_one_eq_zero (p : ℕ) : kerDim (1 : Matrix (Fin p) (Fin p) ℝ) = 0 := by
  rw [kerDim_def]
  have hid : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin = LinearMap.id := by ext v i; simp
  rw [hid, LinearMap.ker_id, finrank_bot]

/-- **Elastic Net error bound (`\label{eq:89}`, `theory.tex:87-90`).**
When `Γ = I_p`, `kerDim 1 = 0`, `invScalingFactor 1 = 1`, `k_S⁻² ≤ 1`, and `lam2 ≤ γ_min`. -/
theorem IsGaussianDesignModel.probReal_elasticNet_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p s : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    {σ : ℝ} (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hp : 2 ≤ p) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2) (hlam2_ub : 8 * lam2 * linftyNorm βStar ≤ lam1)
    (hs : EuclideanSpace.l0Norm βStar ≤ s)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (1 : Matrix (Fin p) (Fin p) ℝ)))
    (hReg : 8192 * (σ ^ 2 * gammaMax covMat /
        gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (1 : Matrix (Fin p) (Fin p) ℝ))) *
        (δ ^ 2 / (n : ℝ) + 1024 * (s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤ σ ^ 2) :
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (1 : Matrix (Fin p) (Fin p) ℝ))
    let rhs := 8192 * (σ ^ 2 * gammaMax covMat / μ) *
      (δ ^ 2 / (n : ℝ) + 1024 * (s : ℝ) * Real.log (p : ℝ) / (n : ℝ))
    lam2 ≤ μ ∧
      1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (p : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
        P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
          (∀ β : EuclideanSpace ℝ (Fin p),
            elasticNetObjective (Y ω) (X ω) lam1 lam2 βHat ≤
              elasticNetObjective (Y ω) (X ω) lam1 lam2 β) →
            ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤ rhs ∧
            ‖βHat - βStar‖ ^ 2 ≤ rhs / (64 * μ)} := by
  intro μ rhs
  have hlam2_le : lam2 ≤ μ :=
    le_gammaMin_add_smul_one_of_posSemidef (hModel.posSemidef_cov.smul (by norm_num))
      (by omega) lam2
  refine ⟨hlam2_le, ?_⟩
  let I : Matrix (Fin p) (Fin p) ℝ := 1
  have hI_lin : ∀ v : EuclideanSpace ℝ (Fin p), I.toEuclideanLin v = v := fun v ↦ by ext i; simp [I]
  have hrho : invScalingFactor I = 1 := invScalingFactor_one (by omega)
  have hker : kerDim I = 0 := kerDim_one_eq_zero p
  have hmp : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
  classical
  let S : Finset (Fin p) := Finset.univ.filter fun j ↦ βStar j ≠ 0
  have hS_le : (S.card : ℝ) ≤ (s : ℝ) := by
    rw [← EuclideanSpace.l0Norm_def]
    exact Nat.cast_le.mpr hs
  have htail : vecRestrictCompl S (I.toEuclideanLin βStar) = 0 := by
    rw [hI_lin]; exact vecRestrictCompl_filter_ne_zero βStar
  have hlam1_I : lam1 = 32 * σ * invScalingFactor I *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) := by
    rw [hrho, mul_one]; exact hlam1
  have hlam1_sq := lam1_sq_eq hp hmp hn I hModel.posSemidef_cov hlam1_I
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hItI : Iᵀ * I = 1 := by simp [I]
  have hcompat : (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 ≤ (s : ℝ) :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (inv_compatibilityFactor_one_sq_le S)).trans hS_le
  have hterm2_le : lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 ≤
      σ ^ 2 * gammaMax covMat * (1024 * (s : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
    rw [hlam1_sq, hrho, one_pow, mul_one, mul_assoc (1024 * σ ^ 2 * _)]
    exact (mul_le_mul_of_nonneg_left hcompat (by positivity)).trans_eq (by ring)
  let A : ℝ := δ ^ 2 / (n : ℝ)
  let B0 : ℝ := 1024 * (s : ℝ) * Real.log (p : ℝ) / (n : ℝ)
  have hA_nn : 0 ≤ gammaMax covMat * A := by dsimp only [A]; positivity
  have hB0_nn : 0 ≤ gammaMax covMat * B0 := by dsimp only [B0]; positivity
  have h8192 : 8192 * gammaMax covMat * (A + B0) ≤ μ := le_mu_of_reg_main hσ hmu_pos hReg
  have hReg1 : 144 * gammaMax covMat * (Real.sqrt (kerDim I : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 / σ ^ 2 ≤
        (1 / 2 : ℝ) * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Iᵀ * I)) := by
    rw [hItI]
    have h1 : 144 * gammaMax covMat * (Real.sqrt (kerDim I : ℝ) + δ) ^ 2 / (n : ℝ) =
        144 * gammaMax covMat * A := by
      rw [hker]; dsimp only [A]; simp [Real.sqrt_zero]; ring
    have h2 : 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 / σ ^ 2 ≤
        36 * gammaMax covMat * B0 := by
      calc 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 / σ ^ 2
          = 36 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2) / σ ^ 2 := by ring
        _ ≤ (36 / σ ^ 2) * (σ ^ 2 * gammaMax covMat * B0) :=
            div_sq_mul_le (by norm_num) hterm2_le
        _ = 36 * gammaMax covMat * B0 := by field_simp [hσ.ne']
    have hsum : 144 * gammaMax covMat * A + 36 * gammaMax covMat * B0 ≤ (1 / 2 : ℝ) * μ := by
      linarith only [h8192, hA_nn, hB0_nn]
    change _ ≤ (1 / 2 : ℝ) * μ
    linarith only [h1, h2, hsum]
  have hprob := probReal_genErrorEvent_of_const I hModel hσ hδ hp hmp hn hlam1_I hlam2
    (by simpa [hI_lin] using hlam2_ub) S hReg1
    (by rw [htail, EuclideanSpace.l1Norm_zero, mul_zero]; positivity)
    (by simpa [hItI] using hmu_pos)
    (B := rhs) (by
      rw [hker, Nat.cast_zero, zero_add, htail, EuclideanSpace.l1Norm_zero,
        mul_zero, mul_zero, add_zero, hItI]
      have h2 : 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 / μ) ≤
          2048 * (σ ^ 2 * gammaMax covMat / μ) * B0 := by
        have hdiv : 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2) / μ ≤
            2048 * (σ ^ 2 * gammaMax covMat * B0) / μ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hterm2_le (by norm_num)) hmu_pos.le
        calc 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2 / μ)
            = 2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor I S)⁻¹ ^ 2) / μ := by ring
          _ ≤ 2048 * (σ ^ 2 * gammaMax covMat * B0) / μ := hdiv
          _ = 2048 * (σ ^ 2 * gammaMax covMat / μ) * B0 := by dsimp only [μ, B0]; ring
      have h0 : 0 ≤ (σ ^ 2 * gammaMax covMat / μ) * B0 := by dsimp only [B0]; positivity
      dsimp only [rhs, μ, B0] at h2 h0 ⊢; linarith only [h2, h0])
  rw [genErrorEvent_def] at hprob
  have : IsProbabilityMeasure P := hModel.isProbability
  refine hprob.trans (measureReal_mono (fun ω hω βHat hminEN ↦ ?_) (measure_ne_top P _))
  have hminGEN : IsGENMinimizer (Y ω) (X ω) I lam1 lam2 βHat :=
    (isGENMinimizer_def (Y ω) (X ω) I lam1 lam2 βHat).mpr fun β ↦ by
      simpa only [I, genObjective_one_gamma] using hminEN β
  have hres := hω βHat hminGEN
  rw [hItI] at hres
  exact hres

end Papers.arxiv_2211_00292
end
