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

public import Papers.arxiv_2211_00292.ChainTheorem

/-!
# Spectral Identity-Matrix Normalization and Complete-Graph Non-Vacuity Witness

Proves `gammaMax (1 : Matrix (Fin p) (Fin p) ℝ) = 1` (and `gammaMin 1 = 1`) for `1 ≤ p`, shared
exponential-tail and identity-plus-Laplacian lower-bound helpers, and an explicit joint
intended-domain non-vacuity witness (`exists_joint_nonvacuity_completeGraph_sec22`) on
`canonicalGaussianDesignMeasure` showing that all hypotheses of Theorem 1, Corollaries 1–3, the
complete-graph bounds, and Section 2.2 (`eq:lambda2` and `eq:lambda2-est` with `c = 1 / 64`) hold
jointly with strictly positive probability lower bounds (see `NonVacuityFamilies.lean` for grid,
star, chain, and Elastic Net witnesses).

## Source correspondence

- `arXiv:2211.00292v2`, Section 2 (`theory.tex:5-238`, joint hypothesis satisfiability).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Eigenvalue Extremes of the Identity Matrix & Exponential Tail Helper -/

/-- The largest eigenvalue of the `p × p` identity matrix (`1 ≤ p`) is `1`. -/
theorem gammaMax_one {p : ℕ} (hp : 1 ≤ p) :
    gammaMax (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [gammaMax_eq_maxEigenvalue (isHermitian_one (n := Fin p) (α := ℝ))]
  exact Matrix.IsHermitian.maxEigenvalue_one

/-- The smallest eigenvalue of the `p × p` identity matrix (`1 ≤ p`) is `1`. -/
theorem gammaMin_one {p : ℕ} (hp : 1 ≤ p) :
    gammaMin (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [gammaMin_eq_minEigenvalue (isHermitian_one (n := Fin p) (α := ℝ))]
  exact Matrix.IsHermitian.minEigenvalue_one

/-- Exponential inverse-linear upper bound `exp (-x) ≤ 1 / (x + 1)` for `0 ≤ x`. -/
lemma exp_neg_le_inv_add_one {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (x + 1) := by
  have h := Real.add_one_le_exp x
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by linarith) h

/-- Linear upper bound `log p ≤ p` for `1 ≤ p`. -/
lemma log_le_self_of_pos {p : ℕ} (hp : 1 ≤ p) : Real.log (p : ℝ) ≤ (p : ℝ) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  exact (Real.log_le_sub_one_of_pos hp_pos).trans (by linarith)

/-- Strict positivity of the Theorem 1 union-bound tail under sample-size and `δ` thresholds. -/
lemma probReal_tail_pos_of_inv_le {n m : ℕ} {δ : ℝ}
    (hm : 4 ≤ m) (hδ : 4 ≤ δ)
    (hexp_n : thm1Const1 / ((n : ℝ) * thm1Const2 + 1) < (1 / 4 : ℝ)) :
    0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) -
      Real.exp (-δ ^ 2 / 2) := by
  have h1 : thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) < 1 / 4 := by
    have he := exp_neg_le_inv_add_one (show 0 ≤ (n : ℝ) * thm1Const2 by
      exact mul_nonneg (Nat.cast_nonneg _) thm1Const2_pos.le)
    rw [neg_mul]
    have hmul := mul_le_mul_of_nonneg_left he thm1Const1_pos.le
    rw [mul_one_div] at hmul
    exact hmul.trans_lt hexp_n
  have h2 : 2 / (m : ℝ) ≤ 1 / 2 := by
    have hm_r : (4 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h3 : Real.exp (-δ ^ 2 / 2) ≤ 1 / 9 := by
    have he := exp_neg_le_inv_add_one (show 0 ≤ δ ^ 2 / 2 by positivity)
    rw [show -δ ^ 2 / 2 = -(δ ^ 2 / 2) by ring]
    have h9 : (9 : ℝ) ≤ δ ^ 2 / 2 + 1 := by nlinarith
    exact he.trans ((one_div_le_one_div_of_le (by norm_num) h9))
  linarith

/-- Numeric upper bound `thm1Const1 ≤ 202`. -/
lemma thm1Const1_le_202 : thm1Const1 ≤ 202 := by
  rw [thm1Const1_def, reConst1_def]; norm_num

/-- Numeric lower bound `1 / 64 ≤ thm1Const2`. -/
lemma one_div_64_le_thm1Const2 : (1 / 64 : ℝ) ≤ thm1Const2 := by
  rw [thm1Const2_def, reConst2_def]; norm_num

/-- Sample-size ratio bound ensuring `thm1Const1 / (n * thm1Const2 + 1) < 1 / 4`. -/
lemma thm1_const_ratio_lt {n : ℕ} (hn : 400000 ≤ n) :
    thm1Const1 / ((n : ℝ) * thm1Const2 + 1) < (1 / 4 : ℝ) := by
  have hn_r : (400000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 := thm1Const1_le_202
  have h2 := one_div_64_le_thm1Const2
  have hden : 0 < (n : ℝ) * thm1Const2 + 1 := by
    have : 0 ≤ thm1Const2 := thm1Const2_pos.le; positivity
  have hnum : thm1Const1 < (1 / 4 : ℝ) * ((n : ℝ) * thm1Const2 + 1) := by nlinarith
  exact (div_lt_iff₀ hden).mpr hnum

/-- Lower bound `1 / 64 ≤ γ_min ((1 / 64) I + λ₂ Γᵀ Γ)` for `0 ≤ λ₂`. -/
lemma unit_mu_ge {p m : ℕ} (hp : 1 ≤ p) {Γ : Matrix (Fin m) (Fin p) ℝ} {lam2 : ℝ}
    (hlam2 : 0 ≤ lam2) :
    (1 / 64 : ℝ) ≤
      gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) + lam2 • (Γᵀ * Γ)) := by
  have h1H : ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian]
  have hΓtΓ : (lam2 • (Γᵀ * Γ)).PosSemidef := by
    have h0 : (Γᴴ * Γ).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Γ
    have h0t : (Γᵀ * Γ).PosSemidef := by simpa using h0
    exact h0t.smul hlam2
  have hB_H : ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) + lam2 • (Γᵀ * Γ)).IsHermitian :=
    h1H.add hΓtΓ.isHermitian
  have hsub : ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) + lam2 • (Γᵀ * Γ) -
      (1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
    simpa [add_sub_cancel_left] using hΓtΓ
  have hmono := gammaMin_mono_of_sub_posSemidef h1H hB_H hsub
  have hg : gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)) = 1 / 64 := by
    have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    have h0 := gammaMin_add_smul_one (Matrix.isHermitian_zero (n := Fin p) (α := ℝ)) hp (1 / 64)
    rw [zero_add, gammaMin_eq_minEigenvalue (Matrix.isHermitian_zero (n := Fin p) (α := ℝ)),
      Matrix.IsHermitian.minEigenvalue_zero, zero_add] at h0
    exact h0
  linarith

/-- Indicator vector `e₀ ∈ ℝ^p` (`2 ≤ p`) has non-zero incidence image of `ℓ_∞` norm `1` for any
connected graph. -/
lemma first_two_coord_jump_vec {p : ℕ} (hp : 2 ≤ p) :
    ∃ βStar : EuclideanSpace ℝ (Fin p),
      (∀ (m : ℕ) {G : SimpleGraph (Fin p)} [DecidableRel G.Adj] (e : Fin m ≃ G.edgeFinset),
        G.Connected →
        (graphIncMatrix G e).toEuclideanLin βStar ≠ 0 ∧
        linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) = 1) := by
  let βStar : EuclideanSpace ℝ (Fin p) :=
    WithLp.toLp 2 fun i : Fin p ↦ if i = ⟨0, by omega⟩ then (1 : ℝ) else 0
  refine ⟨βStar, fun m G _ e hconn ↦ ?_⟩
  have hadj_ex : ∃ v : Fin p, G.Adj ⟨0, by omega⟩ v := by
    obtain ⟨w⟩ := hconn (⟨0, by omega⟩ : Fin p) ⟨1, by omega⟩
    cases w with
    | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
  have hlinf_le : linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) ≤ 1 := by
    rw [linftyNorm_le_iff zero_le_one]
    intro r
    obtain ⟨u, v, huv, _, hr⟩ := exists_eq_sym2_adj G e r
    rw [graphIncMatrix_toEuclideanLin_apply G e βStar huv hr]
    dsimp only [βStar]; split_ifs <;> norm_num
  obtain ⟨v, hadj⟩ := hadj_ex
  let z : Fin p := ⟨0, by omega⟩
  let r := e.symm ⟨s(z, v), SimpleGraph.mem_edgeFinset.mpr hadj⟩
  have hr : (e r).1 = s(z, v) := congrArg Subtype.val (e.apply_symm_apply _)
  have hzv_ne : z ≠ v := G.ne_of_adj hadj
  have habs_eq : |((graphIncMatrix G e).toEuclideanLin βStar) r| = 1 := by
    have hz1 : βStar z = 1 := by simp [βStar, z]
    have hv0 : βStar v = 0 := by
      have hv_ne : v ≠ ⟨0, by omega⟩ := hzv_ne.symm
      simp [βStar, hv_ne]
    rcases lt_or_gt_of_ne hzv_ne with hlt | hgt
    · rw [graphIncMatrix_toEuclideanLin_apply G e βStar hlt hr, hz1, hv0]
      norm_num
    · rw [graphIncMatrix_toEuclideanLin_apply G e βStar hgt (hr.trans Sym2.eq_swap), hv0, hz1]
      norm_num
  have hne : (graphIncMatrix G e).toEuclideanLin βStar ≠ 0 := by
    intro h0
    have hval := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w r) h0
    simp only [PiLp.zero_apply] at hval
    rw [hval, abs_zero] at habs_eq
    norm_num at habs_eq
  have hlinf_ge : 1 ≤ linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) := by
    rw [← habs_eq]
    exact abs_apply_le_linftyNorm ((graphIncMatrix G e).toEuclideanLin βStar) r
  exact ⟨hne, le_antisymm hlinf_le hlinf_ge⟩

/-! ### 2. Concrete Graph Instances & Non-Vacuity Witnesses -/

private lemma completeGraph_four_edges :
    Fintype.card (⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
  rw [Fintype.card_coe, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  decide

/-- **Joint intended-domain non-vacuity for Complete Graph (`p = 4, m = 6`) & Section 2.2:**
on `canonicalGaussianDesignMeasure n 4 1 1` with `⊤ : SimpleGraph (Fin 4)`, `c = 1 / 64`,
and `n = 10^20`, every hypothesis of Theorem 1, Corollaries 1–3, `probReal_completeGraph_*`,
and BOTH Section 2.2 bounds (`eq:lambda2` and `eq:lambda2-est` with `c = 1 / 64`) hold jointly
with a strictly positive probability lower bound. -/
theorem exists_joint_nonvacuity_completeGraph_sec22 :
    ∃ (n : ℕ) (P : Measure (Matrix (Fin n) (Fin 4) ℝ × EuclideanSpace ℝ (Fin n)))
      (βStar : EuclideanSpace ℝ (Fin 4)) (e : Fin 6 ≃ (⊤ : SimpleGraph (Fin 4)).edgeFinset)
      (lam1 lam2 : ℝ),
      let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin 4)) e
      let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + lam2 • (Γᵀ * Γ))
      IsGaussianDesignModel P Prod.fst Prod.snd (fun ω ↦ ω.1.toEuclideanLin βStar + ω.2) βStar
        (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 ∧
      10 ≤ n ∧ 0 < invScalingFactor Γ ∧ Γ.toEuclideanLin βStar ≠ 0 ∧
      lam1 = 32 * 1 * invScalingFactor Γ *
        Real.sqrt (gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) * Real.log (4 : ℝ) / (n : ℝ)) ∧
      lam2 = lam1 / (8 * linftyNorm (Γ.toEuclideanLin βStar)) ∧
      (1 / 64 : ℝ) * lam2 ≤ μ ∧
      (1 / 64 : ℝ) * Real.sqrt lam2 ≤ μ ∧
      IsJumpSparse Γ βStar 6 ∧
      IsLqAligned Γ βStar (1 / 2 : ℝ) 6 ∧
      0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (6 : ℝ) -
        Real.exp (-(4 : ℝ) ^ 2 / 2) ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
          ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
            2048 * ((6 : ℝ) * Real.log (4 : ℝ) / ((4 : ℝ) * (n : ℝ)))) ≤ (1 : ℝ) ^ 2 ∧
      (2048 / (1 / 64 : ℝ)) * 1 * Real.sqrt (gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
          linftyNorm (Γ.toEuclideanLin βStar) *
          ((4 : ℝ) * (1 + (4 : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) +
            2048 * (6 : ℝ) * Real.sqrt (Real.log (4 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 ∧
      8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
          (((kerDim Γ : ℝ) + (4 : ℝ) ^ 2) / (n : ℝ) +
            1024 * invScalingFactor Γ ^ 2 * (Nat.min 3 6 : ℝ) *
              ((6 : ℝ) * Real.log (4 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 := by
  classical
  let n : ℕ := 10 ^ 20
  let e : Fin 6 ≃ (⊤ : SimpleGraph (Fin 4)).edgeFinset :=
    (Fintype.equivFinOfCardEq completeGraph_four_edges).symm
  let Γ := graphIncMatrix (⊤ : SimpleGraph (Fin 4)) e
  obtain ⟨βStar, hβ_fn⟩ := first_two_coord_jump_vec (p := 4) (by norm_num)
  obtain ⟨hΓβ_ne, hlinf_eq⟩ := hβ_fn 6 e SimpleGraph.connected_top
  have hlinf_le : linftyNorm (Γ.toEuclideanLin βStar) ≤ 1 := hlinf_eq.le
  have hlinf_pos : 0 < linftyNorm (Γ.toEuclideanLin βStar) := by rw [hlinf_eq]; norm_num
  have hρ_eq : invScalingFactor Γ = Real.sqrt 2 / 4 := by
    have h0 := invScalingFactor_graphIncMatrix_top (p := 4) (by norm_num) e
    simpa only [show ((4 : ℕ) : ℝ) = 4 by norm_num] using h0
  have hρ_pos : 0 < invScalingFactor Γ := by rw [hρ_eq]; positivity
  let lam1 : ℝ := 32 * 1 * invScalingFactor Γ *
    Real.sqrt (gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) * Real.log (4 : ℝ) / (n : ℝ))
  let lam2 : ℝ := lam1 / (8 * linftyNorm (Γ.toEuclideanLin βStar))
  let μ := gammaMin ((1 / 64 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + lam2 • (Γᵀ * Γ))
  have hgmax : gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) = 1 := gammaMax_one (by norm_num)
  have hlog4_ge : 1 ≤ Real.log (4 : ℝ) := by
    have hexp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have h2 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hexp
    rw [one_div, Real.log_inv, Real.log_exp] at h2
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith
  have hlog4_le : Real.log (4 : ℝ) ≤ 4 := by simpa using log_le_self_of_pos (p := 4) (by norm_num)
  have hlam1_le : lam1 ≤ 32 * (2 / 4 : ℝ) * Real.sqrt (4 / (n : ℝ)) := by
    dsimp only [lam1]
    rw [hgmax, one_mul, hρ_eq]
    have hrt2 : Real.sqrt 2 ≤ 2 :=
      (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 2 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
    have hrt4 : Real.sqrt (Real.log (4 : ℝ) / (n : ℝ)) ≤ Real.sqrt (4 / (n : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog4_le (Nat.cast_nonneg n))
    calc 32 * 1 * (Real.sqrt 2 / 4) * Real.sqrt (Real.log (4 : ℝ) / (n : ℝ))
        ≤ 32 * 1 * (2 / 4 : ℝ) * Real.sqrt (4 / (n : ℝ)) := by gcongr
      _ = 32 * (2 / 4 : ℝ) * Real.sqrt (4 / (n : ℝ)) := by ring
  have hlam1_num : lam1 ≤ 1 / 1000 := by
    refine hlam1_le.trans ?_
    have hrt : Real.sqrt (4 / (n : ℝ)) ≤ 1 / 16000 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      dsimp only [n]; norm_num
    linarith
  have hlam1_nn : 0 ≤ lam1 := by dsimp only [lam1]; positivity
  have hlam2_nn : 0 ≤ lam2 := by dsimp only [lam2]; positivity
  have hlam2_le_one : lam2 ≤ 1 := by
    dsimp only [lam2]; rw [hlinf_eq, mul_one]; linarith
  have hmu_ge : (1 / 64 : ℝ) ≤ μ := unit_mu_ge (p := 4) (by norm_num) hlam2_nn
  have hc_mu1 : (1 / 64 : ℝ) * lam2 ≤ μ := by linarith
  have hc_mu2 : (1 / 64 : ℝ) * Real.sqrt lam2 ≤ μ := by
    have hrt : Real.sqrt lam2 ≤ 1 :=
      (Real.sqrt_le_sqrt hlam2_le_one).trans_eq Real.sqrt_one
    linarith
  have hs6 : IsJumpSparse Γ βStar 6 := by
    rw [isJumpSparse_iff]
    simpa [Fintype.card_fin] using EuclideanSpace.l0Norm_le_card (Γ.toEuclideanLin βStar)
  have hRq6 : IsLqAligned Γ βStar (1 / 2 : ℝ) 6 := by
    rw [isLqAligned_iff, lqSum_def]
    calc ∑ r : Fin 6, |Γ.toEuclideanLin βStar r| ^ (1 / 2 : ℝ)
        ≤ ∑ _r : Fin 6, (1 : ℝ) ^ (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun r _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ (by norm_num)
          exact (abs_apply_le_linftyNorm (Γ.toEuclideanLin βStar) r).trans hlinf_le
      _ = 6 := by simp
  have htail : 0 < 1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (6 : ℝ) -
      Real.exp (-(4 : ℝ) ^ 2 / 2) :=
    probReal_tail_pos_of_inv_le (by norm_num) le_rfl (thm1_const_ratio_lt (by dsimp [n]; norm_num))
  have hreg1 : 8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
      ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
        2048 * ((6 : ℝ) * Real.log (4 : ℝ) / ((4 : ℝ) * (n : ℝ)))) ≤ (1 : ℝ) ^ 2 := by
    rw [hgmax]
    have hinv_mu : 1 / μ ≤ 64 :=
      (one_div_le_one_div_of_le (by norm_num) hmu_ge).trans_eq (by norm_num)
    calc 8192 * ((1 : ℝ) ^ 2 * 1 / μ) *
          ((1 + (4 : ℝ) ^ 2) / (n : ℝ) + 2048 * ((6 : ℝ) * Real.log (4 : ℝ) / ((4 : ℝ) * (n : ℝ))))
        = 8192 * (1 / μ) *
            ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
              2048 * ((6 : ℝ) * Real.log (4 : ℝ) / ((4 : ℝ) * (n : ℝ)))) := by
          ring
      _ ≤ 8192 * 64 * ((1 + (4 : ℝ) ^ 2) / (n : ℝ) +
            2048 * ((6 : ℝ) * 4 / ((4 : ℝ) * (n : ℝ)))) := by
          gcongr
      _ ≤ 1 ^ 2 := by dsimp only [n]; norm_num
  have hreg2 : (2048 / (1 / 64 : ℝ)) * 1 * Real.sqrt (gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
      linftyNorm (Γ.toEuclideanLin βStar) *
      ((4 : ℝ) * (1 + (4 : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) +
        2048 * (6 : ℝ) * Real.sqrt (Real.log (4 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 := by
    rw [hgmax, Real.sqrt_one, hlinf_eq]
    have hrt1 : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg n) hlog4_ge)
    have hdiv1 : (4 : ℝ) * (1 + (4 : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) ≤
        (4 : ℝ) * 17 / (10 ^ 10 : ℝ) := by
      have hn10 : (10 ^ 10 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by positivity) (Nat.cast_nonneg n)]
        dsimp only [n]; norm_num
      exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (hn10.trans hrt1)).trans_eq (by ring)
    have hdiv2 : Real.sqrt (Real.log (4 : ℝ) / (n : ℝ)) ≤ 2 / (10 ^ 10 : ℝ) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hn_pos : (0 : ℝ) < n := by dsimp only [n]; positivity
      refine (div_le_div_of_nonneg_right hlog4_le hn_pos.le).trans ?_
      dsimp only [n]; norm_num
    have hsum_le : (4 : ℝ) * (1 + (4 : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) +
        2048 * (6 : ℝ) * Real.sqrt (Real.log (4 : ℝ) / (n : ℝ)) ≤
        (4 : ℝ) * 17 / (10 ^ 10 : ℝ) + 2048 * (6 : ℝ) * (2 / (10 ^ 10 : ℝ)) :=
      add_le_add hdiv1 (mul_le_mul_of_nonneg_left hdiv2 (by norm_num))
    calc (2048 / (1 / 64 : ℝ)) * 1 * 1 * 1 *
          ((4 : ℝ) * (1 + (4 : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) +
            2048 * (6 : ℝ) * Real.sqrt (Real.log (4 : ℝ) / (n : ℝ)))
        = (2048 / (1 / 64 : ℝ)) *
            ((4 : ℝ) * (1 + (4 : ℝ) ^ 2) / Real.sqrt ((n : ℝ) * Real.log (4 : ℝ)) +
              2048 * (6 : ℝ) * Real.sqrt (Real.log (4 : ℝ) / (n : ℝ))) := by ring
      _ ≤ (2048 / (1 / 64 : ℝ)) *
            ((4 : ℝ) * 17 / (10 ^ 10 : ℝ) + 2048 * (6 : ℝ) * (2 / (10 ^ 10 : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
      _ ≤ (1 : ℝ) ^ 2 := by norm_num
  have hreg3 : 8192 * ((1 : ℝ) ^ 2 * gammaMax (1 : Matrix (Fin 4) (Fin 4) ℝ) / μ) *
      (((kerDim Γ : ℝ) + (4 : ℝ) ^ 2) / (n : ℝ) +
        1024 * invScalingFactor Γ ^ 2 * (Nat.min 3 6 : ℝ) *
          ((6 : ℝ) * Real.log (4 : ℝ) / (n : ℝ))) ≤ (1 : ℝ) ^ 2 := by
    have hker : kerDim Γ = 1 :=
      kerDim_graphIncMatrix_eq_one_of_connected SimpleGraph.connected_top e
    rw [hker, Nat.cast_one, hρ_eq]
    have hsq : (Real.sqrt 2 / 4) ^ 2 = 1 / 8 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsq, show (Nat.min 3 6 : ℝ) = 3 by norm_num]
    refine le_trans ?_ hreg1
    rw [hgmax]
    have hfrac : 1024 * (1 / 8 : ℝ) * 3 * ((6 : ℝ) * Real.log (4 : ℝ) / (n : ℝ)) ≤
        2048 * ((6 : ℝ) * Real.log (4 : ℝ) / ((4 : ℝ) * (n : ℝ))) := by
      have hnn : 0 ≤ Real.log (4 : ℝ) / (n : ℝ) := by positivity
      calc 1024 * (1 / 8 : ℝ) * 3 * ((6 : ℝ) * Real.log (4 : ℝ) / (n : ℝ))
          = 2304 * (Real.log (4 : ℝ) / (n : ℝ)) := by ring
        _ ≤ 3072 * (Real.log (4 : ℝ) / (n : ℝ)) := by gcongr; norm_num
        _ = 2048 * ((6 : ℝ) * Real.log (4 : ℝ) / ((4 : ℝ) * (n : ℝ))) := by ring
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hfrac) (by positivity)
  refine ⟨n, canonicalGaussianDesignMeasure n 4 1 1, βStar, e, lam1, lam2,
    isGaussianDesignModel_canonical βStar Matrix.PosSemidef.one zero_le_one,
    by dsimp only [n]; norm_num, hρ_pos, hΓβ_ne, rfl, rfl, hc_mu1, hc_mu2, hs6, hRq6, htail,
    hreg1, hreg2, hreg3⟩

end Papers.arxiv_2211_00292
end
