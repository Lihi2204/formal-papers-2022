module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tran, Sansen Wei, Claire Donnat, "The
   Generalized Elastic Net for least squares regression with network-aligned signal and
   correlated design", arXiv:2211.00292 (v1), https://arxiv.org/abs/2211.00292, DOI:
   https://doi.org/10.1109/TSIPN.2025.3617171. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00292.GaussianDesign

/-!
# Main Non-Asymptotic Error Bounds for the Generalized Elastic Net

Formalizes the deterministic variational and oracle error analysis (`appendix_proofs.tex:25-148`)
and the main high-probability prediction and estimation error theorem for arbitrary symmetric
idempotent
projectors `Q` and for `Q = kerProj Γ` from `arXiv:2211.00292v1`.

## Main declarations

- `Papers.arxiv_2211_00292.thm1Const1`, `Papers.arxiv_2211_00292.thm1Const2`: explicit
  positive universal tail constants in Theorem 1.
- `Papers.arxiv_2211_00292.isGENMinimizer_variational_ineq`,
  `Papers.arxiv_2211_00292.isGENMinimizer_aug_ineq`,
  `Papers.arxiv_2211_00292.deterministic_oracle_ineq_proj`: deterministic GEN variational and
  oracle inequalities for arbitrary symmetric idempotent projectors `Q`.
- `Papers.arxiv_2211_00292.gammaMin_aug_pos_of_regularity`: strict positivity of
  `gammaMin ((1 / 64) • covMat + lam2 • Γᵀ Γ)` implied by Regularity Condition 1.
- `Papers.arxiv_2211_00292.IsGaussianDesignModel.probReal_gen_error_proj`,
  `IsGaussianDesignModel.probReal_gen_error`: Main Theorem in general-projector and
  kernel-projector forms.

## Source correspondence

- `arXiv:2211.00292v1`, Section 2.1 `\label{theorem:1}`, `\label{eq:est-error-main}` and
  Appendix A (`appendix_proofs.tex:2-148`).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_00292

open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### 1. Universal Constants, Variational Inequality & Deterministic Oracle Bound -/

/-- Universal prefactor constant `c₁ = reConst1 + 2 = 202` in Theorem 1 probability bounds. -/
def thm1Const1 : ℝ := reConst1 + 2

/-- Universal exponent constant `c₂ = min reConst2 (1 / 8) = 1 / 64` in Theorem 1 bounds. -/
def thm1Const2 : ℝ := min reConst2 (1 / 8 : ℝ)

theorem thm1Const1_def : thm1Const1 = reConst1 + 2 := by unfold thm1Const1; rfl
theorem thm1Const2_def : thm1Const2 = min reConst2 (1 / 8 : ℝ) := by unfold thm1Const2; rfl
theorem thm1Const1_pos : 0 < thm1Const1 := by unfold thm1Const1; linarith [reConst1_pos]
theorem thm1Const2_pos : 0 < thm1Const2 := by
  unfold thm1Const2; exact lt_min reConst2_pos (by norm_num)

private abbrev augMat {p : ℕ} (covMat : Matrix (Fin p) (Fin p) ℝ) {m : ℕ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)

private lemma posSemidef_augMat {p m : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) (Γ : Matrix (Fin m) (Fin p) ℝ) {lam2 : ℝ} (hlam2 : 0 ≤ lam2) :
    (augMat covMat Γ lam2).PosSemidef := by
  have hGtG : (Γᵀ * Γ).PosSemidef := by
    change (Γᴴ * Γ).PosSemidef; exact Matrix.posSemidef_conjTranspose_mul_self Γ
  exact (hCov.smul (by norm_num)).add (hGtG.smul hlam2)

private lemma inner_augMat_eq {p m : ℕ} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (hCov : covMat.PosSemidef) (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, (augMat covMat Γ lam2).toEuclideanLin v⟫_ℝ =
      (1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin v‖ ^ 2 +
        lam2 * ‖Γ.toEuclideanLin v‖ ^ 2 := by
  have hmul : (Γᵀ * Γ).toEuclideanLin v = Γᵀ.toEuclideanLin (Γ.toEuclideanLin v) := by
    ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [augMat, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right,
    ← norm_cfcSqrt_toEuclideanLin_sq hCov v, hmul, ← inner_toEuclideanLin_left,
    real_inner_self_eq_norm_sq]

private lemma quad_le_imp_sq_le {x b c : ℝ} (hx : 0 ≤ x) (_hb : 0 ≤ b) (_hc : 0 ≤ c)
    (h : x ^ 2 ≤ b * x + c) : x ^ 2 ≤ 4 * (b ^ 2 + c) := by
  rcases le_or_gt x (2 * b) with hle | hgt
  · have h1 := pow_le_pow_left₀ hx hle 2; nlinarith
  · have hbx : b * x ≤ x ^ 2 / 2 := by nlinarith
    linarith [show 0 ≤ b ^ 2 by positivity]

/-- **First-order variational inequality for any GEN minimizer (`appendix_proofs.tex:52`).** -/
theorem isGENMinimizer_variational_ineq {n m p : ℕ} (hn : 1 ≤ n)
    (Y : EuclideanSpace ℝ (Fin n)) (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ)
    {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {βHat : EuclideanSpace ℝ (Fin p)} (hmin : IsGENMinimizer Y X Γ lam1 lam2 βHat)
    (β : EuclideanSpace ℝ (Fin p)) :
    (2 / (n : ℝ)) * ⟪augResponse (m := m) Y - (augDesign X Γ lam2).toEuclideanLin βHat,
        (augDesign X Γ lam2).toEuclideanLin (β - βHat)⟫_ℝ ≤
      lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Xaug := augDesign X Γ lam2; let Yaug := augResponse (m := m) Y
  let d := β - βHat; let r := Yaug - Xaug.toEuclideanLin βHat
  refine le_of_forall_pos_lt_add fun eps heps ↦ ?_
  let denom : ℝ := (1 / (n : ℝ)) * ‖Xaug.toEuclideanLin d‖ ^ 2 + 1
  have hdenom_pos : 0 < denom := by dsimp only [denom]; positivity
  let t : ℝ := min (1 : ℝ) (eps / (2 * denom))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos heps (mul_pos two_pos hdenom_pos))
  have ht_le_one : t ≤ 1 := min_le_left _ _
  have ht_sub_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_le_one
  let βt : EuclideanSpace ℝ (Fin p) := (1 - t) • βHat + t • β
  have hβt_eq : βt = βHat + t • d := by dsimp only [βt, d]; module
  have hres : Yaug - Xaug.toEuclideanLin βt = r - t • Xaug.toEuclideanLin d := by
    rw [hβt_eq, map_add, map_smul]; dsimp only [r]; abel
  have hnorm_sq : ‖Yaug - Xaug.toEuclideanLin βt‖ ^ 2 =
      ‖r‖ ^ 2 - 2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ + t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2 := by
    rw [hres, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, inner_smul_right]; ring
  have hl1_le : EuclideanSpace.l1Norm (Γ.toEuclideanLin βt) ≤
      (1 - t) * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) +
        t * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) := by
    dsimp only [βt]; rw [map_add, map_smul, map_smul]
    refine (EuclideanSpace.l1Norm_add_le _ _).trans_eq ?_
    rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul, abs_of_nonneg ht_sub_nn,
      abs_of_nonneg ht_pos.le]
  have hopt := (isGENMinimizer_def Y X Γ lam1 lam2 βHat).mp hmin βt
  rw [genObjective_eq_aug hn Y X Γ lam1 hlam2 βHat,
    genObjective_eq_aug hn Y X Γ lam1 hlam2 βt, hnorm_sq] at hopt
  change (1 / (n : ℝ)) * ‖r‖ ^ 2 + lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) ≤
    (1 / (n : ℝ)) * (‖r‖ ^ 2 - 2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ +
      t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2) +
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βt) at hopt
  have hcomb : 0 ≤ (1 / (n : ℝ)) * (-2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ +
      t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2) +
      lam1 * (t * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat))) := by
    have hlam1_l1 : lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βt) ≤
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) +
          lam1 * (t * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
            EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat))) :=
      (mul_le_mul_of_nonneg_left hl1_le hlam1).trans_eq (by ring)
    have hdiff : (1 / (n : ℝ)) * (‖r‖ ^ 2 - 2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ +
        t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2) - (1 / (n : ℝ)) * ‖r‖ ^ 2 =
        (1 / (n : ℝ)) * (-2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ +
          t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2) := by ring
    linarith only [hopt, hlam1_l1, hdiff]
  have hdiv : 0 ≤ t⁻¹ * ((1 / (n : ℝ)) * (-2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ +
      t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2) +
      lam1 * (t * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)))) :=
    mul_nonneg (inv_nonneg.mpr ht_pos.le) hcomb
  have hlin : (2 / (n : ℝ)) * ⟪r, Xaug.toEuclideanLin d⟫_ℝ ≤
      t * ((1 / (n : ℝ)) * ‖Xaug.toEuclideanLin d‖ ^ 2) +
        lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) := by
    have heq : t⁻¹ * ((1 / (n : ℝ)) * (-2 * t * ⟪r, Xaug.toEuclideanLin d⟫_ℝ +
        t ^ 2 * ‖Xaug.toEuclideanLin d‖ ^ 2) +
        lam1 * (t * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)))) =
        -((2 / (n : ℝ)) * ⟪r, Xaug.toEuclideanLin d⟫_ℝ) +
          t * ((1 / (n : ℝ)) * ‖Xaug.toEuclideanLin d‖ ^ 2) +
          lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
            EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) := by
      field_simp [ht_pos.ne']
    rw [heq] at hdiv; linarith only [hdiv]
  have ht_eps : t * ((1 / (n : ℝ)) * ‖Xaug.toEuclideanLin d‖ ^ 2) < eps := by
    have h1 : t ≤ eps / (2 * denom) := min_le_right _ _
    have h2 : t * ((1 / (n : ℝ)) * ‖Xaug.toEuclideanLin d‖ ^ 2) ≤ (eps / (2 * denom)) * denom :=
      mul_le_mul h1 (by dsimp only [denom]; linarith only) (by positivity) (by positivity)
    have h3 : (eps / (2 * denom)) * denom = eps / 2 := by field_simp [hdenom_pos.ne']
    linarith only [h2, h3, heps]
  linarith only [hlin, ht_eps]

/-- **Augmented regression inequality (`appendix_proofs.tex:55-61`).** -/
theorem isGENMinimizer_aug_ineq {n m p : ℕ} (hn : 1 ≤ n) (X : Matrix (Fin n) (Fin p) ℝ)
    (Γ : Matrix (Fin m) (Fin p) ℝ) (βStar : EuclideanSpace ℝ (Fin p))
    (ε : EuclideanSpace ℝ (Fin n)) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1)
    {βHat : EuclideanSpace ℝ (Fin p)}
    (hmin : IsGENMinimizer (X.toEuclideanLin βStar + ε) X Γ lam1 lam2 βHat)
    (β : EuclideanSpace ℝ (Fin p)) :
    (2 / (n : ℝ)) * ⟪(augDesign X Γ lam2).toEuclideanLin (βHat - β),
        (augDesign X Γ lam2).toEuclideanLin (βHat - βStar)⟫_ℝ ≤
      (2 / (n : ℝ)) * ⟪ε, X.toEuclideanLin (βHat - β)⟫_ℝ +
        (lam1 / 4) * EuclideanSpace.l1Norm (Γ.toEuclideanLin (βHat - β)) +
        lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Xaug := augDesign X Γ lam2
  have hvi := isGENMinimizer_variational_ineq hn (X.toEuclideanLin βStar + ε) X Γ hlam1 hlam2 hmin β
  have hY_eq : augResponse (m := m) (X.toEuclideanLin βStar + ε) - Xaug.toEuclideanLin βHat =
      -(Xaug.toEuclideanLin (βHat - βStar)) + augNoise ε Γ βStar lam2 := by
    rw [augResponse_linear_eq X Γ βStar ε lam2]
    change Xaug.toEuclideanLin βStar + augNoise ε Γ βStar lam2 - Xaug.toEuclideanLin βHat = _
    rw [add_sub_right_comm, ← map_sub, show βStar - βHat = -(βHat - βStar) by abel, map_neg]
  have hneg : Xaug.toEuclideanLin (β - βHat) = -(Xaug.toEuclideanLin (βHat - β)) := by
    rw [← map_neg, neg_sub]
  rw [hY_eq, hneg, inner_add_left, inner_neg_left, inner_neg_right, neg_neg, inner_neg_right,
    mul_add, mul_neg] at hvi
  rw [real_inner_comm (Xaug.toEuclideanLin (βHat - β)) (Xaug.toEuclideanLin (βHat - βStar))] at hvi
  have hnoise := inner_augNoise_augDesign X Γ βStar (βHat - β) ε hlam2
  have hinner_bd : -⟪Γ.toEuclideanLin βStar, Γ.toEuclideanLin (βHat - β)⟫_ℝ ≤
      linftyNorm (Γ.toEuclideanLin βStar) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin (βHat - β)) := by
    rw [← inner_neg_right]
    exact (inner_le_linftyNorm_mul_l1Norm _ _).trans_eq (by rw [EuclideanSpace.l1Norm_neg])
  have hlam2_bd : 2 * lam2 * (-⟪Γ.toEuclideanLin βStar, Γ.toEuclideanLin (βHat - β)⟫_ℝ) ≤
      (lam1 / 4) * EuclideanSpace.l1Norm (Γ.toEuclideanLin (βHat - β)) := by
    calc 2 * lam2 * (-⟪Γ.toEuclideanLin βStar, Γ.toEuclideanLin (βHat - β)⟫_ℝ)
        ≤ 2 * lam2 * (linftyNorm (Γ.toEuclideanLin βStar) *
            EuclideanSpace.l1Norm (Γ.toEuclideanLin (βHat - β))) :=
          mul_le_mul_of_nonneg_left hinner_bd (by positivity)
      _ = (8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) / 4) *
            EuclideanSpace.l1Norm (Γ.toEuclideanLin (βHat - β)) := by ring
      _ ≤ (lam1 / 4) * EuclideanSpace.l1Norm (Γ.toEuclideanLin (βHat - β)) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlam2_ub (by norm_num))
            (EuclideanSpace.l1Norm_nonneg _)
  have hscale : (2 / (n : ℝ)) * ⟪augNoise ε Γ βStar lam2, Xaug.toEuclideanLin (βHat - β)⟫_ℝ =
      (2 / (n : ℝ)) * ⟪ε, X.toEuclideanLin (βHat - β)⟫_ℝ +
        2 * lam2 * (-⟪Γ.toEuclideanLin βStar, Γ.toEuclideanLin (βHat - β)⟫_ℝ) := by
    rw [hnoise]; field_simp [hn_pos.ne']; ring
  have hlam1_dist : lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) =
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin β) -
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) := by ring
  linarith only [hvi, hscale, hlam2_bd, hlam1_dist]

private lemma l1Norm_sub_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace.l1Norm (u - v) ≤ EuclideanSpace.l1Norm u + EuclideanSpace.l1Norm v := by
  rw [sub_eq_add_neg]
  exact (EuclideanSpace.l1Norm_add_le u (-v)).trans_eq (by rw [EuclideanSpace.l1Norm_neg])

private lemma abs_l1Norm_sub_l1Norm_le {k : ℕ} (u v : EuclideanSpace ℝ (Fin k)) :
    |EuclideanSpace.l1Norm u - EuclideanSpace.l1Norm v| ≤ EuclideanSpace.l1Norm (u - v) := by
  have h1 : EuclideanSpace.l1Norm u ≤
      EuclideanSpace.l1Norm (u - v) + EuclideanSpace.l1Norm v := by
    have h := EuclideanSpace.l1Norm_add_le (u - v) v
    rwa [sub_add_cancel] at h
  have h2 : EuclideanSpace.l1Norm v ≤
      EuclideanSpace.l1Norm (u - v) + EuclideanSpace.l1Norm u := by
    have h := EuclideanSpace.l1Norm_add_le (v - u) u
    rwa [sub_add_cancel, show v - u = -(u - v) by abel, EuclideanSpace.l1Norm_neg] at h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma l1_cone_split {m : ℕ} {lam1 : ℝ} (_hlam1 : 0 ≤ lam1) (S : Finset (Fin m))
    (u v : EuclideanSpace ℝ (Fin m)) :
    (lam1 / 2) * EuclideanSpace.l1Norm (u - v) +
        lam1 * EuclideanSpace.l1Norm v - lam1 * EuclideanSpace.l1Norm u ≤
      2 * lam1 * EuclideanSpace.l1Norm (vecRestrict S (u - v)) +
        2 * lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S v) -
        (lam1 / 2) * EuclideanSpace.l1Norm (u - v) := by
  have h1 : EuclideanSpace.l1Norm (u - v) =
      EuclideanSpace.l1Norm (vecRestrict S (u - v)) +
        EuclideanSpace.l1Norm (vecRestrictCompl S (u - v)) :=
    l1Norm_eq_add_vecRestrict S (u - v)
  have h2 : EuclideanSpace.l1Norm u =
      EuclideanSpace.l1Norm (vecRestrict S u) + EuclideanSpace.l1Norm (vecRestrictCompl S u) :=
    l1Norm_eq_add_vecRestrict S u
  have h3 : EuclideanSpace.l1Norm v =
      EuclideanSpace.l1Norm (vecRestrict S v) + EuclideanSpace.l1Norm (vecRestrictCompl S v) :=
    l1Norm_eq_add_vecRestrict S v
  have htri_S : EuclideanSpace.l1Norm (vecRestrict S v) -
        EuclideanSpace.l1Norm (vecRestrict S u) ≤
      EuclideanSpace.l1Norm (vecRestrict S (u - v)) := by
    rw [vecRestrict_sub]
    have h := abs_l1Norm_sub_l1Norm_le (vecRestrict S u) (vecRestrict S v)
    linarith only [(abs_sub_le_iff.mp h).2]
  have htri_Sc : EuclideanSpace.l1Norm (vecRestrictCompl S (u - v)) ≤
      EuclideanSpace.l1Norm (vecRestrictCompl S u) +
        EuclideanSpace.l1Norm (vecRestrictCompl S v) :=
    (congrArg EuclideanSpace.l1Norm (vecRestrict_sub Sᶜ u v)).trans_le (l1Norm_sub_le _ _)
  nlinarith only [_hlam1, h1, h2, h3, htri_S, htri_Sc]

/-- **Deterministic GEN oracle inequality (`appendix_proofs.tex:64-148`, general projector `Q`).**
-/
theorem deterministic_oracle_ineq_proj {n m p : ℕ} (hn : 1 ≤ n)
    (X : Matrix (Fin n) (Fin p) ℝ) (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) (ε : EuclideanSpace ℝ (Fin n))
    {covMat Q : Matrix (Fin p) (Fin p) ℝ} (hCov : covMat.PosSemidef)
    (hQs : Q.IsSymm) (hQker : (1 - Q) * kerProj Γ = 0)
    {σ δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 ≤ δ) (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    (hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1)
    (hLam1_lb : 32 * σ * projInvScalingFactor Γ Q *
        Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ≤ lam1)
    (S : Finset (Fin m))
    (hNoiseProj : ‖Q.toEuclideanLin (Xᵀ.toEuclideanLin ε)‖ ≤
        Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) * (Real.sqrt (Q.rank : ℝ) + δ))
    (hNoiseDual : (8 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
        ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε))) ≤ lam1)
    (hRE : ∀ v : EuclideanSpace ℝ (Fin p),
        ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
          72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
          576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
            EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
          ‖(augDesign X Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ))
    (hReg1 : 144 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
        36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
      (1 / 2 : ℝ) * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    (hReg2 : lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤
      σ ^ 2 / 18)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    {βHat : EuclideanSpace ℝ (Fin p)}
    (hmin : IsGENMinimizer (X.toEuclideanLin βStar + ε) X Γ lam1 lam2 βHat) :
    let μ := gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))
    let tail := EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar))
    let kS := compatibilityFactor Γ S
    ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤
        8192 * (σ ^ 2 * gammaMax covMat / μ) * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
          2048 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / μ) + 1024 * (lam1 * tail) ∧
      ‖βHat - βStar‖ ^ 2 ≤
        128 * (σ ^ 2 * gammaMax covMat / μ ^ 2) * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
          32 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / μ ^ 2) + 16 * (lam1 * tail / μ) := by
  intro μ tail kS
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hCov
  let Δ := βHat - βStar; let gΔ := Γ.toEuclideanLin Δ
  let Xaug := augDesign X Γ lam2; let M := augMat covMat Γ lam2
  have hM_psd : M.PosSemidef := posSemidef_augMat hCov Γ hlam2
  have haug_ineq := isGENMinimizer_aug_ineq hn X Γ βStar ε hlam1 hlam2 hlam2_ub hmin βStar
  have hsplit := inner_le_proj_norm_add_pinv_linfty_mul_l1 hQs hQker (Xᵀ.toEuclideanLin ε) Δ
  have hεX : ⟪ε, X.toEuclideanLin Δ⟫_ℝ = ⟪Xᵀ.toEuclideanLin ε, Δ⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
  have hdual_coeff : (2 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
      ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε))) ≤ lam1 / 4 := by
    calc (2 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
          ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε)))
        = (1 / 4 : ℝ) * ((8 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
            ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε)))) := by ring
      _ ≤ (1 / 4 : ℝ) * lam1 := mul_le_mul_of_nonneg_left hNoiseDual (by norm_num)
      _ = lam1 / 4 := by ring
  have hdual_mul : (2 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
      ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε))) * EuclideanSpace.l1Norm gΔ ≤
      (lam1 / 4) * EuclideanSpace.l1Norm gΔ :=
    mul_le_mul_of_nonneg_right hdual_coeff (EuclideanSpace.l1Norm_nonneg gΔ)
  let α : ℝ := Real.sqrt (2 * σ ^ 2 * gammaMax covMat) * (Real.sqrt (Q.rank : ℝ) + δ) /
    Real.sqrt (n : ℝ)
  have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
  have hproj_mul : (2 / (n : ℝ)) * ‖Q.toEuclideanLin (Xᵀ.toEuclideanLin ε)‖ * ‖Δ‖ ≤
      2 * α * ‖Δ‖ := by
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg Δ)
    have hmul := mul_le_mul_of_nonneg_left hNoiseProj (show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity)
    have hrad : (2 / (n : ℝ)) * (Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) *
        (Real.sqrt (Q.rank : ℝ) + δ)) = 2 * α := by
      have hsq : Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) =
          Real.sqrt (2 * σ ^ 2 * gammaMax covMat) * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      dsimp only [α]; rw [hsq]; field_simp [hn_pos.ne', hsqn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]; ring
    linarith only [hmul, hrad]
  have hcone := l1_cone_split hlam1 S (Γ.toEuclideanLin βHat) (Γ.toEuclideanLin βStar)
  rw [← map_sub] at hcone
  change (lam1 / 2) * EuclideanSpace.l1Norm gΔ +
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) -
      lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) ≤
    2 * lam1 * EuclideanSpace.l1Norm (vecRestrict S gΔ) + 2 * lam1 * tail -
      (lam1 / 2) * EuclideanSpace.l1Norm gΔ at hcone
  change (2 / (n : ℝ)) * ⟪Xaug.toEuclideanLin Δ, Xaug.toEuclideanLin Δ⟫_ℝ ≤
    (2 / (n : ℝ)) * ⟪ε, X.toEuclideanLin Δ⟫_ℝ + (lam1 / 4) * EuclideanSpace.l1Norm gΔ +
      lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) -
        EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) at haug_ineq
  have hcompat : EuclideanSpace.l1Norm (vecRestrict S gΔ) ≤ Real.sqrt (S.card : ℝ) / kS * ‖Δ‖ :=
    l1Norm_vecRestrict_le_div_compatibilityFactor Γ S Δ
  let A : ℝ := α + lam1 * Real.sqrt (S.card : ℝ) / kS
  have hkS_pos : 0 < kS := compatibilityFactor_pos Γ S
  have hA_nn : 0 ≤ A := add_nonneg hα_nn (div_nonneg (mul_nonneg hlam1 (Real.sqrt_nonneg _))
    hkS_pos.le)
  have hgeer22 : ‖Xaug.toEuclideanLin Δ‖ ^ 2 / (n : ℝ) +
      (lam1 / 4) * EuclideanSpace.l1Norm gΔ ≤ A * ‖Δ‖ + lam1 * tail := by
    have h0 : 2 * (‖Xaug.toEuclideanLin Δ‖ ^ 2 / (n : ℝ)) =
        (2 / (n : ℝ)) * ⟪Xaug.toEuclideanLin Δ, Xaug.toEuclideanLin Δ⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq]; ring
    have h1 : (2 / (n : ℝ)) * ⟪ε, X.toEuclideanLin Δ⟫_ℝ ≤
        2 * α * ‖Δ‖ + (lam1 / 4) * EuclideanSpace.l1Norm gΔ := by
      rw [hεX]
      have hs := mul_le_mul_of_nonneg_left hsplit (show (0 : ℝ) ≤ 2 / (n : ℝ) by positivity)
      have hlin_eq : (2 / (n : ℝ)) * (‖Q.toEuclideanLin (Xᵀ.toEuclideanLin ε)‖ * ‖Δ‖ +
          linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε))) *
            EuclideanSpace.l1Norm gΔ) =
          (2 / (n : ℝ)) * ‖Q.toEuclideanLin (Xᵀ.toEuclideanLin ε)‖ * ‖Δ‖ +
            (2 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
              ((1 - Q).toEuclideanLin (Xᵀ.toEuclideanLin ε))) *
              EuclideanSpace.l1Norm gΔ := by ring
      linarith only [hs, hlin_eq, hproj_mul, hdual_mul]
    have hcompat_mul : 2 * lam1 * EuclideanSpace.l1Norm (vecRestrict S gΔ) ≤
        2 * (lam1 * Real.sqrt (S.card : ℝ) / kS) * ‖Δ‖ :=
      (mul_le_mul_of_nonneg_left hcompat (show (0 : ℝ) ≤ 2 * lam1 by positivity)).trans_eq (by ring)
    have hAdist : 2 * α * ‖Δ‖ + 2 * (lam1 * Real.sqrt (S.card : ℝ) / kS) * ‖Δ‖ =
        2 * A * ‖Δ‖ := by dsimp only [A]; ring
    have hlam_tail : lam1 * (EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) -
          EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat)) =
        lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βStar) -
          lam1 * EuclideanSpace.l1Norm (Γ.toEuclideanLin βHat) := by ring
    have hcomb : (2 / (n : ℝ)) * ⟪Xaug.toEuclideanLin Δ, Xaug.toEuclideanLin Δ⟫_ℝ ≤
        2 * A * ‖Δ‖ + 2 * lam1 * tail - (lam1 / 2) * EuclideanSpace.l1Norm gΔ :=
      haug_ineq.trans (by linarith only [h1, hcone, hcompat_mul, hAdist, hlam_tail])
    rw [← h0] at hcomb
    linarith only [hcomb]
  have hl1_bd : lam1 * EuclideanSpace.l1Norm gΔ ≤ 4 * A * ‖Δ‖ + 4 * lam1 * tail := by
    have hX_nn : 0 ≤ ‖Xaug.toEuclideanLin Δ‖ ^ 2 / (n : ℝ) := by positivity
    linarith only [hgeer22, hX_nn]
  have hre_term : 576 * projInvScalingFactor Γ Q ^ 2 *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) * EuclideanSpace.l1Norm gΔ ^ 2 ≤
      (72 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
        36 * lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / σ ^ 2) * ‖Δ‖ ^ 2 + lam1 * tail := by
    have hρ_le : 1024 * (σ ^ 2 * projInvScalingFactor Γ Q ^ 2 *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))) ≤ lam1 ^ 2 := by
      have hnonneg : 0 ≤ 32 * σ * projInvScalingFactor Γ Q *
          Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hσ.le) (projInvScalingFactor_nonneg Γ Q))
          (Real.sqrt_nonneg _)
      have hp := pow_le_pow_left₀ hnonneg hLam1_lb 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hp
      linarith only [hp, show (32 : ℝ) ^ 2 * σ ^ 2 * projInvScalingFactor Γ Q ^ 2 *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) =
        1024 * (σ ^ 2 * projInvScalingFactor Γ Q ^ 2 *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))) by ring]
    have hcoef_le : 576 * projInvScalingFactor Γ Q ^ 2 *
        (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ≤ (9 / 16 : ℝ) * (lam1 ^ 2 / σ ^ 2) := by
      calc 576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))
          = (9 / 16 : ℝ) * (1024 * (σ ^ 2 * projInvScalingFactor Γ Q ^ 2 *
              (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))) / σ ^ 2) := by
            field_simp [hσ.ne']; ring
        _ ≤ (9 / 16 : ℝ) * (lam1 ^ 2 / σ ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hρ_le (sq_nonneg σ)) (by norm_num)
    have hl1_sq : (lam1 * EuclideanSpace.l1Norm gΔ) ^ 2 ≤
        32 * (A ^ 2 * ‖Δ‖ ^ 2 + (lam1 * tail) ^ 2) := by
      have hsq := pow_le_pow_left₀ (mul_nonneg hlam1 (EuclideanSpace.l1Norm_nonneg gΔ)) hl1_bd 2
      have hsub : (4 * A * ‖Δ‖ + 4 * lam1 * tail) ^ 2 ≤
          32 * (A ^ 2 * ‖Δ‖ ^ 2 + (lam1 * tail) ^ 2) := by
        nlinarith only [sq_nonneg (A * ‖Δ‖ - lam1 * tail)]
      exact hsq.trans hsub
    have hA_sq : A ^ 2 ≤ 2 * α ^ 2 + 2 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2) := by
      have hsq1 : (lam1 * Real.sqrt (S.card : ℝ) / kS) ^ 2 =
          lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, inv_pow]
      dsimp only [A]
      nlinarith only [sq_nonneg (α - lam1 * Real.sqrt (S.card : ℝ) / kS), hsq1]
    have hα_sq : α ^ 2 = 2 * σ ^ 2 * gammaMax covMat *
        (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) := by
      dsimp only [α]
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
    have htail_sq : 18 * (lam1 * tail) ^ 2 / σ ^ 2 ≤ lam1 * tail := by
      have hlt_nn : 0 ≤ lam1 * tail := mul_nonneg hlam1 (EuclideanSpace.l1Norm_nonneg _)
      rw [div_le_iff₀ (sq_pos_of_pos hσ)]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hReg2 (by norm_num : (0 : ℝ) ≤ 18)) hlt_nn
      linarith only [h1, show lam1 * tail * σ ^ 2 = 18 * (σ ^ 2 / 18) * (lam1 * tail) by ring,
        show 18 * (lam1 * tail) ^ 2 = 18 * (lam1 * tail) * (lam1 * tail) by ring]
    calc 576 * projInvScalingFactor Γ Q ^ 2 *
          (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) * EuclideanSpace.l1Norm gΔ ^ 2
        ≤ ((9 / 16 : ℝ) * (lam1 ^ 2 / σ ^ 2)) * EuclideanSpace.l1Norm gΔ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _)
      _ = (9 / 16 : ℝ) * ((lam1 * EuclideanSpace.l1Norm gΔ) ^ 2 / σ ^ 2) := by ring
      _ ≤ (9 / 16 : ℝ) * (32 * (A ^ 2 * ‖Δ‖ ^ 2 + (lam1 * tail) ^ 2) / σ ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hl1_sq (sq_nonneg σ))
            (by norm_num)
      _ = 18 * A ^ 2 / σ ^ 2 * ‖Δ‖ ^ 2 + 18 * (lam1 * tail) ^ 2 / σ ^ 2 := by ring
      _ ≤ 18 * (2 * α ^ 2 + 2 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2)) / σ ^ 2 * ‖Δ‖ ^ 2 +
            lam1 * tail :=
          add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hA_sq (by norm_num)) (sq_nonneg σ)) (sq_nonneg _)) htail_sq
      _ = (72 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
            36 * lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / σ ^ 2) * ‖Δ‖ ^ 2 + lam1 * tail := by
          rw [hα_sq]; field_simp [hσ.ne', hn_pos.ne']; ring
  have hrank_le : (Q.rank : ℝ) ≤ (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 := by
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_add_of_nonneg_right hδ : Real.sqrt (Q.rank : ℝ) ≤ Real.sqrt (Q.rank : ℝ) + δ) 2
    rwa [Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  have hqrank_bd : 72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖Δ‖ ^ 2 ≤
      72 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) * ‖Δ‖ ^ 2 := by
    have hmul_eq : 72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) =
        72 * gammaMax covMat * (Q.rank : ℝ) / (n : ℝ) := by ring
    rw [hmul_eq]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrank_le (mul_nonneg (by norm_num) hgm_nn)) hn_pos.le)
      (sq_nonneg _)
  have hP_ub : ⟪Δ, M.toEuclideanLin Δ⟫_ℝ ≤
      A * ‖Δ‖ + 2 * lam1 * tail + (1 / 2 : ℝ) * μ * ‖Δ‖ ^ 2 := by
    have hreΔ := hRE Δ
    have hl1_nn : 0 ≤ (lam1 / 4) * EuclideanSpace.l1Norm gΔ :=
      mul_nonneg (by positivity) (EuclideanSpace.l1Norm_nonneg gΔ)
    have hreg1_mul : (144 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
        36 * lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / σ ^ 2) * ‖Δ‖ ^ 2 ≤
        (1 / 2 : ℝ) * μ * ‖Δ‖ ^ 2 := mul_le_mul_of_nonneg_right hReg1 (sq_nonneg _)
    have hcomb_coef : 72 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) * ‖Δ‖ ^ 2 +
        (72 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
          36 * lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / σ ^ 2) * ‖Δ‖ ^ 2 =
        (144 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
          36 * lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / σ ^ 2) * ‖Δ‖ ^ 2 := by ring
    change ⟪Δ, M.toEuclideanLin Δ⟫_ℝ - _ - _ ≤ ‖Xaug.toEuclideanLin Δ‖ ^ 2 / (n : ℝ) at hreΔ
    linarith only [hreΔ, hgeer22, hl1_nn, hqrank_bd, hre_term, hcomb_coef, hreg1_mul]
  have hray : μ * ‖Δ‖ ^ 2 ≤ ⟪Δ, M.toEuclideanLin Δ⟫_ℝ :=
    gammaMin_mul_norm_sq_le_inner hM_psd.isHermitian Δ
  have htail_nn : 0 ≤ lam1 * tail := mul_nonneg hlam1 (EuclideanSpace.l1Norm_nonneg _)
  have hquad1 : ‖Δ‖ ^ 2 ≤ (2 * A / μ) * ‖Δ‖ + 4 * (lam1 * tail) / μ := by
    rw [← mul_le_mul_iff_right₀ hmu_pos]
    have hmu_ne : μ ≠ 0 := hmu_pos.ne'
    have h1 : ‖Δ‖ ^ 2 * μ ≤ 2 * A * ‖Δ‖ + 4 * (lam1 * tail) := by linarith only [hP_ub, hray]
    have h2 : ((2 * A / μ) * ‖Δ‖ + 4 * (lam1 * tail) / μ) * μ =
        2 * A * ‖Δ‖ + 4 * (lam1 * tail) := by
      rw [add_mul, mul_assoc (2 * A / μ), mul_comm ‖Δ‖ μ, ← mul_assoc (2 * A / μ),
        div_mul_cancel₀ _ hmu_ne, div_mul_cancel₀ _ hmu_ne]
    linarith only [h1, h2]
  have hΔ_sq := quad_le_imp_sq_le (norm_nonneg Δ) (by positivity) (by positivity) hquad1
  let Pval : ℝ := ⟪Δ, M.toEuclideanLin Δ⟫_ℝ
  have hP_nn : 0 ≤ Pval := le_trans (mul_nonneg hmu_pos.le (sq_nonneg _)) hray
  have hΔ_le_sqrt : ‖Δ‖ ≤ Real.sqrt Pval / Real.sqrt μ := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hmu_pos), ← Real.sqrt_sq (norm_nonneg Δ),
      ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith only [hray])
  have hquad2 :
      (Real.sqrt Pval) ^ 2 ≤ (2 * A / Real.sqrt μ) * Real.sqrt Pval + 4 * (lam1 * tail) := by
    rw [Real.sq_sqrt hP_nn]
    have hhalf : (1 / 2 : ℝ) * μ * ‖Δ‖ ^ 2 ≤ (1 / 2 : ℝ) * Pval := by linarith only [hray]
    have h1 : Pval ≤ A * (Real.sqrt Pval / Real.sqrt μ) + 2 * lam1 * tail + (1 / 2 : ℝ) * Pval :=
      hP_ub.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hΔ_le_sqrt hA_nn) le_rfl)
        hhalf)
    have h2 : A * (Real.sqrt Pval / Real.sqrt μ) = (A / Real.sqrt μ) * Real.sqrt Pval := by ring
    have h3 : 2 * ((A / Real.sqrt μ) * Real.sqrt Pval) =
        (2 * A / Real.sqrt μ) * Real.sqrt Pval := by ring
    linarith only [h1, h2, h3]
  have hP_le := quad_le_imp_sq_le (Real.sqrt_nonneg Pval) (by positivity) (by positivity) hquad2
  rw [Real.sq_sqrt hP_nn] at hP_le
  have hα_sq_ub : α ^ 2 ≤ 4 * σ ^ 2 * gammaMax covMat * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) := by
    have hsq2 : (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 ≤ 2 * ((Q.rank : ℝ) + δ ^ 2) := by
      have h1 : (Real.sqrt (Q.rank : ℝ)) ^ 2 = (Q.rank : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      nlinarith only [sq_nonneg (Real.sqrt (Q.rank : ℝ) - δ), h1]
    dsimp only [α]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]
    calc 2 * σ ^ 2 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ)
        ≤ 2 * σ ^ 2 * gammaMax covMat * (2 * ((Q.rank : ℝ) + δ ^ 2)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (by positivity)) hn_pos.le
      _ = 4 * σ ^ 2 * gammaMax covMat * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) := by ring
  have hA_sq_ub : A ^ 2 ≤
      8 * σ ^ 2 * gammaMax covMat * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
        2 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2) := by
    have hsq1 : (lam1 * Real.sqrt (S.card : ℝ) / kS) ^ 2 = lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_eq_mul_inv, inv_pow]
    have hA2 : A ^ 2 ≤ 2 * α ^ 2 + 2 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2) := by
      dsimp only [A]; nlinarith only [sq_nonneg (α - lam1 * Real.sqrt (S.card : ℝ) / kS), hsq1]
    linarith only [hA2, mul_le_mul_of_nonneg_left hα_sq_ub zero_le_two]
  have hpred_cov : ‖(CFC.sqrt covMat).toEuclideanLin Δ‖ ^ 2 ≤ 64 * Pval := by
    have hq := inner_augMat_eq hCov Γ lam2 Δ
    have h1 : 0 ≤ lam2 * ‖Γ.toEuclideanLin Δ‖ ^ 2 := mul_nonneg hlam2 (sq_nonneg _)
    change Pval = (1 / 64 : ℝ) * ‖(CFC.sqrt covMat).toEuclideanLin Δ‖ ^ 2 +
      lam2 * ‖Γ.toEuclideanLin Δ‖ ^ 2 at hq
    linarith only [hq, h1]
  refine ⟨?_, ?_⟩
  · have hstep : 4 * ((2 * A / Real.sqrt μ) ^ 2 + 4 * (lam1 * tail)) =
        16 * A ^ 2 / μ + 16 * (lam1 * tail) := by
      rw [div_pow, mul_pow, Real.sq_sqrt hmu_pos.le]; ring
    rw [hstep] at hP_le
    calc ‖(CFC.sqrt covMat).toEuclideanLin Δ‖ ^ 2 ≤ 64 * Pval := hpred_cov
      _ ≤ 64 * (16 * A ^ 2 / μ + 16 * (lam1 * tail)) :=
          mul_le_mul_of_nonneg_left hP_le (by norm_num)
      _ = 1024 * A ^ 2 / μ + 1024 * (lam1 * tail) := by ring
      _ ≤ 1024 * (8 * σ ^ 2 * gammaMax covMat * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
            2 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2)) / μ + 1024 * (lam1 * tail) :=
          add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sq_ub (by norm_num))
            hmu_pos.le) le_rfl
      _ = 8192 * (σ ^ 2 * gammaMax covMat / μ) * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
            2048 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / μ) + 1024 * (lam1 * tail) := by ring
  · have hstep : 4 * ((2 * A / μ) ^ 2 + 4 * (lam1 * tail) / μ) =
        16 * A ^ 2 / μ ^ 2 + 16 * (lam1 * tail / μ) := by ring
    rw [hstep] at hΔ_sq
    calc ‖Δ‖ ^ 2 ≤ 16 * A ^ 2 / μ ^ 2 + 16 * (lam1 * tail / μ) := hΔ_sq
      _ ≤ 16 * (8 * σ ^ 2 * gammaMax covMat * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
            2 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2)) / μ ^ 2 + 16 * (lam1 * tail / μ) :=
          add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA_sq_ub (by norm_num))
            (sq_nonneg μ)) le_rfl
      _ = 128 * (σ ^ 2 * gammaMax covMat / μ ^ 2) * (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
            32 * (lam1 ^ 2 * (S.card : ℝ) * kS⁻¹ ^ 2 / μ ^ 2) + 16 * (lam1 * tail / μ) := by ring

/-- When `0 < gammaMax covMat`, `0 < δ`, and `1 ≤ n`, Regularity Condition 1
(`eq:regularity`) automatically forces `0 < gammaMin ((1/64) • covMat + lam2 • Γᵀ Γ)`. -/
theorem gammaMin_aug_pos_of_regularity {n m p : ℕ} (hn : 1 ≤ n)
    {covMat : Matrix (Fin p) (Fin p) ℝ} (hCov_pos : 0 < gammaMax covMat)
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ)
    (qRank : ℕ) (S : Finset (Fin m))
    (hReg1 : 144 * gammaMax covMat * (Real.sqrt (qRank : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
        (1 / 2 : ℝ) * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) :
    0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : 0 < 144 * gammaMax covMat * (Real.sqrt (qRank : ℝ) + δ) ^ 2 / (n : ℝ) := by
    have hpos : 0 < Real.sqrt (qRank : ℝ) + δ := by positivity
    positivity
  have h2 : 0 ≤ 36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 := by
    positivity
  linarith

/-! ### 2. Main Probabilistic Error Bounds -/

private lemma continuous_augDesign_toEuclideanLin {n m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (lam2 : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    Continuous (fun M : Matrix (Fin n) (Fin p) ℝ ↦ (augDesign M Γ lam2).toEuclideanLin v) := by
  have heq : (fun M : Matrix (Fin n) (Fin p) ℝ ↦ (augDesign M Γ lam2).toEuclideanLin v) =
      fun M ↦ WithLp.toLp 2 fun idx : Fin (n + m) ↦
        if h : idx.val < n then ∑ k : Fin p, M ⟨idx.val, h⟩ k * v k
        else Real.sqrt (lam2 * (n : ℝ)) * Γ.toEuclideanLin v ⟨idx.val - n, by omega⟩ := by
    funext M; ext idx; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · rw [augDesign_toEuclideanLin_castAdd]
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    · rw [augDesign_toEuclideanLin_natAdd]
      simp [not_lt.mpr (Nat.le_add_right n j)]
  rw [heq]; refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
  split_ifs
  · fun_prop
  · exact continuous_const

private lemma nullMeasurableSet_augDesign_re {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n m p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} {covMat Q : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) (lam2 : ℝ)
    (hX : HasLaw X (TauCeti.Probability.matrixNormalMeasure 0 1 covMat) P) :
    NullMeasurableSet {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
        72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖(augDesign (X ω) Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)} P := by
  let T : Set (Matrix (Fin n) (Fin p) ℝ) :=
    ⋂ v : EuclideanSpace ℝ (Fin p), {M |
      ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
        72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖(augDesign M Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)}
  have hT_closed : IsClosed T := isClosed_iInter fun v ↦ isClosed_le continuous_const
    (((continuous_augDesign_toEuclideanLin Γ lam2 v).norm.pow 2).div_const _)
  have hpre : X ⁻¹' T = {ω | ∀ v : EuclideanSpace ℝ (Fin p),
      ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
        72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
        576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
          EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
        ‖(augDesign (X ω) Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)} := by ext ω; simp [T]
  rw [← hpre]; exact hX.aemeasurable.nullMeasurable hT_closed.measurableSet

private lemma continuous_matTranspose_mulVec {n p : ℕ} :
    Continuous (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1ᵀ.toEuclideanLin q.2) := by
  have heq : (fun q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) ↦
      q.1ᵀ.toEuclideanLin q.2) =
      fun q ↦ WithLp.toLp 2 fun k : Fin p ↦ ∑ i : Fin n, q.1 i k * q.2.ofLp i := by
    funext q; ext k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]; fun_prop

private lemma probReal_inter_three_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B C : Set Ω} (hA : NullMeasurableSet A P)
    (hB : NullMeasurableSet B P) (hC : NullMeasurableSet C P) {a b c : ℝ}
    (ha : 1 - a ≤ P.real A) (hb : 1 - b ≤ P.real B) (hc : 1 - c ≤ P.real C) :
    1 - (a + b + c) ≤ P.real (A ∩ B ∩ C) := by
  have hABC : NullMeasurableSet (A ∩ B ∩ C) P := (hA.inter hB).inter hC
  have hcompl_eq : (A ∩ B ∩ C)ᶜ = Aᶜ ∪ Bᶜ ∪ Cᶜ := by
    ext ω; simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union]; tauto
  have hc_sub := probReal_compl_eq_one_sub₀ hABC
  rw [hcompl_eq] at hc_sub
  have hu : P.real (Aᶜ ∪ Bᶜ ∪ Cᶜ) ≤ P.real Aᶜ + P.real Bᶜ + P.real Cᶜ :=
    (measureReal_union_le (Aᶜ ∪ Bᶜ) Cᶜ).trans
      (add_le_add (measureReal_union_le Aᶜ Bᶜ) le_rfl)
  rw [probReal_compl_eq_one_sub₀ hA, probReal_compl_eq_one_sub₀ hB,
    probReal_compl_eq_one_sub₀ hC] at hu
  linarith

/-- **Main Theorem (general projector `Q` version, `\label{theorem:1}` & `\label{eq:chain2}`).** -/
theorem IsGaussianDesignModel.probReal_gen_error_proj
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat Q : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n)
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (hQker : (1 - Q) * kerProj Γ = 0)
    (hLam1_lb : 32 * σ * projInvScalingFactor Γ Q *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) ≤ lam1)
    (hlam2 : 0 ≤ lam2) (hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1)
    (S : Finset (Fin m))
    (hReg1 : 144 * gammaMax covMat * (Real.sqrt (Q.rank : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
        (1 / 2 : ℝ) * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    (hReg2 : lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤
      σ ^ 2 / 18)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) :
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤
            8192 * (σ ^ 2 * gammaMax covMat /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) *
              (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
              2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) +
              1024 * (lam1 *
                EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar))) ∧
          ‖βHat - βStar‖ ^ 2 ≤
            128 * (σ ^ 2 * gammaMax covMat /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)) ^ 2) *
              (((Q.rank : ℝ) + δ ^ 2) / (n : ℝ)) +
              32 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)) ^ 2) +
              16 * (lam1 *
                EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))} := by
  have : IsProbabilityMeasure P := hModel.isProbability
  have hgm_nn : 0 ≤ gammaMax covMat := gammaMax_nonneg_of_posSemidef hModel.posSemidef_cov
  have hρ_nn := projInvScalingFactor_nonneg Γ Q
  have hlam1_nn : 0 ≤ lam1 := le_trans (by positivity) hLam1_lb
  let A : Set Ω := {ω | ∀ v : EuclideanSpace ℝ (Fin p),
    ⟪v, ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)).toEuclideanLin v⟫_ℝ -
      72 * (gammaMax covMat * (Q.rank : ℝ) / (n : ℝ)) * ‖v‖ ^ 2 -
      576 * projInvScalingFactor Γ Q ^ 2 * (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)) *
        EuclideanSpace.l1Norm (Γ.toEuclideanLin v) ^ 2 ≤
      ‖(augDesign (X ω) Γ lam2).toEuclideanLin v‖ ^ 2 / (n : ℝ)}
  let B : Set Ω := {ω | ‖Q.toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω))‖ ≤
    Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) * (Real.sqrt (Q.rank : ℝ) + δ)}
  let C : Set Ω := {ω | (8 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
      ((1 - Q).toEuclideanLin ((X ω)ᵀ.toEuclideanLin (ε ω)))) ≤
    32 * σ * projInvScalingFactor Γ Q * Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))}
  have hA_nm : NullMeasurableSet A P :=
    nullMeasurableSet_augDesign_re Γ lam2 hModel.hasLaw_design
  have hPair_am : AEMeasurable (fun ω ↦ (X ω, ε ω)) P :=
    hModel.hasLaw_design.aemeasurable.prodMk hModel.hasLaw_noise.aemeasurable
  have hB_nm : NullMeasurableSet B P := by
    have hcl : IsClosed {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) |
        ‖Q.toEuclideanLin (q.1ᵀ.toEuclideanLin q.2)‖ ≤
          Real.sqrt (2 * σ ^ 2 * (n : ℝ) * gammaMax covMat) * (Real.sqrt (Q.rank : ℝ) + δ)} :=
      isClosed_le ((Q.toEuclideanLin.toContinuousLinearMap.continuous.comp
        continuous_matTranspose_mulVec).norm) continuous_const
    exact hPair_am.nullMeasurable hcl.measurableSet
  have hC_nm : NullMeasurableSet C P := by
    have hcl : IsClosed {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) |
        (8 / (n : ℝ)) * linftyNorm ((Γ.pinv)ᵀ.toEuclideanLin
          ((1 - Q).toEuclideanLin (q.1ᵀ.toEuclideanLin q.2))) ≤
          32 * σ * projInvScalingFactor Γ Q *
            Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ))} :=
      isClosed_le (continuous_const.mul (continuous_linftyNorm.comp
        (((Γ.pinv)ᵀ * (1 - Q)).toEuclideanLin.toContinuousLinearMap.continuous.comp
          continuous_matTranspose_mulVec |>.congr fun q ↦ by
            ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]))) continuous_const
    exact hPair_am.nullMeasurable hcl.measurableSet
  have hA_pr := probReal_augDesign_restricted_eigenvalue_proj Γ hModel.posSemidef_cov
    hModel.hasLaw_design hQs hQi hQker hlam2 hm hmp hn
  have hB_pr : 1 - (Real.exp (-(n : ℝ) / 8) + Real.exp (-δ ^ 2 / 2)) ≤ P.real B := by
    have hb := hModel.probReal_norm_proj_design_noise_le hQs hQi hδ; linarith
  have hC_pr : 1 - (2 / (m : ℝ) + Real.exp (-(n : ℝ) / 8)) ≤ P.real C := by
    have hc := hModel.probReal_scaled_linftyNorm_pinv_sub_proj_design_noise_le
      Γ hQs (by omega) (by omega) hmp; linarith
  have hABC := probReal_inter_three_ge hA_nm hB_nm hC_nm hA_pr hB_pr hC_pr
  have hexp_re : Real.exp (-(n : ℝ) * reConst2) ≤ Real.exp (-(n : ℝ) * thm1Const2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [thm1Const2_def, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg n)
  have hexp_8 : Real.exp (-(n : ℝ) / 8) ≤ Real.exp (-(n : ℝ) * thm1Const2) := by
    refine Real.exp_le_exp.mpr ?_
    rw [thm1Const2_def, show -(n : ℝ) / 8 = -((n : ℝ) * (1 / 8 : ℝ)) by ring, neg_mul,
      neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg n)
  have hprob_le :
      1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
        P.real (A ∩ B ∩ C) := by
    have hre1_mul : reConst1 * Real.exp (-(n : ℝ) * reConst2) ≤
        reConst1 * Real.exp (-(n : ℝ) * thm1Const2) :=
      mul_le_mul_of_nonneg_left hexp_re reConst1_pos.le
    rw [thm1Const1_def]; linarith only [hABC, hexp_8, hre1_mul]
  refine hprob_le.trans (measureReal_mono (fun ω ⟨⟨hAω, hBω⟩, hCω⟩ βHat hmin ↦ ?_)
    (measure_ne_top P _))
  rw [hModel.response_eq ω] at hmin
  exact deterministic_oracle_ineq_proj (by omega) (X ω) Γ βStar (ε ω) hModel.posSemidef_cov hQs
    hQker hσ hδ.le hlam1_nn hlam2 hlam2_ub hLam1_lb S hBω (hCω.trans hLam1_lb) hAω
    hReg1 hReg2 hmu_pos hmin

/-- **Main Theorem (`\label{theorem:1}`, `theory.tex:5-23`, `eq:pred-error-main`,
`eq:est-error-main`).** -/
theorem IsGaussianDesignModel.probReal_gen_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n m p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε Y : Ω → EuclideanSpace ℝ (Fin n)}
    {βStar : EuclideanSpace ℝ (Fin p)} {covMat : Matrix (Fin p) (Fin p) ℝ}
    (Γ : Matrix (Fin m) (Fin p) ℝ) {σ : ℝ}
    (hModel : IsGaussianDesignModel P X ε Y βStar covMat σ)
    {δ lam1 lam2 : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) (hm : 2 ≤ m) (hmp : m ≤ p ^ 2) (hn : 10 ≤ n)
    (hlam1 : lam1 = 32 * σ * invScalingFactor Γ *
      Real.sqrt (gammaMax covMat * Real.log (p : ℝ) / (n : ℝ)))
    (hlam2 : 0 ≤ lam2) (hlam2_ub : 8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1)
    (S : Finset (Fin m))
    (hReg1 : 144 * gammaMax covMat * (Real.sqrt (kerDim Γ : ℝ) + δ) ^ 2 / (n : ℝ) +
      36 * lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 / σ ^ 2 ≤
        (1 / 2 : ℝ) * gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))
    (hReg2 : lam1 * EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) ≤
      σ ^ 2 / 18)
    (hmu_pos : 0 < gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) :
    1 - thm1Const1 * Real.exp (-(n : ℝ) * thm1Const2) - 2 / (m : ℝ) - Real.exp (-δ ^ 2 / 2) ≤
      P.real {ω | ∀ βHat : EuclideanSpace ℝ (Fin p),
        IsGENMinimizer (Y ω) (X ω) Γ lam1 lam2 βHat →
          ‖(CFC.sqrt covMat).toEuclideanLin (βHat - βStar)‖ ^ 2 ≤
            8192 * (σ ^ 2 * gammaMax covMat /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) *
              (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
              2048 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ))) +
              1024 * (lam1 *
                EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar))) ∧
          ‖βHat - βStar‖ ^ 2 ≤
            128 * (σ ^ 2 * gammaMax covMat /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)) ^ 2) *
              (((kerDim Γ : ℝ) + δ ^ 2) / (n : ℝ)) +
              32 * (lam1 ^ 2 * (S.card : ℝ) * (compatibilityFactor Γ S)⁻¹ ^ 2 /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)) ^ 2) +
              16 * (lam1 *
                EuclideanSpace.l1Norm (vecRestrictCompl S (Γ.toEuclideanLin βStar)) /
                gammaMin ((1 / 64 : ℝ) • covMat + lam2 • (Γᵀ * Γ)))} := by
  simpa only [rank_kerProj_eq_kerDim, projInvScalingFactor_kerProj] using
    hModel.probReal_gen_error_proj Γ hσ hδ hm hmp hn (isSymm_kerProj Γ) (kerProj_mul_self Γ)
      (one_sub_kerProj_mul_kerProj Γ) (by rw [projInvScalingFactor_kerProj, hlam1])
      hlam2 hlam2_ub S (by simpa only [rank_kerProj_eq_kerDim] using hReg1) hReg2 hmu_pos

/-- When `Γ β* ≠ 0 ∨ lam2 = 0` and `lam1 ≥ 0`, `lam2 ≤ lam1 / (8 ‖Γ β*‖_∞)` gives
`8 * lam2 * ‖Γ β*‖_∞ ≤ lam1`. -/
private lemma mul_linftyNorm_le_of_le_div {m p : ℕ} (Γ : Matrix (Fin m) (Fin p) ℝ)
    (βStar : EuclideanSpace ℝ (Fin p)) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1)
    (hnz : Γ.toEuclideanLin βStar ≠ 0 ∨ lam2 = 0)
    (hlam2_div : lam2 ≤ lam1 / (8 * linftyNorm (Γ.toEuclideanLin βStar))) :
    8 * lam2 * linftyNorm (Γ.toEuclideanLin βStar) ≤ lam1 := by
  rcases hnz with hne | rfl
  · have hpos : 0 < 8 * linftyNorm (Γ.toEuclideanLin βStar) :=
      mul_pos (by norm_num) (linftyNorm_eq_zero_iff.not.mpr hne |> fun h ↦
        lt_of_le_of_ne (linftyNorm_nonneg _) (Ne.symm h))
    exact ((le_div_iff₀ hpos).mp hlam2_div).trans_eq' (by ring)
  · simpa using hlam1

end Papers.arxiv_2211_00292
end
