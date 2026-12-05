module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v1), https://arxiv.org/abs/2211.10605v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10605.SystemModel
public import Papers.arxiv_2211_10605.ExtendedTarget
public import Papers.arxiv_2211_10605.ConvexDuality
public import Papers.arxiv_2211_10605.ExtendedTargetSolution

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Co-Located R-E Time-Switching and Power-Splitting Designs

This module formalizes Section V-C of Yilong Chen, Haocheng Hua, Jie Xu, and Derrick Wing Kwan Ng,
*"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing, Communication, and
Powering"* (`arXiv:2211.10605v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Section V-C1 (`\subsubsection{Time-switching design}`, inline TS Pareto equation): `tsRate`,
  `tsEnergy`, `tsAvgCov`, `IsFeasibleTS`, `tsParetoRate`, `tsRequiredPower`,
  `isFeasibleP2_tsAvgCov_of_isFeasibleTS`, `ts_multiantenna_diagonal_reduction`,
  `singleAntenna_ts_pareto_lower_bound`, `singleAntenna_ts_pareto_tightness`.
* Section V-C2 (`\subsubsection{Power-splitting design}`, inline PS Pareto equation): `psDelta`,
  `psBarDelta`, `psDeltaSqrt`, `psBarDeltaSqrt`, `psRate`, `psEnergy`, `IsFeasiblePS`,
  `isFeasiblePS_iff_isFeasibleP2`, `psParetoRate`, `psParetoEnergy`, `psRequiredPower`,
  `singleAntenna_ps_pareto_lower_bound`, `singleAntenna_ps_pareto_tightness`.
* Section V-C comparisons (lines 514–517, Figs. 4–5): `tsParetoRate_lt_psParetoRate`,
  `tendsto_tsParetoRate_zero_eq_psParetoRate`, `psPareto_eq_tsPareto_zero`,
  `psRate_le_separateRate`, `psEnergy_le_separateEnergy`,
  `singleAntenna_ps_strict_gap_to_separate`.

## Formalization notes

* Section V-C2, line 498 cites `"Proposition 4"` for tightness of the CRB and power constraints in
  single-antenna power splitting, whereas compiled Proposition 4 treats
  low-SNR `(P3)` in Section V-B. Tightness and the inline PS Pareto boundary hold directly for
  $M > 1$ via `singleAntenna_ps_pareto_lower_bound` and `singleAntenna_ps_pareto_tightness`.
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Matrix, Spectral, and Scalar Helpers -/

private theorem re_dotProduct_star_self_pos {M : ℕ} {g : Fin M → ℂ} (hg : g ≠ 0) :
    0 < RCLike.re (star g ⬝ᵥ g) := by
  have h0 : star g ⬝ᵥ g ≠ 0 := mt dotProduct_star_self_eq_zero.mp hg
  have hn := Complex.nonneg_iff.mp (dotProduct_star_self_nonneg g)
  exact lt_of_le_of_ne hn.1 (fun h ↦ h0 (Complex.ext h.symm hn.2.symm))

private theorem trace_vecMulVec_mul {M : ℕ} (u v : Fin M → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.vecMulVec u v * S).trace = v ⬝ᵥ (S *ᵥ u) := by
  simpa using trace_vecMulVec_star_mul (star u) v S

private theorem posSemidef_diagonal_ofReal {n : Type*} [DecidableEq n]
    {d : n → ℝ} (hd : ∀ i, 0 ≤ d i) : (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; exact fun i ↦ by simpa [Complex.le_def] using hd i

private theorem replicateRow_fin1_mul_mul_conjTranspose {M : ℕ} (v : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.replicateRow (Fin 1) v * S * (Matrix.replicateRow (Fin 1) v)ᴴ =
      Matrix.of (fun _ _ : Fin 1 ↦ v ⬝ᵥ (S *ᵥ star v)) := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem achievableRate_replicateRow_fin1 {M : ℕ} (σ_ID_sq : ℝ) (v : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate σ_ID_sq (Matrix.replicateRow (Fin 1) v) S =
      Real.logb 2 (1 + RCLike.re (v ⬝ᵥ (S *ᵥ star v)) / σ_ID_sq) := by
  rw [achievableRate_def, replicateRow_fin1_mul_mul_conjTranspose, Matrix.det_fin_one]
  simp [inv_mul_eq_div]

private theorem harvestedEnergy_replicateRow_fin1 {M : ℕ} (v : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy (Matrix.replicateRow (Fin 1) v) S = RCLike.re (v ⬝ᵥ (S *ᵥ star v)) := by
  rw [harvestedEnergy_def, replicateRow_fin1_mul_mul_conjTranspose]; simp [Matrix.trace]

private theorem replicateRow_fin1_conjTranspose_mul_self {M : ℕ} (g : Fin M → ℂ) :
    (Matrix.replicateRow (Fin 1) (star g))ᴴ * Matrix.replicateRow (Fin 1) (star g) =
      Matrix.vecMulVec g (star g) := by
  ext i j; simp [Matrix.mul_apply, Matrix.replicateRow_apply, vecMulVec_apply]

private theorem trace_cong_isometry {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {U : Matrix m n ℂ} (hUU : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_comm (U * A), ← Matrix.mul_assoc, hUU, Matrix.one_mul]

private theorem inv_conj_isometry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {U : Matrix m n ℂ} (hUU₁ : Uᴴ * U = 1)
    (hUU₂ : U * Uᴴ = 1) {A : Matrix n n ℂ} (hA : A.PosDef) :
    (U * A * Uᴴ)⁻¹ = U * A⁻¹ * Uᴴ := Matrix.inv_eq_left_inv <| by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  calc (U * A⁻¹ * Uᴴ) * (U * A * Uᴴ)
      = U * (A⁻¹ * (Uᴴ * U) * A) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hUU₁, Matrix.mul_one, Matrix.nonsing_inv_mul A hdet, Matrix.mul_one, hUU₂]

private theorem trace_inv_cong_fromCols {M r d : ℕ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1)
    (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0) (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1)
    {A : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℂ} (hA : A.PosDef) :
    RCLike.re (Matrix.fromCols V₁ V₀ * A * (Matrix.fromCols V₁ V₀)ᴴ)⁻¹.trace =
      RCLike.re A⁻¹.trace := by
  have hQ := fromCols_conjTranspose_mul_self h₁₁ h₀₀ h₁₀ h₀₁ hsum
  rw [inv_conj_isometry hQ.1 hQ.2 hA, trace_cong_isometry hQ.1]

private theorem singleAntenna_power_curve_mono {M : ℕ} (hM : 0 < M) {a c x₁ x₂ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx₁ : (M : ℝ) * a / c ≤ x₁) (hx : x₁ < x₂) :
    x₁ / a + ((M : ℝ) - 1) ^ 2 / (c - a / x₁) < x₂ / a + ((M : ℝ) - 1) ^ 2 / (c - a / x₂) := by
  have hMa : (0 : ℝ) < (M : ℝ) * a := mul_pos (Nat.cast_pos.mpr hM) ha
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le (div_pos hMa hc) hx₁
  have hx₂_pos : 0 < x₂ := hx₁_pos.trans hx
  have hcx₁ : (M : ℝ) * a ≤ c * x₁ := by
    simpa only [mul_comm x₁ c] using (div_le_iff₀ hc).mp hx₁
  have hcx₂ : (M : ℝ) * a < c * x₂ := lt_of_le_of_lt hcx₁ (mul_lt_mul_of_pos_left hx hc)
  have hden₁_ge : ((M : ℝ) - 1) * a ≤ c * x₁ - a := by linarith
  have hden₂_gt : ((M : ℝ) - 1) * a < c * x₂ - a := by linarith
  rcases Nat.eq_or_lt_of_le hM with rfl | hM1
  · simp only [Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero]
    exact div_lt_div_of_pos_right hx ha
  · have hM1_r : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hM1_pos : 0 < (M : ℝ) - 1 := by linarith
    have hden₁_pos : 0 < c * x₁ - a := lt_of_lt_of_le (mul_pos hM1_pos ha) hden₁_ge
    have hden₂_pos : 0 < c * x₂ - a := hden₁_pos.trans (by nlinarith)
    have h1 : c - a / x₁ = (c * x₁ - a) / x₁ := by field_simp [hx₁_pos.ne']
    have h2 : c - a / x₂ = (c * x₂ - a) / x₂ := by field_simp [hx₂_pos.ne']
    rw [h1, h2]
    have hdiff : (x₂ / a + ((M : ℝ) - 1) ^ 2 / ((c * x₂ - a) / x₂)) -
        (x₁ / a + ((M : ℝ) - 1) ^ 2 / ((c * x₁ - a) / x₁)) =
        (x₂ - x₁) * ((c * x₁ - a) * (c * x₂ - a) - ((M : ℝ) - 1) ^ 2 * a ^ 2) /
          (a * (c * x₁ - a) * (c * x₂ - a)) := by
      have hden_ne : a * (c * x₁ - a) * (c * x₂ - a) ≠ 0 := by positivity
      rw [div_div_eq_mul_div, div_div_eq_mul_div, eq_div_iff hden_ne, sub_mul, add_mul, add_mul]
      have h1' : x₂ / a * (a * (c * x₁ - a) * (c * x₂ - a)) =
          x₂ * (c * x₁ - a) * (c * x₂ - a) := by
        calc _ = x₂ / a * a * ((c * x₁ - a) * (c * x₂ - a)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ ha.ne']; ring
      have h2' : ((M : ℝ) - 1) ^ 2 * x₂ / (c * x₂ - a) * (a * (c * x₁ - a) * (c * x₂ - a)) =
          ((M : ℝ) - 1) ^ 2 * x₂ * a * (c * x₁ - a) := by
        calc _ = ((M : ℝ) - 1) ^ 2 * x₂ / (c * x₂ - a) * (c * x₂ - a) * (a * (c * x₁ - a)) := by
              ring
          _ = _ := by rw [div_mul_cancel₀ _ hden₂_pos.ne']; ring
      have h3' : x₁ / a * (a * (c * x₁ - a) * (c * x₂ - a)) =
          x₁ * (c * x₁ - a) * (c * x₂ - a) := by
        calc _ = x₁ / a * a * ((c * x₁ - a) * (c * x₂ - a)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ ha.ne']; ring
      have h4' : ((M : ℝ) - 1) ^ 2 * x₁ / (c * x₁ - a) * (a * (c * x₁ - a) * (c * x₂ - a)) =
          ((M : ℝ) - 1) ^ 2 * x₁ * a * (c * x₂ - a) := by
        calc _ = ((M : ℝ) - 1) ^ 2 * x₁ / (c * x₁ - a) * (c * x₁ - a) * (a * (c * x₂ - a)) := by
              ring
          _ = _ := by rw [div_mul_cancel₀ _ hden₁_pos.ne']; ring
      rw [h1', h2', h3', h4']; ring
    have hprod_gt : ((M : ℝ) - 1) ^ 2 * a ^ 2 < (c * x₁ - a) * (c * x₂ - a) := by
      calc ((M : ℝ) - 1) ^ 2 * a ^ 2
          = (((M : ℝ) - 1) * a) * (((M : ℝ) - 1) * a) := by ring
        _ < (c * x₁ - a) * (c * x₂ - a) :=
            mul_lt_mul' hden₁_ge hden₂_gt (mul_nonneg hM1_pos.le ha.le) hden₁_pos
    have hnum : 0 < (x₂ - x₁) * ((c * x₁ - a) * (c * x₂ - a) - ((M : ℝ) - 1) ^ 2 * a ^ 2) :=
      mul_pos (sub_pos.mpr hx) (sub_pos.mpr hprod_gt)
    have hden : 0 < a * (c * x₁ - a) * (c * x₂ - a) := by positivity
    linarith [div_pos hnum hden]

private theorem le_right_root_of_singleAntenna_power {M : ℕ} (hM : 0 < M) {a c P x x_star : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx_star : (M : ℝ) * a / c ≤ x_star)
    (hP_star : x_star / a + ((M : ℝ) - 1) ^ 2 / (c - a / x_star) = P)
    (hx_le : x / a + ((M : ℝ) - 1) ^ 2 / (c - a / x) ≤ P) : x ≤ x_star := by
  by_contra hlt; push Not at hlt
  have hmono := singleAntenna_power_curve_mono hM ha hc hx_star hlt
  linarith

private theorem exists_rank1_nullspace_decomp {M : ℕ} {g : Fin M → ℂ} (hg : g ≠ 0) :
    ∃ (d : ℕ) (_ : 1 + d = M) (V₁ : Matrix (Fin M) (Fin 1) ℂ)
      (V₀ : Matrix (Fin M) (Fin d) ℂ) (lam : Fin 1 → ℝ),
      (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
      V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧ Matrix.vecMulVec g (star g) =
        V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ := by
  let G : Matrix (Fin 1) (Fin M) ℂ := Matrix.replicateRow (Fin 1) (star g)
  obtain ⟨r, d, hrd, V₁, V₀, lam, hlam, hV₁₁, hV₀₀, hV₁₀, hV₀₁, hsum, hGG, _⟩ :=
    exists_matrix_nullspace_partition G
  have hGG' := replicateRow_fin1_conjTranspose_mul_self g
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exfalso; apply hg; ext i
      have h0 := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A i i) (hGG'.symm.trans hGG)
      simpa [vecMulVec_apply, Matrix.mul_apply] using h0
    · exact hpos
  have hr_eq : r = 1 := by
    by_contra hr_ne; have hr_gt : 1 < r := lt_of_le_of_ne hr_pos (Ne.symm hr_ne)
    have hGV : (G * V₁)ᴴ * (G * V₁) = Matrix.diagonal (fun j ↦ ((lam j) ^ 2 : ℂ)) := by
      calc (G * V₁)ᴴ * (G * V₁) = V₁ᴴ * (Gᴴ * G) * V₁ := by
            rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = (V₁ᴴ * V₁) * Matrix.diagonal (fun j ↦ ((lam j) ^ 2 : ℂ)) * (V₁ᴴ * V₁) := by
            rw [hGG]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j ↦ ((lam j) ^ 2 : ℂ)) := by
            rw [hV₁₁, Matrix.one_mul, Matrix.mul_one]
    have hne : ∀ j : Fin r, (G * V₁) 0 j ≠ 0 := fun j hj ↦ by
      have hjj := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ ↦ A j j) hGV
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
        Fin.default_eq_zero, Matrix.diagonal_apply_eq] at hjj
      change star ((G * V₁) 0 j) * (G * V₁) 0 j = (lam j : ℂ) ^ 2 at hjj
      rw [hj, star_zero, zero_mul] at hjj
      exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hlam j).ne') hjj.symm
    have h01 := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ ↦ A ⟨0, hr_pos⟩ ⟨1, hr_gt⟩) hGV
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_unique,
      Fin.default_eq_zero] at h01
    rw [Matrix.diagonal_apply_ne _ (by simp [Fin.ext_iff])] at h01
    exact (mul_eq_zero.mp h01).elim (fun h ↦ hne ⟨0, hr_pos⟩ (star_eq_zero.mp h)) (hne ⟨1, hr_gt⟩)
  subst hr_eq
  exact ⟨d, hrd, V₁, V₀, lam, hlam, hV₁₁, hV₀₀, hV₁₀, hV₀₁, hsum, hGG'.symm.trans hGG⟩

private theorem singleAntenna_power_lower_bound {M : ℕ} (_hM : 0 < M) {g : Fin M → ℂ}
    (hg : g ≠ 0) {Γ_S2 P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.PosDef) (hCRB : RCLike.re S⁻¹.trace ≤ Γ_S2) (hTr : RCLike.re S.trace ≤ P) :
    let g_norm_sq := RCLike.re (star g ⬝ᵥ g); let Γ := RCLike.re (star g ⬝ᵥ (S *ᵥ g))
    0 < g_norm_sq ∧ 0 < Γ ∧ (1 < M → 0 < Γ_S2 - g_norm_sq / Γ) ∧
      Γ / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / Γ) ≤ RCLike.re S.trace ∧
      Γ / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / Γ) ≤ P := by
  intro g_norm_sq Γ
  have hg_pos := re_dotProduct_star_self_pos hg; have hΓ_pos := hS.re_dotProduct_pos hg
  obtain ⟨d, hrd, V₁, V₀, lam, _, hV₁₁, hV₀₀, hV₁₀, hV₀₁, hsum, hgg⟩ :=
    exists_rank1_nullspace_decomp hg
  let Q := Matrix.fromCols V₁ V₀
  let S₁₁ := V₁ᴴ * S * V₁; let B := V₁ᴴ * S * V₀; let S₀₀ := V₀ᴴ * S * V₀
  let Mblk := Matrix.fromBlocks S₁₁ B Bᴴ S₀₀
  have hB_ct : Bᴴ = V₀ᴴ * S * V₁ := by
    dsimp [B]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hS.isHermitian.eq, Matrix.mul_assoc]
  have hS_decomp : S = Q * Mblk * Qᴴ := by
    dsimp [Q, Mblk]; rw [fromCols_mul_fromBlocks_mul_conjTranspose]; symm
    calc V₁ * S₁₁ * V₁ᴴ + V₁ * B * V₀ᴴ + V₀ * Bᴴ * V₁ᴴ + V₀ * S₀₀ * V₀ᴴ
        = (V₁ * V₁ᴴ + V₀ * V₀ᴴ) * S * (V₁ * V₁ᴴ + V₀ * V₀ᴴ) := by
          dsimp [S₁₁, B, S₀₀]; rw [hB_ct]; simp only [Matrix.add_mul, Matrix.mul_add,
            Matrix.mul_assoc]; abel
      _ = S := by rw [hsum, Matrix.one_mul, Matrix.mul_one]
  have hMblk_pd : Mblk.PosDef :=
    (posDef_cong_fromCols_iff hV₁₁ hV₀₀ hV₁₀ hV₀₁ hsum S₁₁ B S₀₀).mp (hS_decomp ▸ hS)
  have hS₁₁_pd : S₁₁.PosDef := posDef_fromBlocks_fst hMblk_pd
  have hS₀₀_pd : S₀₀.PosDef := posDef_fromBlocks_snd hMblk_pd
  have hlam0 : g_norm_sq = (lam 0) ^ 2 := by
    have htr := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ RCLike.re A.trace) hgg
    rw [trace_cong_isometry hV₁₁, Matrix.trace_diagonal, Fintype.sum_unique] at htr
    have htrL : (Matrix.vecMulVec g (star g)).trace = star g ⬝ᵥ g := by
      simp [Matrix.trace, dotProduct, vecMulVec_apply, mul_comm]
    rw [htrL] at htr; simpa [g_norm_sq, ← Complex.ofReal_pow] using htr
  have hΓ_eq : Γ = g_norm_sq * RCLike.re (S₁₁ 0 0) := by
    have htr : star g ⬝ᵥ (S *ᵥ g) = (Matrix.vecMulVec g (star g) * S).trace :=
      (trace_vecMulVec_mul g (star g) S).symm
    have hmul : (Matrix.vecMulVec g (star g) * S).trace =
        (Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * S₁₁).trace := by
      calc (Matrix.vecMulVec g (star g) * S).trace
          = (V₁ * (Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * (V₁ᴴ * S))).trace := by
            rw [hgg]; simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * (V₁ᴴ * S) * V₁).trace :=
            Matrix.trace_mul_comm _ _
        _ = (Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * S₁₁).trace := by
            simp only [S₁₁, Matrix.mul_assoc]
    dsimp only [Γ]; rw [htr, hmul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Fintype.sum_unique, Fin.default_eq_zero, ↓reduceIte, ← Complex.ofReal_pow, ← hlam0]
    change RCLike.re ((g_norm_sq : ℂ) * S₁₁ 0 0) = g_norm_sq * RCLike.re (S₁₁ 0 0)
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl
  have hS₁₁_eq : S₁₁ = Matrix.diagonal (fun _ : Fin 1 ↦ ((Γ / g_norm_sq : ℝ) : ℂ)) := by
    ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    have him : (S₁₁ 0 0).im = 0 := (Complex.pos_iff.mp hS₁₁_pd.diag_pos).2.symm
    apply Complex.ext
    · change RCLike.re (S₁₁ 0 0) = Γ / g_norm_sq; rw [hΓ_eq, mul_div_cancel_left₀ _ hg_pos.ne']
    · simp [him]
  have hS₁₁_tr : RCLike.re S₁₁.trace = Γ / g_norm_sq := by
    rw [hS₁₁_eq, Matrix.trace_diagonal]; simp
  have hS₁₁_inv_tr : RCLike.re S₁₁⁻¹.trace = g_norm_sq / Γ := by
    have hinv : S₁₁⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ ((g_norm_sq / Γ : ℝ) : ℂ)) :=
      Matrix.inv_eq_left_inv <| by
        rw [hS₁₁_eq, Matrix.diagonal_mul_diagonal]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
        exact_mod_cast (by
          rw [div_mul_div_comm, mul_comm Γ g_norm_sq]
          exact div_self (mul_ne_zero hg_pos.ne' hΓ_pos.ne') :
            (g_norm_sq / Γ) * (Γ / g_norm_sq) = 1)
    rw [hinv, Matrix.trace_diagonal]; simp
  have hStr : RCLike.re S.trace = Γ / g_norm_sq + RCLike.re S₀₀.trace := by
    rw [hS_decomp, trace_cong_fromCols hV₁₁ hV₀₀ hV₁₀ hV₀₁, map_add, hS₁₁_tr]
  have hSinv_le : g_norm_sq / Γ + RCLike.re S₀₀⁻¹.trace ≤ Γ_S2 := by
    have h1 := trace_inv_fromBlocks_diag_le S₁₁ B S₀₀ hMblk_pd
    rw [trace_inv_fromBlocks_diag hS₁₁_pd hS₀₀_pd, hS₁₁_inv_tr] at h1
    rw [hS_decomp, trace_inv_cong_fromCols hV₁₁ hV₀₀ hV₁₀ hV₀₁ hsum hMblk_pd] at hCRB
    exact h1.trans hCRB
  have hgap_of : 1 < M → 0 < Γ_S2 - g_norm_sq / Γ := fun hM1 ↦ by
    have hd_pos : 0 < d := by omega
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    have hinv_pos : 0 < RCLike.re S₀₀⁻¹.trace := (Complex.pos_iff.mp hS₀₀_pd.inv.trace_pos).1
    linarith
  have hbound_tr : Γ / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / Γ) ≤
      RCLike.re S.trace := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hM1 : M = 1 := by omega
      subst hM1
      have hS₀₀_tr : RCLike.re S₀₀.trace = 0 := by simp [Matrix.trace]
      simp only [Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, add_zero]
      linarith
    · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
      have hgap : 0 < Γ_S2 - g_norm_sq / Γ := hgap_of (by omega)
      have hdiv := div_re_trace_le_re_trace_inv hd_pos S₀₀ hS₀₀_pd
      have hS₀₀_tr_pos : 0 < RCLike.re S₀₀.trace := (Complex.pos_iff.mp hS₀₀_pd.trace_pos).1
      have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      have hsq : (d : ℝ) ^ 2 / RCLike.re S₀₀.trace ≤ Γ_S2 - g_norm_sq / Γ := by
        calc (d : ℝ) ^ 2 / RCLike.re S₀₀.trace
            = (d : ℝ) / (RCLike.re S₀₀.trace / (d : ℝ)) := by
              field_simp [hd_pos_r.ne', hS₀₀_tr_pos.ne']
          _ ≤ RCLike.re S₀₀⁻¹.trace := hdiv
          _ ≤ Γ_S2 - g_norm_sq / Γ := by linarith
      have hbound_d : (d : ℝ) ^ 2 / (Γ_S2 - g_norm_sq / Γ) ≤ RCLike.re S₀₀.trace :=
        (div_le_iff₀ hgap).mpr ((div_le_iff₀ hS₀₀_tr_pos).mp hsq |>.trans_eq (mul_comm _ _))
      have hd_eq : (d : ℝ) = (M : ℝ) - 1 := by
        have : (1 : ℝ) + (d : ℝ) = (M : ℝ) := by exact_mod_cast hrd
        linarith
      rw [← hd_eq]; linarith
  exact ⟨hg_pos, hΓ_pos, hgap_of, hbound_tr, hbound_tr.trans hTr⟩

private theorem singleAntenna_construct_cov {M : ℕ} (_hM : 0 < M) {g : Fin M → ℂ} (hg : g ≠ 0) :
    ∃ (d : ℕ) (_ : 1 + d = M) (proj orthProj : Matrix (Fin M) (Fin M) ℂ),
      (∀ (q p₀ : ℝ), 0 ≤ q → (0 < d → 0 ≤ p₀) →
        (((q / RCLike.re (star g ⬝ᵥ g) : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj).PosSemidef) ∧
      (∀ (q p₀ : ℝ), 0 < q → (0 < d → 0 < p₀) →
        (((q / RCLike.re (star g ⬝ᵥ g) : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj).PosDef) ∧
      (∀ (q p₀ : ℝ),
        RCLike.re (((q / RCLike.re (star g ⬝ᵥ g) : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj).trace =
          q / RCLike.re (star g ⬝ᵥ g) + (d : ℝ) * p₀) ∧
      (∀ (q p₀ : ℝ), 0 < q → (0 < d → 0 < p₀) →
        RCLike.re (((q / RCLike.re (star g ⬝ᵥ g) : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj)⁻¹.trace =
          RCLike.re (star g ⬝ᵥ g) / q + (d : ℝ) / p₀) ∧
      (∀ (q p₀ : ℝ),
        RCLike.re (star g ⬝ᵥ ((((q / RCLike.re (star g ⬝ᵥ g) : ℝ) : ℂ) • proj +
          (p₀ : ℂ) • orthProj) *ᵥ g)) = q) := by
  obtain ⟨d, hrd, V₁, V₀, lam, _, hV₁₁, hV₀₀, hV₁₀, hV₀₁, hsum, hgg⟩ :=
    exists_rank1_nullspace_decomp hg
  let g_norm_sq := RCLike.re (star g ⬝ᵥ g)
  have hg_pos : 0 < g_norm_sq := re_dotProduct_star_self_pos hg
  have hlam0 : g_norm_sq = (lam 0) ^ 2 := by
    have htr := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ RCLike.re A.trace) hgg
    rw [trace_cong_isometry hV₁₁, Matrix.trace_diagonal, Fintype.sum_unique] at htr
    have htrL : (Matrix.vecMulVec g (star g)).trace = star g ⬝ᵥ g := by
      simp [Matrix.trace, dotProduct, vecMulVec_apply, mul_comm]
    rw [htrL] at htr; simpa [g_norm_sq, ← Complex.ofReal_pow] using htr
  let proj := V₁ * V₁ᴴ; let orthProj := V₀ * V₀ᴴ
  have hrec : ∀ a b : ℝ, (a : ℂ) • proj + (b : ℂ) • orthProj =
      reconstructP2Cov V₁ V₀ (Matrix.diagonal (fun _ : Fin 1 ↦ (a : ℂ))) b := fun a b ↦ by
    rw [reconstructP2Cov_def, ← Matrix.smul_one_eq_diagonal (a : ℂ), Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
  refine ⟨d, hrd, proj, orthProj, ?_, ?_, ?_, ?_, ?_⟩
  · intro q p₀ hq hp₀
    have ha_psd : (((q / g_norm_sq : ℝ) : ℂ) • proj).PosSemidef := by
      change ((q / g_norm_sq) • proj).PosSemidef
      rw [show proj = V₁ * (1 : Matrix (Fin 1) (Fin 1) ℂ) * V₁ᴴ by simp [proj]]
      exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same V₁).smul (div_nonneg hq hg_pos.le)
    have hb_psd : ((p₀ : ℂ) • orthProj).PosSemidef := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have h0 : orthProj = 0 := by ext i j; simp [orthProj]
        rw [h0, smul_zero]; exact Matrix.PosSemidef.zero
      · change (p₀ • orthProj).PosSemidef
        rw [show orthProj = V₀ * (1 : Matrix (Fin d) (Fin d) ℂ) * V₀ᴴ by simp [orthProj]]
        exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same V₀).smul (hp₀ hd_pos)
    exact ha_psd.add hb_psd
  · intro q p₀ hq hp₀
    have ha_pd : (Matrix.diagonal (fun _ : Fin 1 ↦ ((q / g_norm_sq : ℝ) : ℂ))).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun _ ↦ by simpa [Complex.pos_iff] using div_pos hq hg_pos
    rw [hrec, posDef_reconstructP2Cov_iff hV₁₁ hV₀₀ hV₁₀ hV₀₁ hsum]
    exact ⟨ha_pd, hp₀⟩
  · intro q p₀
    rw [hrec, trace_reconstructP2Cov hV₁₁ hV₀₀ hV₁₀ hV₀₁, Matrix.trace_diagonal, Fintype.sum_unique]
    simp
  · intro q p₀ hq hp₀
    have ha_pd : (Matrix.diagonal (fun _ : Fin 1 ↦ ((q / g_norm_sq : ℝ) : ℂ))).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun _ ↦ by simpa [Complex.pos_iff] using div_pos hq hg_pos
    have ha_inv : (Matrix.diagonal (fun _ : Fin 1 ↦ ((q / g_norm_sq : ℝ) : ℂ)))⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 ↦ ((g_norm_sq / q : ℝ) : ℂ)) :=
      Matrix.inv_eq_left_inv <| by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
        exact_mod_cast (by
          rw [div_mul_div_comm, mul_comm q g_norm_sq]
          exact div_self (mul_ne_zero hg_pos.ne' hq.ne') :
            (g_norm_sq / q) * (q / g_norm_sq) = 1)
    rw [hrec, trace_inv_reconstructP2Cov hV₁₁ hV₀₀ hV₁₀ hV₀₁ hsum ha_pd hp₀, ha_inv,
      Matrix.trace_diagonal, Fintype.sum_unique]
    simp [g_norm_sq]
  · intro q p₀
    have htr : star g ⬝ᵥ ((((q / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj) *ᵥ g) =
        (Matrix.vecMulVec g (star g) * (((q / g_norm_sq : ℝ) : ℂ) • proj +
          (p₀ : ℂ) • orthProj)).trace := (trace_vecMulVec_mul g (star g) _).symm
    have hV₁_gg : Matrix.vecMulVec g (star g) * proj = Matrix.vecMulVec g (star g) := by
      rw [hgg]; dsimp [proj]
      calc V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ * (V₁ * V₁ᴴ)
          = V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * (V₁ᴴ * V₁) * V₁ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ := by
            rw [hV₁₁, Matrix.mul_one]
    have hV₀_gg : Matrix.vecMulVec g (star g) * orthProj = 0 := by
      rw [hgg]; dsimp [orthProj]
      calc V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ * (V₀ * V₀ᴴ)
          = V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * (V₁ᴴ * V₀) * V₀ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hV₁₀, Matrix.mul_zero, Matrix.zero_mul]
    rw [htr, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hV₁_gg, hV₀_gg, smul_zero, add_zero,
      Matrix.trace_smul, smul_eq_mul]
    have htr_gg : (Matrix.vecMulVec g (star g)).trace = star g ⬝ᵥ g := by
      simp [Matrix.trace, dotProduct, vecMulVec_apply, mul_comm]
    have hgg_im : (star g ⬝ᵥ g).im = 0 :=
      (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg g)).2.symm
    have hgg_eq : star g ⬝ᵥ g = (g_norm_sq : ℂ) := Complex.ext rfl hgg_im
    rw [htr_gg, hgg_eq, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re,
      div_mul_cancel₀ q hg_pos.ne']

/-! ### Section V-C1: Co-located R-E Setup with Time-Switching -/

/-- Time-switching communication rate $(1 - \tau) R(\boldsymbol{S}_1)$. -/
noncomputable def tsRate (τ σ_ID_sq : ℝ) {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S₁ : Matrix (Fin M) (Fin M) ℂ) : ℝ := (1 - τ) * achievableRate σ_ID_sq G S₁
theorem tsRate_def (τ σ_ID_sq : ℝ) {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S₁ : Matrix (Fin M) (Fin M) ℂ) :
    tsRate τ σ_ID_sq G S₁ = (1 - τ) * achievableRate σ_ID_sq G S₁ := by rfl
@[simp, grind =] theorem tsRate_apply (τ σ_ID_sq : ℝ) {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S₁ : Matrix (Fin M) (Fin M) ℂ) :
    tsRate τ σ_ID_sq G S₁ = (1 - τ) * achievableRate σ_ID_sq G S₁ := by rfl

/-- Time-switching harvested energy $\tau E(\boldsymbol{S}_2)$. -/
noncomputable def tsEnergy (τ : ℝ) {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S₂ : Matrix (Fin M) (Fin M) ℂ) : ℝ := τ * harvestedEnergy G S₂
theorem tsEnergy_def (τ : ℝ) {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S₂ : Matrix (Fin M) (Fin M) ℂ) : tsEnergy τ G S₂ = τ * harvestedEnergy G S₂ := by rfl
@[simp, grind =] theorem tsEnergy_apply (τ : ℝ) {M N : ℕ} (G : Matrix (Fin N) (Fin M) ℂ)
    (S₂ : Matrix (Fin M) (Fin M) ℂ) : tsEnergy τ G S₂ = τ * harvestedEnergy G S₂ := by rfl

/-- Time-switching average transmit covariance $(1 - \tau)\boldsymbol{S}_1 +
\tau\boldsymbol{S}_2$. -/
noncomputable def tsAvgCov {M : ℕ} (τ : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin M) (Fin M) ℂ := (1 - τ) • S₁ + τ • S₂
theorem tsAvgCov_def {M : ℕ} (τ : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    tsAvgCov τ S₁ S₂ = (1 - τ) • S₁ + τ • S₂ := by rfl
@[simp, grind =] theorem tsAvgCov_apply {M : ℕ} (τ : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ)
    (i j : Fin M) :
    tsAvgCov τ S₁ S₂ i j = ((1 - τ : ℝ) : ℂ) * S₁ i j + (τ : ℂ) * S₂ i j := by
  simp only [tsAvgCov_def, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

/-- Feasibility predicate for the co-located R-E time-switching problem in Section V-C1. -/
def IsFeasibleTS {M N : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (τ : ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S₁.PosSemidef ∧ S₂.PosSemidef ∧ (tsAvgCov τ S₁ S₂).PosDef ∧ Γ_EH ≤ tsEnergy τ G S₂ ∧
  extendedTargetCRB N_S σ_S_sq L (tsAvgCov τ S₁ S₂) ≤ Γ_S ∧ RCLike.re (tsAvgCov τ S₁ S₂).trace ≤ P
theorem isFeasibleTS_def {M N : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (τ : ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleTS N_S σ_S_sq L τ G Γ_EH Γ_S P S₁ S₂ ↔
      S₁.PosSemidef ∧ S₂.PosSemidef ∧ (tsAvgCov τ S₁ S₂).PosDef ∧ Γ_EH ≤ tsEnergy τ G S₂ ∧
      extendedTargetCRB N_S σ_S_sq L (tsAvgCov τ S₁ S₂) ≤ Γ_S ∧
      RCLike.re (tsAvgCov τ S₁ S₂).trace ≤ P := by exact Iff.rfl
@[simp, grind =] theorem isFeasibleTS_iff {M N : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (τ : ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleTS N_S σ_S_sq L τ G Γ_EH Γ_S P S₁ S₂ ↔
      S₁.PosSemidef ∧ S₂.PosSemidef ∧ (tsAvgCov τ S₁ S₂).PosDef ∧ Γ_EH ≤ tsEnergy τ G S₂ ∧
      extendedTargetCRB N_S σ_S_sq L (tsAvgCov τ S₁ S₂) ≤ Γ_S ∧
      RCLike.re (tsAvgCov τ S₁ S₂).trace ≤ P := by exact Iff.rfl

/-- Single-antenna TS Pareto rate
$(1 - \tau)\log_2\big(1 + \frac{\Gamma_1}{(1 - \tau)\sigma_{\mathrm{ID}}^2}\big)$
(Section V-C1 inline TS Pareto equation). -/
noncomputable def tsParetoRate (τ σ_ID_sq Γ₁ : ℝ) : ℝ :=
  (1 - τ) * Real.logb 2 (1 + Γ₁ / ((1 - τ) * σ_ID_sq))
theorem tsParetoRate_def (τ σ_ID_sq Γ₁ : ℝ) :
    tsParetoRate τ σ_ID_sq Γ₁ = (1 - τ) * Real.logb 2 (1 + Γ₁ / ((1 - τ) * σ_ID_sq)) := by rfl
@[simp, grind =] theorem tsParetoRate_apply (τ σ_ID_sq Γ₁ : ℝ) :
    tsParetoRate τ σ_ID_sq Γ₁ = (1 - τ) * Real.logb 2 (1 + Γ₁ / ((1 - τ) * σ_ID_sq)) := by rfl

/-- Single-antenna TS minimum required transmit power (Section V-C1 inline TS Pareto eq.). -/
noncomputable def tsRequiredPower (M : ℕ) (g_norm_sq Γ_S2 Γ₁ Γ₂ : ℝ) : ℝ :=
  (Γ₁ + Γ₂) / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / (Γ₁ + Γ₂))
theorem tsRequiredPower_def (M : ℕ) (g_norm_sq Γ_S2 Γ₁ Γ₂ : ℝ) :
    tsRequiredPower M g_norm_sq Γ_S2 Γ₁ Γ₂ =
      (Γ₁ + Γ₂) / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / (Γ₁ + Γ₂)) := by rfl
@[simp, grind =] theorem tsRequiredPower_apply (M : ℕ) (g_norm_sq Γ_S2 Γ₁ Γ₂ : ℝ) :
    tsRequiredPower M g_norm_sq Γ_S2 Γ₁ Γ₂ =
      (Γ₁ + Γ₂) / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / (Γ₁ + Γ₂)) := by rfl

/-- Any TS-feasible `(S₁, S₂)` induces a `(P2)`-feasible average covariance `tsAvgCov τ S₁ S₂`
whose separate rate is at least the TS rate. -/
theorem isFeasibleP2_tsAvgCov_of_isFeasibleTS {M N N_S L : ℕ} {σ_S_sq σ_ID_sq τ : ℝ}
    {G : Matrix (Fin N) (Fin M) ℂ} {Γ_EH Γ_S P : ℝ} {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hσ : 0 < σ_ID_sq)
    (hFeas : IsFeasibleTS N_S σ_S_sq L τ G Γ_EH Γ_S P S₁ S₂) :
    IsFeasibleP2 N_S σ_S_sq L G Γ_EH Γ_S P (tsAvgCov τ S₁ S₂) ∧
      tsRate τ σ_ID_sq G S₁ ≤ achievableRate σ_ID_sq G (tsAvgCov τ S₁ S₂) := by
  rcases hFeas with ⟨hS₁, hS₂, hAvg, hEH, hCRB, hTr⟩
  have hE_avg : harvestedEnergy G (tsAvgCov τ S₁ S₂) =
      (1 - τ) * harvestedEnergy G S₁ + τ * harvestedEnergy G S₂ := by
    simp only [harvestedEnergy_def, tsAvgCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
  have h1 := mul_nonneg (sub_nonneg.mpr hτ₁) (harvestedEnergy_nonneg G hS₁)
  have hconc := (concaveOn_achievableRate hσ G).2 hS₁ hS₂ (sub_nonneg.mpr hτ₁) hτ₀ (by ring)
  have hR₂ := mul_nonneg hτ₀ (achievableRate_nonneg G hS₂ hσ)
  rw [tsEnergy_def] at hEH
  refine ⟨⟨hAvg, by linarith, hCRB, hTr⟩, ?_⟩
  rw [tsRate_def, tsAvgCov_def]; rw [smul_eq_mul, smul_eq_mul] at hconc; linarith

private theorem hadamard_diag_rate_le {M N r d : ℕ} {σ_ID_sq : ℝ}
    {G : Matrix (Fin N) (Fin M) ℂ} {U : Matrix (Fin N) (Fin r) ℂ}
    {V : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ} {σ : Fin r → ℝ}
    (hσ : 0 < σ_ID_sq) (hUU : Uᴴ * U = 1) (hVV : Vᴴ * V = 1) (hVV₀ : Vᴴ * V₀ = 0)
    (hG_svd : G = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) (p₀ : ℝ) :
    let p : Fin r → ℝ := fun k ↦ RCLike.re ((Vᴴ * S * V) k k)
    let S' := V * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Vᴴ + (p₀ : ℂ) • (V₀ * V₀ᴴ)
    achievableRate σ_ID_sq G S ≤ achievableRate σ_ID_sq G S' := by
  intro p S'
  let A := Vᴴ * S * V
  have hA_psd : A.PosSemidef := by
    simpa [Matrix.conjTranspose_conjTranspose] using hS.mul_mul_conjTranspose_same Vᴴ
  have hG_conj : ∀ X : Matrix (Fin M) (Fin M) ℂ,
      G * X * Gᴴ = U * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * (Vᴴ * X * V) *
        Matrix.diagonal (fun k ↦ (σ k : ℂ))) * Uᴴ := fun X ↦ by
    have hDct : (Matrix.diagonal (fun k ↦ (σ k : ℂ)))ᴴ = Matrix.diagonal (fun k ↦ (σ k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
    conv_lhs => rw [hG_svd]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDct, Matrix.mul_assoc]
  have hV_S' : Vᴴ * S' * V = Matrix.diagonal (fun k ↦ (p k : ℂ)) := by
    dsimp only [S']
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : Vᴴ * (V * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Vᴴ) * V =
        Matrix.diagonal (fun k ↦ (p k : ℂ)) := by
      calc Vᴴ * (V * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal (fun k ↦ (p k : ℂ)) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k ↦ (p k : ℂ)) := by rw [hVV, Matrix.one_mul, Matrix.mul_one]
    have h2 : Vᴴ * ((p₀ : ℂ) • (V₀ * V₀ᴴ)) * V = 0 := by
      simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hVV₀, Matrix.zero_mul, smul_zero]
    rw [h1, h2, add_zero]
  let D_s : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal (fun k ↦ ((σ k / Real.sqrt σ_ID_sq : ℝ) : ℂ))
  have hDs_herm : D_sᴴ = D_s := by
    ext i j; by_cases hij : i = j <;> simp [D_s, hij, Ne.symm]
  have hDs_sq : D_s * D_s = ((1 / σ_ID_sq : ℝ) : ℂ) •
      (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Matrix.diagonal (fun k ↦ (σ k : ℂ))) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
      rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hσ.le]; push_cast; ring
    · simp [hij]
  have hdet_red : ∀ X : Matrix (Fin M) (Fin M) ℂ,
      (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (G * X * Gᴴ)).det =
        (1 + D_s * (Vᴴ * X * V) * D_s).det := fun X ↦ by
    rw [hG_conj X]
    have h1 : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (U * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
        (Vᴴ * X * V) * Matrix.diagonal (fun k ↦ (σ k : ℂ))) * Uᴴ)).det =
        (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * (Vᴴ * X * V) *
          Matrix.diagonal (fun k ↦ (σ k : ℂ)))).det := by
      calc (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (U * (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
            (Vᴴ * X * V) * Matrix.diagonal (fun k ↦ (σ k : ℂ))) * Uᴴ)).det
          = (1 + (U * (((1 / σ_ID_sq : ℝ) : ℂ) • (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
              (Vᴴ * X * V) * Matrix.diagonal (fun k ↦ (σ k : ℂ))))) * Uᴴ).det := by
            simp only [Matrix.mul_smul, Matrix.smul_mul]
        _ = (1 + Uᴴ * (U * (((1 / σ_ID_sq : ℝ) : ℂ) • (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
              (Vᴴ * X * V) * Matrix.diagonal (fun k ↦ (σ k : ℂ)))))).det :=
            Matrix.det_one_add_mul_comm _ _
        _ = (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * (Vᴴ * X * V) *
              Matrix.diagonal (fun k ↦ (σ k : ℂ)))).det := by
            rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have h2 : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
          (Vᴴ * X * V) * Matrix.diagonal (fun k ↦ (σ k : ℂ)))).det =
        (1 + D_s * (Vᴴ * X * V) * D_s).det := by
      calc (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (Matrix.diagonal (fun k ↦ (σ k : ℂ)) *
            (Vᴴ * X * V) * Matrix.diagonal (fun k ↦ (σ k : ℂ)))).det
          = (1 + (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * (Vᴴ * X * V)) *
              (((1 / σ_ID_sq : ℝ) : ℂ) • Matrix.diagonal (fun k ↦ (σ k : ℂ)))).det := by
            simp only [Matrix.mul_smul]
        _ = (1 + (((1 / σ_ID_sq : ℝ) : ℂ) • Matrix.diagonal (fun k ↦ (σ k : ℂ))) *
              (Matrix.diagonal (fun k ↦ (σ k : ℂ)) * (Vᴴ * X * V))).det :=
            Matrix.det_one_add_mul_comm _ _
        _ = (1 + (D_s * (Vᴴ * X * V)) * D_s).det := by
            rw [← Matrix.mul_assoc, Matrix.smul_mul, ← hDs_sq, Matrix.mul_assoc D_s D_s,
              Matrix.det_one_add_mul_comm D_s (D_s * (Vᴴ * X * V)), ← Matrix.mul_assoc]
    rw [h1, h2]
  have hM1_pd : (1 + D_s * A * D_s).PosDef := by
    have hpsd : (D_s * A * D_s).PosSemidef := by
      simpa only [hDs_herm] using hA_psd.mul_mul_conjTranspose_same D_s
    exact Matrix.PosDef.one.add_posSemidef hpsd
  have hdet_pos : 0 < RCLike.re (1 + D_s * A * D_s).det := (Complex.pos_iff.mp hM1_pd.det_pos).1
  have hhad : RCLike.re (1 + D_s * A * D_s).det ≤
      RCLike.re (1 + D_s * (Vᴴ * S' * V) * D_s).det := by
    have hmat : 1 + D_s * (Vᴴ * S' * V) * D_s =
        Matrix.diagonal (fun k ↦ (((1 + ((σ k) ^ 2 / σ_ID_sq) * p k) : ℝ) : ℂ)) := by
      rw [hV_S']; dsimp [D_s]; rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        rw [mul_right_comm, ← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt hσ.le]
        push_cast; ring
      · simp [hij]
    have hdet' : RCLike.re (1 + D_s * (Vᴴ * S' * V) * D_s).det =
        ∏ k : Fin r, (1 + ((σ k) ^ 2 / σ_ID_sq) * p k) := by
      rw [hmat, Matrix.det_diagonal]
      simp only [RCLike.re_to_complex, ← Complex.ofReal_prod, Complex.ofReal_re]
    have hdiag_eq : ∀ k : Fin r, RCLike.re ((1 + D_s * A * D_s) k k) =
        1 + ((σ k) ^ 2 / σ_ID_sq) * p k := fun k ↦ by
      have hentry : (1 + D_s * A * D_s) k k =
          1 + (((σ k) ^ 2 / σ_ID_sq : ℝ) : ℂ) * A k k := by
        rw [Matrix.add_apply, Matrix.one_apply_eq]
        dsimp only [D_s]
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← Complex.ofReal_mul,
          div_mul_div_comm, Real.mul_self_sqrt hσ.le, ← sq]
      rw [hentry]
      change RCLike.re (1 + (((σ k) ^ 2 / σ_ID_sq : ℝ) : ℂ) * A k k) = _
      rw [map_add, RCLike.one_re, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      rfl
    rw [hdet']; simpa only [hdiag_eq] using hM1_pd.posSemidef.re_det_le_prod_re_diag
  rw [achievableRate_def, achievableRate_def, hdet_red S, hdet_red S']
  exact Real.logb_le_logb_of_le one_lt_two hdet_pos hhad

private theorem block_diag_iso_reduction {M r d : ℕ}
    {V : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (hVV : Vᴴ * V = 1) (hV₀₀ : V₀ᴴ * V₀ = 1) (hVV₀ : Vᴴ * V₀ = 0) (hV₀V : V₀ᴴ * V = 0)
    (hsum : V * Vᴴ + V₀ * V₀ᴴ = 1) {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosDef) :
    let p : Fin r → ℝ := fun k ↦ RCLike.re ((Vᴴ * A * V) k k)
    let p₀ : ℝ := if d = 0 then 0 else RCLike.re (V₀ᴴ * A * V₀).trace / (d : ℝ)
    let A' := V * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Vᴴ + (p₀ : ℂ) • (V₀ * V₀ᴴ)
    A'.PosDef ∧ RCLike.re A'⁻¹.trace ≤ RCLike.re A⁻¹.trace ∧
      RCLike.re A'.trace = RCLike.re A.trace := by
  intro p p₀ A'
  let M₁₁ := Vᴴ * A * V; let B := Vᴴ * A * V₀; let M₀₀ := V₀ᴴ * A * V₀
  have hA_eq := reconstructP2BlockCov_projections hsum hA.isHermitian
  let Mblk := Matrix.fromBlocks M₁₁ B Bᴴ M₀₀
  have hMblk_pd : Mblk.PosDef := (posDef_cong_fromCols_iff hVV hV₀₀ hVV₀ hV₀V hsum M₁₁ B M₀₀).mp
    (by rw [← reconstructP2BlockCov_def, hA_eq]; exact hA)
  have hM₁₁_pd : M₁₁.PosDef := posDef_fromBlocks_fst hMblk_pd
  have hM₀₀_pd : M₀₀.PosDef := posDef_fromBlocks_snd hMblk_pd
  let D := Matrix.diagonal (fun k ↦ (p k : ℂ))
  have hD_pd : D.PosDef := posDef_diagonal_re_diag hM₁₁_pd
  have hM₀₀_tr : RCLike.re M₀₀.trace = (d : ℝ) * p₀ := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp [Matrix.trace]
    · have hd0 : d ≠ 0 := hd_pos.ne'
      simp only [p₀, hd0, ↓reduceIte]
      exact (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd0)).symm
  have hp0_pos : 0 < d → 0 < p₀ := fun hd_pos ↦ by
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
    have htr_pos : 0 < RCLike.re M₀₀.trace := (Complex.pos_iff.mp hM₀₀_pd.trace_pos).1
    rw [hM₀₀_tr] at htr_pos; exact pos_of_mul_pos_right htr_pos (Nat.cast_nonneg d)
  have hA'_eq : A' = reconstructP2Cov V V₀ D p₀ := (reconstructP2Cov_def V V₀ D p₀).symm
  have hA'_pd : A'.PosDef := by
    rw [hA'_eq]
    exact (posDef_reconstructP2Cov_iff hVV hV₀₀ hVV₀ hV₀V hsum D p₀).mpr ⟨hD_pd, hp0_pos⟩
  have hTr_eq : RCLike.re A'.trace = RCLike.re A.trace := by
    rw [hA'_eq, trace_reconstructP2Cov hVV hV₀₀ hVV₀ hV₀V D p₀, ← hM₀₀_tr]
    have hD_tr : RCLike.re D.trace = RCLike.re M₁₁.trace := by simp [D, p, M₁₁, Matrix.trace]
    rw [hD_tr, ← map_add, ← trace_cong_fromCols hVV hV₀₀ hVV₀ hV₀V M₁₁ B Bᴴ M₀₀,
      ← reconstructP2BlockCov_def, hA_eq]
  have hInv_le : RCLike.re A'⁻¹.trace ≤ RCLike.re A⁻¹.trace := by
    rw [hA'_eq, trace_inv_reconstructP2Cov hVV hV₀₀ hVV₀ hV₀V hsum hD_pd hp0_pos]
    have hD_inv : D⁻¹ = Matrix.diagonal (fun k ↦ (((p k)⁻¹ : ℝ) : ℂ)) :=
      Matrix.inv_eq_left_inv <| by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
          exact_mod_cast inv_mul_cancel₀ (diag_re_pos_of_posDef hM₁₁_pd i).ne'
        · simp [hij]
    have h1 : RCLike.re D⁻¹.trace ≤ RCLike.re M₁₁⁻¹.trace := by
      rw [hD_inv, Matrix.trace_diagonal]
      simp only [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
      exact trace_inv_diagonal_le_trace_inv M₁₁ hM₁₁_pd
    have h2 : (d : ℝ) / p₀ ≤ RCLike.re M₀₀⁻¹.trace := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with hd0 | hd_pos
      · subst hd0; simp [Matrix.trace]
      · have hdiv := div_re_trace_le_re_trace_inv hd_pos M₀₀ hM₀₀_pd
        rwa [hM₀₀_tr, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd_pos.ne')] at hdiv
    have h3 := trace_inv_fromBlocks_diag_le M₁₁ B M₀₀ hMblk_pd
    rw [trace_inv_fromBlocks_diag hM₁₁_pd hM₀₀_pd] at h3
    have hA_inv : RCLike.re Mblk⁻¹.trace = RCLike.re A⁻¹.trace := by
      conv_rhs => rw [← hA_eq, reconstructP2BlockCov_def]
      exact (trace_inv_cong_fromCols hVV hV₀₀ hVV₀ hV₀V hsum hMblk_pd).symm
    linarith
  exact ⟨hA'_pd, hInv_le, hTr_eq⟩

/-- **Multi-antenna TS diagonalization reduction (Section V-C1)**: for general channel `G`, the
fixed thin SVD `G = U diag(σ) Vᴴ` (with `r = rank(G)`, `σ > 0`, `Gᴴ G = V diag(σ²) Vᴴ`, and
nullspace isometry `V₀`) diagonalizes any TS-feasible `(S₁, S₂)` in `[V, V₀]` with isotropic
nullspace blocks while preserving TS feasibility, energy, and trace and not decreasing TS rate. -/
theorem ts_multiantenna_diagonal_reduction {M N N_S L : ℕ} {σ_S_sq σ_ID_sq τ : ℝ}
    {G : Matrix (Fin N) (Fin M) ℂ} {Γ_EH Γ_S P : ℝ}
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hσ_S : 0 ≤ σ_S_sq) (hσ_ID : 0 < σ_ID_sq) :
    ∃ (r d : ℕ) (_ : r + d = M) (U : Matrix (Fin N) (Fin r) ℂ)
      (V : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ) (σ : Fin r → ℝ),
      G.rank = r ∧ (∀ k, 0 < σ k) ∧
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ V₀ᴴ * V₀ = 1 ∧ Vᴴ * V₀ = 0 ∧ V₀ᴴ * V = 0 ∧
      V * Vᴴ + V₀ * V₀ᴴ = 1 ∧
      G = U * Matrix.diagonal (fun k ↦ (σ k : ℂ)) * Vᴴ ∧
      Gᴴ * G = V * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : ℂ)) * Vᴴ ∧
      G * V₀ = 0 ∧
      ∀ {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ},
        IsFeasibleTS N_S σ_S_sq L τ G Γ_EH Γ_S P S₁ S₂ →
        ∃ (p₁ p₂ : Fin r → ℝ) (p₁₀ p₂₀ : ℝ),
          (∀ k, 0 ≤ p₁ k) ∧ (∀ k, 0 ≤ p₂ k) ∧ 0 ≤ p₁₀ ∧ 0 ≤ p₂₀ ∧
          let S₁' := V * Matrix.diagonal (fun k ↦ (p₁ k : ℂ)) * Vᴴ + (p₁₀ : ℂ) • (V₀ * V₀ᴴ)
          let S₂' := V * Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) * Vᴴ + (p₂₀ : ℂ) • (V₀ * V₀ᴴ)
          IsFeasibleTS N_S σ_S_sq L τ G Γ_EH Γ_S P S₁' S₂' ∧
          0 ≤ tsRate τ σ_ID_sq G S₁' ∧ 0 ≤ tsEnergy τ G S₂' ∧
          tsRate τ σ_ID_sq G S₁ ≤ tsRate τ σ_ID_sq G S₁' ∧
          tsEnergy τ G S₂ = tsEnergy τ G S₂' ∧
          RCLike.re (tsAvgCov τ S₁' S₂').trace = RCLike.re (tsAvgCov τ S₁ S₂).trace := by
  obtain ⟨r, d, hrd, U, V, V₀, σ, hσ, hUU, hVV, hV₀₀, hVV₀, hV₀V, hsum, hG_svd, hGV₀⟩ :=
    exists_matrix_thin_svd G
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ (σ k : ℂ))
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  have hG_svd' : G = U * D * Vᴴ := hG_svd
  have hGG : Gᴴ * G = V * Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : ℂ)) * Vᴴ := by
    conv_lhs => rw [hG_svd']
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul, ← Matrix.mul_assoc D D]
    dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]; simp only [← sq, ← Matrix.mul_assoc]
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.ofReal_ne_zero.mpr (hσ k).ne'
  have hG_rank : G.rank = r := by
    refine le_antisymm ?_ ?_
    · rw [hG_svd]; exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
    · have hUGV : Uᴴ * G * V = D := by
        rw [hG_svd']; simp only [Matrix.mul_assoc, hVV, Matrix.mul_one]
        rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
      calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
        _ = D.rank := (Matrix.rank_of_det_ne_zero hD_det).symm
        _ = ((Uᴴ * G) * V).rank := by rw [hUGV]
        _ ≤ (Uᴴ * G).rank := Matrix.rank_mul_le_left _ _
        _ ≤ G.rank := Matrix.rank_mul_le_right _ _
  refine ⟨r, d, hrd, U, V, V₀, σ, hG_rank, hσ, hUU, hVV, hV₀₀, hVV₀, hV₀V, hsum, hG_svd, hGG,
    hGV₀, fun {S₁ S₂} hFeas ↦ ?_⟩
  rcases hFeas with ⟨hS₁, hS₂, hAvg, hEH, hCRB, hTr⟩
  let A₁ := Vᴴ * S₁ * V; let B₁ := V₀ᴴ * S₁ * V₀
  let A₂ := Vᴴ * S₂ * V; let B₂ := V₀ᴴ * S₂ * V₀
  have hpsd_blk : ∀ {S : Matrix (Fin M) (Fin M) ℂ} {k} (W : Matrix (Fin M) (Fin k) ℂ),
      S.PosSemidef → (Wᴴ * S * W).PosSemidef := fun W hS ↦ by
    simpa [Matrix.conjTranspose_conjTranspose] using hS.mul_mul_conjTranspose_same Wᴴ
  have hA₁_psd := hpsd_blk V hS₁; have hB₁_psd := hpsd_blk V₀ hS₁
  have hA₂_psd := hpsd_blk V hS₂; have hB₂_psd := hpsd_blk V₀ hS₂
  let p₁ : Fin r → ℝ := fun k ↦ RCLike.re (A₁ k k)
  let p₂ : Fin r → ℝ := fun k ↦ RCLike.re (A₂ k k)
  let p₁₀ : ℝ := if d = 0 then 0 else RCLike.re B₁.trace / (d : ℝ)
  let p₂₀ : ℝ := if d = 0 then 0 else RCLike.re B₂.trace / (d : ℝ)
  have hp₁ : ∀ k, 0 ≤ p₁ k := fun k ↦ (Complex.le_def.mp (hA₁_psd.diag_nonneg (i := k))).1
  have hp₂ : ∀ k, 0 ≤ p₂ k := fun k ↦ (Complex.le_def.mp (hA₂_psd.diag_nonneg (i := k))).1
  have hp₀_nn : ∀ {B : Matrix (Fin d) (Fin d) ℂ}, B.PosSemidef →
      0 ≤ if d = 0 then 0 else RCLike.re B.trace / (d : ℝ) := fun hB ↦ by
    by_cases hd : d = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte]
      exact div_nonneg (RCLike.nonneg_iff.mp hB.trace_nonneg).1 (Nat.cast_nonneg d)
  have hp₁₀ : 0 ≤ p₁₀ := hp₀_nn hB₁_psd
  have hp₂₀ : 0 ≤ p₂₀ := hp₀_nn hB₂_psd
  let S₁' := V * Matrix.diagonal (fun k ↦ (p₁ k : ℂ)) * Vᴴ + (p₁₀ : ℂ) • (V₀ * V₀ᴴ)
  let S₂' := V * Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) * Vᴴ + (p₂₀ : ℂ) • (V₀ * V₀ᴴ)
  have hpsd_rec : ∀ {p : Fin r → ℝ} {p₀ : ℝ}, (∀ k, 0 ≤ p k) → 0 ≤ p₀ →
      (V * Matrix.diagonal (fun k ↦ (p k : ℂ)) * Vᴴ + (p₀ : ℂ) • (V₀ * V₀ᴴ)).PosSemidef :=
    fun {_} {p₀} hp hp₀ ↦ ((posSemidef_diagonal_ofReal hp).mul_mul_conjTranspose_same V).add <| by
      change (p₀ • (V₀ * V₀ᴴ)).PosSemidef
      rw [show V₀ * V₀ᴴ = V₀ * (1 : Matrix (Fin d) (Fin d) ℂ) * V₀ᴴ by simp]
      exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same V₀).smul hp₀
  have hS₁'_psd : S₁'.PosSemidef := hpsd_rec hp₁ hp₁₀
  have hS₂'_psd : S₂'.PosSemidef := hpsd_rec hp₂ hp₂₀
  let D_avg := Matrix.diagonal (fun k ↦ (RCLike.re ((Vᴴ * tsAvgCov τ S₁ S₂ * V) k k) : ℂ))
  let p₀_avg : ℝ := if d = 0 then 0 else RCLike.re (V₀ᴴ * tsAvgCov τ S₁ S₂ * V₀).trace / (d : ℝ)
  have hAvg_eq : tsAvgCov τ S₁' S₂' = V * D_avg * Vᴴ + (p₀_avg : ℂ) • (V₀ * V₀ᴴ) := by
    have hp_lin : ∀ k : Fin r, (1 - τ) * p₁ k + τ * p₂ k =
        RCLike.re ((Vᴴ * tsAvgCov τ S₁ S₂ * V) k k) := fun k ↦ by
      simp [tsAvgCov_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        A₁, A₂, p₁, p₂]
    have hp₀_lin : (1 - τ) * p₁₀ + τ * p₂₀ = p₀_avg := by
      by_cases hd : d = 0
      · simp [hd, p₁₀, p₂₀, p₀_avg]
      · simp only [hd, ↓reduceIte, p₁₀, p₂₀, p₀_avg, tsAvgCov_def, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, map_add,
          RCLike.smul_re]
        dsimp [B₁, B₂]; ring
    dsimp only [S₁', S₂']; rw [tsAvgCov_def]
    have hdiag : (1 - τ) • Matrix.diagonal (fun k ↦ (p₁ k : ℂ)) +
        τ • Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) = D_avg := by
      ext i j; by_cases hij : i = j
      · subst hij; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
          D_avg, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add, hp_lin]
      · simp [D_avg, hij]
    have hpart1 : (1 - τ) • (V * Matrix.diagonal (fun k ↦ (p₁ k : ℂ)) * Vᴴ) +
        τ • (V * Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) * Vᴴ) = V * D_avg * Vᴴ := by
      rw [← hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hpart2 : (1 - τ) • ((p₁₀ : ℂ) • (V₀ * V₀ᴴ)) + τ • ((p₂₀ : ℂ) • (V₀ * V₀ᴴ)) =
        (p₀_avg : ℂ) • (V₀ * V₀ᴴ) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul, ← hp₀_lin]
      push_cast; ring
    rw [smul_add, smul_add, add_add_add_comm, hpart1, hpart2]
  have hred := block_diag_iso_reduction hVV hV₀₀ hVV₀ hV₀V hsum hAvg
  dsimp only at hred
  rw [← hAvg_eq] at hred
  have hCRB' : extendedTargetCRB N_S σ_S_sq L (tsAvgCov τ S₁' S₂') ≤ Γ_S := by
    have hc : 0 ≤ σ_S_sq * (N_S : ℝ) / (L : ℝ) :=
      div_nonneg (mul_nonneg hσ_S (Nat.cast_nonneg N_S)) (Nat.cast_nonneg L)
    rw [extendedTargetCRB_def] at hCRB ⊢
    exact (mul_le_mul_of_nonneg_left hred.2.1 hc).trans hCRB
  have hE_eq : tsEnergy τ G S₂ = tsEnergy τ G S₂' := by
    let D2 : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal (fun k ↦ ((σ k) ^ 2 : ℂ))
    have htr_G : ∀ X : Matrix (Fin M) (Fin M) ℂ,
        (G * X * Gᴴ).trace = (D2 * (Vᴴ * X * V)).trace := fun X ↦ by
      rw [Matrix.trace_mul_comm (G * X), ← Matrix.mul_assoc, hGG]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm V]
      simp only [Matrix.mul_assoc]; rfl
    have hV_S₂' : Vᴴ * S₂' * V = Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) := by
      dsimp only [S₂']; rw [Matrix.mul_add, Matrix.add_mul]
      have h1 : Vᴴ * (V * Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) * Vᴴ) * V =
          Matrix.diagonal (fun k ↦ (p₂ k : ℂ)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Vᴴ V, hVV, Matrix.one_mul, Matrix.mul_one]
      have h2 : Vᴴ * ((p₂₀ : ℂ) • (V₀ * V₀ᴴ)) * V = 0 := by
        simp only [Matrix.mul_smul, ← Matrix.mul_assoc, hVV₀, Matrix.zero_mul, smul_zero]
      rw [h1, h2, add_zero]
    have htr2 : (G * S₂ * Gᴴ).trace = (G * S₂' * Gᴴ).trace := by
      rw [htr_G S₂, htr_G S₂', hV_S₂']
      simp only [Matrix.trace, Matrix.diag_apply, D2, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h_eq : (Vᴴ * S₂ * V) k k = (p₂ k : ℂ) :=
        Complex.ext rfl (Complex.le_def.mp (hA₂_psd.diag_nonneg (i := k))).2.symm
      rw [h_eq]
    simp only [tsEnergy_def, harvestedEnergy_def, htr2]
  have hR_le : tsRate τ σ_ID_sq G S₁ ≤ tsRate τ σ_ID_sq G S₁' := by
    rw [tsRate_def, tsRate_def]
    exact mul_le_mul_of_nonneg_left
      (hadamard_diag_rate_le hσ_ID hUU hVV hVV₀ hG_svd hS₁ p₁₀) (sub_nonneg.mpr hτ₁)
  exact ⟨p₁, p₂, p₁₀, p₂₀, hp₁, hp₂, hp₁₀, hp₂₀,
    ⟨hS₁'_psd, hS₂'_psd, hred.1, by linarith [hE_eq], hCRB', by linarith [hred.2.2]⟩,
    mul_nonneg (sub_nonneg.mpr hτ₁) (achievableRate_nonneg G hS₁'_psd hσ_ID),
    mul_nonneg hτ₀ (harvestedEnergy_nonneg G hS₂'_psd), hR_le, hE_eq, hred.2.2⟩

/-- **Single-antenna TS Pareto lower bound (Section V-C1, inline Pareto)**: for any TS-feasible
`(S₁, S₂)` on a single-antenna co-located receiver `gᴴ`, letting `Γ₁ = (1 - τ) Re(gᴴ S₁ g)` and
`Γ₂ = τ Re(gᴴ S₂ g)`, the achieved rate equals `tsParetoRate τ σ_ID_sq Γ₁`, the power constraint
requires `tsRequiredPower M ‖g‖² Γ_S2 Γ₁ Γ₂ ≤ P`, and any right-branch boundary point
`Γ₁_star` with `tsRequiredPower = P` upper-bounds both `Γ₁` and the TS rate. -/
theorem singleAntenna_ts_pareto_lower_bound {M N_S L : ℕ} {σ_S_sq σ_ID_sq τ Γ_EH Γ_S P : ℝ}
    {g : Fin M → ℂ} {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    (hM : 0 < M) (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq) (hL : 0 < L)
    (hτ₀ : 0 ≤ τ) (hτ₁ : τ < 1) (hg : g ≠ 0)
    (hFeas : IsFeasibleTS N_S σ_S_sq L τ (Matrix.replicateRow (Fin 1) (star g))
      Γ_EH Γ_S P S₁ S₂) :
    let G := Matrix.replicateRow (Fin 1) (star g)
    let g_norm_sq := RCLike.re (star g ⬝ᵥ g)
    let Γ_S2_val := Γ_S2 N_S σ_S_sq L Γ_S
    let Γ₁ := (1 - τ) * RCLike.re (star g ⬝ᵥ (S₁ *ᵥ g))
    let Γ₂ := τ * RCLike.re (star g ⬝ᵥ (S₂ *ᵥ g))
    0 < g_norm_sq ∧ 0 ≤ Γ₁ ∧ 0 ≤ Γ₂ ∧ 0 < Γ₁ + Γ₂ ∧
      tsRate τ σ_ID_sq G S₁ = tsParetoRate τ σ_ID_sq Γ₁ ∧
      tsEnergy τ G S₂ = Γ₂ ∧ Γ_EH ≤ Γ₂ ∧
      (1 < M → 0 < Γ_S2_val - g_norm_sq / (Γ₁ + Γ₂)) ∧
      tsRequiredPower M g_norm_sq Γ_S2_val Γ₁ Γ₂ ≤ RCLike.re (tsAvgCov τ S₁ S₂).trace ∧
      tsRequiredPower M g_norm_sq Γ_S2_val Γ₁ Γ₂ ≤ P ∧
      ∀ Γ₁_star : ℝ, (M : ℝ) * g_norm_sq / Γ_S2_val ≤ Γ₁_star + Γ₂ →
        tsRequiredPower M g_norm_sq Γ_S2_val Γ₁_star Γ₂ = P →
        Γ₁ ≤ Γ₁_star ∧ tsRate τ σ_ID_sq G S₁ ≤ tsParetoRate τ σ_ID_sq Γ₁_star := by
  intro G g_norm_sq Γ_S2_val Γ₁ Γ₂
  rcases hFeas with ⟨hS₁, hS₂, hAvg, hEH, hCRB, hTr⟩
  have hCRB' : RCLike.re (tsAvgCov τ S₁ S₂)⁻¹.trace ≤ Γ_S2_val :=
    (extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S _ hNS hσ_S hL).mp hCRB
  have hlb := singleAntenna_power_lower_bound hM hg hAvg hCRB' hTr
  have havg_quad : RCLike.re (star g ⬝ᵥ (tsAvgCov τ S₁ S₂ *ᵥ g)) = Γ₁ + Γ₂ := by
    simp only [tsAvgCov_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, Complex.real_smul, map_add, RCLike.re_to_complex, Complex.re_ofReal_mul]
    rfl
  rw [havg_quad] at hlb
  have hΓ₁ : 0 ≤ Γ₁ := mul_nonneg (sub_nonneg.mpr hτ₁.le) (RCLike.nonneg_iff.mp
    (hS₁.dotProduct_mulVec_nonneg g)).1
  have hΓ₂ : 0 ≤ Γ₂ := mul_nonneg hτ₀ (RCLike.nonneg_iff.mp (hS₂.dotProduct_mulVec_nonneg g)).1
  have hR_eq : tsRate τ σ_ID_sq G S₁ = tsParetoRate τ σ_ID_sq Γ₁ := by
    rw [tsRate_def, tsParetoRate_def, achievableRate_replicateRow_fin1, star_star]
    have hτ_ne : 1 - τ ≠ 0 := (sub_pos.mpr hτ₁).ne'
    dsimp only [Γ₁]; congr 2; rw [mul_div_mul_left _ _ hτ_ne]
  have hE_eq : tsEnergy τ G S₂ = Γ₂ := by
    rw [tsEnergy_def, harvestedEnergy_replicateRow_fin1]; simp [star_star, Γ₂]
  have hΓ_S2_pos : 0 < Γ_S2_val := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    exact lt_of_lt_of_le (Complex.pos_iff.mp hAvg.inv.trace_pos).1 hCRB'
  refine ⟨hlb.1, hΓ₁, hΓ₂, hlb.2.1, hR_eq, hE_eq, by linarith [tsEnergy_def, hE_eq],
    hlb.2.2.1, hlb.2.2.2.1, hlb.2.2.2.2, fun Γ₁_star hstar_min hstar_eq ↦ ?_⟩
  rw [tsRequiredPower_def] at hstar_eq
  have hsum_le : Γ₁ + Γ₂ ≤ Γ₁_star + Γ₂ :=
    le_right_root_of_singleAntenna_power hM hlb.1 hΓ_S2_pos hstar_min hstar_eq
      (by rw [← tsRequiredPower_def]; exact hlb.2.2.2.2)
  have hΓ_le : Γ₁ ≤ Γ₁_star := by linarith
  refine ⟨hΓ_le, ?_⟩
  rw [hR_eq, tsParetoRate_def, tsParetoRate_def]
  have hpos1 : 0 < 1 + Γ₁ / ((1 - τ) * σ_ID_sq) := by
    have := mul_pos (sub_pos.mpr hτ₁) hσ_ID; positivity
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hpos1
    (add_le_add le_rfl (div_le_div_of_nonneg_right hΓ_le
      (mul_pos (sub_pos.mpr hτ₁) hσ_ID).le))) (sub_nonneg.mpr hτ₁.le)

/-- **Single-antenna TS Pareto tightness (Section V-C1, inline Pareto)**: for any `(Γ₁, Γ₂)`
meeting the energy, CRB, and power thresholds, rank-two/isotropic-nullspace `(S₁, S₂)` are
TS-feasible and attain `tsParetoRate`, `tsEnergy = Γ₂`, `tsRequiredPower`, and CRB tightness. -/
theorem singleAntenna_ts_pareto_tightness {M N_S L : ℕ} {σ_S_sq σ_ID_sq τ Γ_EH Γ_S P Γ₁ Γ₂ : ℝ}
    {g : Fin M → ℂ} (hM : 0 < M) (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hL : 0 < L) (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hg : g ≠ 0)
    (hΓ₁ : 0 ≤ Γ₁) (hΓ₂ : 0 ≤ Γ₂) (hsum_pos : 0 < Γ₁ + Γ₂) (hEH : Γ_EH ≤ Γ₂)
    (hCRB : (1 < M → RCLike.re (star g ⬝ᵥ g) / (Γ₁ + Γ₂) < Γ_S2 N_S σ_S_sq L Γ_S) ∧
      (M = 1 → RCLike.re (star g ⬝ᵥ g) / (Γ₁ + Γ₂) ≤ Γ_S2 N_S σ_S_sq L Γ_S))
    (hP : tsRequiredPower M (RCLike.re (star g ⬝ᵥ g)) (Γ_S2 N_S σ_S_sq L Γ_S) Γ₁ Γ₂ ≤ P) :
    let G := Matrix.replicateRow (Fin 1) (star g)
    let g_norm_sq := RCLike.re (star g ⬝ᵥ g)
    let Γ_S2_val := Γ_S2 N_S σ_S_sq L Γ_S
    ∃ S₁ S₂ : Matrix (Fin M) (Fin M) ℂ,
      IsFeasibleTS N_S σ_S_sq L τ G Γ_EH Γ_S P S₁ S₂ ∧
      0 ≤ tsParetoRate τ σ_ID_sq Γ₁ ∧
      tsRate τ σ_ID_sq G S₁ = tsParetoRate τ σ_ID_sq Γ₁ ∧
      tsEnergy τ G S₂ = Γ₂ ∧
      RCLike.re (tsAvgCov τ S₁ S₂).trace = tsRequiredPower M g_norm_sq Γ_S2_val Γ₁ Γ₂ ∧
      (1 < M → extendedTargetCRB N_S σ_S_sq L (tsAvgCov τ S₁ S₂) =
        σ_S_sq * (N_S : ℝ) * Γ_S2_val / (L : ℝ)) := by
  intro G g_norm_sq Γ_S2_val
  obtain ⟨d, hrd, proj, orthProj, hpsd, hpd, htr, hinv_tr, hquad⟩ :=
    singleAntenna_construct_cov hM hg
  let p₀ : ℝ := ((M : ℝ) - 1) / (Γ_S2_val - g_norm_sq / (Γ₁ + Γ₂))
  have hp₀_pos : 0 < d → 0 < p₀ := fun hd_pos ↦ by
    have hM1 : 1 < M := by omega
    have hM1_r : (0 : ℝ) < (M : ℝ) - 1 := by
      linarith [show (1 : ℝ) < (M : ℝ) from by exact_mod_cast hM1]
    exact div_pos hM1_r (sub_pos.mpr (hCRB.1 hM1))
  have hp₀_nonneg : 0 < d → 0 ≤ p₀ := fun hd_pos ↦ (hp₀_pos hd_pos).le
  let q₁ := Γ₁ / (1 - τ); let q₂ := Γ₂ / τ
  let S₁ := ((q₁ / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj
  let S₂ := ((q₂ / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj
  have hS₁_psd : S₁.PosSemidef := hpsd q₁ p₀ (div_nonneg hΓ₁ (sub_nonneg.mpr hτ₁.le)) hp₀_nonneg
  have hS₂_psd : S₂.PosSemidef := hpsd q₂ p₀ (div_nonneg hΓ₂ hτ₀.le) hp₀_nonneg
  have hAvg_eq : tsAvgCov τ S₁ S₂ =
      (((Γ₁ + Γ₂) / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj := by
    have hq_mix : (1 - τ) * (q₁ / g_norm_sq) + τ * (q₂ / g_norm_sq) = (Γ₁ + Γ₂) / g_norm_sq := by
      dsimp [q₁, q₂]; field_simp [(sub_pos.mpr hτ₁).ne', hτ₀.ne']
    have hp₀_mix : (1 - τ) * p₀ + τ * p₀ = p₀ := by ring
    have hqC : ((1 - τ : ℝ) : ℂ) * ((q₁ / g_norm_sq : ℝ) : ℂ) +
        (τ : ℂ) * ((q₂ / g_norm_sq : ℝ) : ℂ) = (((Γ₁ + Γ₂) / g_norm_sq : ℝ) : ℂ) := by
      exact_mod_cast hq_mix
    have hpC : ((1 - τ : ℝ) : ℂ) * (p₀ : ℂ) + (τ : ℂ) * (p₀ : ℂ) = (p₀ : ℂ) := by
      exact_mod_cast hp₀_mix
    ext i j
    dsimp only [S₁, S₂]
    simp only [tsAvgCov_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc ((1 - τ : ℝ) : ℂ) * (((q₁ / g_norm_sq : ℝ) : ℂ) * proj i j + (p₀ : ℂ) * orthProj i j) +
          (τ : ℂ) * (((q₂ / g_norm_sq : ℝ) : ℂ) * proj i j + (p₀ : ℂ) * orthProj i j)
        = (((1 - τ : ℝ) : ℂ) * ((q₁ / g_norm_sq : ℝ) : ℂ) +
            (τ : ℂ) * ((q₂ / g_norm_sq : ℝ) : ℂ)) * proj i j +
          (((1 - τ : ℝ) : ℂ) * (p₀ : ℂ) + (τ : ℂ) * (p₀ : ℂ)) * orthProj i j := by ring
      _ = (((Γ₁ + Γ₂) / g_norm_sq : ℝ) : ℂ) * proj i j + (p₀ : ℂ) * orthProj i j := by
          rw [hqC, hpC]
  have hAvg_pd : (tsAvgCov τ S₁ S₂).PosDef := by
    rw [hAvg_eq]; exact hpd (Γ₁ + Γ₂) p₀ hsum_pos hp₀_pos
  have hd_eq : (d : ℝ) = (M : ℝ) - 1 := by
    have : (1 : ℝ) + (d : ℝ) = (M : ℝ) := by exact_mod_cast hrd
    linarith
  have hTr_eq : RCLike.re (tsAvgCov τ S₁ S₂).trace =
      tsRequiredPower M g_norm_sq Γ_S2_val Γ₁ Γ₂ := by
    dsimp only [g_norm_sq]
    rw [hAvg_eq, htr, tsRequiredPower_def, hd_eq]
    rcases Nat.eq_or_lt_of_le hM with rfl | hM1
    · simp
    · dsimp [p₀, g_norm_sq]; rw [mul_div_assoc', ← sq]
  have hCRB_eq_of : 1 < M → RCLike.re (tsAvgCov τ S₁ S₂)⁻¹.trace = Γ_S2_val := fun hM1 ↦ by
    have hd_pos : 0 < d := by omega
    have hM1_r : (0 : ℝ) < (M : ℝ) - 1 := by
      linarith [show (1 : ℝ) < (M : ℝ) from by exact_mod_cast hM1]
    have hm1_ne : (M : ℝ) - 1 ≠ 0 := hM1_r.ne'
    have hgap_ne : Γ_S2_val - g_norm_sq / (Γ₁ + Γ₂) ≠ 0 := (sub_pos.mpr (hCRB.1 hM1)).ne'
    rw [hAvg_eq, hinv_tr (Γ₁ + Γ₂) p₀ hsum_pos hp₀_pos, hd_eq]
    dsimp only [p₀, g_norm_sq]; field_simp [hm1_ne, hgap_ne]; ring
  have hCRB_le : extendedTargetCRB N_S σ_S_sq L (tsAvgCov τ S₁ S₂) ≤ Γ_S := by
    rw [extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S _ hNS hσ_S hL]
    rcases Nat.eq_or_lt_of_le hM with rfl | hM1
    · have hd0 : d = 0 := by omega
      subst hd0; rw [hAvg_eq, hinv_tr (Γ₁ + Γ₂) p₀ hsum_pos hp₀_pos]
      simpa using hCRB.2 rfl
    · exact (hCRB_eq_of hM1).le
  have hR_nonneg : 0 ≤ tsParetoRate τ σ_ID_sq Γ₁ := by
    rw [tsParetoRate_def]
    refine mul_nonneg (sub_nonneg.mpr hτ₁.le) (Real.logb_nonneg one_lt_two ?_)
    have := mul_pos (sub_pos.mpr hτ₁) hσ_ID
    exact le_add_of_nonneg_right (div_nonneg hΓ₁ this.le)
  have hR_eq : tsRate τ σ_ID_sq G S₁ = tsParetoRate τ σ_ID_sq Γ₁ := by
    rw [tsRate_def, tsParetoRate_def, achievableRate_replicateRow_fin1, star_star, hquad q₁ p₀]
    dsimp [q₁]; rw [div_div]
  have hE_eq : tsEnergy τ G S₂ = Γ₂ := by
    rw [tsEnergy_def, harvestedEnergy_replicateRow_fin1, star_star, hquad q₂ p₀]
    dsimp [q₂]; exact mul_div_cancel₀ Γ₂ hτ₀.ne'
  refine ⟨S₁, S₂, ⟨hS₁_psd, hS₂_psd, hAvg_pd, by linarith, hCRB_le, by linarith⟩, hR_nonneg,
    hR_eq, hE_eq, hTr_eq, fun hM1 ↦ ?_⟩
  rw [extendedTargetCRB_def, hCRB_eq_of hM1]; ring

/-! ### Section V-C2: Co-located R-E Setup with Power-Splitting -/

/-- Power-splitting diagonal EH allocation matrix $\boldsymbol{\Delta} =
\mathrm{diag}(\rho_1, \dots, \rho_N)$. -/
noncomputable def psDelta {N : ℕ} (ρ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (ρ n : ℂ))
theorem psDelta_def {N : ℕ} (ρ : Fin N → ℝ) :
    psDelta ρ = Matrix.diagonal (fun n ↦ (ρ n : ℂ)) := by rfl
@[simp, grind =] theorem psDelta_apply {N : ℕ} (ρ : Fin N → ℝ) (i j : Fin N) :
    psDelta ρ i j = if i = j then (ρ i : ℂ) else 0 := by simp [psDelta, Matrix.diagonal_apply]

/-- Power-splitting diagonal ID allocation matrix $\boldsymbol{\bar{\Delta}} =
\boldsymbol{I}_N - \boldsymbol{\Delta}$. -/
noncomputable def psBarDelta {N : ℕ} (ρ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  1 - psDelta ρ
theorem psBarDelta_def {N : ℕ} (ρ : Fin N → ℝ) : psBarDelta ρ = 1 - psDelta ρ := by rfl
@[simp, grind =] theorem psBarDelta_apply {N : ℕ} (ρ : Fin N → ℝ) (i j : Fin N) :
    psBarDelta ρ i j = if i = j then ((1 - ρ i : ℝ) : ℂ) else 0 := by
  by_cases hij : i = j <;> simp [psBarDelta, psDelta, hij]

/-- Square-root EH power-splitting matrix $\boldsymbol{\Delta}^{1/2} =
\mathrm{diag}(\sqrt{\rho_1}, \dots, \sqrt{\rho_N})$. -/
noncomputable def psDeltaSqrt {N : ℕ} (ρ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ ((Real.sqrt (ρ n) : ℝ) : ℂ))
theorem psDeltaSqrt_def {N : ℕ} (ρ : Fin N → ℝ) :
    psDeltaSqrt ρ = Matrix.diagonal (fun n ↦ ((Real.sqrt (ρ n) : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem psDeltaSqrt_apply {N : ℕ} (ρ : Fin N → ℝ) (i j : Fin N) :
    psDeltaSqrt ρ i j = if i = j then ((Real.sqrt (ρ i) : ℝ) : ℂ) else 0 := by
  simp [psDeltaSqrt, Matrix.diagonal_apply]

/-- Square-root ID power-splitting matrix $\boldsymbol{\bar{\Delta}}^{1/2} =
\mathrm{diag}(\sqrt{1 - \rho_1}, \dots, \sqrt{1 - \rho_N})$. -/
noncomputable def psBarDeltaSqrt {N : ℕ} (ρ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ ((Real.sqrt (1 - ρ n) : ℝ) : ℂ))
theorem psBarDeltaSqrt_def {N : ℕ} (ρ : Fin N → ℝ) :
    psBarDeltaSqrt ρ = Matrix.diagonal (fun n ↦ ((Real.sqrt (1 - ρ n) : ℝ) : ℂ)) := by rfl
@[simp, grind =] theorem psBarDeltaSqrt_apply {N : ℕ} (ρ : Fin N → ℝ) (i j : Fin N) :
    psBarDeltaSqrt ρ i j = if i = j then ((Real.sqrt (1 - ρ i) : ℝ) : ℂ) else 0 := by
  simp [psBarDeltaSqrt, Matrix.diagonal_apply]

/-- Power-splitting communication rate
$\log_2 \det\big(\boldsymbol{I}_N + \frac{1}{\sigma_{\mathrm{ID}}^2}
\boldsymbol{\bar{\Delta}}^{1/2}\boldsymbol{G}\boldsymbol{S}\boldsymbol{G}^H
\boldsymbol{\bar{\Delta}}^{1/2}\big)$. -/
noncomputable def psRate {M N : ℕ} (ρ : Fin N → ℝ) (σ_ID_sq : ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  achievableRate σ_ID_sq (psBarDeltaSqrt ρ * G) S
theorem psRate_def {M N : ℕ} (ρ : Fin N → ℝ) (σ_ID_sq : ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    psRate ρ σ_ID_sq G S = achievableRate σ_ID_sq (psBarDeltaSqrt ρ * G) S := by rfl
@[simp, grind =] theorem psRate_apply {M N : ℕ} (ρ : Fin N → ℝ) (σ_ID_sq : ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    psRate ρ σ_ID_sq G S = achievableRate σ_ID_sq (psBarDeltaSqrt ρ * G) S := by rfl

/-- Power-splitting harvested energy $\mathrm{tr}(\boldsymbol{\Delta}^{1/2}\boldsymbol{G}
\boldsymbol{S}\boldsymbol{G}^H\boldsymbol{\Delta}^{1/2})$. -/
noncomputable def psEnergy {M N : ℕ} (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  harvestedEnergy (psDeltaSqrt ρ * G) S
theorem psEnergy_def {M N : ℕ} (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    psEnergy ρ G S = harvestedEnergy (psDeltaSqrt ρ * G) S := by rfl
@[simp, grind =] theorem psEnergy_apply {M N : ℕ} (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    psEnergy ρ G S = harvestedEnergy (psDeltaSqrt ρ * G) S := by rfl

/-- Feasibility predicate for the co-located R-E power-splitting problem in Section V-C2. -/
def IsFeasiblePS {M N : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosDef ∧ Γ_EH ≤ psEnergy ρ G S ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧ RCLike.re S.trace ≤ P
theorem isFeasiblePS_def {M N : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasiblePS N_S σ_S_sq L ρ G Γ_EH Γ_S P S ↔
      S.PosDef ∧ Γ_EH ≤ psEnergy ρ G S ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧
      RCLike.re S.trace ≤ P := by exact Iff.rfl
@[simp, grind =] theorem isFeasiblePS_iff {M N : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasiblePS N_S σ_S_sq L ρ G Γ_EH Γ_S P S ↔
      S.PosDef ∧ Γ_EH ≤ psEnergy ρ G S ∧ extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ∧
      RCLike.re S.trace ≤ P := by exact Iff.rfl

/-- Equivalence of the multi-antenna power-splitting problem with problem $(\mathrm{P}2)$ under
effective EH channel $\boldsymbol{\Delta}^{1/2}\boldsymbol{G}$ (Section V-C2). -/
theorem isFeasiblePS_iff_isFeasibleP2 {M N N_S L : ℕ} (σ_S_sq : ℝ) (ρ : Fin N → ℝ)
    (G : Matrix (Fin N) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasiblePS N_S σ_S_sq L ρ G Γ_EH Γ_S P S ↔
      IsFeasibleP2 N_S σ_S_sq L (psDeltaSqrt ρ * G) Γ_EH Γ_S P S := by exact Iff.rfl

/-- Single-antenna PS Pareto rate $\log_2\big(1 + \frac{(1 - \rho_1)\Gamma}
{\sigma_{\mathrm{ID}}^2}\big)$ (Section V-C2 inline PS Pareto eq.). -/
noncomputable def psParetoRate (ρ₁ σ_ID_sq Γ : ℝ) : ℝ :=
  Real.logb 2 (1 + (1 - ρ₁) * Γ / σ_ID_sq)
theorem psParetoRate_def (ρ₁ σ_ID_sq Γ : ℝ) :
    psParetoRate ρ₁ σ_ID_sq Γ = Real.logb 2 (1 + (1 - ρ₁) * Γ / σ_ID_sq) := by rfl
@[simp, grind =] theorem psParetoRate_apply (ρ₁ σ_ID_sq Γ : ℝ) :
    psParetoRate ρ₁ σ_ID_sq Γ = Real.logb 2 (1 + (1 - ρ₁) * Γ / σ_ID_sq) := by rfl

/-- Single-antenna PS Pareto energy $\rho_1 \Gamma$ (Section V-C2 inline PS Pareto eq.). -/
noncomputable def psParetoEnergy (ρ₁ Γ : ℝ) : ℝ := ρ₁ * Γ
theorem psParetoEnergy_def (ρ₁ Γ : ℝ) : psParetoEnergy ρ₁ Γ = ρ₁ * Γ := by rfl
@[simp, grind =] theorem psParetoEnergy_apply (ρ₁ Γ : ℝ) : psParetoEnergy ρ₁ Γ = ρ₁ * Γ := by rfl

/-- Single-antenna PS minimum required transmit power
$\frac{\Gamma}{\|\boldsymbol{g}\|^2} + \frac{(M - 1)^2}{\Gamma_{\mathrm{S},2} -
\frac{\|\boldsymbol{g}\|^2}{\Gamma}}$ (Section V-C2 inline PS Pareto eq.). -/
noncomputable def psRequiredPower (M : ℕ) (g_norm_sq Γ_S2 Γ : ℝ) : ℝ :=
  Γ / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / Γ)
theorem psRequiredPower_def (M : ℕ) (g_norm_sq Γ_S2 Γ : ℝ) :
    psRequiredPower M g_norm_sq Γ_S2 Γ =
      Γ / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / Γ) := by rfl
@[simp, grind =] theorem psRequiredPower_apply (M : ℕ) (g_norm_sq Γ_S2 Γ : ℝ) :
    psRequiredPower M g_norm_sq Γ_S2 Γ =
      Γ / g_norm_sq + ((M : ℝ) - 1) ^ 2 / (Γ_S2 - g_norm_sq / Γ) := by rfl

private theorem psBarDeltaSqrt_mul_replicateRow {M : ℕ} (ρ : Fin 1 → ℝ) (g : Fin M → ℂ) :
    psBarDeltaSqrt ρ * Matrix.replicateRow (Fin 1) (star g) =
      Matrix.replicateRow (Fin 1) (((Real.sqrt (1 - ρ 0) : ℝ) : ℂ) • star g) := by
  ext i j; rw [Fin.eq_zero i]; simp [Matrix.mul_apply, Matrix.replicateRow_apply]

private theorem psDeltaSqrt_mul_replicateRow {M : ℕ} (ρ : Fin 1 → ℝ) (g : Fin M → ℂ) :
    psDeltaSqrt ρ * Matrix.replicateRow (Fin 1) (star g) =
      Matrix.replicateRow (Fin 1) (((Real.sqrt (ρ 0) : ℝ) : ℂ) • star g) := by
  ext i j; rw [Fin.eq_zero i]; simp [Matrix.mul_apply, Matrix.replicateRow_apply]

private theorem singleAntenna_ps_rate_eq {M : ℕ} {ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ 1) (σ_ID_sq : ℝ)
    (g : Fin M → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    psRate (fun _ ↦ ρ₁) σ_ID_sq (Matrix.replicateRow (Fin 1) (star g)) S =
      psParetoRate ρ₁ σ_ID_sq (RCLike.re (star g ⬝ᵥ (S *ᵥ g))) := by
  rw [psRate_def, psBarDeltaSqrt_mul_replicateRow, achievableRate_replicateRow_fin1,
    psParetoRate_def]
  have hst : star (((Real.sqrt (1 - ρ₁) : ℝ) : ℂ) • star g) =
      ((Real.sqrt (1 - ρ₁) : ℝ) : ℂ) • g := by
    ext i; simp
  rw [hst, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hρ₁),
    RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl

private theorem singleAntenna_ps_energy_eq {M : ℕ} {ρ₁ : ℝ} (hρ₀ : 0 ≤ ρ₁)
    (g : Fin M → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    psEnergy (fun _ ↦ ρ₁) (Matrix.replicateRow (Fin 1) (star g)) S =
      psParetoEnergy ρ₁ (RCLike.re (star g ⬝ᵥ (S *ᵥ g))) := by
  rw [psEnergy_def, psDeltaSqrt_mul_replicateRow, harvestedEnergy_replicateRow_fin1,
    psParetoEnergy_def]
  have hst : star (((Real.sqrt ρ₁ : ℝ) : ℂ) • star g) =
      ((Real.sqrt ρ₁ : ℝ) : ℂ) • g := by
    ext i; simp
  rw [hst, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hρ₀,
    RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl

/-- **Single-antenna PS Pareto lower bound (Section V-C2, inline Pareto)**: for any PS-feasible
covariance `S` on a single-antenna co-located receiver `gᴴ`, letting `Γ = Re(gᴴ S g)`, achieved
rate and energy match the inline PS Pareto curve, `psRequiredPower M ‖g‖² Γ_S2 Γ ≤ P`, and any
right-branch boundary value `Γ_star` with `psRequiredPower = P` upper-bounds `Γ` and the rate. -/
theorem singleAntenna_ps_pareto_lower_bound {M N_S L : ℕ} {σ_S_sq σ_ID_sq ρ₁ Γ_EH Γ_S P : ℝ}
    {g : Fin M → ℂ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hM : 0 < M) (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq) (hL : 0 < L)
    (hρ₀ : 0 ≤ ρ₁) (hρ₁ : ρ₁ ≤ 1) (hg : g ≠ 0)
    (hFeas : IsFeasiblePS N_S σ_S_sq L (fun _ ↦ ρ₁) (Matrix.replicateRow (Fin 1) (star g))
      Γ_EH Γ_S P S) :
    let G := Matrix.replicateRow (Fin 1) (star g)
    let g_norm_sq := RCLike.re (star g ⬝ᵥ g)
    let Γ_S2_val := Γ_S2 N_S σ_S_sq L Γ_S
    let Γ := RCLike.re (star g ⬝ᵥ (S *ᵥ g))
    0 < g_norm_sq ∧ 0 < Γ ∧
      psRate (fun _ ↦ ρ₁) σ_ID_sq G S = psParetoRate ρ₁ σ_ID_sq Γ ∧
      psEnergy (fun _ ↦ ρ₁) G S = psParetoEnergy ρ₁ Γ ∧ Γ_EH ≤ ρ₁ * Γ ∧
      (1 < M → 0 < Γ_S2_val - g_norm_sq / Γ) ∧
      psRequiredPower M g_norm_sq Γ_S2_val Γ ≤ RCLike.re S.trace ∧
      psRequiredPower M g_norm_sq Γ_S2_val Γ ≤ P ∧
      ∀ Γ_star : ℝ, (M : ℝ) * g_norm_sq / Γ_S2_val ≤ Γ_star →
        psRequiredPower M g_norm_sq Γ_S2_val Γ_star = P →
        Γ ≤ Γ_star ∧ psRate (fun _ ↦ ρ₁) σ_ID_sq G S ≤ psParetoRate ρ₁ σ_ID_sq Γ_star := by
  intro G g_norm_sq Γ_S2_val Γ
  rcases hFeas with ⟨hS, hEH, hCRB, hTr⟩
  have hCRB' : RCLike.re S⁻¹.trace ≤ Γ_S2_val :=
    (extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S _ hNS hσ_S hL).mp hCRB
  have hlb := singleAntenna_power_lower_bound hM hg hS hCRB' hTr
  have hR_eq := singleAntenna_ps_rate_eq hρ₁ σ_ID_sq g S
  have hE_eq := singleAntenna_ps_energy_eq hρ₀ g S
  have hΓ_S2_pos : 0 < Γ_S2_val := by
    have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
    exact lt_of_lt_of_le (Complex.pos_iff.mp hS.inv.trace_pos).1 hCRB'
  rw [hE_eq, psParetoEnergy_def] at hEH
  refine ⟨hlb.1, hlb.2.1, hR_eq, hE_eq, hEH, hlb.2.2.1,
    hlb.2.2.2.1, hlb.2.2.2.2, fun Γ_star hstar_min hstar_eq ↦ ?_⟩
  rw [psRequiredPower_def] at hstar_eq
  have hΓ_le := le_right_root_of_singleAntenna_power hM hlb.1 hΓ_S2_pos hstar_min hstar_eq
    (by rw [← psRequiredPower_def]; exact hlb.2.2.2.2)
  refine ⟨hΓ_le, ?_⟩
  rw [hR_eq, psParetoRate_def, psParetoRate_def]
  have hpos1 : 0 < 1 + (1 - ρ₁) * Γ / σ_ID_sq := by
    have := mul_nonneg (sub_nonneg.mpr hρ₁) hlb.2.1.le; positivity
  exact Real.logb_le_logb_of_le one_lt_two hpos1 (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ_le (sub_nonneg.mpr hρ₁)) hσ_ID.le))

/-- **Single-antenna PS Pareto tightness (Section V-C2, inline Pareto)**: for any `Γ > 0`
satisfying the energy, CRB, and power thresholds, the rank-one-plus-isotropic covariance `S` is
PS-feasible and attains `psParetoRate ρ₁ σ_ID_sq Γ`, `psParetoEnergy ρ₁ Γ`, trace
`psRequiredPower`, and (for `M > 1`) exact CRB tightness. -/
theorem singleAntenna_ps_pareto_tightness {M N_S L : ℕ} {σ_S_sq σ_ID_sq ρ₁ Γ_EH Γ_S P Γ : ℝ}
    {g : Fin M → ℂ} (hM : 0 < M) (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hL : 0 < L) (hρ₀ : 0 ≤ ρ₁) (hρ₁ : ρ₁ ≤ 1) (hg : g ≠ 0) (hΓ : 0 < Γ) (hEH : Γ_EH ≤ ρ₁ * Γ)
    (hCRB : (1 < M → RCLike.re (star g ⬝ᵥ g) / Γ < Γ_S2 N_S σ_S_sq L Γ_S) ∧
      (M = 1 → RCLike.re (star g ⬝ᵥ g) / Γ ≤ Γ_S2 N_S σ_S_sq L Γ_S))
    (hP : psRequiredPower M (RCLike.re (star g ⬝ᵥ g)) (Γ_S2 N_S σ_S_sq L Γ_S) Γ ≤ P) :
    let G := Matrix.replicateRow (Fin 1) (star g)
    let g_norm_sq := RCLike.re (star g ⬝ᵥ g)
    let Γ_S2_val := Γ_S2 N_S σ_S_sq L Γ_S
    ∃ S : Matrix (Fin M) (Fin M) ℂ,
      IsFeasiblePS N_S σ_S_sq L (fun _ ↦ ρ₁) G Γ_EH Γ_S P S ∧
      0 ≤ psParetoRate ρ₁ σ_ID_sq Γ ∧
      psRate (fun _ ↦ ρ₁) σ_ID_sq G S = psParetoRate ρ₁ σ_ID_sq Γ ∧
      psEnergy (fun _ ↦ ρ₁) G S = psParetoEnergy ρ₁ Γ ∧
      RCLike.re S.trace = psRequiredPower M g_norm_sq Γ_S2_val Γ ∧
      (1 < M → extendedTargetCRB N_S σ_S_sq L S = σ_S_sq * (N_S : ℝ) * Γ_S2_val / (L : ℝ)) := by
  intro G g_norm_sq Γ_S2_val
  obtain ⟨d, hrd, proj, orthProj, _, hpd, htr, hinv_tr, hquad⟩ :=
    singleAntenna_construct_cov hM hg
  let p₀ : ℝ := ((M : ℝ) - 1) / (Γ_S2_val - g_norm_sq / Γ)
  have hp₀_pos : 0 < d → 0 < p₀ := fun hd_pos ↦ by
    have hM1 : 1 < M := by omega
    have hM1_r : (0 : ℝ) < (M : ℝ) - 1 := by
      linarith [show (1 : ℝ) < (M : ℝ) from by exact_mod_cast hM1]
    exact div_pos hM1_r (sub_pos.mpr (hCRB.1 hM1))
  let S := ((Γ / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj
  have hS_pd : S.PosDef := hpd Γ p₀ hΓ hp₀_pos
  have hd_eq : (d : ℝ) = (M : ℝ) - 1 := by
    have : (1 : ℝ) + (d : ℝ) = (M : ℝ) := by exact_mod_cast hrd
    linarith
  have hTr_eq : RCLike.re S.trace = psRequiredPower M g_norm_sq Γ_S2_val Γ := by
    dsimp only [g_norm_sq]
    rw [show S = ((Γ / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj from rfl, htr,
      psRequiredPower_def, hd_eq]
    rcases Nat.eq_or_lt_of_le hM with rfl | hM1
    · simp
    · dsimp [p₀, g_norm_sq]; rw [mul_div_assoc', ← sq]
  have hCRB_eq_of : 1 < M → RCLike.re S⁻¹.trace = Γ_S2_val := fun hM1 ↦ by
    have hd_pos : 0 < d := by omega
    have hM1_r : (0 : ℝ) < (M : ℝ) - 1 := by
      linarith [show (1 : ℝ) < (M : ℝ) from by exact_mod_cast hM1]
    have hm1_ne : (M : ℝ) - 1 ≠ 0 := hM1_r.ne'
    have hgap_ne : Γ_S2_val - g_norm_sq / Γ ≠ 0 := (sub_pos.mpr (hCRB.1 hM1)).ne'
    rw [show S = ((Γ / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj from rfl,
      hinv_tr Γ p₀ hΓ hp₀_pos, hd_eq]
    dsimp only [p₀, g_norm_sq]; field_simp [hm1_ne, hgap_ne]; ring
  have hCRB_le : extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S := by
    rw [extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S _ hNS hσ_S hL]
    rcases Nat.eq_or_lt_of_le hM with rfl | hM1
    · have hd0 : d = 0 := by omega
      subst hd0; rw [show S = ((Γ / g_norm_sq : ℝ) : ℂ) • proj + (p₀ : ℂ) • orthProj from rfl,
        hinv_tr Γ p₀ hΓ hp₀_pos]
      simpa using hCRB.2 rfl
    · exact (hCRB_eq_of hM1).le
  have hR_nonneg : 0 ≤ psParetoRate ρ₁ σ_ID_sq Γ := by
    rw [psParetoRate_def]
    exact Real.logb_nonneg one_lt_two
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁) hΓ.le) hσ_ID.le))
  have hR_eq : psRate (fun _ ↦ ρ₁) σ_ID_sq G S = psParetoRate ρ₁ σ_ID_sq Γ := by
    rw [singleAntenna_ps_rate_eq hρ₁ σ_ID_sq g S, hquad Γ p₀]
  have hE_eq : psEnergy (fun _ ↦ ρ₁) G S = psParetoEnergy ρ₁ Γ := by
    rw [singleAntenna_ps_energy_eq hρ₀ g S, hquad Γ p₀]
  have hEH' : Γ_EH ≤ psEnergy (fun _ ↦ ρ₁) G S := by
    rw [hE_eq, psParetoEnergy_def]; exact hEH
  refine ⟨S, ⟨hS_pd, hEH', hCRB_le, by linarith⟩, hR_nonneg, hR_eq, hE_eq, hTr_eq, fun hM1 ↦ ?_⟩
  rw [extendedTargetCRB_def, hCRB_eq_of hM1]; ring

/-! ### Section V-C Comparisons: TS vs. PS and Co-located vs. Separate (lines 514–517) -/

/-- **Strict TS vs. PS Pareto dominance (lines 514–515, Figs. 4–5)**: for $0 < \tau < 1$,
$\Gamma_1 > 0$, and $\Gamma_2 \ge 0$, power-splitting at $\rho_1 = \Gamma_2 / (\Gamma_1 + \Gamma_2)$
and $\Gamma = \Gamma_1 + \Gamma_2$ matches the harvested energy $\Gamma_2$ and minimum required
transmit power of time-switching while achieving a strictly higher communication rate. -/
theorem tsParetoRate_lt_psParetoRate {M : ℕ} {g_norm_sq Γ_S2 τ σ_ID_sq Γ₁ Γ₂ : ℝ}
    (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (hσ : 0 < σ_ID_sq) (hΓ₁ : 0 < Γ₁) (hΓ₂ : 0 ≤ Γ₂) :
    let Γ := Γ₁ + Γ₂
    let ρ₁ := Γ₂ / Γ
    0 < Γ ∧ 0 ≤ ρ₁ ∧ ρ₁ < 1 ∧ (1 - ρ₁) * Γ = Γ₁ ∧
      psParetoEnergy ρ₁ Γ = Γ₂ ∧
      psRequiredPower M g_norm_sq Γ_S2 Γ = tsRequiredPower M g_norm_sq Γ_S2 Γ₁ Γ₂ ∧
      tsParetoRate τ σ_ID_sq Γ₁ < psParetoRate ρ₁ σ_ID_sq Γ := by
  intro Γ ρ₁
  have hΓ : 0 < Γ := by linarith
  have hρ₀ : 0 ≤ ρ₁ := div_nonneg hΓ₂ hΓ.le
  have hρ₁ : ρ₁ < 1 := (div_lt_one hΓ).mpr (by linarith)
  have h1ρ : (1 - ρ₁) * Γ = Γ₁ := by dsimp [ρ₁, Γ]; field_simp [hΓ.ne']; ring
  have hE : psParetoEnergy ρ₁ Γ = Γ₂ := by
    rw [psParetoEnergy_def]; dsimp [ρ₁]; exact div_mul_cancel₀ _ hΓ.ne'
  have hP : psRequiredPower M g_norm_sq Γ_S2 Γ = tsRequiredPower M g_norm_sq Γ_S2 Γ₁ Γ₂ := rfl
  have hx : 0 < 1 + Γ₁ / ((1 - τ) * σ_ID_sq) := by
    have := mul_pos (sub_pos.mpr hτ₁) hσ; positivity
  have hne : 1 + Γ₁ / ((1 - τ) * σ_ID_sq) ≠ (1 : ℝ) := by
    have := div_pos hΓ₁ (mul_pos (sub_pos.mpr hτ₁) hσ); linarith
  have hconc := strictConcaveOn_log_Ioi.2 hx (zero_lt_one' ℝ) hne (sub_pos.mpr hτ₁) hτ₀ (by ring)
  have hmix : (1 - τ) • (1 + Γ₁ / ((1 - τ) * σ_ID_sq)) + τ • (1 : ℝ) = 1 + Γ₁ / σ_ID_sq := by
    rw [smul_eq_mul, smul_eq_mul]; field_simp [(sub_pos.mpr hτ₁).ne', hσ.ne']; ring
  rw [hmix, Real.log_one, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hconc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlt : tsParetoRate τ σ_ID_sq Γ₁ < psParetoRate ρ₁ σ_ID_sq Γ := by
    rw [tsParetoRate_def, psParetoRate_def, h1ρ, Real.logb, Real.logb, mul_div_assoc']
    exact div_lt_div_of_pos_right hconc hlog2
  exact ⟨hΓ, hρ₀, hρ₁, h1ρ, hE, hP, hlt⟩

/-- As $\tau \to 0^+$, the TS Pareto rate approaches the PS Pareto rate at $\rho_1 =
\Gamma_2 / (\Gamma_1 + \Gamma_2)$ and equals it at $\tau = 0$. -/
theorem tendsto_tsParetoRate_zero_eq_psParetoRate {σ_ID_sq Γ₁ Γ₂ : ℝ}
    (hσ : 0 < σ_ID_sq) (hΓ₁ : 0 < Γ₁) (hΓ₂ : 0 ≤ Γ₂) :
    let Γ := Γ₁ + Γ₂
    let ρ₁ := Γ₂ / Γ
    tsParetoRate 0 σ_ID_sq Γ₁ = psParetoRate ρ₁ σ_ID_sq Γ ∧
      Filter.Tendsto (fun τ ↦ tsParetoRate τ σ_ID_sq Γ₁)
        (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (psParetoRate ρ₁ σ_ID_sq Γ)) := by
  intro Γ ρ₁
  have hΓ : 0 < Γ := by linarith
  have h1ρ : (1 - ρ₁) * Γ = Γ₁ := by dsimp [ρ₁, Γ]; field_simp [hΓ.ne']; ring
  have heq : tsParetoRate 0 σ_ID_sq Γ₁ = psParetoRate ρ₁ σ_ID_sq Γ := by
    rw [tsParetoRate_def, psParetoRate_def, h1ρ]; simp
  refine ⟨heq, ?_⟩
  rw [← heq]
  have hcont_inner : ContinuousAt (fun τ : ℝ ↦ 1 + Γ₁ / ((1 - τ) * σ_ID_sq)) 0 := by
    have hden : ((1 - (0 : ℝ)) * σ_ID_sq) ≠ 0 := by simpa using hσ.ne'
    fun_prop (disch := exact hden)
  have hpos_inner : 1 + Γ₁ / ((1 - (0 : ℝ)) * σ_ID_sq) ≠ 0 := by
    rw [sub_zero, one_mul]; exact (add_pos zero_lt_one (div_pos hΓ₁ hσ)).ne'
  have hcont : ContinuousAt (fun τ : ℝ ↦ tsParetoRate τ σ_ID_sq Γ₁) 0 := by
    change ContinuousAt (fun τ : ℝ ↦ (1 - τ) * (Real.log (1 + Γ₁ / ((1 - τ) * σ_ID_sq)) /
      Real.log 2)) 0
    exact (continuousAt_const.sub continuousAt_id).mul
      (((Real.continuousAt_log hpos_inner).comp
        (f := fun τ : ℝ ↦ 1 + Γ₁ / ((1 - τ) * σ_ID_sq)) hcont_inner).div_const _)
  exact tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto

/-- Every single-antenna PS Pareto point `(CRB, R_PS, E_PS)` with $0 \le \rho_1 \le 1$ equals
the $\tau = 0$ limit of the TS Pareto boundary at $\Gamma_1 = (1 - \rho_1)\Gamma$,
$\Gamma_2 = \rho_1 \Gamma$. -/
theorem psPareto_eq_tsPareto_zero {M : ℕ} (g_norm_sq Γ_S2 σ_ID_sq ρ₁ Γ : ℝ) :
    psParetoRate ρ₁ σ_ID_sq Γ = tsParetoRate 0 σ_ID_sq ((1 - ρ₁) * Γ) ∧
      psRequiredPower M g_norm_sq Γ_S2 Γ =
        tsRequiredPower M g_norm_sq Γ_S2 ((1 - ρ₁) * Γ) (psParetoEnergy ρ₁ Γ) := by
  rw [psParetoRate_def, tsParetoRate_def, psRequiredPower_def, tsRequiredPower_def,
    psParetoEnergy_def]
  refine ⟨by simp, ?_⟩
  rw [show (1 - ρ₁) * Γ + ρ₁ * Γ = Γ by ring]

/-- Co-located PS achievable rate never exceeds the separate-receiver achievable rate on the
same channel `G` and covariance `S succeq 0` (`0 ≤ ρ n ≤ 1`). -/
theorem psRate_le_separateRate {M N : ℕ} {σ_ID_sq : ℝ} {ρ : Fin N → ℝ}
    (hσ : 0 < σ_ID_sq) (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (G : Matrix (Fin N) (Fin M) ℂ) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    psRate ρ σ_ID_sq G S ≤ achievableRate σ_ID_sq G S := by
  open scoped MatrixOrder in
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  have hS_eq : S = Xᴴ * X := hX
  let D := psBarDeltaSqrt ρ
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, psBarDeltaSqrt, hij, Ne.symm]
  have hD_sq : Dᴴ * D = psBarDelta ρ := by
    rw [hD_herm]; dsimp [D, psBarDeltaSqrt]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, psBarDelta_apply, ↓reduceIte]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (hρ₁ i))]
    · simp [hij]
  have h1_sub_psd : ((1 : Matrix (Fin N) (Fin N) ℂ) - Dᴴ * D).PosSemidef := by
    rw [hD_sq, psBarDelta_def, sub_sub_cancel]
    exact posSemidef_diagonal_ofReal hρ₀
  let T_ps : Matrix (Fin M) (Fin M) ℂ :=
    ((1 / σ_ID_sq : ℝ) : ℂ) • (X * (Gᴴ * (Dᴴ * D) * G) * Xᴴ)
  let T_sep : Matrix (Fin M) (Fin M) ℂ :=
    ((1 / σ_ID_sq : ℝ) : ℂ) • (X * (Gᴴ * G) * Xᴴ)
  have hTps_psd : T_ps.PosSemidef := by
    have hD_psd : (Dᴴ * D).PosSemidef := by
      have hbar : psBarDelta ρ = Matrix.diagonal (fun n ↦ ((1 - ρ n : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hD_sq, hbar]; exact posSemidef_diagonal_ofReal (fun n ↦ sub_nonneg.mpr (hρ₁ n))
    have hG_psd : (Gᴴ * (Dᴴ * D) * G).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hD_psd.mul_mul_conjTranspose_same Gᴴ
    change ((1 / σ_ID_sq : ℝ) • (X * (Gᴴ * (Dᴴ * D) * G) * Xᴴ)).PosSemidef
    exact (hG_psd.mul_mul_conjTranspose_same X).smul (one_div_nonneg.mpr hσ.le)
  have hdiff : ((1 + T_sep) - (1 + T_ps)).PosSemidef := by
    rw [add_sub_add_left_eq_sub]
    have hmat : T_sep - T_ps = ((1 / σ_ID_sq : ℝ) : ℂ) •
        (X * (Gᴴ * (1 - Dᴴ * D) * G) * Xᴴ) := by
      dsimp [T_sep, T_ps]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, smul_sub]
    rw [hmat]
    change ((1 / σ_ID_sq : ℝ) • (X * (Gᴴ * (1 - Dᴴ * D) * G) * Xᴴ)).PosSemidef
    have hG_psd : (Gᴴ * (1 - Dᴴ * D) * G).PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using
        h1_sub_psd.mul_mul_conjTranspose_same Gᴴ
    exact (hG_psd.mul_mul_conjTranspose_same X).smul (one_div_nonneg.mpr hσ.le)
  have hdet_ps : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • ((D * G) * S * (D * G)ᴴ)).det = (1 + T_ps).det := by
    rw [hS_eq, Matrix.conjTranspose_mul]
    calc (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • ((D * G) * (Xᴴ * X) * (Gᴴ * Dᴴ))).det
        = (1 + (D * G * Xᴴ) * (((1 / σ_ID_sq : ℝ) : ℂ) • (X * Gᴴ * Dᴴ))).det := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 + (((1 / σ_ID_sq : ℝ) : ℂ) • (X * Gᴴ * Dᴴ)) * (D * G * Xᴴ)).det :=
          Matrix.det_one_add_mul_comm _ _
      _ = (1 + T_ps).det := by
          dsimp only [T_ps]; rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  have hdet_sep : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (G * S * Gᴴ)).det = (1 + T_sep).det := by
    rw [hS_eq]
    calc (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (G * (Xᴴ * X) * Gᴴ)).det
        = (1 + (G * Xᴴ) * (((1 / σ_ID_sq : ℝ) : ℂ) • (X * Gᴴ))).det := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = (1 + (((1 / σ_ID_sq : ℝ) : ℂ) • (X * Gᴴ)) * (G * Xᴴ)).det :=
          Matrix.det_one_add_mul_comm _ _
      _ = (1 + T_sep).det := by
          dsimp only [T_sep]; rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  have h1_pd : (1 + T_ps).PosDef := Matrix.PosDef.one.add_posSemidef hTps_psd
  have hdet_pos : 0 < RCLike.re (1 + T_ps).det := (Complex.pos_iff.mp h1_pd.det_pos).1
  rw [psRate_def, achievableRate_def, achievableRate_def, hdet_ps, hdet_sep]
  exact Real.logb_le_logb_of_le one_lt_two hdet_pos (re_det_le_of_posDef_le h1_pd hdiff)

/-- Co-located PS harvested energy never exceeds the separate-receiver harvested energy on the
same channel `G` and covariance `S succeq 0` (`0 ≤ ρ n ≤ 1`). -/
theorem psEnergy_le_separateEnergy {M N : ℕ} {ρ : Fin N → ℝ}
    (hρ₀ : ∀ n, 0 ≤ ρ n) (hρ₁ : ∀ n, ρ n ≤ 1)
    (G : Matrix (Fin N) (Fin M) ℂ) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    psEnergy ρ G S ≤ harvestedEnergy G S := by
  let D := psDeltaSqrt ρ
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases hij : i = j <;> simp [D, psDeltaSqrt, hij, Ne.symm]
  have hD_sq : Dᴴ * D = psDelta ρ := by
    rw [hD_herm]; dsimp [D, psDeltaSqrt]; rw [Matrix.diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, psDelta_apply, ↓reduceIte]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ₀ i)]
    · simp [hij]
  have h1_sub_eq : (1 : Matrix (Fin N) (Fin N) ℂ) - Dᴴ * D = psBarDelta ρ := by
    rw [hD_sq, psBarDelta_def]
  have h1_sub_psd : ((1 : Matrix (Fin N) (Fin N) ℂ) - Dᴴ * D).PosSemidef := by
    rw [h1_sub_eq, show psBarDelta ρ = Matrix.diagonal (fun n ↦ ((1 - ρ n : ℝ) : ℂ)) by
      ext i j; by_cases hij : i = j <;> simp [hij]]
    exact posSemidef_diagonal_ofReal fun n ↦ sub_nonneg.mpr (hρ₁ n)
  have hdiff := re_trace_mul_nonneg_of_posSemidef h1_sub_psd (hS.mul_mul_conjTranspose_same G)
  have htr_ps : RCLike.re (Dᴴ * D * (G * S * Gᴴ)).trace = psEnergy ρ G S := by
    rw [psEnergy_def, harvestedEnergy_def, Matrix.conjTranspose_mul, hD_herm,
      ← Matrix.mul_assoc (D * G * S) Gᴴ D, Matrix.trace_mul_comm _ D]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, map_sub, htr_ps,
    ← harvestedEnergy_def, sub_nonneg] at hdiff
  exact hdiff

/-- For single-antenna receivers with `0 < ρ₁ < 1` and `0 < Re(gᴴ S g)`, the co-located PS design
has a strictly lower communication rate and strictly lower harvested energy than the separate
receiver setup at the same covariance `S` (lines 515–517). -/
theorem singleAntenna_ps_strict_gap_to_separate {M : ℕ} {σ_ID_sq ρ₁ : ℝ}
    (hσ : 0 < σ_ID_sq) (hρ₀ : 0 < ρ₁) (hρ₁ : ρ₁ < 1)
    (g : Fin M → ℂ) {S : Matrix (Fin M) (Fin M) ℂ}
    (hΓ : 0 < RCLike.re (star g ⬝ᵥ (S *ᵥ g))) :
    let G := Matrix.replicateRow (Fin 1) (star g)
    psRate (fun _ ↦ ρ₁) σ_ID_sq G S < achievableRate σ_ID_sq G S ∧
      psEnergy (fun _ ↦ ρ₁) G S < harvestedEnergy G S := by
  intro G
  rw [singleAntenna_ps_rate_eq hρ₁.le σ_ID_sq g S, singleAntenna_ps_energy_eq hρ₀.le g S,
    achievableRate_replicateRow_fin1, harvestedEnergy_replicateRow_fin1, star_star,
    psParetoRate_def, psParetoEnergy_def]
  have h1 : 0 < 1 + (1 - ρ₁) * RCLike.re (star g ⬝ᵥ (S *ᵥ g)) / σ_ID_sq := by
    have := mul_nonneg (sub_nonneg.mpr hρ₁.le) hΓ.le
    linarith [div_nonneg this hσ.le]
  have h2 : 0 < 1 + RCLike.re (star g ⬝ᵥ (S *ᵥ g)) / σ_ID_sq := by
    linarith [div_pos hΓ hσ]
  have hlt : (1 - ρ₁) * RCLike.re (star g ⬝ᵥ (S *ᵥ g)) < RCLike.re (star g ⬝ᵥ (S *ᵥ g)) := by
    nlinarith
  exact ⟨(Real.strictMonoOn_logb one_lt_two) h1 h2
    (by linarith [div_lt_div_of_pos_right hlt hσ]), by nlinarith⟩

end Papers.arxiv_2211_10605
