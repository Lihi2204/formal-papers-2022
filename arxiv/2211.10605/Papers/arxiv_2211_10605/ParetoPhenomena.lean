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

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2211_10605.ConvexDuality
import Papers.arxiv_2211_10605.ExtendedTarget
import Papers.arxiv_2211_10605.ExtendedTargetSolution
import Papers.arxiv_2211_10605.PointTarget
import Papers.arxiv_2211_10605.PointTargetColocated

/-!
# Channel-Alignment and Rank-Deficiency Pareto Phenomena (Section VI, Figs. 6–7)

This module formalizes the analytical characterizations underlying Figs. 6 and 7 in Section VI of
Yilong Chen, Haocheng Hua, Jie Xu, and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional
Wireless Systems Integrating Sensing, Communication, and Powering"* (`arXiv:2211.10605v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2211_10605.re_det_one_add_smul_posSemidef`: spectral determinant expansion and
  positive definiteness of $I + t Q$ for positive semidefinite $Q$ and $t \ge 0$.
* **Section VI, Fig. 6**: `dotProduct_star_ulaSteeringVec_eq_zero`,
  `dotProduct_ulaSteeringVec_star_eq_zero`, `gamma_zero_pareto_collapse`,
  `gamma_one_orthogonal_conflict`.
* **Section VI, Fig. 7**: `ehMaxCovariance_det_eq_zero_of_one_lt`,
  `ehMaxCovariance_not_posDef_of_one_lt`, `mul_mul_conjTranspose_not_posDef_of_lt`,
  `re_edge_optimal_not_posDef_of_combined_lt`, `rmax_optimal_not_posDef_of_lt`,
  `fig7a_crb_inactive_limit`, `fig7b_rmax_achievable_emax_unachievable_M2`.
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Matrix and Nullspace Rate-Improvement Helpers -/

private theorem replicateRow_fin1_mul_mul_conjTranspose {M : ℕ} (v : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.replicateRow (Fin 1) v * S * (Matrix.replicateRow (Fin 1) v)ᴴ =
      Matrix.of (fun _ _ : Fin 1 ↦ v ⬝ᵥ (S *ᵥ star v)) := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem achievableRate_smul_replicateRow_fin1 {M : ℕ} (σ_ID_sq : ℝ) (c : ℂ)
    (v : Fin M → ℂ) (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate σ_ID_sq (c • Matrix.replicateRow (Fin 1) v) S =
      Real.logb 2 (1 + ‖c‖ ^ 2 * RCLike.re (v ⬝ᵥ (S *ᵥ star v)) / σ_ID_sq) := by
  have hmul : (c • Matrix.replicateRow (Fin 1) v) * S * (c • Matrix.replicateRow (Fin 1) v)ᴴ =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • Matrix.of (fun _ _ : Fin 1 ↦ v ⬝ᵥ (S *ᵥ star v)) := by
    calc (c • Matrix.replicateRow (Fin 1) v) * S * (c • Matrix.replicateRow (Fin 1) v)ᴴ
        = (c * star c) •
            (Matrix.replicateRow (Fin 1) v * S * (Matrix.replicateRow (Fin 1) v)ᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) • Matrix.of (fun _ _ : Fin 1 ↦ v ⬝ᵥ (S *ᵥ star v)) := by
          rw [replicateRow_fin1_mul_mul_conjTranspose, RCLike.star_def, Complex.mul_conj',
            Complex.ofReal_pow]
  rw [achievableRate_def, hmul, smul_smul, Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1; ring

private theorem harvestedEnergy_smul_replicateRow_fin1 {M : ℕ} (c : ℂ) (v : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy (c • Matrix.replicateRow (Fin 1) v) S =
      ‖c‖ ^ 2 * RCLike.re (v ⬝ᵥ (S *ᵥ star v)) := by
  have hmul : (c • Matrix.replicateRow (Fin 1) v) * S * (c • Matrix.replicateRow (Fin 1) v)ᴴ =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • Matrix.of (fun _ _ : Fin 1 ↦ v ⬝ᵥ (S *ᵥ star v)) := by
    calc (c • Matrix.replicateRow (Fin 1) v) * S * (c • Matrix.replicateRow (Fin 1) v)ᴴ
        = (c * star c) •
            (Matrix.replicateRow (Fin 1) v * S * (Matrix.replicateRow (Fin 1) v)ᴴ) := by
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul]
      _ = ((‖c‖ ^ 2 : ℝ) : ℂ) • Matrix.of (fun _ _ : Fin 1 ↦ v ⬝ᵥ (S *ᵥ star v)) := by
          rw [replicateRow_fin1_mul_mul_conjTranspose, RCLike.star_def, Complex.mul_conj',
            Complex.ofReal_pow]
  rw [harvestedEnergy_def, hmul, Matrix.trace, Fin.sum_univ_one]
  simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem replicateRow_eq_vecMulVec {M : ℕ} (v : Fin M → ℂ) :
    Matrix.replicateRow (Fin 1) v = Matrix.vecMulVec (![(1 : ℂ)]) v := by
  ext i j; rw [Fin.eq_zero i]; simp [Matrix.replicateRow_apply, vecMulVec_apply]

private theorem not_posDef_of_mulVec_eq_zero {M : ℕ} {S : Matrix (Fin M) (Fin M) ℂ}
    {x : Fin M → ℂ} (hx : x ≠ 0) (hSx : S *ᵥ x = 0) :
    S.det = 0 ∧ ¬ S.PosDef ∧
      ∀ N_S N_EH L σ_S_sq (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) Γ_EH Γ_S P,
        ¬ IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S := by
  have hdet : S.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hx, hSx⟩
  have hnpd : ¬ S.PosDef := fun hpd ↦ by
    have hunit : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hpd.isUnit
    rw [hdet] at hunit; exact not_isUnit_zero hunit
  exact ⟨hdet, hnpd, fun _ _ _ _ _ _ _ _ hF ↦ by rw [isFeasibleP2_def] at hF; exact hnpd hF.1⟩

private theorem exists_mulVec_eq_zero_of_lt {M r : ℕ} (hrM : r < M)
    (V : Matrix (Fin M) (Fin r) ℂ) : ∃ x : Fin M → ℂ, x ≠ 0 ∧ Vᴴ *ᵥ x = 0 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker Vᴴ.mulVecLin
  have hM_eq : Module.finrank ℂ (Fin M → ℂ) = M := Module.finrank_fin_fun ℂ
  have hr_eq : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
  have hle : Module.finrank ℂ (LinearMap.range Vᴴ.mulVecLin) ≤ r :=
    (Submodule.finrank_le _).trans_eq hr_eq
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Vᴴ.mulVecLin) := by omega
  have hker_ne : LinearMap.ker Vᴴ.mulVecLin ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨x, hx_ne, by simpa using hx_mem⟩

/-- Spectral determinant expansion and positive definiteness of $\boldsymbol{I} + t \boldsymbol{Q}$
for any complex positive semidefinite matrix $\boldsymbol{Q}$ and scalar $t \ge 0$. -/
theorem re_det_one_add_smul_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.PosSemidef) :
    let lam := hQ.isHermitian.eigenvalues
    (∀ i, 0 ≤ lam i) ∧ (Q ≠ 0 → ∃ i₀, 0 < lam i₀) ∧
    ∀ {t : ℝ}, 0 ≤ t →
      RCLike.re (1 + (t : ℂ) • Q).det = ∏ i : Fin n, (1 + t * lam i) ∧
      (1 + (t : ℂ) • Q).PosDef := by
  intro lam
  let U : Matrix (Fin n) (Fin n) ℂ := hQ.isHermitian.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hQ.isHermitian.eigenvectorUnitary
  have hspec : Q = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
      hQ.isHermitian.spectral_theorem
  have hnonneg : ∀ i, 0 ≤ lam i := hQ.eigenvalues_nonneg
  have hne : Q ≠ 0 → ∃ i₀, 0 < lam i₀ := fun hQ0 ↦ by
    by_contra hnone; push Not at hnone
    apply hQ0
    have hD0 : Matrix.diagonal (fun i ↦ (lam i : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [le_antisymm (hnone i) (hnonneg i)]
      · simp [hij]
    rw [hspec, hD0, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨hnonneg, hne, fun {t} ht ↦ ?_⟩
  have hconj : 1 + (t : ℂ) • Q =
      U * Matrix.diagonal (fun i ↦ ((1 + t * lam i : ℝ) : ℂ)) * Uᴴ := by
    have hD_add : (1 : Matrix (Fin n) (Fin n) ℂ) +
        (t : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ)) =
        Matrix.diagonal (fun i ↦ ((1 + t * lam i : ℝ) : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    calc 1 + (t : ℂ) • Q
        = U * (1 : Matrix (Fin n) (Fin n) ℂ) * Uᴴ +
            U * ((t : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ))) * Uᴴ := by
          rw [Matrix.mul_one, hUU, hspec, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (1 + (t : ℂ) • Matrix.diagonal (fun i ↦ (lam i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = U * Matrix.diagonal (fun i ↦ ((1 + t * lam i : ℝ) : ℂ)) * Uᴴ := by rw [hD_add]
  have hdet : RCLike.re (1 + (t : ℂ) • Q).det = ∏ i : Fin n, (1 + t * lam i) := by
    rw [hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUU,
      Matrix.det_one, one_mul, Matrix.det_diagonal]
    rw [← Complex.ofReal_prod, RCLike.re_to_complex, Complex.ofReal_re]
  have hQt : ((t : ℂ) • Q).PosSemidef := by
    rw [show (t : ℂ) • Q = t • Q from by ext i j; simp [Complex.real_smul]]
    exact hQ.smul ht
  have hpd : (1 + (t : ℂ) • Q).PosDef :=
    (Matrix.PosDef.one (R := ℂ) (n := Fin n)).add_posSemidef hQt
  exact ⟨hdet, hpd⟩

private theorem not_posDef_of_nullspace_rate_opt {M r d N_ID N_EH : ℕ} (hd : 0 < d)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (hH_ID : H_ID ≠ 0)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) (hID₀ : H_ID * V₀ = 0) (hEH₀ : H_EH * V₀ = 0)
    {σ_ID_sq Γ_EH P : ℝ} (hσ_ID : 0 < σ_ID_sq) (hP : 0 < P)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS_pd : S.PosDef) (hS_EH : Γ_EH ≤ harvestedEnergy H_EH S)
    (hS_tr : RCLike.re S.trace ≤ P) :
    ∃ S' : Matrix (Fin M) (Fin M) ℂ, S'.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S' ∧
      RCLike.re S'.trace ≤ P ∧ achievableRate σ_ID_sq H_ID S < achievableRate σ_ID_sq H_ID S' := by
  let S₁ := V₁ᴴ * S * V₁
  let S₀ := V₀ᴴ * S * V₀
  let B := V₁ᴴ * S * V₀
  have hS_eq : S = reconstructP2BlockCov V₁ V₀ S₁ B S₀ :=
    (reconstructP2BlockCov_projections hsum hS_pd.isHermitian).symm
  have hblk_pd : (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef := by
    rw [← posDef_cong_fromCols_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum]
    rw [reconstructP2BlockCov_def] at hS_eq
    rw [← hS_eq]; exact hS_pd
  have hS₁_pd : S₁.PosDef := posDef_fromBlocks_fst hblk_pd
  have hS₀_pd : S₀.PosDef := posDef_fromBlocks_snd hblk_pd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hS₀_tr_pos : 0 < RCLike.re S₀.trace := (Complex.pos_iff.mp hS₀_pd.trace_pos).1
  have htr_sum : RCLike.re S.trace = RCLike.re S₁.trace + RCLike.re S₀.trace := by
    conv_lhs => rw [hS_eq, reconstructP2BlockCov_def, trace_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁, map_add]
  have hHID_V₁ : H_ID * V₁ ≠ 0 := fun h0 ↦ hH_ID <| by
    calc H_ID = H_ID * (V₁ * V₁ᴴ + V₀ * V₀ᴴ) := by rw [hsum, Matrix.mul_one]
      _ = (H_ID * V₁) * V₁ᴴ + (H_ID * V₀) * V₀ᴴ := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = 0 := by rw [h0, hID₀, Matrix.zero_mul, Matrix.zero_mul, add_zero]
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exfalso; exact hHID_V₁ (Matrix.ext fun i j ↦ Fin.elim0 j)
    · exact hpos
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  have hS₁_tr_pos : 0 < RCLike.re S₁.trace := (Complex.pos_iff.mp hS₁_pd.trace_pos).1
  have hS₁_tr_lt : RCLike.re S₁.trace < P := by linarith
  let c : ℝ := P / RCLike.re S₁.trace
  have hc_gt : 1 < c := (one_lt_div hS₁_tr_pos).mpr hS₁_tr_lt
  let S' : Matrix (Fin M) (Fin M) ℂ := V₁ * ((c : ℂ) • S₁) * V₁ᴴ
  have hS'_psd : S'.PosSemidef :=
    (hS₁_pd.posSemidef.smul (by positivity)).mul_mul_conjTranspose_same V₁
  have hS'_tr : RCLike.re S'.trace = P := by
    have htr : S'.trace = (c : ℂ) * S₁.trace := by
      dsimp [S']
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h₁₁, Matrix.one_mul, Matrix.trace_smul,
        Complex.real_smul]
    rw [htr, RCLike.re_to_complex, Complex.re_ofReal_mul]
    exact div_mul_cancel₀ P hS₁_tr_pos.ne'
  have hE_S : harvestedEnergy H_EH S = harvestedEnergy (H_EH * V₁) S₁ := by
    conv_lhs => rw [hS_eq]
    rw [harvestedEnergy_reconstructP2BlockCov hEH₀, H_EH_tilde_def]
  have hE_S' : harvestedEnergy H_EH S' = c * harvestedEnergy H_EH S := by
    rw [hE_S, harvestedEnergy_def, harvestedEnergy_def]
    have hmul : H_EH * S' * H_EHᴴ = ((c : ℂ) • ((H_EH * V₁) * S₁ * (H_EH * V₁)ᴴ)) := by
      dsimp [S']; simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc]
    rw [hmul, Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl
  have hEH' : Γ_EH ≤ harvestedEnergy H_EH S' := by
    have hE_nn : 0 ≤ harvestedEnergy H_EH S := harvestedEnergy_nonneg H_EH hS_pd.posSemidef
    rw [hE_S']; nlinarith
  have hR_S : H_ID * S * H_IDᴴ = (H_ID * V₁) * S₁ * (H_ID * V₁)ᴴ := by
    conv_lhs => rw [hS_eq]
    exact mul_reconstructP2BlockCov_mul_conjTranspose_eq hID₀ S₁ B S₀
  have hR_S' : H_ID * S' * H_IDᴴ = (c : ℂ) • ((H_ID * V₁) * S₁ * (H_ID * V₁)ᴴ) := by
    dsimp [S']; simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc]
  let Q : Matrix (Fin N_ID) (Fin N_ID) ℂ :=
    ((1 / σ_ID_sq : ℝ) : ℂ) • ((H_ID * V₁) * S₁ * (H_ID * V₁)ᴴ)
  have hQ_psd : Q.PosSemidef :=
    ((hS₁_pd.posSemidef).mul_mul_conjTranspose_same (H_ID * V₁)).smul (by positivity)
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hHID_V₁ <| by
    have h0 : (H_ID * V₁) * S₁ * (H_ID * V₁)ᴴ = 0 := by
      have hsc : (((1 / σ_ID_sq : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact (smul_eq_zero.mp hQ0).resolve_left hsc
    ext i j
    let u : Fin r → ℂ := fun k ↦ star ((H_ID * V₁) i k)
    have hquad : star u ⬝ᵥ (S₁ *ᵥ u) = 0 := by
      have hii := congrArg (fun M : Matrix (Fin N_ID) (Fin N_ID) ℂ ↦ M i i) h0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply] at hii
      have hswap : star u ⬝ᵥ (S₁ *ᵥ u) =
          ∑ k : Fin r, (∑ l : Fin r, (H_ID * V₁) i l * S₁ l k) * star ((H_ID * V₁) i k) := by
        simp only [u, dotProduct, mulVec, Pi.star_apply, star_star, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      exact hswap.trans hii
    have hu0 : u = 0 := by
      by_contra hune
      have hpos := hS₁_pd.re_dotProduct_pos hune
      rw [hquad, map_zero] at hpos; exact lt_irrefl 0 hpos
    have hrow := congrFun hu0 j
    exact star_eq_zero.mp hrow
  obtain ⟨hlam_nn, hlam_pos_ex, hdet_fn⟩ := re_det_one_add_smul_posSemidef hQ_psd
  obtain ⟨i₀, hi₀⟩ := hlam_pos_ex hQ_ne
  have h1 := (hdet_fn zero_le_one).1
  have hc := (hdet_fn (by positivity : 0 ≤ c)).1
  simp only [Complex.ofReal_one, one_smul, one_mul] at h1
  have hprod_lt : (∏ i : Fin N_ID, (1 + hQ_psd.isHermitian.eigenvalues i)) <
      ∏ i : Fin N_ID, (1 + c * hQ_psd.isHermitian.eigenvalues i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hle : ∀ s : Finset (Fin N_ID),
        (∏ i ∈ s, (1 + hQ_psd.isHermitian.eigenvalues i)) ≤
          ∏ i ∈ s, (1 + c * hQ_psd.isHermitian.eigenvalues i) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_nn : 0 ≤ 1 + hQ_psd.isHermitian.eigenvalues a := by linarith [hlam_nn a]
        have ha_le : 1 + hQ_psd.isHermitian.eigenvalues a ≤
            1 + c * hQ_psd.isHermitian.eigenvalues a := by nlinarith [hlam_nn a, hc_gt]
        have hs_nn : 0 ≤ ∏ i ∈ s, (1 + hQ_psd.isHermitian.eigenvalues i) :=
          Finset.prod_nonneg fun i _ ↦ by linarith [hlam_nn i]
        exact mul_le_mul ha_le ih hs_nn (le_trans ha_nn ha_le)
    have hp1 : 0 < ∏ i ∈ Finset.univ.erase i₀, (1 + hQ_psd.isHermitian.eigenvalues i) :=
      Finset.prod_pos fun i _ ↦ by linarith [hlam_nn i]
    have h1_lt : 1 + hQ_psd.isHermitian.eigenvalues i₀ <
        1 + c * hQ_psd.isHermitian.eigenvalues i₀ := by nlinarith [hi₀, hc_gt]
    calc (1 + hQ_psd.isHermitian.eigenvalues i₀) *
          ∏ i ∈ Finset.univ.erase i₀, (1 + hQ_psd.isHermitian.eigenvalues i)
        < (1 + c * hQ_psd.isHermitian.eigenvalues i₀) *
            ∏ i ∈ Finset.univ.erase i₀, (1 + hQ_psd.isHermitian.eigenvalues i) :=
          mul_lt_mul_of_pos_right h1_lt hp1
      _ ≤ (1 + c * hQ_psd.isHermitian.eigenvalues i₀) *
            ∏ i ∈ Finset.univ.erase i₀, (1 + c * hQ_psd.isHermitian.eigenvalues i) :=
          mul_le_mul_of_nonneg_left (hle _) (by nlinarith [hi₀, hc_gt])
  have hprod_pos : 0 < ∏ i : Fin N_ID, (1 + hQ_psd.isHermitian.eigenvalues i) :=
    Finset.prod_pos fun i _ ↦ by linarith [hlam_nn i]
  have hrate_lt : achievableRate σ_ID_sq H_ID S < achievableRate σ_ID_sq H_ID S' := by
    have hQ1 : ((1 / σ_ID_sq : ℝ) : ℂ) • ((H_ID * V₁) * S₁ * (H_ID * V₁)ᴴ) = Q := rfl
    have hQc : ((1 / σ_ID_sq : ℝ) : ℂ) • ((c : ℂ) • ((H_ID * V₁) * S₁ * (H_ID * V₁)ᴴ)) =
        (c : ℂ) • Q := smul_comm _ _ _
    rw [achievableRate_def, achievableRate_def, hR_S, hR_S', hQ1, hQc, h1, hc]
    exact (Real.strictMonoOn_logb one_lt_two) hprod_pos (lt_trans hprod_pos hprod_lt) hprod_lt
  exact ⟨S', hS'_psd, hEH', hS'_tr.le, hrate_lt⟩

/-!
### Section VI, Fig. 6: ULA Orthogonality, Pareto Collapse ($\gamma = 0$),
and Conflict ($\gamma = 1$)
-/

/-- ULA steering vectors at angles $\theta_1, \theta_2$ are orthogonal whenever
$M(\sin\theta_2 - \sin\theta_1) = 2k$ for an integer $k$ with $M \nmid k$. -/
theorem dotProduct_star_ulaSteeringVec_eq_zero {M : ℕ} (_hM : 0 < M) {θ₁ θ₂ : ℝ} {k : ℤ}
    (hdiff : (M : ℝ) * (Real.sin θ₂ - Real.sin θ₁) = 2 * (k : ℝ))
    (hndiv : ¬ ((M : ℤ) ∣ k)) :
    star (ulaSteeringVec M θ₁) ⬝ᵥ ulaSteeringVec M θ₂ = 0 := by
  let δ : ℝ := Real.pi * (Real.sin θ₂ - Real.sin θ₁)
  let r : ℂ := Complex.exp (Complex.I * (δ : ℂ))
  let c : ℂ := Complex.exp (-Complex.I * ((((M : ℝ) - 1) / 2 * δ : ℝ) : ℂ))
  have hterm : ∀ i : Fin M,
      star (ulaSteeringVec M θ₁ i) * ulaSteeringVec M θ₂ i = c * r ^ (i : ℕ) := fun i ↦ by
    rw [ulaSteeringVec_apply, ulaSteeringVec_apply, RCLike.star_def,
      ← Complex.exp_conj, ← Complex.exp_add]
    have hconj : (starRingEnd ℂ) (Complex.I * ((ulaPhaseOffset M i * Real.sin θ₁ : ℝ) : ℂ)) =
        -Complex.I * ((ulaPhaseOffset M i * Real.sin θ₁ : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [hconj, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    simp only [ulaPhaseOffset_apply, δ, Complex.ofReal_mul, Complex.ofReal_sub,
      Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  have hsum_eq : star (ulaSteeringVec M θ₁) ⬝ᵥ ulaSteeringVec M θ₂ =
      c * ∑ i ∈ Finset.range M, r ^ i := by
    rw [dotProduct]
    simp_rw [Pi.star_apply, hterm]
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ r ^ i) M]
  have hrM : r ^ M = 1 := by
    have hMd : (M : ℝ) * δ = (k : ℝ) * (2 * Real.pi) := by
      dsimp [δ]
      calc (M : ℝ) * (Real.pi * (Real.sin θ₂ - Real.sin θ₁))
          = Real.pi * ((M : ℝ) * (Real.sin θ₂ - Real.sin θ₁)) := by ring
        _ = Real.pi * (2 * (k : ℝ)) := by rw [hdiff]
        _ = (k : ℝ) * (2 * Real.pi) := by ring
    dsimp [r]
    rw [← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (Complex.I * (δ : ℂ)) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      have hc := congrArg (fun t : ℝ ↦ (t : ℂ) * Complex.I) hMd
      push_cast at hc
      linear_combination hc
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hr_ne : r ≠ 1 := by
    intro hr1
    have hre : r.re = 1 := by rw [hr1]; rfl
    have hcos : Real.cos δ = 1 := by
      have hr_eq : r = Complex.exp ((δ : ℂ) * Complex.I) := by dsimp [r]; rw [mul_comm]
      rw [hr_eq, Complex.exp_ofReal_mul_I_re] at hre
      exact hre
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff δ).mp hcos
    have hMn : (k : ℝ) = (M : ℝ) * (n : ℝ) := by
      have h1 : (M : ℝ) * δ = (k : ℝ) * (2 * Real.pi) := by
        dsimp [δ]
        calc (M : ℝ) * (Real.pi * (Real.sin θ₂ - Real.sin θ₁))
            = Real.pi * ((M : ℝ) * (Real.sin θ₂ - Real.sin θ₁)) := by ring
          _ = Real.pi * (2 * (k : ℝ)) := by rw [hdiff]
          _ = (k : ℝ) * (2 * Real.pi) := by ring
      rw [← hn] at h1
      have hpi : (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
      exact mul_right_cancel₀ hpi (by linarith)
    have hMk : (k : ℤ) = (M : ℤ) * n := by exact_mod_cast hMn
    exact hndiv ⟨n, hMk⟩
  have hgeom : ∑ i ∈ Finset.range M, r ^ i = 0 := by
    have hm := mul_geom_sum r M
    rw [hrM, sub_self] at hm
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hr_ne)
  rw [hsum_eq, hgeom, mul_zero]

/-- Conjugate symmetric version of `dotProduct_star_ulaSteeringVec_eq_zero`. -/
theorem dotProduct_ulaSteeringVec_star_eq_zero {M : ℕ} (hM : 0 < M) {θ₁ θ₂ : ℝ} {k : ℤ}
    (hdiff : (M : ℝ) * (Real.sin θ₂ - Real.sin θ₁) = 2 * (k : ℝ))
    (hndiv : ¬ ((M : ℤ) ∣ k)) :
    ulaSteeringVec M θ₁ ⬝ᵥ star (ulaSteeringVec M θ₂) = 0 := by
  rw [dotProduct_comm]
  exact dotProduct_star_ulaSteeringVec_eq_zero hM (k := -k) (by push_cast; linarith)
    fun ⟨d, hd⟩ ↦ hndiv ⟨-d, by linarith⟩

/-- **Fig. 6 ($\gamma = 0$) Pareto Collapse**: when the point target, ID receiver, and EH receiver
share the same LoS angle $\theta$ ($\cos\theta \neq 0$), `pointCMinCovariance M P θ` simultaneously
minimizes $\mathrm{CRB}_1$, maximizes $R$, maximizes $E$, and solves $(\mathrm{P}1)$ at all
achievable thresholds. -/
theorem gamma_zero_pareto_collapse {M N_S L : ℕ} {σ_S_sq σ_ID_sq P θ : ℝ} {α α_ID α_EH : ℂ}
    (hM : 1 < M) (hMNS : M ≤ N_S) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hα : α ≠ 0) (hα_ID : α_ID ≠ 0) (hα_EH : α_EH ≠ 0) (hL : 0 < L) (hP : 0 < P)
    (hcos : Real.cos θ ≠ 0) :
    let A := pointTargetSteeringMatrix M N_S θ
    let Adot := pointTargetDerivMatrix M N_S θ
    let H_ID := α_ID • Matrix.replicateRow (Fin 1) (ulaSteeringVec M θ)
    let H_EH := α_EH • Matrix.replicateRow (Fin 1) (ulaSteeringVec M θ)
    let S_cmin := pointCMinCovariance M P θ
    S_cmin.PosSemidef ∧ RCLike.re S_cmin.trace ≤ P ∧
    pointTargetCRB σ_S_sq α L A Adot S_cmin = pointCMinValue M N_S σ_S_sq α L P θ ∧
    (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
      0 < crb1Denom A Adot S → pointTargetCRB σ_S_sq α L A Adot S_cmin ≤
        pointTargetCRB σ_S_sq α L A Adot S) ∧
    (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_cmin) ∧
    (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
      harvestedEnergy H_EH S ≤ harvestedEnergy H_EH S_cmin) ∧
    (∀ Γ_EH Γ_S : ℝ, Γ_EH ≤ harvestedEnergy H_EH S_cmin →
      pointCMinValue M N_S σ_S_sq α L P θ ≤ Γ_S →
      IsOptimalP1 σ_S_sq σ_ID_sq α L A Adot H_ID H_EH Γ_EH Γ_S P S_cmin) := by
  intro A Adot H_ID H_EH S_cmin
  have hM_pos : 0 < M := by omega
  have hNS_gt : 1 < N_S := by omega
  have h1 : star (![(1 : ℂ)]) ⬝ᵥ ![(1 : ℂ)] = ((1 : ℕ) : ℂ) := by simp [dotProduct]
  have hH_ID_eq : H_ID = α_ID • Matrix.vecMulVec ![(1 : ℂ)] (ulaSteeringVec M θ) := by
    dsimp [H_ID]; rw [replicateRow_eq_vecMulVec]
  have hH_EH_eq : H_EH = α_EH • Matrix.vecMulVec ![(1 : ℂ)] (ulaSteeringVec M θ) := by
    dsimp [H_EH]; rw [replicateRow_eq_vecMulVec]
  have hCR := colocated_CR_cmin_rmax_coincide (M := M) (N_S := N_S) (N_ID := 1) (N_EH := 1)
    (σ_S_sq := σ_S_sq) (σ_ID_sq := σ_ID_sq) (P := P) (θ := θ) (Γ_EH := 0) (Γ_S := 1)
    (α := α) (α_ID := α_ID) (L := L) H_EH hM_pos hNS_gt one_pos hσ_S hσ_ID hα hα_ID hL one_pos
    hP hcos h1
  have hCE := colocated_CE_cmin_emax_coincide (M := M) (N_S := N_S) (N_EH := 1)
    (σ_S_sq := σ_S_sq) (σ_ID_sq := σ_ID_sq) (P := P) (θ := θ) (Γ_EH := 0) (Γ_S := 1)
    (α := α) (α_EH := α_EH) (L := L) (star (ulaSteeringVec M θ)) hM_pos hNS_gt one_pos hσ_S hσ_ID
    hα hα_EH hL one_pos hP hcos h1
  have hS_psd := hCR.1.1
  have hS_tr := hCR.1.2.1
  have hS_crb : pointTargetCRB σ_S_sq α L A Adot S_cmin = pointCMinValue M N_S σ_S_sq α L P θ :=
    hCR.1.2.2.1
  have hR_max : ∀ S, S.PosSemidef → RCLike.re S.trace ≤ P →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_cmin := fun S hS hTr ↦ by
    rw [hH_ID_eq]; exact hCR.1.2.2.2 S hS hTr
  have hE_max : ∀ S, S.PosSemidef → RCLike.re S.trace ≤ P →
      harvestedEnergy H_EH S ≤ harvestedEnergy H_EH S_cmin := fun S hS hTr ↦ by
    rw [hH_EH_eq]; exact hCE.1.2.2.2 S hS hTr
  have hcr_pos : 0 < ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2 :=
    sum_ulaPhaseOffset_mul_cos_sq_pos hNS_gt hcos
  have hden_cmin : 0 < crb1Denom A Adot S_cmin := by
    let s : Fin M → ℂ :=
      fun k ↦ ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * star (ulaSteeringVec M θ k)
    have hPM : 0 < P / (M : ℝ) := div_pos hP (Nat.cast_pos.mpr hM_pos)
    have hS_r1 : S_cmin = Matrix.vecMulVec s (star s) := by
      ext i j
      have hsj : (star s) j = ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * ulaSteeringVec M θ j := by
        simp [s]
      dsimp only [S_cmin]
      rw [pointCMinCovariance_apply, vecMulVec_apply, hsj]; dsimp only [s]
      have hsq : ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) =
          ((P / (M : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hPM.le]
      rw [← hsq]; ring
    rw [hS_r1, crb1Denom_pointTarget_vecMulVec]
    have hdot_ne : ulaSteeringVec M θ ⬝ᵥ s ≠ 0 := by
      have : ulaSteeringVec M θ ⬝ᵥ s = ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) * (M : ℂ) := by
        have hsum : ulaSteeringVec M θ ⬝ᵥ s =
            ((Real.sqrt (P / (M : ℝ)) : ℝ) : ℂ) *
              (ulaSteeringVec M θ ⬝ᵥ star (ulaSteeringVec M θ)) := by
          simp [dotProduct, s, Finset.mul_sum, mul_left_comm]
        rw [hsum, dotProduct_ulaSteeringVec_star_self]
      rw [this]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hPM))
        (Nat.cast_ne_zero.mpr hM_pos.ne')
    have hns_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnorm_pos : 0 < (‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2) ^ 2 :=
      pow_pos (pow_pos (norm_pos_iff.mpr hdot_ne) 2) 2
    exact mul_pos (mul_pos hns_pos hcr_pos) hnorm_pos
  refine ⟨hS_psd, hS_tr, hS_crb, fun S hS hTr hDen ↦ ?_, hR_max, hE_max, ?_⟩
  · rw [hS_crb]
    exact pointCMinValue_le_pointTargetCRB hM hMNS hσ_S hα hL hP hcos hS hTr hDen
  · intro Γ_EH Γ_S hEH_le hCRB_le
    rw [isOptimalP1_def, isFeasibleP1_def]
    refine ⟨⟨hS_psd, hEH_le, hden_cmin, hS_crb ▸ hCRB_le, hS_tr⟩, fun S hFeas ↦ ?_⟩
    rw [isFeasibleP1_def] at hFeas
    exact hR_max S hFeas.1 hFeas.2.2.2.2

/-- **Fig. 6 ($\gamma = 1$) Orthogonal Conflict**: for $M \ge 5$, $\theta = 0$,
$\sin\theta_{\mathrm{ID}} = 2/M$, and $\sin\theta_{\mathrm{EH}} = 4/M$, the sensing, ID, and EH
channels are mutually orthogonal; each vertex covariance optimizes its own metric while driving
the other two metrics to zero rate, zero energy, or singular CRB denominator. -/
theorem gamma_one_orthogonal_conflict {M N_S L : ℕ} {σ_S_sq σ_ID_sq P : ℝ} {α α_ID α_EH : ℂ}
    (hM : 5 ≤ M) (hMNS : M ≤ N_S) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hα : α ≠ 0) (hα_ID : α_ID ≠ 0) (hα_EH : α_EH ≠ 0) (hL : 0 < L) (hP : 0 < P) :
    let θ : ℝ := 0
    let θ_ID : ℝ := Real.arcsin (2 / (M : ℝ))
    let θ_EH : ℝ := Real.arcsin (4 / (M : ℝ))
    let A := pointTargetSteeringMatrix M N_S θ
    let Adot := pointTargetDerivMatrix M N_S θ
    let H_ID := α_ID • Matrix.replicateRow (Fin 1) (ulaSteeringVec M θ_ID)
    let H_EH := α_EH • Matrix.replicateRow (Fin 1) (ulaSteeringVec M θ_EH)
    let S_S := pointCMinCovariance M P θ
    let S_ID := pointCMinCovariance M P θ_ID
    let S_EH := pointCMinCovariance M P θ_EH
    star (ulaSteeringVec M θ) ⬝ᵥ ulaSteeringVec M θ_ID = 0 ∧
    star (ulaSteeringVec M θ) ⬝ᵥ ulaSteeringVec M θ_EH = 0 ∧
    star (ulaSteeringVec M θ_ID) ⬝ᵥ ulaSteeringVec M θ_EH = 0 ∧
    (pointTargetCRB σ_S_sq α L A Adot S_S = pointCMinValue M N_S σ_S_sq α L P θ ∧
      (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        0 < crb1Denom A Adot S → pointTargetCRB σ_S_sq α L A Adot S_S ≤
          pointTargetCRB σ_S_sq α L A Adot S) ∧
      achievableRate σ_ID_sq H_ID S_S = 0 ∧ harvestedEnergy H_EH S_S = 0) ∧
    (achievableRate σ_ID_sq H_ID S_ID = Real.logb 2 (1 + ‖α_ID‖ ^ 2 * (P * (M : ℝ)) / σ_ID_sq) ∧
      (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_ID) ∧
      harvestedEnergy H_EH S_ID = 0 ∧ crb1Denom A Adot S_ID = 0) ∧
    (harvestedEnergy H_EH S_EH = ‖α_EH‖ ^ 2 * (P * (M : ℝ)) ∧
      (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        harvestedEnergy H_EH S ≤ harvestedEnergy H_EH S_EH) ∧
      achievableRate σ_ID_sq H_ID S_EH = 0 ∧ crb1Denom A Adot S_EH = 0) := by
  intro θ θ_ID θ_EH A Adot H_ID H_EH S_S S_ID S_EH
  have hM_pos : 0 < M := by omega
  have hM_r : (5 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := by linarith
  have hM_ne : (M : ℝ) ≠ 0 := by linarith
  have hsin_0 : Real.sin θ = 0 := Real.sin_zero
  have hsin_ID : Real.sin θ_ID = 2 / (M : ℝ) :=
    Real.sin_arcsin (by have := div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hM_nn; linarith)
      ((div_le_one (by linarith)).mpr (by linarith))
  have hsin_EH : Real.sin θ_EH = 4 / (M : ℝ) :=
    Real.sin_arcsin (by have := div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM_nn; linarith)
      ((div_le_one (by linarith)).mpr (by linarith))
  have hnd1 : ¬ ((M : ℤ) ∣ 1) := fun ⟨d, hd⟩ ↦ by
    rcases le_or_gt d 0 with h | h <;> nlinarith [show (5 : ℤ) ≤ M from by exact_mod_cast hM]
  have hnd2 : ¬ ((M : ℤ) ∣ 2) := fun ⟨d, hd⟩ ↦ by
    rcases le_or_gt d 0 with h | h <;> nlinarith [show (5 : ℤ) ≤ M from by exact_mod_cast hM]
  have ho_0_ID : star (ulaSteeringVec M θ) ⬝ᵥ ulaSteeringVec M θ_ID = 0 :=
    dotProduct_star_ulaSteeringVec_eq_zero hM_pos
      (by rw [hsin_0, hsin_ID, sub_zero, mul_div_cancel₀ _ hM_ne]; norm_num) hnd1
  have ho_0_EH : star (ulaSteeringVec M θ) ⬝ᵥ ulaSteeringVec M θ_EH = 0 :=
    dotProduct_star_ulaSteeringVec_eq_zero hM_pos
      (by rw [hsin_0, hsin_EH, sub_zero, mul_div_cancel₀ _ hM_ne]; norm_num) hnd2
  have ho_ID_EH : star (ulaSteeringVec M θ_ID) ⬝ᵥ ulaSteeringVec M θ_EH = 0 :=
    dotProduct_star_ulaSteeringVec_eq_zero hM_pos (k := 1)
      (by rw [hsin_ID, hsin_EH]; field_simp [hM_ne]; norm_num) hnd1
  have ho_ID_0 : ulaSteeringVec M θ_ID ⬝ᵥ star (ulaSteeringVec M θ) = 0 := by
    simpa [dotProduct_comm] using ho_0_ID
  have ho_EH_0 : ulaSteeringVec M θ_EH ⬝ᵥ star (ulaSteeringVec M θ) = 0 := by
    simpa [dotProduct_comm] using ho_0_EH
  have ho_EH_ID : ulaSteeringVec M θ_EH ⬝ᵥ star (ulaSteeringVec M θ_ID) = 0 := by
    simpa [dotProduct_comm] using ho_ID_EH
  have ho_0_ID' : ulaSteeringVec M θ ⬝ᵥ star (ulaSteeringVec M θ_ID) = 0 :=
    dotProduct_ulaSteeringVec_star_eq_zero hM_pos
      (by rw [hsin_0, hsin_ID, sub_zero, mul_div_cancel₀ _ hM_ne]; norm_num) hnd1
  have ho_0_EH' : ulaSteeringVec M θ ⬝ᵥ star (ulaSteeringVec M θ_EH) = 0 :=
    dotProduct_ulaSteeringVec_star_eq_zero hM_pos
      (by rw [hsin_0, hsin_EH, sub_zero, mul_div_cancel₀ _ hM_ne]; norm_num) hnd2
  have ho_ID_EH' : ulaSteeringVec M θ_ID ⬝ᵥ star (ulaSteeringVec M θ_EH) = 0 :=
    dotProduct_ulaSteeringVec_star_eq_zero hM_pos (k := 1)
      (by rw [hsin_ID, hsin_EH]; field_simp [hM_ne]; norm_num) hnd1
  have hquad_zero : ∀ {θ₁ θ₂ : ℝ},
      ulaSteeringVec M θ₁ ⬝ᵥ star (ulaSteeringVec M θ₂) = 0 →
      ulaSteeringVec M θ₁ ⬝ᵥ (pointCMinCovariance M P θ₂ *ᵥ star (ulaSteeringVec M θ₁)) = 0 := by
    intro θ₁ θ₂ h12
    rw [pointCMinCovariance_def, Matrix.smul_mulVec, dotProduct_smul]
    have hvmv : Matrix.vecMulVec (star (ulaSteeringVec M θ₂)) (ulaSteeringVec M θ₂) *ᵥ
        star (ulaSteeringVec M θ₁) =
        (ulaSteeringVec M θ₂ ⬝ᵥ star (ulaSteeringVec M θ₁)) • star (ulaSteeringVec M θ₂) := by
      ext i; simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hvmv, dotProduct_smul, h12, smul_zero, smul_zero]
  have hcrb_denom_zero : ∀ {θ₁ : ℝ},
      ulaSteeringVec M θ ⬝ᵥ star (ulaSteeringVec M θ₁) = 0 →
      crb1Denom A Adot (pointCMinCovariance M P θ₁) = 0 := fun {θ₁} h01 ↦ by
    have hAA : crb1TraceAA A (pointCMinCovariance M P θ₁) = 0 := by
      rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix, Matrix.smul_mul,
        Matrix.trace_smul, trace_vecMulVec_star_mul, hquad_zero h01, smul_zero, map_zero]
    have hAdotA : crb1TraceAdotA A Adot (pointCMinCovariance M P θ₁) = 0 := by
      rw [crb1TraceAdotA_def, conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix,
        Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_star_mul, pointCMinCovariance_def,
        Matrix.smul_mulVec]
      have hleft : ulaSteeringVec M θ ⬝ᵥ
          (Matrix.vecMulVec (star (ulaSteeringVec M θ₁)) (ulaSteeringVec M θ₁) *ᵥ
            star (ulaSteeringDerivVec M θ)) = 0 := by
        calc ulaSteeringVec M θ ⬝ᵥ
              (Matrix.vecMulVec (star (ulaSteeringVec M θ₁)) (ulaSteeringVec M θ₁) *ᵥ
                star (ulaSteeringDerivVec M θ))
            = (ulaSteeringVec M θ ⬝ᵥ star (ulaSteeringVec M θ₁)) *
                (ulaSteeringVec M θ₁ ⬝ᵥ star (ulaSteeringDerivVec M θ)) := by
              simp only [dotProduct, Matrix.mulVec, vecMulVec_apply, Finset.mul_sum,
                Finset.sum_mul]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [h01, zero_mul]
      rw [dotProduct_smul, hleft, smul_zero, smul_zero]
    rw [crb1Denom_def, hAA, hAdotA]; simp
  have h1 : star (![(1 : ℂ)]) ⬝ᵥ ![(1 : ℂ)] = ((1 : ℕ) : ℂ) := by simp [dotProduct]
  have hCR_S := gamma_zero_pareto_collapse (M := M) (N_S := N_S) (L := L) (σ_S_sq := σ_S_sq)
    (σ_ID_sq := σ_ID_sq) (P := P) (θ := θ) (α := α) (α_ID := α_ID) (α_EH := α_EH)
    (by omega) hMNS hσ_S hσ_ID hα hα_ID hα_EH hL hP (by simp [θ])
  have hCR_ID := colocated_CR_cmin_rmax_coincide (M := M) (N_S := N_S) (N_ID := 1) (N_EH := 1)
    (σ_S_sq := σ_S_sq) (σ_ID_sq := σ_ID_sq) (P := P) (θ := θ_ID) (Γ_EH := 0) (Γ_S := 1)
    (α := α) (α_ID := α_ID) (L := L) H_EH hM_pos (by omega) one_pos hσ_S hσ_ID hα hα_ID hL
    one_pos hP (by
      intro hc
      have := Real.sin_sq_add_cos_sq θ_ID
      rw [hsin_ID, hc, zero_pow two_ne_zero, add_zero] at this
      have h2m_nn : (0 : ℝ) ≤ 2 / (M : ℝ) := div_nonneg (by norm_num) hM_nn
      have hsq : (2 / (M : ℝ)) ^ 2 ≤ (2 / 5 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_r)
      linarith) h1
  have hCE_EH := colocated_CE_cmin_emax_coincide (M := M) (N_S := N_S) (N_EH := 1)
    (σ_S_sq := σ_S_sq) (σ_ID_sq := σ_ID_sq) (P := P) (θ := θ_EH) (Γ_EH := 0) (Γ_S := 1)
    (α := α) (α_EH := α_EH) (L := L) (star (ulaSteeringVec M θ_EH)) hM_pos (by omega) one_pos hσ_S
    hσ_ID hα hα_EH hL one_pos hP (by
      intro hc
      have := Real.sin_sq_add_cos_sq θ_EH
      rw [hsin_EH, hc, zero_pow two_ne_zero, add_zero] at this
      have h4m_nn : (0 : ℝ) ≤ 4 / (M : ℝ) := div_nonneg (by norm_num) hM_nn
      have hsq : (4 / (M : ℝ)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hM_r)
      linarith) h1
  refine ⟨ho_0_ID, ho_0_EH, ho_ID_EH, ?_, ?_, ?_⟩
  · refine ⟨hCR_S.2.2.1, hCR_S.2.2.2.1, ?_, ?_⟩
    · rw [achievableRate_smul_replicateRow_fin1, hquad_zero ho_ID_0]; simp
    · rw [harvestedEnergy_smul_replicateRow_fin1, hquad_zero ho_EH_0]; simp
  · refine ⟨?_, fun S hS hTr ↦ ?_, ?_, hcrb_denom_zero ho_0_ID'⟩
    · rw [achievableRate_smul_replicateRow_fin1, quadratic_pointCMinCovariance hM_pos P θ_ID]
    · dsimp [H_ID] at *; rw [replicateRow_eq_vecMulVec]
      exact hCR_ID.1.2.2.2 S hS hTr
    · rw [harvestedEnergy_smul_replicateRow_fin1, hquad_zero ho_EH_ID]; simp
  · refine ⟨?_, fun S hS hTr ↦ ?_, ?_, hcrb_denom_zero ho_0_EH'⟩
    · rw [harvestedEnergy_smul_replicateRow_fin1, quadratic_pointCMinCovariance hM_pos P θ_EH]
    · dsimp [H_EH] at *; rw [replicateRow_eq_vecMulVec]
      exact hCE_EH.1.2.2.2 S hS hTr
    · rw [achievableRate_smul_replicateRow_fin1, hquad_zero ho_ID_EH']; simp

/-! ### Section VI, Fig. 7: Extended-Target Rank-Deficiency Obstructions and Limits -/

/-- For $M > 1$, the rank-one E-max covariance $\boldsymbol{S}_{\mathrm{EH}} =
P \boldsymbol{v}_{\mathrm{EH},1}\boldsymbol{v}_{\mathrm{EH},1}^H$ has zero determinant. -/
theorem ehMaxCovariance_det_eq_zero_of_one_lt {M : ℕ} (hM : 1 < M) (P : ℝ) (v_EH : Fin M → ℂ) :
    (ehMaxCovariance P v_EH).det = 0 := by
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  have hi_ne : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases h0 : v_EH i₀ = 0
  · let x : Fin M → ℂ := Pi.single i₀ 1
    have hx : x ≠ 0 := fun hx0 ↦ by have := congrFun hx0 i₀; simp [x] at this
    have hSx : ehMaxCovariance P v_EH *ᵥ x = 0 := by
      ext i; simp only [ehMaxCovariance_apply, Matrix.mulVec, dotProduct, x]
      rw [Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb])
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem)]
      simp [h0]
    exact (not_posDef_of_mulVec_eq_zero hx hSx).1
  · let x : Fin M → ℂ :=
      Pi.single i₁ (star (v_EH i₀)) - Pi.single i₀ (star (v_EH i₁))
    have hx : x ≠ 0 := fun hx0 ↦ by
      have h1 := congrFun hx0 i₁
      simp only [x, Pi.sub_apply, Pi.single_apply, hi_ne, ↓reduceIte, sub_zero,
        Pi.zero_apply] at h1
      exact h0 (star_eq_zero.mp h1)
    have hdot : star v_EH ⬝ᵥ x = 0 := by
      simp only [dotProduct, Pi.star_apply, x, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single i₁ (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ i₁) h),
        Finset.sum_eq_single i₀ (fun b _ hb ↦ by simp [hb])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      simp [mul_comm]
    have hSx : ehMaxCovariance P v_EH *ᵥ x = 0 := by
      ext i
      calc (ehMaxCovariance P v_EH *ᵥ x) i
          = (P : ℂ) * v_EH i * (star v_EH ⬝ᵥ x) := by
            simp only [Matrix.mulVec, dotProduct, ehMaxCovariance_apply, Pi.star_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hdot, mul_zero]
    exact (not_posDef_of_mulVec_eq_zero hx hSx).1

/-- For $M > 1$, the rank-one E-max covariance is never positive definite and never feasible for
$(\mathrm{P}2)$ (`Fig. 7(a)–(b)`, Section V-A). -/
theorem ehMaxCovariance_not_posDef_of_one_lt {M N_S N_EH L : ℕ} (hM : 1 < M) (P : ℝ)
    (v_EH : Fin M → ℂ) (σ_S_sq : ℝ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S : ℝ) :
    ¬ (ehMaxCovariance P v_EH).PosDef ∧
      ¬ IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (ehMaxCovariance P v_EH) := by
  have hdet := ehMaxCovariance_det_eq_zero_of_one_lt hM P v_EH
  have hnpd : ¬ (ehMaxCovariance P v_EH).PosDef := fun hpd ↦ by
    have hunit : IsUnit (ehMaxCovariance P v_EH).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
    rw [hdet] at hunit; exact not_isUnit_zero hunit
  exact ⟨hnpd, fun hF ↦ by rw [isFeasibleP2_def] at hF; exact hnpd hF.1⟩

/-- Any factored covariance $\boldsymbol{V} \boldsymbol{A} \boldsymbol{V}^H$ with rank bound
$r < M$ is singular, non-positive-definite, and infeasible for $(\mathrm{P}2)$. -/
theorem mul_mul_conjTranspose_not_posDef_of_lt {M r N_S N_EH L : ℕ} (hrM : r < M)
    (V : Matrix (Fin M) (Fin r) ℂ) (A : Matrix (Fin r) (Fin r) ℂ)
    (σ_S_sq : ℝ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) :
    (V * A * Vᴴ).det = 0 ∧ ¬ (V * A * Vᴴ).PosDef ∧
      ¬ IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (V * A * Vᴴ) := by
  obtain ⟨x, hx, hVx⟩ := exists_mulVec_eq_zero_of_lt hrM V
  have hSx : (V * A * Vᴴ) *ᵥ x = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVx, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  exact ⟨(not_posDef_of_mulVec_eq_zero hx hSx).1, (not_posDef_of_mulVec_eq_zero hx hSx).2.1,
    (not_posDef_of_mulVec_eq_zero hx hSx).2.2 N_S N_EH L σ_S_sq H_EH Γ_EH Γ_S P⟩

/-- **Fig. 7(a) R-E Edge Rank-Deficiency Obstruction**: whenever $N_{\mathrm{ID}} + N_{\mathrm{EH}}
< M$ (for example $M = 6$, $N_{\mathrm{ID}} = N_{\mathrm{EH}} = 2$) and
$\boldsymbol{H}_{\mathrm{ID}} \neq \boldsymbol{0}$, every R-E edge optimal transmit covariance
matrix is singular ($\det(\boldsymbol{S}) = 0$, not positive definite) and hence infeasible for
$(\mathrm{P}2)$. -/
theorem re_edge_optimal_not_posDef_of_combined_lt {M N_ID N_EH N_S L : ℕ}
    (hNM : N_ID + N_EH < M) (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (hH_ID : H_ID ≠ 0)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) {σ_ID_sq σ_S_sq Γ_EH Γ_S P : ℝ}
    (hσ_ID : 0 < σ_ID_sq) (hP : 0 < P) {S_re : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleREEdge H_EH Γ_EH P S_re)
    (hMax : ∀ S : Matrix (Fin M) (Fin M) ℂ, IsFeasibleREEdge H_EH Γ_EH P S →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_re) :
    S_re.det = 0 ∧ ¬ S_re.PosDef ∧
      ¬ IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S_re := by
  rw [isFeasibleREEdge_def] at hFeas
  obtain ⟨r, d, hrd, U, V₁, V₀, _, _, hUU, h₁₁, h₀₀, h₁₀, h₀₁, hsum, _, hHV₀⟩ :=
    exists_matrix_thin_svd (combinedChannel H_ID H_EH)
  have hinj : Function.Injective U.mulVecLin := fun x y hxy ↦ by
    have h1 := congrArg (fun v ↦ Uᴴ *ᵥ v) hxy
    simpa [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] using h1
  have hr_le : r ≤ N_ID + N_EH := by
    have hfin := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at hfin
  have hd_pos : 0 < d := by omega
  obtain ⟨hID₀, hEH₀⟩ := mul_eq_zero_of_combinedChannel_mul_eq_zero hHV₀
  have hnpd : ¬ S_re.PosDef := fun hpd ↦ by
    obtain ⟨S', hS'_psd, hS'_EH, hS'_tr, hlt⟩ := not_posDef_of_nullspace_rate_opt hd_pos H_ID hH_ID
      H_EH h₁₁ h₀₀ h₁₀ h₀₁ hsum hID₀ hEH₀ hσ_ID hP hpd hFeas.2.1 hFeas.2.2
    have hS'_edge : IsFeasibleREEdge H_EH Γ_EH P S' := by
      rw [isFeasibleREEdge_def]; exact ⟨hS'_psd, hS'_EH, hS'_tr⟩
    exact absurd (hMax S' hS'_edge) (not_le_of_gt hlt)
  obtain ⟨x, hx, hSx⟩ : ∃ x : Fin M → ℂ, x ≠ 0 ∧ S_re *ᵥ x = 0 := by
    by_contra hnone; push Not at hnone
    exact hnpd <| Matrix.PosDef.of_dotProduct_mulVec_pos hFeas.1.isHermitian fun x hx ↦ by
      have hquad := hFeas.1.dotProduct_mulVec_nonneg x
      rcases eq_or_lt_of_le hquad with h0 | hpos
      · exfalso
        have hker := (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hFeas.1).mp h0.symm
        exact hnone x hx hker
      · exact hpos
  exact (not_posDef_of_mulVec_eq_zero hx hSx).imp id
    fun ⟨_, hp⟩ ↦ ⟨hnpd, hp N_S N_EH L σ_S_sq H_EH Γ_EH Γ_S P⟩

/-- **Fig. 7(a) R-max Rank-Deficiency Obstruction**: whenever $N_{\mathrm{ID}} < M$ and
$\boldsymbol{H}_{\mathrm{ID}} \neq \boldsymbol{0}$, every R-max optimal transmit covariance
matrix is singular ($\det(\boldsymbol{S}_{\mathrm{ID}}) = 0$, not positive definite) and hence
infeasible for $(\mathrm{P}2)$. -/
theorem rmax_optimal_not_posDef_of_lt {M N_ID N_S N_EH L : ℕ} (hNM : N_ID < M)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (hH_ID : H_ID ≠ 0) {σ_ID_sq σ_S_sq P : ℝ}
    (hσ_ID : 0 < σ_ID_sq) (hP : 0 < P) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S : ℝ)
    {S_ID : Matrix (Fin M) (Fin M) ℂ} (hS_psd : S_ID.PosSemidef) (hS_tr : RCLike.re S_ID.trace ≤ P)
    (hS_max : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_ID) :
    S_ID.det = 0 ∧ ¬ S_ID.PosDef ∧
      ¬ IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S_ID := by
  let H_EH0 : Matrix (Fin 0) (Fin M) ℂ := 0
  have hS_edge : IsFeasibleREEdge H_EH0 0 P S_ID := by
    rw [isFeasibleREEdge_def]
    exact ⟨hS_psd, harvestedEnergy_nonneg H_EH0 hS_psd, hS_tr⟩
  have hre := re_edge_optimal_not_posDef_of_combined_lt (M := M) (N_ID := N_ID) (N_EH := 0)
    (N_S := N_S) (L := L) (σ_S_sq := σ_S_sq) (by omega) H_ID hH_ID H_EH0 (Γ_EH := 0) (Γ_S := Γ_S)
    hσ_ID hP hS_edge fun S hF ↦ by
      rw [isFeasibleREEdge_def] at hF
      exact hS_max S hF.1 hF.2.2
  exact ⟨hre.1, hre.2.1, fun hF ↦ by rw [isFeasibleP2_def] at hF; exact hre.2.1 hF.1⟩

/-- **Fig. 7(a) Large-$\Gamma_{\mathrm{S}}$ Decoupling**: any R-E feasible matrix
$\boldsymbol{S}_{\mathrm{RE}}$ with $E(\boldsymbol{S}_{\mathrm{RE}}) > \Gamma_{\mathrm{EH}}$
can be approximated arbitrarily closely in rate by full-rank covariance matrices that are feasible
for $(\mathrm{P}2)$ once $\Gamma_{\mathrm{S}}$ is sufficiently large. -/
theorem fig7a_crb_inactive_limit {M N_S N_ID N_EH L : ℕ} (hM : 0 < M)
    {σ_S_sq σ_ID_sq Γ_EH P δ : ℝ} (hσ_ID : 0 < σ_ID_sq) (hP : 0 < P) (hδ : 0 < δ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    {S_re : Matrix (Fin M) (Fin M) ℂ}
    (hPSD : S_re.PosSemidef) (hEH : Γ_EH < harvestedEnergy H_EH S_re)
    (hTr : RCLike.re S_re.trace ≤ P) :
    ∃ S_eps : Matrix (Fin M) (Fin M) ℂ, S_eps.PosDef ∧ Γ_EH ≤ harvestedEnergy H_EH S_eps ∧
      RCLike.re S_eps.trace ≤ P ∧ achievableRate σ_ID_sq H_ID S_re - δ <
        achievableRate σ_ID_sq H_ID S_eps ∧
      ∀ Γ_S : ℝ, extendedTargetCRB N_S σ_S_sq L S_eps ≤ Γ_S →
        (IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S_eps ↔
          IsFeasibleREEdge H_EH Γ_EH P S_eps) := by
  let S_iso : Matrix (Fin M) (Fin M) ℂ := ((P / (M : ℝ) : ℝ) : ℂ) • 1
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hS_iso_pd : S_iso.PosDef := by
    rw [show S_iso = (P / (M : ℝ)) • (1 : Matrix (Fin M) (Fin M) ℂ) by simp [S_iso]]
    exact (Matrix.PosDef.one (n := Fin M)).smul (div_pos hP hM_r)
  have hS_iso_tr : RCLike.re S_iso.trace = P := by
    simp [S_iso, Matrix.trace_one, div_mul_cancel₀ P hM_r.ne']
  let mix : ℝ → Matrix (Fin M) (Fin M) ℂ := fun ε ↦ (1 - ε) • S_re + ε • S_iso
  let eps : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have heps_pos : ∀ n : ℕ, 0 < eps n := fun n ↦ by dsimp [eps]; positivity
  have heps_lt1 : ∀ n : ℕ, eps n < 1 := fun n ↦ by
    dsimp [eps]
    have hgt : (1 : ℝ) < (n : ℝ) + 2 := by linarith
    exact (div_lt_one (by linarith)).mpr hgt
  have htend_eps : Filter.Tendsto eps Filter.atTop (nhds 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [eps, Function.comp_def, Nat.cast_add, Nat.cast_one, add_assoc,
      one_add_one_eq_two] using h
  have htend : Filter.Tendsto (fun n : ℕ ↦ mix (eps n)) Filter.atTop (nhdsWithin S_re
      {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
    · have hcont : Continuous mix :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hlim : mix 0 = S_re := by simp [mix]
      exact hlim ▸ (hcont.continuousAt.tendsto.comp htend_eps)
    · exact (hPSD.smul (sub_nonneg.mpr (heps_lt1 n).le)).add
        (hS_iso_pd.posSemidef.smul (heps_pos n).le)
  have hrate_tend : Filter.Tendsto (fun n : ℕ ↦ achievableRate σ_ID_sq H_ID (mix (eps n)))
      Filter.atTop (nhds (achievableRate σ_ID_sq H_ID S_re)) :=
    ((continuousOn_achievableRate hσ_ID H_ID).continuousWithinAt hPSD).tendsto.comp htend
  have hcont_eh : Filter.Tendsto (fun n : ℕ ↦ (1 - eps n) * harvestedEnergy H_EH S_re)
      Filter.atTop (nhds (harvestedEnergy H_EH S_re)) := by
    have hcont : Continuous (fun ε : ℝ ↦ (1 - ε) * harvestedEnergy H_EH S_re) :=
      (continuous_const.sub continuous_id).mul continuous_const
    have h0 : (1 - (0 : ℝ)) * harvestedEnergy H_EH S_re = harvestedEnergy H_EH S_re := by ring
    simpa [Function.comp_def, h0] using hcont.continuousAt.tendsto.comp htend_eps
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      achievableRate σ_ID_sq H_ID S_re - δ < achievableRate σ_ID_sq H_ID (mix (eps n)) ∧
      Γ_EH ≤ (1 - eps n) * harvestedEnergy H_EH S_re :=
    (hrate_tend.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))).and
      (hcont_eh.eventually (Ici_mem_nhds hEH))
  obtain ⟨n, hrate_gt, hEH_ge⟩ := hev.exists
  let ε : ℝ := eps n
  have hε_pos : 0 < ε := heps_pos n
  have hε_lt1 : ε < 1 := heps_lt1 n
  let S_eps := mix ε
  have hS_eps_pd : S_eps.PosDef := by
    rw [show S_eps = ε • S_iso + (1 - ε) • S_re by dsimp [S_eps, mix]; rw [add_comm]]
    exact (hS_iso_pd.smul hε_pos).add_posSemidef (hPSD.smul (sub_nonneg.mpr hε_lt1.le))
  have hS_eps_EH : Γ_EH ≤ harvestedEnergy H_EH S_eps := by
    have hlin : harvestedEnergy H_EH S_eps =
        (1 - ε) * harvestedEnergy H_EH S_re + ε * harvestedEnergy H_EH S_iso := by
      simp only [S_eps, mix, harvestedEnergy_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
    linarith [mul_nonneg hε_pos.le (harvestedEnergy_nonneg H_EH hS_iso_pd.posSemidef)]
  have hS_eps_tr : RCLike.re S_eps.trace ≤ P := by
    simp only [S_eps, mix, Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re,
      hS_iso_tr]
    nlinarith [hε_pos, hε_lt1]
  exact ⟨S_eps, hS_eps_pd, hS_eps_EH, hS_eps_tr, hrate_gt, fun Γ_S hCRB ↦
    isFeasibleP2_iff_isFeasibleREEdge_of_crb_inactive N_S σ_S_sq L H_EH Γ_EH Γ_S P S_eps
      hS_eps_pd hCRB⟩

/-- **Fig. 7(b) ($M = N_{\mathrm{ID}} = 2$) Contrast**: the E-max vertex remains rank-one and
infeasible for $(\mathrm{P}2)$, while a full-rank ID channel admits a positive-definite R-max
optimal covariance achieving `IsFeasibleP2` whenever the energy and CRB thresholds accommodate
it. -/
theorem fig7b_rmax_achievable_emax_unachievable_M2 {N_S N_EH L : ℕ} {σ_S_sq σ_ID_sq P : ℝ}
    (hσ_ID : 0 < σ_ID_sq) (hP : 0 < P) (v_EH : Fin 2 → ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin 2) ℂ) (Γ_EH Γ_S : ℝ) :
    ¬ (ehMaxCovariance P v_EH).PosDef ∧
    ¬ IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (ehMaxCovariance P v_EH) ∧
    (let H_ID : Matrix (Fin 2) (Fin 2) ℂ := ((2 : ℝ) : ℂ) • 1
     let S_ID : Matrix (Fin 2) (Fin 2) ℂ := ((P / 2 : ℝ) : ℂ) • 1
     S_ID.PosDef ∧ RCLike.re S_ID.trace = P ∧
     (∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
       achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_ID) ∧
     (Γ_EH ≤ harvestedEnergy H_EH S_ID → extendedTargetCRB N_S σ_S_sq L S_ID ≤ Γ_S →
       IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S_ID)) := by
  have heh := ehMaxCovariance_not_posDef_of_one_lt (N_S := N_S) (L := L) (by omega) P v_EH
    σ_S_sq H_EH Γ_EH Γ_S
  refine ⟨heh.1, heh.2, ?_⟩
  intro H_ID S_ID
  have hS_pd : S_ID.PosDef := by
    rw [show S_ID = (P / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) by simp [S_ID]]
    exact (Matrix.PosDef.one (n := Fin 2)).smul (by positivity)
  have hS_tr : RCLike.re S_ID.trace = P := by simp [S_ID, Matrix.trace_one]
  have hR_max : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_ID := fun S hS hTr ↦ by
    let Q : Matrix (Fin 2) (Fin 2) ℂ := 1 + ((4 / σ_ID_sq : ℝ) : ℂ) • S
    have hQ_pd : Q.PosDef := by
      rw [show Q = 1 + (4 / σ_ID_sq) • S by ext i j; simp [Q, Complex.real_smul]]
      exact (Matrix.PosDef.one (n := Fin 2)).add_posSemidef (hS.smul (by positivity))
    have hhad := hQ_pd.posSemidef.re_det_le_prod_re_diag
    have hdet_S : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det = Q.det := by
      congr 1; ext i j
      simp [H_ID, Q, smul_smul]; ring_nf
    have hdet_ID : RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S_ID * H_IDᴴ)).det =
        (1 + 2 * P / σ_ID_sq) ^ 2 := by
      have hmat : 1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S_ID * H_IDᴴ) =
          Matrix.diagonal (fun _ : Fin 2 ↦ ((1 + 2 * P / σ_ID_sq : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j
        · simp [H_ID, S_ID, hij, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]; ring
        · simp [H_ID, S_ID, hij]
      rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two, ← sq, ← Complex.ofReal_pow,
        RCLike.re_to_complex, Complex.ofReal_re]
    have hdiag0 : 0 ≤ RCLike.re (S 0 0) := (Complex.le_def.mp (hS.diag_nonneg (i := 0))).1
    have hdiag1 : 0 ≤ RCLike.re (S 1 1) := (Complex.le_def.mp (hS.diag_nonneg (i := 1))).1
    have htr_re : RCLike.re (S 0 0) + RCLike.re (S 1 1) ≤ P := by
      simpa [Matrix.trace, Fin.sum_univ_two] using hTr
    have hprod_re : ∏ i : Fin 2, RCLike.re (Q i i) =
        (1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) * (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1)) := by
      simp [Q, Fin.prod_univ_two]
    have hAMGM : (1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) *
        (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1)) ≤ (1 + 2 * P / σ_ID_sq) ^ 2 := by
      have hsum : (1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) +
          (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1)) ≤ 2 * (1 + 2 * P / σ_ID_sq) := by
        have h1 : (4 / σ_ID_sq) * (RCLike.re (S 0 0) + RCLike.re (S 1 1)) ≤ (4 / σ_ID_sq) * P :=
          mul_le_mul_of_nonneg_left htr_re (by positivity)
        have h2 : 1 + 4 / σ_ID_sq * RCLike.re (S 0 0) + (1 + 4 / σ_ID_sq * RCLike.re (S 1 1)) =
            2 + 4 / σ_ID_sq * (RCLike.re (S 0 0) + RCLike.re (S 1 1)) := by ring
        have h3 : 2 * (1 + 2 * P / σ_ID_sq) = 2 + 4 / σ_ID_sq * P := by ring
        linarith
      have hsq : 4 * ((1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) *
          (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1))) ≤
          ((1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) +
            (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1))) ^ 2 := by
        nlinarith [sq_nonneg ((1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) -
          (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1)))]
      have hsq2 : ((1 + (4 / σ_ID_sq) * RCLike.re (S 0 0)) +
          (1 + (4 / σ_ID_sq) * RCLike.re (S 1 1))) ^ 2 ≤ (2 * (1 + 2 * P / σ_ID_sq)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsum 2
      linarith
    have hdet_pos : 0 < RCLike.re Q.det := (Complex.pos_iff.mp hQ_pd.det_pos).1
    rw [achievableRate_def, achievableRate_def, hdet_S, hdet_ID]
    exact Real.logb_le_logb_of_le one_lt_two hdet_pos (hhad.trans (by rw [hprod_re]; exact hAMGM))
  refine ⟨hS_pd, hS_tr, hR_max, fun hEH hCRB ↦ ?_⟩
  rw [isFeasibleP2_def]; exact ⟨hS_pd, hEH, hCRB, hS_tr.le⟩

end Papers.arxiv_2211_10605
