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

public import Papers.arxiv_2211_10605.ConvexDuality
public import Papers.arxiv_2211_10605.ExtendedTarget

import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Optimal Solution to Problem (P2) with Extended Target and Low-SNR Analysis

Formalization of Section V-A, Section V-B, Appendix B, and Appendix C of Chen, Hua, Xu, and Ng,
*"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing, Communication, and
Powering"* (`arXiv:2211.10605v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_10605.combinedChannel`, `H_ID_tilde`, `H_EH_tilde`,
  `reconstructP2BlockCov`, `reconstructP2Cov`, `IsFeasibleP2_1`, `IsOptimalP2_1`,
  `IsFeasibleP2_2`, `IsOptimalP2_2`, `prop3_p2_equiv_p2_2`, `prop3_reconstruct_optimal`:
  combined/projected channels, eqs. (28)–(31), Proposition 3, and Remark 2.
* `Papers.arxiv_2211_10605.lowSNRRate`, `IsFeasibleP3`, `IsOptimalP3`, `lowSNRDualE`,
  `lowSNRLagrangian`, `lowSNRDualFunc`, `lem4_lowSNRDualE_posSemidef_of_bddAbove`,
  `lowSNRS1Opt`, `lowSNRP0Opt`, `prop4_lagrangian_max_eq_Slow`, `lowSNRDualFunc_subgradient`,
  `lowSNRDualE_minEig_subgradient`, `exists_strong_duality_multipliers_P3`, `prop4_optimalP3`,
  `posDef_reconstructP2Cov_lowSNROpt`: $(\mathrm{P}3)$, Lemma 4, eq. (33), and Prop. 4.
* `Papers.arxiv_2211_10605.erratum_r_eq_M_slack_crb_counterexample`:
  explicit $r = M = 2$ slack-CRB counterexample to Proposition 4.

## Source correspondence & errata

* Section V-A & Appendix B: `prop3_p2_equiv_p2_2`,
  `prop3_reconstruct_optimal`, `isUnit_det_of_isFeasibleP2`, `pos_of_isFeasibleP2_2_of_pos`.
* Section V-B & Appendix C (`\label{lem4}`, Proposition 4 `\label{prop5}`):
  `lem4_lowSNRDualE_posSemidef_of_bddAbove`, `prop4_lagrangian_max_eq_Slow`,
  `lowSNRDualFunc_subgradient`, `lowSNRDualE_minEig_subgradient`, `prop4_optimalP3`.
* Erratum (Proposition 4): Appendix C claims CRB tightness and $\mu^*, \nu^* > 0$,
  $\boldsymbol{E}^* \succ \boldsymbol{0}$ unconditionally. When $r = M$ ($d = 0$), the CRB can
  be slack at optimality with $\mu^* = 0$, $\nu^* = 1$, $\boldsymbol{E}^* = \boldsymbol{0}$
  (`erratum_r_eq_M_slack_crb_counterexample`). Rigorous for $r < M$ ($d > 0$) and
  $\widetilde{\boldsymbol{H}}_{\mathrm{ID}} \neq \boldsymbol{0}$ (`prop4_optimalP3`).
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Matrix, Unitary Congruence, and Rank-One Inverse Helpers -/

private theorem posDef_fin0 (A : Matrix (Fin 0) (Fin 0) ℂ) : A.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i; exact Fin.elim0 i)
    fun _ hx ↦ False.elim (hx (funext fun i ↦ Fin.elim0 i))

private theorem re_ofReal_mul_trace {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    RCLike.re (((c : ℂ) • A).trace) = c * RCLike.re A.trace := by
  rw [Matrix.trace_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl

private theorem re_add_ofReal_smul_trace {n : ℕ} (c : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    RCLike.re (A + (c : ℂ) • B).trace = RCLike.re A.trace + c * RCLike.re B.trace := by
  rw [Matrix.trace_add, map_add, re_ofReal_mul_trace]

private theorem re_lin_comb_trace {n : ℕ} (a b : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    RCLike.re ((a : ℂ) • A + (b : ℂ) • B).trace = a * RCLike.re A.trace + b * RCLike.re B.trace :=
  by rw [Matrix.trace_add, map_add, re_ofReal_mul_trace, re_ofReal_mul_trace]

private theorem fromCols_conjTranspose_eq {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) : (Matrix.fromCols V₁ V₀)ᴴ = Matrix.fromRows V₁ᴴ V₀ᴴ := by
  simpa [Matrix.conjTranspose_conjTranspose] using
    (congrArg conjTranspose (conjTranspose_fromRows_eq_fromCols_conjTranspose V₁ᴴ V₀ᴴ)).symm

private theorem posDef_mul_mul_conjTranspose {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq m] {U : Matrix m n ℂ} (hU : U * Uᴴ = 1) {A : Matrix n n ℂ}
    (hA : A.PosDef) : (U * A * Uᴴ).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  exact hA.mul_mul_conjTranspose_same fun _ _ hxy ↦ by
    simpa [Matrix.vecMul_vecMul, hU, Matrix.vecMul_one] using congrArg (· ᵥ* Uᴴ) hxy

private theorem inv_conj_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {U : Matrix m n ℂ} (hU₁ : Uᴴ * U = 1) (hU₂ : U * Uᴴ = 1)
    {A : Matrix n n ℂ} (hA : A.PosDef) : (U * A * Uᴴ)⁻¹ = U * A⁻¹ * Uᴴ :=
  Matrix.inv_eq_right_inv <| by
    have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    calc (U * A * Uᴴ) * (U * A⁻¹ * Uᴴ)
        = U * (A * (Uᴴ * U) * A⁻¹) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU₁, Matrix.mul_one, Matrix.mul_nonsing_inv A hdet, Matrix.mul_one, hU₂]

private theorem trace_mul_vecMulVec_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    (A * Matrix.vecMulVec v (star v)).trace = star v ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.trace_mul_comm]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    vecMulVec_apply, Pi.star_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    by ring

private theorem trace_inv_cong_fromCols {M r d : ℕ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1)
    (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0) (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1)
    {A : Matrix (Fin r ⊕ Fin d) (Fin r ⊕ Fin d) ℂ} (hA : A.PosDef) :
    RCLike.re (Matrix.fromCols V₁ V₀ * A * (Matrix.fromCols V₁ V₀)ᴴ)⁻¹.trace =
      RCLike.re A⁻¹.trace := by
  have hV := fromCols_conjTranspose_mul_self h₁₁ h₀₀ h₁₀ h₀₁ hsum
  rw [inv_conj_unitary hV.1 hV.2 hA, Matrix.trace_mul_comm (_ * A⁻¹), ← Matrix.mul_assoc, hV.1,
    Matrix.one_mul]

private theorem inv_posDef_add_smul_vecMulVec {r : ℕ} {S : Matrix (Fin r) (Fin r) ℂ}
    (hS : S.PosDef) {t : ℝ} (ht : 0 ≤ t) (v : Fin r → ℂ) :
    let w := S⁻¹ *ᵥ v; let q := RCLike.re (star v ⬝ᵥ w); let c := t / (1 + t * q)
    (S + (t : ℂ) • Matrix.vecMulVec v (star v)).PosDef ∧ 0 ≤ q ∧ (v ≠ 0 → 0 < q) ∧
    RCLike.re (S + (t : ℂ) • Matrix.vecMulVec v (star v))⁻¹.trace =
      RCLike.re S⁻¹.trace - c * RCLike.re (star w ⬝ᵥ w) := by
  intro w q c; have hSinv := hS.inv
  have hden_pos : 0 < 1 + t * q := by nlinarith [hSinv.posSemidef.re_dotProduct_nonneg v]
  have hq_eq : star v ⬝ᵥ w = (q : ℂ) := Complex.ext rfl <| by
    simpa [w, RCLike.im] using hSinv.isHermitian.im_star_dotProduct_mulVec_self v
  have hS_pd : (S + (t : ℂ) • Matrix.vecMulVec v (star v)).PosDef := hS.add_posSemidef <| by
    change (t • Matrix.vecMulVec v (star v)).PosSemidef
    exact (posSemidef_vecMulVec_self_star v).smul ht
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSw : S *ᵥ w = v := by
    dsimp [w]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hdet, Matrix.one_mulVec]
  have h1 : S * Matrix.vecMulVec w (star w) = Matrix.vecMulVec v (star w) := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply]
    rw [← hSw, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : Matrix.vecMulVec v (star v) * S⁻¹ = Matrix.vecMulVec v (star w) := by
    ext i j; simp only [Matrix.mul_apply, vecMulVec_apply, Pi.star_apply, w, Matrix.mulVec,
      dotProduct, star_sum, star_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show star (S⁻¹ j k) = S⁻¹ k j by
      simpa [conjTranspose_apply] using congrFun (congrFun hSinv.isHermitian k) j]; ring
  have h3 : Matrix.vecMulVec v (star v) * Matrix.vecMulVec w (star w) =
      (q : ℂ) • Matrix.vecMulVec v (star w) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul]
    rw [← hq_eq, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.star_apply]; ring
  have hinv_eq : (S + (t : ℂ) • Matrix.vecMulVec v (star v))⁻¹ =
      S⁻¹ - (c : ℂ) • Matrix.vecMulVec w (star w) := Matrix.inv_eq_right_inv <| by
    have hcf : (t : ℂ) - (c : ℂ) - (t : ℂ) * (c : ℂ) * (q : ℂ) = 0 := by
      exact_mod_cast (by dsimp [c]; field_simp [hden_pos.ne']; ring : t - c - t * c * q = 0)
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_nonsing_inv S hdet, h1, h2, h3]
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]; linear_combination (Matrix.vecMulVec v (star w) i j) * hcf
  have hww_tr : (Matrix.vecMulVec w (star w)).trace = star w ⬝ᵥ w := by
    simp only [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨hS_pd, hSinv.posSemidef.re_dotProduct_nonneg v, fun hv ↦ hSinv.re_dotProduct_pos hv, ?_⟩
  rw [hinv_eq, Matrix.trace_sub, map_sub, re_ofReal_mul_trace, hww_tr]

/-! ### Section V-A & Appendix B: Problems (P2.1) and (P2.2), Proposition 3, and Remark 2 -/

/-- Combined communication and energy-harvesting channel matrix
$\boldsymbol{H} = [\boldsymbol{H}_{\mathrm{ID}}^T \ \boldsymbol{H}_{\mathrm{EH}}^T]^T$. -/
def combinedChannel {M N_ID N_EH : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) : Matrix (Fin (N_ID + N_EH)) (Fin M) ℂ :=
  (Matrix.fromRows H_ID H_EH).submatrix finSumFinEquiv.symm id
theorem combinedChannel_def {M N_ID N_EH : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) : combinedChannel H_ID H_EH =
      (Matrix.fromRows H_ID H_EH).submatrix finSumFinEquiv.symm id := by rfl
@[simp, grind =] theorem combinedChannel_apply {M N_ID N_EH : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (i : Fin (N_ID + N_EH)) (j : Fin M) : combinedChannel H_ID H_EH i j =
      Matrix.fromRows H_ID H_EH (finSumFinEquiv.symm i) j := by rfl

/-- Reindexing the rows of `combinedChannel H_ID H_EH` recovers `Matrix.fromRows H_ID H_EH`. -/
theorem submatrix_finSumFinEquiv_combinedChannel {M N_ID N_EH : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) :
    (combinedChannel H_ID H_EH).submatrix finSumFinEquiv id = Matrix.fromRows H_ID H_EH := by
  ext i j; simp [combinedChannel_apply]

/-- Nullspace invariance of component channels under
$\boldsymbol{H}\boldsymbol{V}^{\mathrm{null}} = \boldsymbol{0}$. -/
theorem mul_eq_zero_of_combinedChannel_mul_eq_zero {M N_ID N_EH d : ℕ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (hHV₀ : combinedChannel H_ID H_EH * V₀ = 0) :
    H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 := by
  have hrows : Matrix.fromRows H_ID H_EH * V₀ = 0 := by
    ext i j; simpa [Matrix.mul_apply, combinedChannel_apply] using
      congrFun (congrFun hHV₀ (finSumFinEquiv i)) j
  rw [Matrix.fromRows_mul] at hrows
  exact ⟨by ext i j; simpa using congrFun (congrFun hrows (Sum.inl i)) j,
    by ext i j; simpa using congrFun (congrFun hrows (Sum.inr i)) j⟩

/-- Right-singular nullspace partition of $\boldsymbol{H}$ from eq. (28). -/
theorem exists_combinedChannel_nullspace_partition {M N_ID N_EH : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) :
    ∃ (r d : ℕ) (_ : r + d = M) (V₁ : Matrix (Fin M) (Fin r) ℂ)
      (V₀ : Matrix (Fin M) (Fin d) ℂ) (lam : Fin r → ℝ),
      (∀ i, 0 < lam i) ∧ V₁ᴴ * V₁ = 1 ∧ V₀ᴴ * V₀ = 1 ∧ V₁ᴴ * V₀ = 0 ∧ V₀ᴴ * V₁ = 0 ∧
      V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1 ∧ (combinedChannel H_ID H_EH)ᴴ * combinedChannel H_ID H_EH =
        V₁ * Matrix.diagonal (fun i ↦ ((lam i) ^ 2 : ℂ)) * V₁ᴴ ∧
      H_ID * V₀ = 0 ∧ H_EH * V₀ = 0 := by
  obtain ⟨r, d, hrd, V₁, V₀, lam, hlam, h₁₁, h₀₀, h₁₀, h₀₁, hsum, hHH, hHV₀⟩ :=
    exists_matrix_nullspace_partition (combinedChannel H_ID H_EH)
  obtain ⟨hID₀, hEH₀⟩ := mul_eq_zero_of_combinedChannel_mul_eq_zero hHV₀
  exact ⟨r, d, hrd, V₁, V₀, lam, hlam, h₁₁, h₀₀, h₁₀, h₀₁, hsum, hHH, hID₀, hEH₀⟩

/-- Projected ID channel $\widetilde{\boldsymbol{H}}_{\mathrm{ID}} = \boldsymbol{H}_{\mathrm{ID}}
\boldsymbol{V}^{\overline{\mathrm{null}}}$. -/
def H_ID_tilde {M N_ID r : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (V₁ : Matrix (Fin M) (Fin r) ℂ) : Matrix (Fin N_ID) (Fin r) ℂ := H_ID * V₁
theorem H_ID_tilde_def {M N_ID r : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (V₁ : Matrix (Fin M) (Fin r) ℂ) : H_ID_tilde H_ID V₁ = H_ID * V₁ := by rfl
@[simp, grind =] theorem H_ID_tilde_apply {M N_ID r : ℕ} (H_ID : Matrix (Fin N_ID) (Fin M) ℂ)
    (V₁ : Matrix (Fin M) (Fin r) ℂ) (i : Fin N_ID) (j : Fin r) :
    H_ID_tilde H_ID V₁ i j = (H_ID * V₁) i j := by rfl

/-- Projected EH channel $\widetilde{\boldsymbol{H}}_{\mathrm{EH}} = \boldsymbol{H}_{\mathrm{EH}}
\boldsymbol{V}^{\overline{\mathrm{null}}}$. -/
def H_EH_tilde {M N_EH r : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (V₁ : Matrix (Fin M) (Fin r) ℂ) : Matrix (Fin N_EH) (Fin r) ℂ := H_EH * V₁
theorem H_EH_tilde_def {M N_EH r : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (V₁ : Matrix (Fin M) (Fin r) ℂ) : H_EH_tilde H_EH V₁ = H_EH * V₁ := by rfl
@[simp, grind =] theorem H_EH_tilde_apply {M N_EH r : ℕ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (V₁ : Matrix (Fin M) (Fin r) ℂ) (i : Fin N_EH) (j : Fin r) :
    H_EH_tilde H_EH V₁ i j = (H_EH * V₁) i j := by rfl

/-- Block covariance reconstruction eq. (29). -/
def reconstructP2BlockCov {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.fromCols V₁ V₀ * Matrix.fromBlocks S₁ B Bᴴ S₀ * (Matrix.fromCols V₁ V₀)ᴴ
theorem reconstructP2BlockCov_def {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) : reconstructP2BlockCov V₁ V₀ S₁ B S₀ =
      Matrix.fromCols V₁ V₀ * Matrix.fromBlocks S₁ B Bᴴ S₀ * (Matrix.fromCols V₁ V₀)ᴴ := by rfl
@[simp, grind =] theorem reconstructP2BlockCov_apply {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) (i j : Fin M) : reconstructP2BlockCov V₁ V₀ S₁ B S₀ i j =
      (Matrix.fromCols V₁ V₀ * Matrix.fromBlocks S₁ B Bᴴ S₀ * (Matrix.fromCols V₁ V₀)ᴴ) i j := by
  rfl

/-- Partitioned covariance reconstruction eq. (31): $\boldsymbol{S} =
\boldsymbol{V}_1\boldsymbol{S}_1\boldsymbol{V}_1^H + p_0\boldsymbol{V}_0\boldsymbol{V}_0^H$. -/
def reconstructP2Cov {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ) (V₀ : Matrix (Fin M) (Fin d) ℂ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  V₁ * S₁ * V₁ᴴ + (p₀ : ℂ) • (V₀ * V₀ᴴ)
theorem reconstructP2Cov_def {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    reconstructP2Cov V₁ V₀ S₁ p₀ = V₁ * S₁ * V₁ᴴ + (p₀ : ℂ) • (V₀ * V₀ᴴ) := by rfl
@[simp, grind =] theorem reconstructP2Cov_apply {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) (i j : Fin M) :
    reconstructP2Cov V₁ V₀ S₁ p₀ i j = (V₁ * S₁ * V₁ᴴ + (p₀ : ℂ) • (V₀ * V₀ᴴ)) i j := by rfl

/-- `reconstructP2Cov` equals `reconstructP2BlockCov` with $\boldsymbol{B} = \boldsymbol{0}$,
$\boldsymbol{S}_0 = p_0\boldsymbol{I}_d$. -/
theorem reconstructP2Cov_eq_reconstructP2BlockCov {M r d : ℕ} (V₁ : Matrix (Fin M) (Fin r) ℂ)
    (V₀ : Matrix (Fin M) (Fin d) ℂ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    reconstructP2Cov V₁ V₀ S₁ p₀ =
      reconstructP2BlockCov V₁ V₀ S₁ 0 ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  rw [reconstructP2Cov_def, reconstructP2BlockCov_def, fromCols_mul_fromBlocks_mul_conjTranspose]
  simp only [Matrix.mul_zero, Matrix.zero_mul, conjTranspose_zero, add_zero, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]

/-- Feasibility predicate for problem $(\mathrm{P}2.1)$ over $(\boldsymbol{S}_1, \boldsymbol{B},
\boldsymbol{S}_0)$. -/
def IsFeasibleP2_1 {r d N_EH : ℕ} (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef ∧ Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧
  RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace ≤ Γ_S2_val ∧
  RCLike.re S₁.trace + RCLike.re S₀.trace ≤ P
theorem isFeasibleP2_1_def {r d N_EH : ℕ} (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) : IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁ B S₀ ↔
      (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef ∧ Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧
      RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace ≤ Γ_S2_val ∧
      RCLike.re S₁.trace + RCLike.re S₀.trace ≤ P := Iff.rfl
@[simp, grind =] theorem isFeasibleP2_1_iff {r d N_EH : ℕ} (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) : IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁ B S₀ ↔
      (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef ∧ Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧
      RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace ≤ Γ_S2_val ∧
      RCLike.re S₁.trace + RCLike.re S₀.trace ≤ P := Iff.rfl

/-- Optimality predicate for problem $(\mathrm{P}2.1)$. -/
def IsOptimalP2_1 {r d N_ID N_EH : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (σ_ID_sq Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁ B S₀ ∧
  ∀ (S₁' : Matrix (Fin r) (Fin r) ℂ) (B' : Matrix (Fin r) (Fin d) ℂ)
    (S₀' : Matrix (Fin d) (Fin d) ℂ), IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁' B' S₀' →
    achievableRate σ_ID_sq Ht_ID S₁' ≤ achievableRate σ_ID_sq Ht_ID S₁
theorem isOptimalP2_1_def {r d N_ID N_EH : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (σ_ID_sq Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    IsOptimalP2_1 Ht_ID Ht_EH σ_ID_sq Γ_EH Γ_S2_val P S₁ B S₀ ↔
      IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁ B S₀ ∧
        ∀ (S₁' : Matrix (Fin r) (Fin r) ℂ) (B' : Matrix (Fin r) (Fin d) ℂ)
          (S₀' : Matrix (Fin d) (Fin d) ℂ),
        IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁' B' S₀' →
        achievableRate σ_ID_sq Ht_ID S₁' ≤ achievableRate σ_ID_sq Ht_ID S₁ := Iff.rfl
@[simp, grind =] theorem isOptimalP2_1_iff {r d N_ID N_EH : ℕ}
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (σ_ID_sq Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    IsOptimalP2_1 Ht_ID Ht_EH σ_ID_sq Γ_EH Γ_S2_val P S₁ B S₀ ↔
      IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁ B S₀ ∧
        ∀ (S₁' : Matrix (Fin r) (Fin r) ℂ) (B' : Matrix (Fin r) (Fin d) ℂ)
          (S₀' : Matrix (Fin d) (Fin d) ℂ),
        IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁' B' S₀' →
        achievableRate σ_ID_sq Ht_ID S₁' ≤ achievableRate σ_ID_sq Ht_ID S₁ := Iff.rfl

/-- Feasibility predicate for reduced problem $(\mathrm{P}2.2)$ over $(\boldsymbol{S}_1, p_0)$,
requiring $0 < p_0$ when $d = M - r > 0$. -/
def IsFeasibleP2_2 {r N_EH : ℕ} (d : ℕ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) : Prop :=
  S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧ Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧
  RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ ≤ Γ_S2_val ∧ RCLike.re S₁.trace + (d : ℝ) * p₀ ≤ P
theorem isFeasibleP2_2_def {r N_EH : ℕ} (d : ℕ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔ S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧ RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ ≤ Γ_S2_val ∧
      RCLike.re S₁.trace + (d : ℝ) * p₀ ≤ P := Iff.rfl
@[simp, grind =] theorem isFeasibleP2_2_iff {r N_EH : ℕ} (d : ℕ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) : IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔
      S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧ Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧
      RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ ≤ Γ_S2_val ∧
      RCLike.re S₁.trace + (d : ℝ) * p₀ ≤ P := Iff.rfl

/-- Optimality predicate for reduced problem $(\mathrm{P}2.2)$. -/
def IsOptimalP2_2 {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (σ_ID_sq Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) : Prop :=
  IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ∧
  ∀ S₁' p₀', IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁' p₀' →
    achievableRate σ_ID_sq Ht_ID S₁' ≤ achievableRate σ_ID_sq Ht_ID S₁
theorem isOptimalP2_2_def {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (σ_ID_sq Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsOptimalP2_2 d Ht_ID Ht_EH σ_ID_sq Γ_EH Γ_S2_val P S₁ p₀ ↔
      IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ∧ ∀ S₁' p₀',
        IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁' p₀' →
        achievableRate σ_ID_sq Ht_ID S₁' ≤ achievableRate σ_ID_sq Ht_ID S₁ := Iff.rfl
@[simp, grind =] theorem isOptimalP2_2_iff {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (σ_ID_sq Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsOptimalP2_2 d Ht_ID Ht_EH σ_ID_sq Γ_EH Γ_S2_val P S₁ p₀ ↔
      IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ∧ ∀ S₁' p₀',
        IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁' p₀' →
        achievableRate σ_ID_sq Ht_ID S₁' ≤ achievableRate σ_ID_sq Ht_ID S₁ := Iff.rfl

/-- Nullspace projection invariance for channel quadratic products under
$\boldsymbol{H}_0 \boldsymbol{V}^{\mathrm{null}} = \boldsymbol{0}$. -/
theorem mul_reconstructP2BlockCov_mul_conjTranspose_eq {M N r d : ℕ}
    {H₀ : Matrix (Fin N) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (hHV₀ : H₀ * V₀ = 0) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    H₀ * reconstructP2BlockCov V₁ V₀ S₁ B S₀ * H₀ᴴ = (H₀ * V₁) * S₁ * (H₀ * V₁)ᴴ := by
  have hV₀H : V₀ᴴ * H₀ᴴ = 0 := by rw [← Matrix.conjTranspose_mul, hHV₀, conjTranspose_zero]
  rw [reconstructP2BlockCov_def, fromCols_mul_fromBlocks_mul_conjTranspose]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [show H₀ * (V₁ * (B * (V₀ᴴ * H₀ᴴ))) = 0 by simp [hV₀H],
    show H₀ * (V₀ * (Bᴴ * (V₁ᴴ * H₀ᴴ))) = 0 by simp [← Matrix.mul_assoc, hHV₀],
    show H₀ * (V₀ * (S₀ * (V₀ᴴ * H₀ᴴ))) = 0 by simp [← Matrix.mul_assoc, hHV₀],
    add_zero, add_zero, add_zero, Matrix.conjTranspose_mul]

/-- Projection invariance of `achievableRate` under `reconstructP2BlockCov`. -/
theorem achievableRate_reconstructP2BlockCov {M N_ID r d : ℕ} (σ_ID_sq : ℝ)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (hID₀ : H_ID * V₀ = 0) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    achievableRate σ_ID_sq H_ID (reconstructP2BlockCov V₁ V₀ S₁ B S₀) =
      achievableRate σ_ID_sq (H_ID_tilde H_ID V₁) S₁ := by
  rw [achievableRate_def, achievableRate_def, H_ID_tilde_def,
    mul_reconstructP2BlockCov_mul_conjTranspose_eq hID₀]

/-- Projection invariance of `harvestedEnergy` under `reconstructP2BlockCov`. -/
theorem harvestedEnergy_reconstructP2BlockCov {M N_EH r d : ℕ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (hEH₀ : H_EH * V₀ = 0) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    harvestedEnergy H_EH (reconstructP2BlockCov V₁ V₀ S₁ B S₀) =
      harvestedEnergy (H_EH_tilde H_EH V₁) S₁ := by
  rw [harvestedEnergy_def, harvestedEnergy_def, H_EH_tilde_def,
    mul_reconstructP2BlockCov_mul_conjTranspose_eq hEH₀]

/-- Projection invariance of `achievableRate` under `reconstructP2Cov`. -/
theorem achievableRate_reconstructP2Cov {M N_ID r d : ℕ} (σ_ID_sq : ℝ)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (hID₀ : H_ID * V₀ = 0) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (p₀ : ℝ) : achievableRate σ_ID_sq H_ID (reconstructP2Cov V₁ V₀ S₁ p₀) =
      achievableRate σ_ID_sq (H_ID_tilde H_ID V₁) S₁ := by
  rw [reconstructP2Cov_eq_reconstructP2BlockCov,
    achievableRate_reconstructP2BlockCov σ_ID_sq hID₀]

/-- Projection invariance of `harvestedEnergy` under `reconstructP2Cov`. -/
theorem harvestedEnergy_reconstructP2Cov {M N_EH r d : ℕ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (hEH₀ : H_EH * V₀ = 0) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (p₀ : ℝ) : harvestedEnergy H_EH (reconstructP2Cov V₁ V₀ S₁ p₀) =
      harvestedEnergy (H_EH_tilde H_EH V₁) S₁ := by
  rw [reconstructP2Cov_eq_reconstructP2BlockCov, harvestedEnergy_reconstructP2BlockCov hEH₀]

/-- Positive definiteness of `reconstructP2Cov V₁ V₀ S₁ p₀` iff $\boldsymbol{S}_1 \succ
\boldsymbol{0}$ and $p_0 > 0$ (when $d > 0$). -/
theorem posDef_reconstructP2Cov_iff {M r d : ℕ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    (reconstructP2Cov V₁ V₀ S₁ p₀).PosDef ↔ S₁.PosDef ∧ (0 < d → 0 < p₀) := by
  rw [reconstructP2Cov_eq_reconstructP2BlockCov, reconstructP2BlockCov_def,
    posDef_cong_fromCols_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum, conjTranspose_zero,
    posDef_fromBlocks_diag_iff]
  refine and_congr_right fun _ ↦ ?_
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using posDef_fin0 _
  · exact ⟨fun h _ ↦ (posDef_smul_one_iff hd p₀).mp h,
      fun hp ↦ (posDef_smul_one_iff hd p₀).mpr (hp hd)⟩

/-- Trace of `reconstructP2Cov V₁ V₀ S₁ p₀` equals $\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}_1) +
d p_0$. -/
theorem trace_reconstructP2Cov {M r d : ℕ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    RCLike.re (reconstructP2Cov V₁ V₀ S₁ p₀).trace = RCLike.re S₁.trace + (d : ℝ) * p₀ := by
  rw [reconstructP2Cov_eq_reconstructP2BlockCov, reconstructP2BlockCov_def,
    trace_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁, map_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_natCast, mul_comm (p₀ : ℂ),
    ← Complex.ofReal_mul]; simp [RCLike.re_to_complex]

/-- Inverse trace of `reconstructP2Cov V₁ V₀ S₁ p₀` equals
$\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}_1^{-1}) + d / p_0$. -/
theorem trace_inv_reconstructP2Cov {M r d : ℕ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) {S₁ : Matrix (Fin r) (Fin r) ℂ} (hS₁ : S₁.PosDef)
    {p₀ : ℝ} (hp₀ : 0 < d → 0 < p₀) :
    RCLike.re (reconstructP2Cov V₁ V₀ S₁ p₀)⁻¹.trace = RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ := by
  have hS₀_pd : ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact posDef_fin0 _
    · exact (posDef_smul_one_iff hd p₀).mpr (hp₀ hd)
  have hblk_pd : (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ)
      (0 : Matrix (Fin r) (Fin d) ℂ)ᴴ ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))).PosDef := by
    rw [conjTranspose_zero]; exact posDef_fromBlocks_diag hS₁ hS₀_pd
  rw [reconstructP2Cov_eq_reconstructP2BlockCov, reconstructP2BlockCov_def,
    trace_inv_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁ hsum hblk_pd, conjTranspose_zero]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [trace_inv_fromBlocks_diag hS₁ hS₀_pd]; simp
  · exact trace_inv_fromBlocks_diag_smul_one hS₁ (hp₀ hd)

/-- Projection reconstruction identity: any Hermitian $\boldsymbol{S}$ equals
`reconstructP2BlockCov` of its block projections in $[\boldsymbol{V}_1 \ \boldsymbol{V}_0]$. -/
theorem reconstructP2BlockCov_projections {M r d : ℕ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    reconstructP2BlockCov V₁ V₀ (V₁ᴴ * S * V₁) (V₁ᴴ * S * V₀) (V₀ᴴ * S * V₀) = S := by
  have hct := fromCols_conjTranspose_eq V₁ V₀
  have hV_mul : Matrix.fromCols V₁ V₀ * (Matrix.fromCols V₁ V₀)ᴴ = 1 := by
    rw [hct, Matrix.fromCols_mul_fromRows, hsum]
  have h21 : (V₁ᴴ * S * V₀)ᴴ = V₀ᴴ * S * V₁ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hS.eq, Matrix.mul_assoc]
  rw [reconstructP2BlockCov_def, h21, ← Matrix.fromRows_mul_fromCols, ← Matrix.fromRows_mul, ← hct]
  calc Matrix.fromCols V₁ V₀ * ((Matrix.fromCols V₁ V₀)ᴴ * S * Matrix.fromCols V₁ V₀) *
        (Matrix.fromCols V₁ V₀)ᴴ
      = (Matrix.fromCols V₁ V₀ * (Matrix.fromCols V₁ V₀)ᴴ) * S *
          (Matrix.fromCols V₁ V₀ * (Matrix.fromCols V₁ V₀)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = S := by rw [hV_mul, Matrix.one_mul, Matrix.mul_one]

/-- Inverse projection identity for `reconstructP2BlockCov` under orthonormal columns. -/
theorem projections_reconstructP2BlockCov {M r d : ℕ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin d) ℂ)
    (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    let S := reconstructP2BlockCov V₁ V₀ S₁ B S₀
    V₁ᴴ * S * V₁ = S₁ ∧ V₁ᴴ * S * V₀ = B ∧ V₀ᴴ * S * V₀ = S₀ := by
  intro S
  have hS : S = V₁ * S₁ * V₁ᴴ + V₁ * B * V₀ᴴ + V₀ * Bᴴ * V₁ᴴ + V₀ * S₀ * V₀ᴴ :=
    fromCols_mul_fromBlocks_mul_conjTranspose V₁ V₀ S₁ B Bᴴ S₀
  refine ⟨?_, ?_, ?_⟩ <;> (
    rw [hS]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc V₁ᴴ, ← Matrix.mul_assoc V₀ᴴ, h₁₁, h₀₀, h₁₀, h₀₁]; simp)

/-- Feasibility equivalence $(\mathrm{P}2) \leftrightarrow (\mathrm{P}2.1)$ under block
projection. -/
theorem isFeasibleP2_iff_isFeasibleP2_1_projections {M N_EH r d N_S L : ℕ}
    {σ_S_sq : ℝ} (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1)
    (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0) (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1)
    (hEH₀ : H_EH * V₀ = 0) (Γ_EH Γ_S P : ℝ) {S : Matrix (Fin M) (Fin M) ℂ}
    (hS : S.IsHermitian) :
    IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S ↔
      IsFeasibleP2_1 (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P
        (V₁ᴴ * S * V₁) (V₁ᴴ * S * V₀) (V₀ᴴ * S * V₀) := by
  have hS_eq := reconstructP2BlockCov_projections hsum hS
  have hpd_iff : S.PosDef ↔ (Matrix.fromBlocks (V₁ᴴ * S * V₁) (V₁ᴴ * S * V₀)
      (V₁ᴴ * S * V₀)ᴴ (V₀ᴴ * S * V₀)).PosDef := by
    conv_lhs => rw [← hS_eq, reconstructP2BlockCov_def,
      posDef_cong_fromCols_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum]
  constructor
  · rintro ⟨hS_pd, hEH, hCRB, hTr⟩; have hblk := hpd_iff.mp hS_pd
    refine ⟨hblk, by rwa [← harvestedEnergy_reconstructP2BlockCov hEH₀, hS_eq], ?_, ?_⟩
    · rw [← trace_inv_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁ hsum hblk]
      change RCLike.re (reconstructP2BlockCov V₁ V₀ _ _ _)⁻¹.trace ≤ _
      rw [hS_eq]; exact (extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S S hNS hσ_S hL).mp hCRB
    · rw [← map_add, ← trace_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁ _ (V₁ᴴ * S * V₀) _ _]
      change RCLike.re (reconstructP2BlockCov V₁ V₀ _ _ _).trace ≤ P; rwa [hS_eq]
  · rintro ⟨hblk, hEH', hCRB', hTr'⟩
    refine ⟨hpd_iff.mpr hblk,
      by rw [← hS_eq, harvestedEnergy_reconstructP2BlockCov hEH₀]; exact hEH', ?_, ?_⟩
    · rw [extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S S hNS hσ_S hL, ← hS_eq,
        reconstructP2BlockCov_def, trace_inv_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁ hsum hblk]; exact hCRB'
    · rw [← hS_eq, reconstructP2BlockCov_def, trace_cong_fromCols h₁₁ h₀₀ h₁₀ h₀₁, map_add]
      exact hTr'

/-- Feasibility equivalence $(\mathrm{P}2.1) \leftrightarrow (\mathrm{P}2)$ under
`reconstructP2BlockCov`. -/
theorem isFeasibleP2_1_iff_isFeasibleP2_reconstructP2BlockCov {M N_EH r d N_S L : ℕ}
    {σ_S_sq : ℝ} (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1)
    (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0) (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1)
    (hEH₀ : H_EH * V₀ = 0) (Γ_EH Γ_S P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ) :
    IsFeasibleP2_1 (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P S₁ B S₀ ↔
      IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (reconstructP2BlockCov V₁ V₀ S₁ B S₀) := by
  have hproj := projections_reconstructP2BlockCov h₁₁ h₀₀ h₁₀ h₀₁ S₁ B S₀
  constructor
  · intro hF1
    have hSh : (reconstructP2BlockCov V₁ V₀ S₁ B S₀).IsHermitian :=
      ((posDef_cong_fromCols_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum S₁ B S₀).mpr hF1.1).isHermitian
    rw [isFeasibleP2_iff_isFeasibleP2_1_projections hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hEH₀
      Γ_EH Γ_S P hSh, hproj.1, hproj.2.1, hproj.2.2]; exact hF1
  · intro hF2
    have hF1 := (isFeasibleP2_iff_isFeasibleP2_1_projections hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum
      hEH₀ Γ_EH Γ_S P hF2.1.isHermitian).mp hF2
    rwa [hproj.1, hproj.2.1, hproj.2.2] at hF1

/-- Optimality equivalence $(\mathrm{P}2) \leftrightarrow (\mathrm{P}2.1)$ under block
projection. -/
theorem isOptimalP2_iff_isOptimalP2_1_projections {M N_ID N_EH r d N_S L : ℕ}
    {σ_S_sq σ_ID_sq : ℝ} (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) (hID₀ : H_ID * V₀ = 0) (hEH₀ : H_EH * V₀ = 0)
    (Γ_EH Γ_S P : ℝ) {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    IsOptimalP2 N_S σ_S_sq σ_ID_sq L H_ID H_EH Γ_EH Γ_S P S ↔
      IsOptimalP2_1 (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁) σ_ID_sq Γ_EH
        (Γ_S2 N_S σ_S_sq L Γ_S) P (V₁ᴴ * S * V₁) (V₁ᴴ * S * V₀) (V₀ᴴ * S * V₀) := by
  have hrate : ∀ {X : Matrix (Fin M) (Fin M) ℂ}, X.IsHermitian → achievableRate σ_ID_sq H_ID X =
      achievableRate σ_ID_sq (H_ID_tilde H_ID V₁) (V₁ᴴ * X * V₁) := fun hX ↦ by
    conv_lhs => rw [← reconstructP2BlockCov_projections hsum hX,
      achievableRate_reconstructP2BlockCov σ_ID_sq hID₀]
  have hfeas := isFeasibleP2_iff_isFeasibleP2_1_projections hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hEH₀
    Γ_EH Γ_S P hS
  constructor
  · rintro ⟨hF, hM⟩; refine ⟨hfeas.mp hF, fun S₁' B' S₀' hF' ↦ ?_⟩
    have hle := hM _ ((isFeasibleP2_1_iff_isFeasibleP2_reconstructP2BlockCov hNS hσ_S hL h₁₁ h₀₀
      h₁₀ h₀₁ hsum hEH₀ Γ_EH Γ_S P S₁' B' S₀').mp hF')
    rwa [achievableRate_reconstructP2BlockCov σ_ID_sq hID₀, hrate hS] at hle
  · rintro ⟨hF, hM⟩; refine ⟨hfeas.mpr hF, fun S' hF' ↦ ?_⟩
    rw [hrate hF'.1.isHermitian, hrate hS]
    exact hM _ _ _ ((isFeasibleP2_iff_isFeasibleP2_1_projections hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum
      hEH₀ Γ_EH Γ_S P hF'.1.isHermitian).mp hF')

/-- Diagonal averaging reduction from $(\mathrm{P}2.1)$ to $(\mathrm{P}2.2)$ (Appendix B). -/
theorem isFeasibleP2_2_of_isFeasibleP2_1 {r d N_EH : ℕ}
    {Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ} {Γ_EH Γ_S2_val P : ℝ}
    {S₁ : Matrix (Fin r) (Fin r) ℂ} {B : Matrix (Fin r) (Fin d) ℂ}
    {S₀ : Matrix (Fin d) (Fin d) ℂ} (hFeas : IsFeasibleP2_1 Ht_EH Γ_EH Γ_S2_val P S₁ B S₀) :
    let p₀ := if d = 0 then 0 else RCLike.re S₀.trace / (d : ℝ)
    IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ := by
  intro p₀; rcases hFeas with ⟨hblk_pd, hEH, hCRB, hTr⟩
  have hS₁_pd := posDef_fromBlocks_fst hblk_pd; have hS₀_pd := posDef_fromBlocks_snd hblk_pd
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hp₀ : p₀ = 0 := ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)
    have hB0 : B = 0 := by ext i j; exact Fin.elim0 j
    have hS₀0 : S₀ = 0 := by ext i j; exact Fin.elim0 i
    have htr_inv : RCLike.re S₁⁻¹.trace = RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace := by
      rw [hB0, hS₀0, conjTranspose_zero, trace_inv_fromBlocks_diag hS₁_pd (hS₀0 ▸ hS₀_pd)]
      simp [Subsingleton.elim (0 : Matrix (Fin 0) (Fin 0) ℂ)⁻¹ 0]
    refine ⟨hS₁_pd, by rw [hp₀], fun h0 ↦ absurd h0 (Nat.lt_irrefl 0), hEH,
      by rw [hp₀]; simpa [htr_inv] using hCRB,
      by rw [hp₀, show RCLike.re S₀.trace = 0 by rw [hS₀0]; simp] at *; simpa using hTr⟩
  · have hp₀_eq : p₀ = RCLike.re S₀.trace / (d : ℝ) := ite_eq_right_iff.mpr fun h ↦ absurd h hd.ne'
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    have hp₀_pos : 0 < p₀ := by
      rw [hp₀_eq]; exact div_pos (Complex.pos_iff.mp hS₀_pd.trace_pos).1 hd_pos
    have hL2 := trace_inv_fromBlocks_diag_le S₁ B S₀ hblk_pd
    rw [trace_inv_fromBlocks_diag hS₁_pd hS₀_pd] at hL2
    have hL3 := div_re_trace_le_re_trace_inv hd S₀ hS₀_pd
    refine ⟨hS₁_pd, hp₀_pos.le, fun _ ↦ hp₀_pos, hEH, by rw [hp₀_eq]; linarith, ?_⟩
    rw [hp₀_eq, mul_div_cancel₀ _ hd_pos.ne']; exact hTr

/-- **Proposition 3** (`\label{prop3}`, feasibility equivalence $(\mathrm{P}2.2) \leftrightarrow
(\mathrm{P}2)$). -/
theorem prop3_p2_equiv_p2_2 {M N_ID N_EH r d N_S L : ℕ}
    {σ_S_sq : ℝ} (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) (hID₀ : H_ID * V₀ = 0) (hEH₀ : H_EH * V₀ = 0)
    (σ_ID_sq Γ_EH Γ_S P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    (IsFeasibleP2_2 d (H_EH_tilde H_EH V₁) Γ_EH (Γ_S2 N_S σ_S_sq L Γ_S) P S₁ p₀ ↔
      IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (reconstructP2Cov V₁ V₀ S₁ p₀)) ∧
    achievableRate σ_ID_sq H_ID (reconstructP2Cov V₁ V₀ S₁ p₀) =
      achievableRate σ_ID_sq (H_ID_tilde H_ID V₁) S₁ := by
  refine ⟨⟨?_, ?_⟩, achievableRate_reconstructP2Cov σ_ID_sq hID₀ S₁ p₀⟩
  · rintro ⟨hS₁_pd, _, hp₀_pos, hEH, hCRB, hTr⟩
    refine ⟨(posDef_reconstructP2Cov_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum S₁ p₀).mpr ⟨hS₁_pd, hp₀_pos⟩,
      by rwa [harvestedEnergy_reconstructP2Cov hEH₀], ?_,
      by rw [trace_reconstructP2Cov h₁₁ h₀₀ h₁₀ h₀₁]; exact hTr⟩
    rw [extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S _ hNS hσ_S hL,
      trace_inv_reconstructP2Cov h₁₁ h₀₀ h₁₀ h₀₁ hsum hS₁_pd hp₀_pos]; exact hCRB
  · rintro ⟨hS_pd, hEH, hCRB, hTr⟩
    obtain ⟨hS₁_pd, hp₀_pos⟩ := (posDef_reconstructP2Cov_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum S₁ p₀).mp hS_pd
    rw [harvestedEnergy_reconstructP2Cov hEH₀] at hEH
    rw [extendedTargetCRB_le_iff N_S σ_S_sq L Γ_S _ hNS hσ_S hL,
      trace_inv_reconstructP2Cov h₁₁ h₀₀ h₁₀ h₀₁ hsum hS₁_pd hp₀_pos] at hCRB
    rw [trace_reconstructP2Cov h₁₁ h₀₀ h₁₀ h₀₁] at hTr; exact ⟨hS₁_pd, hp₀, hp₀_pos, hEH, hCRB, hTr⟩

/-- **Proposition 3** (`\label{prop3}`, optimality equivalence eq. (31)). -/
theorem prop3_reconstruct_optimal {M N_ID N_EH r d N_S L : ℕ}
    {σ_S_sq : ℝ} (hNS : 0 < N_S) (hσ_S : 0 < σ_S_sq) (hL : 0 < L)
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) (hID₀ : H_ID * V₀ = 0) (hEH₀ : H_EH * V₀ = 0)
    (σ_ID_sq Γ_EH Γ_S P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) {p₀ : ℝ} (hp₀ : 0 ≤ p₀) :
    IsOptimalP2_2 d (H_ID_tilde H_ID V₁) (H_EH_tilde H_EH V₁) σ_ID_sq Γ_EH
        (Γ_S2 N_S σ_S_sq L Γ_S) P S₁ p₀ ↔
      IsOptimalP2 N_S σ_S_sq σ_ID_sq L H_ID H_EH Γ_EH Γ_S P (reconstructP2Cov V₁ V₀ S₁ p₀) := by
  have hequiv := prop3_p2_equiv_p2_2 hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hID₀ hEH₀
    σ_ID_sq Γ_EH Γ_S P S₁ hp₀
  constructor
  · rintro ⟨hFeas, hMax⟩; refine ⟨hequiv.1.mp hFeas, fun S' hS'_feas ↦ ?_⟩
    have hle := hMax (V₁ᴴ * S' * V₁) _ <| isFeasibleP2_2_of_isFeasibleP2_1 <|
      (isFeasibleP2_iff_isFeasibleP2_1_projections hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hEH₀
        Γ_EH Γ_S P hS'_feas.1.isHermitian).mp hS'_feas
    have hrate_S' : achievableRate σ_ID_sq H_ID S' =
        achievableRate σ_ID_sq (H_ID_tilde H_ID V₁) (V₁ᴴ * S' * V₁) := by
      conv_lhs => rw [← reconstructP2BlockCov_projections hsum hS'_feas.1.isHermitian,
        achievableRate_reconstructP2BlockCov σ_ID_sq hID₀]
    rwa [hrate_S', hequiv.2]
  · rintro ⟨hFeas, hMax⟩; refine ⟨hequiv.1.mpr hFeas, fun S₁' p₀' hFeas' ↦ ?_⟩
    have hequiv' := prop3_p2_equiv_p2_2 hNS hσ_S hL h₁₁ h₀₀ h₁₀ h₀₁ hsum hID₀ hEH₀
      σ_ID_sq Γ_EH Γ_S P S₁' hFeas'.2.1
    have hle := hMax _ (hequiv'.1.mp hFeas'); rwa [hequiv'.2, hequiv.2] at hle

/-- **Remark 2** (`\label{rem2}`, full-rank necessity): any $(\mathrm{P}2)$-feasible covariance
matrix is nonsingular ($\det(\boldsymbol{S}) \in \mathbb{C}^\times$). -/
theorem isUnit_det_of_isFeasibleP2 {M N_EH N_S L : ℕ} {σ_S_sq : ℝ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P S) : IsUnit S.det :=
  (Matrix.isUnit_iff_isUnit_det S).mp hFeas.1.isUnit

/-- **Remark 2** (`\label{rem2}`, dedicated sensing power necessity in $(\mathrm{P}2.2)$). -/
theorem pos_of_isFeasibleP2_2_of_pos {r N_EH d : ℕ} (hd : 0 < d)
    {Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ} {Γ_EH Γ_S2_val P : ℝ}
    {S₁ : Matrix (Fin r) (Fin r) ℂ} {p₀ : ℝ}
    (hFeas : IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀) : 0 < p₀ := hFeas.2.2.1 hd

/-- **Remark 2** (`\label{rem2}`, dedicated sensing power necessity for reconstructed
$(\mathrm{P}2)$-feasible matrices). -/
theorem pos_of_isFeasibleP2_reconstructP2Cov {M N_EH r d N_S L : ℕ} (hd : 0 < d)
    {σ_S_sq : ℝ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {V₁ : Matrix (Fin M) (Fin r) ℂ}
    {V₀ : Matrix (Fin M) (Fin d) ℂ} (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1)
    (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0) (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1)
    {Γ_EH Γ_S P : ℝ} {S₁ : Matrix (Fin r) (Fin r) ℂ} {p₀ : ℝ}
    (hFeas : IsFeasibleP2 N_S σ_S_sq L H_EH Γ_EH Γ_S P (reconstructP2Cov V₁ V₀ S₁ p₀)) :
    0 < p₀ := ((posDef_reconstructP2Cov_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum S₁ p₀).mp hFeas.1).2 hd

/-! ### Section V-B & Appendix C: Low-SNR (P3), Lemma 4, and Proposition 4 -/

/-- Low-SNR communication rate proxy $\mathrm{Re}\,\mathrm{tr}
(\widetilde{\boldsymbol{H}}_{\mathrm{ID}}\boldsymbol{S}_1
\widetilde{\boldsymbol{H}}_{\mathrm{ID}}^H)$ from eq. (32a). -/
noncomputable def lowSNRRate {r N_ID : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) : ℝ := RCLike.re (Ht_ID * S₁ * Ht_IDᴴ).trace
theorem lowSNRRate_def {r N_ID : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) :
    lowSNRRate Ht_ID S₁ = RCLike.re (Ht_ID * S₁ * Ht_IDᴴ).trace := by rfl
@[simp, grind =] theorem lowSNRRate_apply {r N_ID : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) :
    lowSNRRate Ht_ID S₁ = RCLike.re (Ht_ID * S₁ * Ht_IDᴴ).trace := by rfl

/-- Cyclic trace form $\mathrm{Re}\,\mathrm{tr}(\widetilde{\boldsymbol{H}}_{\mathrm{ID}}^H
\widetilde{\boldsymbol{H}}_{\mathrm{ID}} \boldsymbol{S}_1)$. -/
theorem lowSNRRate_eq_trace_conjTranspose_mul {r N_ID : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) :
    lowSNRRate Ht_ID S₁ = RCLike.re (Ht_IDᴴ * Ht_ID * S₁).trace := by
  rw [lowSNRRate_def, Matrix.trace_mul_cycle, Matrix.mul_assoc]

/-- Nonnegativity of `lowSNRRate Ht_ID S₁` when $\boldsymbol{S}_1 \succeq \boldsymbol{0}$. -/
theorem lowSNRRate_nonneg {r N_ID : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    {S₁ : Matrix (Fin r) (Fin r) ℂ} (hS₁ : S₁.PosSemidef) : 0 ≤ lowSNRRate Ht_ID S₁ :=
  (RCLike.nonneg_iff.mp (hS₁.mul_mul_conjTranspose_same Ht_ID).trace_nonneg).1

/-- Feasibility predicate for low-SNR problem $(\mathrm{P}3)$ in eqs. (32a)–(32d). -/
def IsFeasibleP3 {r N_EH : ℕ} (d : ℕ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) : Prop :=
  S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧ Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧
  RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ ≤ Γ_S2_val ∧ RCLike.re S₁.trace + (d : ℝ) * p₀ ≤ P
theorem isFeasibleP3_def {r N_EH : ℕ} (d : ℕ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔ S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧ RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ ≤ Γ_S2_val ∧
      RCLike.re S₁.trace + (d : ℝ) * p₀ ≤ P := Iff.rfl
@[simp, grind =] theorem isFeasibleP3_iff {r N_EH : ℕ} (d : ℕ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔ S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      Γ_EH ≤ harvestedEnergy Ht_EH S₁ ∧ RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ ≤ Γ_S2_val ∧
      RCLike.re S₁.trace + (d : ℝ) * p₀ ≤ P := Iff.rfl

/-- Problem $(\mathrm{P}3)$ and problem $(\mathrm{P}2.2)$ share the same feasible set. -/
theorem isFeasibleP3_iff_isFeasibleP2_2 {r N_EH : ℕ} (d : ℕ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔
      IsFeasibleP2_2 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ := Iff.rfl

/-- Optimality predicate for low-SNR problem $(\mathrm{P}3)$. -/
def IsOptimalP3 {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) : Prop :=
  IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ∧
  ∀ S₁' p₀', IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁' p₀' →
    lowSNRRate Ht_ID S₁' ≤ lowSNRRate Ht_ID S₁
theorem isOptimalP3_def {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ)
    (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsOptimalP3 d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔
      IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ∧ ∀ S₁' p₀',
        IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁' p₀' →
        lowSNRRate Ht_ID S₁' ≤ lowSNRRate Ht_ID S₁ := Iff.rfl
@[simp, grind =] theorem isOptimalP3_iff {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ) :
    IsOptimalP3 d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ↔
      IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀ ∧ ∀ S₁' p₀',
        IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁' p₀' →
        lowSNRRate Ht_ID S₁' ≤ lowSNRRate Ht_ID S₁ := Iff.rfl

/-- Dual composite matrix $\boldsymbol{E} = \nu \boldsymbol{I}_r -
\widetilde{\boldsymbol{H}}_{\mathrm{ID}}^H \widetilde{\boldsymbol{H}}_{\mathrm{ID}} - \lambda
\widetilde{\boldsymbol{H}}_{\mathrm{EH}}^H \widetilde{\boldsymbol{H}}_{\mathrm{EH}}$. -/
noncomputable def lowSNRDualE {r N_ID N_EH : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (lam nu : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  (nu : ℂ) • 1 - Ht_IDᴴ * Ht_ID - (lam : ℂ) • (Ht_EHᴴ * Ht_EH)
theorem lowSNRDualE_def {r N_ID N_EH : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (lam nu : ℝ) : lowSNRDualE Ht_ID Ht_EH lam nu =
      (nu : ℂ) • 1 - Ht_IDᴴ * Ht_ID - (lam : ℂ) • (Ht_EHᴴ * Ht_EH) := by rfl
@[simp, grind =] theorem lowSNRDualE_apply {r N_ID N_EH : ℕ}
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (lam nu : ℝ) (i j : Fin r) : lowSNRDualE Ht_ID Ht_EH lam nu i j =
      ((nu : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) - Ht_IDᴴ * Ht_ID -
        (lam : ℂ) • (Ht_EHᴴ * Ht_EH)) i j := by rfl

/-- `lowSNRDualE Ht_ID Ht_EH lam nu` is Hermitian for all real dual variables. -/
theorem isHermitian_lowSNRDualE {r N_ID N_EH : ℕ} (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (lam nu : ℝ) :
    (lowSNRDualE Ht_ID Ht_EH lam nu).IsHermitian := by simp [lowSNRDualE_def, Matrix.IsHermitian]

/-- Lagrangian $\mathcal{L}_3(\boldsymbol{S}_1, p_0, \lambda, \mu, \nu)$ of $(\mathrm{P}3)$
from Appendix C eq. (38). -/
noncomputable def lowSNRLagrangian {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ lam mu nu : ℝ) : ℝ :=
  -RCLike.re (lowSNRDualE Ht_ID Ht_EH lam nu * S₁).trace - mu * RCLike.re S₁⁻¹.trace -
    (d : ℝ) * (mu / p₀ + nu * p₀) - lam * Γ_EH + mu * Γ_S2_val + nu * P
theorem lowSNRLagrangian_def {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (p₀ lam mu nu : ℝ) : lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu =
      -RCLike.re (lowSNRDualE Ht_ID Ht_EH lam nu * S₁).trace - mu * RCLike.re S₁⁻¹.trace -
        (d : ℝ) * (mu / p₀ + nu * p₀) - lam * Γ_EH + mu * Γ_S2_val + nu * P := by rfl
@[simp, grind =] theorem lowSNRLagrangian_apply {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ lam mu nu : ℝ) :
    lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu =
      -RCLike.re (lowSNRDualE Ht_ID Ht_EH lam nu * S₁).trace - mu * RCLike.re S₁⁻¹.trace -
        (d : ℝ) * (mu / p₀ + nu * p₀) - lam * Γ_EH + mu * Γ_S2_val + nu * P := by rfl

/-- Equivalence between Appendix C eq. (38) and the primal objective-plus-slacks form of
$\mathcal{L}_3$. -/
theorem lowSNRLagrangian_eq_primal_form {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P : ℝ) (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ lam mu nu : ℝ) :
    lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu =
      lowSNRRate Ht_ID S₁ + lam * (harvestedEnergy Ht_EH S₁ - Γ_EH) +
      mu * (Γ_S2_val - (RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀)) +
      nu * (P - (RCLike.re S₁.trace + (d : ℝ) * p₀)) := by
  rw [lowSNRLagrangian_def, lowSNRDualE_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_sub, map_sub, map_sub,
    re_ofReal_mul_trace, re_ofReal_mul_trace, ← lowSNRRate_eq_trace_conjTranspose_mul,
    ← harvestedEnergy_eq_trace_conjTranspose_mul]; ring

/-- Weak duality for $(\mathrm{P}3)$: for feasible $(\boldsymbol{S}_1, p_0)$ and $\lambda, \mu,
\nu \ge 0$, `lowSNRRate Ht_ID S₁ ≤ lowSNRLagrangian ...`. -/
theorem lowSNRRate_le_lowSNRLagrangian_of_isFeasibleP3 {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    {Γ_EH Γ_S2_val P : ℝ} {S₁ : Matrix (Fin r) (Fin r) ℂ} {p₀ lam mu nu : ℝ}
    (hFeas : IsFeasibleP3 d Ht_EH Γ_EH Γ_S2_val P S₁ p₀) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hnu : 0 ≤ nu) : lowSNRRate Ht_ID S₁ ≤
      lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu := by
  rw [lowSNRLagrangian_eq_primal_form]
  linarith [mul_nonneg hlam (sub_nonneg.mpr hFeas.2.2.2.1),
    mul_nonneg hmu (sub_nonneg.mpr hFeas.2.2.2.2.1),
    mul_nonneg hnu (sub_nonneg.mpr hFeas.2.2.2.2.2)]

/-- Dual function $g_3(\lambda, \mu, \nu)$ of $(\mathrm{P}3)$ from Appendix C eq. (39). -/
noncomputable def lowSNRDualFunc {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P lam mu nu : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ), S₁.PosDef ∧ 0 ≤ p₀ ∧
    (0 < d → 0 < p₀) ∧ v = lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu}
theorem lowSNRDualFunc_def {r N_ID N_EH : ℕ} (d : ℕ) (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) (Γ_EH Γ_S2_val P lam mu nu : ℝ) :
    lowSNRDualFunc d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam mu nu = sSup {v : ℝ | ∃ S₁ p₀,
      S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      v = lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu} := by rfl
@[simp, grind =] theorem lowSNRDualFunc_apply {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P lam mu nu : ℝ) :
    lowSNRDualFunc d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam mu nu = sSup {v : ℝ | ∃ S₁ p₀,
      S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      v = lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu} := by rfl

/-- **Lemma 4**: if $\mu \ge 0$ and $\mathcal{L}_3(\cdot, \cdot, \lambda,
\mu, \nu)$ is bounded above over $\boldsymbol{S}_1 \succ \boldsymbol{0}, p_0 \ge 0$ ($p_0 > 0$
when $d > 0$), then $\boldsymbol{E} \succeq \boldsymbol{0}$. -/
theorem lem4_lowSNRDualE_posSemidef_of_bddAbove {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P lam mu nu : ℝ) (hmu : 0 ≤ mu)
    (hbdd : BddAbove {v : ℝ | ∃ (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ),
      S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      v = lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu}) :
    (lowSNRDualE Ht_ID Ht_EH lam nu).PosSemidef := by
  obtain ⟨B, hB⟩ := hbdd; let E := lowSNRDualE Ht_ID Ht_EH lam nu
  have hEh := isHermitian_lowSNRDualE Ht_ID Ht_EH lam nu
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨hEh, fun v ↦ ?_⟩; by_contra hnot
  have hv_lt : RCLike.re (star v ⬝ᵥ (E *ᵥ v)) < 0 := lt_of_not_ge fun hge ↦ hnot <|
    Complex.le_def.mpr ⟨hge, by
      simpa [RCLike.im] using (hEh.im_star_dotProduct_mulVec_self v).symm⟩
  let a := -RCLike.re (star v ⬝ᵥ (E *ᵥ v)); have ha : 0 < a := neg_pos.mpr hv_lt
  let num := B + RCLike.re E.trace + mu * (r : ℝ) + (d : ℝ) * (mu + nu) +
    lam * Γ_EH - mu * Γ_S2_val - nu * P + 1
  let t := max 0 (num / a); have ht : 0 ≤ t := le_max_left _ _
  have hta : num ≤ t * a := by
    simpa [div_mul_cancel₀ _ ha.ne'] using
      mul_le_mul_of_nonneg_right (le_max_right 0 (num / a)) ha.le
  let S₁ : Matrix (Fin r) (Fin r) ℂ := 1 + (t : ℂ) • Matrix.vecMulVec v (star v)
  have hsm := inv_posDef_add_smul_vecMulVec (Matrix.PosDef.one (n := Fin r)) ht v
  let w := (1 : Matrix (Fin r) (Fin r) ℂ)⁻¹ *ᵥ v
  have htr_inv_le : RCLike.re S₁⁻¹.trace ≤ (r : ℝ) := by
    have h1 := hsm.2.2.2; have hq := hsm.2.1
    have hden_pos : 0 < 1 + t * RCLike.re (star v ⬝ᵥ w) := by nlinarith
    have hone : RCLike.re (1 : Matrix (Fin r) (Fin r) ℂ)⁻¹.trace = (r : ℝ) := by simp
    have hww : 0 ≤ RCLike.re (star w ⬝ᵥ w) := by
      simpa [one_mulVec] using (Matrix.PosDef.one (n := Fin r)).posSemidef.re_dotProduct_nonneg w
    have := mul_nonneg (div_nonneg ht hden_pos.le) hww
    change RCLike.re S₁⁻¹.trace = _ at h1; linarith
  have htr_E : RCLike.re (E * S₁).trace = RCLike.re E.trace - t * a := by
    rw [show E * S₁ = E + (t : ℂ) • (E * Matrix.vecMulVec v (star v)) by
      simp only [S₁, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]]
    rw [re_add_ofReal_smul_trace, trace_mul_vecMulVec_star,
      show RCLike.re (star v ⬝ᵥ (E *ᵥ v)) = -a from by dsimp [a]; ring]; ring
  have hle_B := hB ⟨S₁, 1, hsm.1, zero_le_one, fun _ ↦ zero_lt_one, rfl⟩
  rw [lowSNRLagrangian_def] at hle_B
  change -RCLike.re (E * S₁).trace - mu * RCLike.re S₁⁻¹.trace - (d : ℝ) * (mu / 1 + nu * 1) -
    lam * Γ_EH + mu * Γ_S2_val + nu * P ≤ B at hle_B
  rw [htr_E, div_one, mul_one] at hle_B; linarith [mul_le_mul_of_nonneg_left htr_inv_le hmu]

/-- Closed-form low-SNR optimal transmit covariance $\boldsymbol{S}_1^{\mathrm{low}} =
\boldsymbol{Q}_{\mathrm{e}} \mathrm{diag}\big(\sqrt{\mu / \sigma_{\mathrm{e},k}}\big)
\boldsymbol{Q}_{\mathrm{e}}^H$ from eq. (33). -/
noncomputable def lowSNRS1Opt {r : ℕ} (Q_e : Matrix (Fin r) (Fin r) ℂ) (σ_e : Fin r → ℝ)
    (mu : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  Q_e * Matrix.diagonal (fun k ↦ ((Real.sqrt (mu / σ_e k) : ℝ) : ℂ)) * Q_eᴴ
theorem lowSNRS1Opt_def {r : ℕ} (Q_e : Matrix (Fin r) (Fin r) ℂ) (σ_e : Fin r → ℝ) (mu : ℝ) :
    lowSNRS1Opt Q_e σ_e mu =
      Q_e * Matrix.diagonal (fun k ↦ ((Real.sqrt (mu / σ_e k) : ℝ) : ℂ)) * Q_eᴴ := by rfl
@[simp, grind =] theorem lowSNRS1Opt_apply {r : ℕ} (Q_e : Matrix (Fin r) (Fin r) ℂ)
    (σ_e : Fin r → ℝ) (mu : ℝ) (i j : Fin r) : lowSNRS1Opt Q_e σ_e mu i j =
      (Q_e * Matrix.diagonal (fun k ↦ ((Real.sqrt (mu / σ_e k) : ℝ) : ℂ)) * Q_eᴴ) i j := by rfl

/-- Closed-form low-SNR dedicated sensing power $p_0^{\mathrm{low}} = \sqrt{\mu / \nu}$ from
eq. (33). -/
noncomputable def lowSNRP0Opt (mu nu : ℝ) : ℝ := Real.sqrt (mu / nu)
theorem lowSNRP0Opt_def (mu nu : ℝ) : lowSNRP0Opt mu nu = Real.sqrt (mu / nu) := by rfl
@[simp, grind =] theorem lowSNRP0Opt_apply (mu nu : ℝ) :
    lowSNRP0Opt mu nu = Real.sqrt (mu / nu) := by rfl

/-- `lowSNRS1Opt Q_e σ_e mu` is positive definite when $\boldsymbol{Q}_{\mathrm{e}}$ is
unitary, $\sigma_{\mathrm{e},k} > 0$, and $\mu > 0$. -/
theorem posDef_lowSNRS1Opt {r : ℕ} {Q_e : Matrix (Fin r) (Fin r) ℂ} {σ_e : Fin r → ℝ} {mu : ℝ}
    (hQ₂ : Q_e * Q_eᴴ = 1) (hσ : ∀ k, 0 < σ_e k) (hmu : 0 < mu) :
    (lowSNRS1Opt Q_e σ_e mu).PosDef := by
  rw [lowSNRS1Opt_def]; refine posDef_mul_mul_conjTranspose hQ₂ ?_
  rw [Matrix.posDef_diagonal_iff]
  exact fun k ↦ Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (div_pos hmu (hσ k)), rfl⟩

/-- `lowSNRP0Opt mu nu` is strictly positive when $\mu > 0$ and $\nu > 0$. -/
theorem pos_lowSNRP0Opt {mu nu : ℝ} (hmu : 0 < mu) (hnu : 0 < nu) : 0 < lowSNRP0Opt mu nu :=
  Real.sqrt_pos.mpr (div_pos hmu hnu)

private theorem eq_diagonal_of_posDef_of_sum_inv_diag_eq {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℂ} (hS : S.PosDef)
    (heq : ∑ k : Fin r, (RCLike.re (S k k))⁻¹ = RCLike.re S⁻¹.trace) :
    ∀ i j : Fin r, i ≠ j → S i j = 0 := by
  intro i j hij; by_contra hne
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv.trans (Equiv.swap j (Fin.last n))
  have he_inr : e (Sum.inr 0) = j := by
    simp [e, show finSumFinEquiv (Sum.inr 0) = Fin.last n from Fin.ext (by simp)]
  obtain ⟨l, hel⟩ : ∃ l : Fin n, e (Sum.inl l) = i := by
    rcases hx : e.symm i with l | z
    · exact ⟨l, by rw [← hx, Equiv.apply_symm_apply]⟩
    · exact absurd ((Equiv.apply_symm_apply e i).symm.trans (by rw [hx, Fin.eq_zero z, he_inr]))
        hij
  let M : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := S.submatrix e e
  have hM_pd : M.PosDef := hS.submatrix e.injective
  have hM_blocks : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ := by
    have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᴴ := by
      ext a b; exact (hM_pd.isHermitian.apply _ _).symm
    rw [← h21]; exact (Matrix.fromBlocks_toBlocks M).symm
  have h11_pd : M.toBlocks₁₁.PosDef := hM_pd.submatrix Sum.inl_injective
  have h22_pd : M.toBlocks₂₂.PosDef := hM_pd.submatrix Sum.inr_injective
  have h12_ne : M.toBlocks₁₂ ≠ 0 := fun h0 ↦ hne <| by
    have h0ij : M.toBlocks₁₂ l 0 = 0 := congrFun (congrFun h0 l) 0
    change S (e (Sum.inl l)) (e (Sum.inr 0)) = 0 at h0ij; rwa [hel, he_inr] at h0ij
  have hlt := trace_inv_fromBlocks_diag_lt _ _ _ (hM_blocks ▸ hM_pd) h12_ne
  rw [trace_inv_fromBlocks_diag h11_pd h22_pd, ← hM_blocks] at hlt
  have hM_tr : RCLike.re M⁻¹.trace = RCLike.re S⁻¹.trace := by
    rw [Matrix.inv_submatrix_equiv S e e]
    exact congrArg RCLike.re (Equiv.sum_comp e fun k ↦ S⁻¹ k k)
  have h11 := trace_inv_diagonal_le_trace_inv M.toBlocks₁₁ h11_pd
  have h22 : (RCLike.re (M.toBlocks₂₂ 0 0))⁻¹ ≤ RCLike.re M.toBlocks₂₂⁻¹.trace := by
    simpa [Fintype.sum_unique] using trace_inv_diagonal_le_trace_inv M.toBlocks₂₂ h22_pd
  have hsplit : ∑ k : Fin (n + 1), (RCLike.re (S k k))⁻¹ =
      (∑ a : Fin n, (RCLike.re (M.toBlocks₁₁ a a))⁻¹) + (RCLike.re (M.toBlocks₂₂ 0 0))⁻¹ := by
    rw [← Equiv.sum_comp e (fun k ↦ (RCLike.re (S k k))⁻¹), Fintype.sum_sum_type,
      Fin.sum_univ_one]; rfl
  linarith

private theorem mul_add_div_eq_two_mul_sqrt_iff {μ σ x : ℝ} (hμ : 0 < μ) (hσ : 0 < σ)
    (hx : 0 < x) (heq : σ * x + μ / x = 2 * Real.sqrt (μ * σ)) : x = Real.sqrt (μ / σ) := by
  have hprod : Real.sqrt (σ * x) * Real.sqrt (μ / x) = Real.sqrt (μ * σ) := by
    rw [← Real.sqrt_mul (mul_nonneg hσ.le hx.le)]; congr 1; field_simp [hx.ne']
  have hsq : (Real.sqrt (σ * x) - Real.sqrt (μ / x)) ^ 2 = 0 := by
    nlinarith [Real.sq_sqrt (mul_nonneg hσ.le hx.le), Real.sq_sqrt (div_nonneg hμ.le hx.le)]
  have hsq1 := congrArg (· ^ 2) (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [Real.sq_sqrt (mul_nonneg hσ.le hx.le), Real.sq_sqrt (div_nonneg hμ.le hx.le)] at hsq1
  rw [← Real.sqrt_sq hx.le, show x ^ 2 = μ / σ by field_simp [hσ.ne', hx.ne'] at hsq1 ⊢; linarith]

/-- Global Lagrangian maximization and uniqueness eq. (33) (Appendix C): for $\mu > 0$,
$\nu > 0$, and $\boldsymbol{E} \succ \boldsymbol{0}$, $(\boldsymbol{S}_1^{\mathrm{low}},
p_0^{\mathrm{low}})$ is the unique maximizer of $\mathcal{L}_3$. -/
theorem prop4_lagrangian_max_eq_Slow {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    (Γ_EH Γ_S2_val P lam mu nu : ℝ) (hmu : 0 < mu) (hnu : 0 < nu)
    {Q_e : Matrix (Fin r) (Fin r) ℂ} {σ_e : Fin r → ℝ}
    (hQ₁ : Q_eᴴ * Q_e = 1) (hQ₂ : Q_e * Q_eᴴ = 1) (hσ : ∀ k, 0 < σ_e k)
    (hE_evd : lowSNRDualE Ht_ID Ht_EH lam nu =
      Q_e * Matrix.diagonal (fun k ↦ (σ_e k : ℂ)) * Q_eᴴ) :
    let S₁_opt := lowSNRS1Opt Q_e σ_e mu; let p₀_opt := lowSNRP0Opt mu nu
    S₁_opt.PosDef ∧ 0 < p₀_opt ∧
    lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu =
      -∑ k : Fin r, 2 * Real.sqrt (mu * σ_e k) - (d : ℝ) * (2 * Real.sqrt (mu * nu)) -
        lam * Γ_EH + mu * Γ_S2_val + nu * P ∧
    ∀ (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ), S₁.PosDef → 0 ≤ p₀ → (0 < d → 0 < p₀) →
      lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu ≤
        lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu ∧
      (lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu =
        lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu →
        S₁ = S₁_opt ∧ (0 < d → p₀ = p₀_opt)) := by
  intro S₁_opt p₀_opt
  let D_σ := Matrix.diagonal (fun k ↦ (σ_e k : ℂ))
  let D_opt := Matrix.diagonal (fun k ↦ ((Real.sqrt (mu / σ_e k) : ℝ) : ℂ))
  let D_inv := Matrix.diagonal (fun k ↦ (((Real.sqrt (mu / σ_e k))⁻¹ : ℝ) : ℂ))
  have hD_opt_pd : D_opt.PosDef := (Matrix.posDef_diagonal_iff).mpr
    fun k ↦ Complex.pos_iff.mpr ⟨Real.sqrt_pos.mpr (div_pos hmu (hσ k)), rfl⟩
  have hD_inv : D_opt⁻¹ = D_inv := Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with k
    exact_mod_cast mul_inv_cancel₀ (Real.sqrt_pos.mpr (div_pos hmu (hσ k))).ne'
  have hopt_tr_E : RCLike.re (lowSNRDualE Ht_ID Ht_EH lam nu * S₁_opt).trace =
      ∑ k : Fin r, σ_e k * Real.sqrt (mu / σ_e k) := by
    have hmul : lowSNRDualE Ht_ID Ht_EH lam nu * S₁_opt = Q_e * (D_σ * D_opt) * Q_eᴴ := by
      rw [hE_evd]; change Q_e * D_σ * Q_eᴴ * (Q_e * D_opt * Q_eᴴ) = _
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q_eᴴ Q_e, hQ₁, Matrix.one_mul]
    rw [hmul, Matrix.trace_mul_cycle, hQ₁, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]; simp [← Complex.ofReal_mul]
  have hopt_tr_inv : RCLike.re S₁_opt⁻¹.trace = ∑ k : Fin r, (Real.sqrt (mu / σ_e k))⁻¹ := by
    have hinv : S₁_opt⁻¹ = Q_e * D_inv * Q_eᴴ := by
      rw [← hD_inv]; exact inv_conj_unitary hQ₁ hQ₂ hD_opt_pd
    rw [hinv, Matrix.trace_mul_cycle, hQ₁, Matrix.one_mul, Matrix.trace_diagonal]; simp
  have hopt_val : lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu =
      -∑ k : Fin r, 2 * Real.sqrt (mu * σ_e k) - (d : ℝ) * (2 * Real.sqrt (mu * nu)) -
        lam * Γ_EH + mu * Γ_S2_val + nu * P := by
    have hsum_eq : ∑ k : Fin r, σ_e k * Real.sqrt (mu / σ_e k) +
        mu * ∑ k : Fin r, (Real.sqrt (mu / σ_e k))⁻¹ =
          ∑ k : Fin r, 2 * Real.sqrt (mu * σ_e k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← div_eq_mul_inv]; exact mul_add_div_sqrt_eq hmu (hσ k)
    have hp₀_eq : mu / p₀_opt + nu * p₀_opt = 2 * Real.sqrt (mu * nu) := by
      dsimp [p₀_opt, lowSNRP0Opt]; rw [add_comm]; exact mul_add_div_sqrt_eq hmu hnu
    rw [lowSNRLagrangian_def, hopt_tr_E, hopt_tr_inv, hp₀_eq]; linarith
  refine ⟨posDef_lowSNRS1Opt hQ₂ hσ hmu, pos_lowSNRP0Opt hmu hnu, hopt_val, ?_⟩
  intro S₁ p₀ hS₁ hp₀ hp₀_d
  let S_t : Matrix (Fin r) (Fin r) ℂ := Q_eᴴ * S₁ * Q_e
  have hS_t_pd : S_t.PosDef := by
    simpa [S_t, conjTranspose_conjTranspose] using
      posDef_mul_mul_conjTranspose (U := Q_eᴴ) (by simpa using hQ₁) hS₁
  have htr_inv_eq : RCLike.re S₁⁻¹.trace = RCLike.re S_t⁻¹.trace := by
    rw [show S_t⁻¹ = Q_eᴴ * S₁⁻¹ * Q_e from by
      simpa [S_t, conjTranspose_conjTranspose] using
        inv_conj_unitary (U := Q_eᴴ) (by simpa using hQ₂) (by simpa using hQ₁) hS₁,
      Matrix.trace_mul_cycle, hQ₂, Matrix.one_mul]
  have htr_E_eq : RCLike.re (lowSNRDualE Ht_ID Ht_EH lam nu * S₁).trace =
      ∑ k : Fin r, σ_e k * RCLike.re (S_t k k) := by
    have htr : (lowSNRDualE Ht_ID Ht_EH lam nu * S₁).trace = (D_σ * S_t).trace := by
      rw [hE_evd, Matrix.mul_assoc Q_e, Matrix.mul_assoc Q_e, Matrix.trace_mul_comm Q_e]
      simp only [D_σ, S_t, Matrix.mul_assoc]
    rw [htr, Matrix.trace]; simp only [Matrix.diag_apply, D_σ, Matrix.diagonal_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have him := (Complex.pos_iff.mp (hS_t_pd.diag_pos (i := k))).2.symm
    change ((σ_e k : ℂ) * S_t k k).re = _; simp [Complex.mul_re, him, RCLike.re_to_complex]
  have hx_pos : ∀ k : Fin r, 0 < RCLike.re (S_t k k) := fun k ↦
    (Complex.pos_iff.mp (hS_t_pd.diag_pos (i := k))).1
  have hdiag_inv := trace_inv_diagonal_le_trace_inv S_t hS_t_pd
  have h1d : ∀ k : Fin r, 2 * Real.sqrt (mu * σ_e k) ≤
      σ_e k * RCLike.re (S_t k k) + mu / RCLike.re (S_t k k) := fun k ↦
    two_mul_sqrt_le_mul_add_div hmu.le (hσ k).le (hx_pos k)
  have hp₀_bd : (d : ℝ) * (2 * Real.sqrt (mu * nu)) ≤ (d : ℝ) * (mu / p₀ + nu * p₀) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact mul_le_mul_of_nonneg_left (by
        rw [add_comm]; exact two_mul_sqrt_le_mul_add_div hmu.le hnu.le (hp₀_d hd))
        (Nat.cast_nonneg d)
  have hsum_1d := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ h1d k
  have hsum_split : ∑ k : Fin r, (σ_e k * RCLike.re (S_t k k) + mu / RCLike.re (S_t k k)) =
      (∑ k : Fin r, σ_e k * RCLike.re (S_t k k)) +
        mu * ∑ k : Fin r, (RCLike.re (S_t k k))⁻¹ := by
    simp only [div_eq_mul_inv, Finset.sum_add_distrib, Finset.mul_sum]
  have hmu_diag := mul_le_mul_of_nonneg_left hdiag_inv hmu.le
  have hbound : lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu ≤
      lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu := by
    rw [hopt_val, lowSNRLagrangian_def, htr_E_eq, htr_inv_eq]; nlinarith
  refine ⟨hbound, fun heq ↦ ?_⟩
  rw [hopt_val, lowSNRLagrangian_def, htr_E_eq, htr_inv_eq] at heq
  have hinv_eq : ∑ k : Fin r, (RCLike.re (S_t k k))⁻¹ = RCLike.re S_t⁻¹.trace := by
    have hz : mu * (RCLike.re S_t⁻¹.trace - ∑ k : Fin r, (RCLike.re (S_t k k))⁻¹) = 0 := by
      linarith
    linarith [(mul_eq_zero.mp hz).resolve_left hmu.ne']
  have h1d_eq : ∀ k : Fin r,
      σ_e k * RCLike.re (S_t k k) + mu / RCLike.re (S_t k k) = 2 * Real.sqrt (mu * σ_e k) := by
    have hz : ∑ k : Fin r, (σ_e k * RCLike.re (S_t k k) + mu / RCLike.re (S_t k k) -
        2 * Real.sqrt (mu * σ_e k)) = 0 := by rw [Finset.sum_sub_distrib]; linarith
    intro k; linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (h1d j)).mp hz k
      (Finset.mem_univ k)]
  have hS_t_eq : S_t = D_opt := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hre := mul_add_div_eq_two_mul_sqrt_iff hmu (hσ i) (hx_pos i) (h1d_eq i)
      have him := (Complex.pos_iff.mp (hS_t_pd.diag_pos (i := i))).2.symm
      exact Complex.ext (by simpa [D_opt] using hre) (by simp [D_opt, him])
    · rw [eq_diagonal_of_posDef_of_sum_inv_diag_eq hS_t_pd hinv_eq i j hij]; simp [D_opt, hij]
  refine ⟨?_, fun hd ↦ ?_⟩
  · calc S₁ = (Q_e * Q_eᴴ) * S₁ * (Q_e * Q_eᴴ) := by rw [hQ₂, Matrix.one_mul, Matrix.mul_one]
      _ = Q_e * S_t * Q_eᴴ := by simp only [S_t, Matrix.mul_assoc]
      _ = S₁_opt := by rw [hS_t_eq]; rfl
  · have hdz : (d : ℝ) * (mu / p₀ + nu * p₀ - 2 * Real.sqrt (mu * nu)) = 0 := by
      rw [mul_sub]; linarith
    exact mul_add_div_eq_two_mul_sqrt_iff hmu hnu (hp₀_d hd)
      (by linarith [(mul_eq_zero.mp hdz).resolve_left (Nat.cast_pos.mpr hd).ne'])

/-- Dual function subgradient inequality for $g_3(\lambda, \mu, \nu)$ (Appendix C). -/
theorem lowSNRDualFunc_subgradient {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    {Γ_EH Γ_S2_val P lam mu nu lam' mu' nu' : ℝ}
    {S₁_star : Matrix (Fin r) (Fin r) ℂ} {p₀_star : ℝ}
    (hS₁ : S₁_star.PosDef) (hp₀ : 0 ≤ p₀_star) (hp₀_d : 0 < d → 0 < p₀_star)
    (hg : lowSNRDualFunc d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam mu nu =
      lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_star p₀_star lam mu nu)
    (hbdd' : BddAbove {v : ℝ | ∃ (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ),
      S₁.PosDef ∧ 0 ≤ p₀ ∧ (0 < d → 0 < p₀) ∧
      v = lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam' mu' nu'}) :
    lowSNRDualFunc d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam mu nu +
      (lam' - lam) * (RCLike.re (Ht_EHᴴ * Ht_EH * S₁_star).trace - Γ_EH) +
      (mu' - mu) * (Γ_S2_val - (RCLike.re S₁_star⁻¹.trace + (d : ℝ) / p₀_star)) +
      (nu' - nu) * (P - (RCLike.re S₁_star.trace + (d : ℝ) * p₀_star)) ≤
      lowSNRDualFunc d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam' mu' nu' := by
  have hle := le_csSup hbdd' ⟨S₁_star, p₀_star, hS₁, hp₀, hp₀_d, rfl⟩
  rw [← lowSNRDualFunc_def] at hle
  rw [hg, lowSNRLagrangian_eq_primal_form, harvestedEnergy_eq_trace_conjTranspose_mul]
  rw [lowSNRLagrangian_eq_primal_form, harvestedEnergy_eq_trace_conjTranspose_mul] at hle; linarith

/-- Minimum-eigenvalue subgradient inequality for $\boldsymbol{E}(\lambda, \mu, \nu) \succeq
\boldsymbol{0}$ (Appendix C). -/
theorem lowSNRDualE_minEig_subgradient {r N_ID N_EH : ℕ}
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    {lam mu nu lam' mu' nu' σ_min σ_min' : ℝ} {q₃ : Fin r → ℂ} (hq₃ : star q₃ ⬝ᵥ q₃ = 1)
    (hmin : RCLike.re (star q₃ ⬝ᵥ (lowSNRDualE Ht_ID Ht_EH lam nu *ᵥ q₃)) = σ_min)
    (hmin' : ∀ q : Fin r → ℂ, star q ⬝ᵥ q = 1 →
      σ_min' ≤ RCLike.re (star q ⬝ᵥ (lowSNRDualE Ht_ID Ht_EH lam' nu' *ᵥ q))) :
    (-σ_min) + (lam' - lam) * RCLike.re (star q₃ ⬝ᵥ ((Ht_EHᴴ * Ht_EH) *ᵥ q₃)) +
      (mu' - mu) * 0 + (nu' - nu) * (-1) ≤ -σ_min' := by
  have hE_diff : lowSNRDualE Ht_ID Ht_EH lam' nu' = lowSNRDualE Ht_ID Ht_EH lam nu +
      ((nu' - nu : ℝ) : ℂ) • 1 - ((lam' - lam : ℝ) : ℂ) • (Ht_EHᴴ * Ht_EH) := by
    simp only [lowSNRDualE_def]; ext i j; simp; ring
  have hdiff : RCLike.re (star q₃ ⬝ᵥ (lowSNRDualE Ht_ID Ht_EH lam' nu' *ᵥ q₃)) =
      σ_min + (nu' - nu) - (lam' - lam) * RCLike.re (star q₃ ⬝ᵥ ((Ht_EHᴴ * Ht_EH) *ᵥ q₃)) := by
    rw [hE_diff, Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hq₃, mul_one]
    simp only [map_sub, map_add, RCLike.re_to_complex, Complex.ofReal_re, Complex.re_ofReal_mul]
    rw [← hmin]; rfl
  linarith [hmin' q₃ hq₃]

private lemma inv_convex_on_pos {a b p₁ p₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) : 1 / (a * p₁ + b * p₂) ≤ a / p₁ + b / p₂ := by
  have hden : 0 < a * p₁ + b * p₂ := by
    rcases eq_or_lt_of_le ha with rfl | _
    · rw [zero_add] at hab; subst hab; simpa using hp₂
    · positivity
  have hid : (a / p₁ + b / p₂) * (a * p₁ + b * p₂) - 1 = a * b * (p₁ - p₂) ^ 2 / (p₁ * p₂) := by
    rw [← one_pow 2, ← hab]; field_simp [hp₁.ne', hp₂.ne']; ring
  exact (div_le_iff₀ hden).mpr <| by
    linarith [show 0 ≤ a * b * (p₁ - p₂) ^ 2 / (p₁ * p₂) by positivity]

/-- Slater strong duality and complementary slackness for low-SNR problem $(\mathrm{P}3)$. -/
theorem exists_strong_duality_multipliers_P3 {r N_ID N_EH : ℕ} (d : ℕ)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ)
    {Γ_EH Γ_S2_val P : ℝ} {S₀ : Matrix (Fin r) (Fin r) ℂ} {p₀0 : ℝ}
    (hS₀_pd : S₀.PosDef) (hp₀0_nn : 0 ≤ p₀0) (hp₀0_d : 0 < d → 0 < p₀0)
    (hSlater_EH : Γ_EH < harvestedEnergy Ht_EH S₀ ∨ Γ_EH ≤ 0)
    (hSlater_CRB : RCLike.re S₀⁻¹.trace + (d : ℝ) / p₀0 < Γ_S2_val)
    (hSlater_Tr : RCLike.re S₀.trace + (d : ℝ) * p₀0 < P)
    {S₁_opt : Matrix (Fin r) (Fin r) ℂ} {p₀_opt : ℝ}
    (hOpt : IsOptimalP3 d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt) :
    ∃ lam mu nu : ℝ, 0 ≤ lam ∧ 0 ≤ mu ∧ 0 ≤ nu ∧
      (lowSNRDualE Ht_ID Ht_EH lam nu).PosSemidef ∧
      lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu =
        lowSNRRate Ht_ID S₁_opt ∧
      (∀ (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ), S₁.PosDef → 0 ≤ p₀ → (0 < d → 0 < p₀) →
        lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam mu nu ≤
          lowSNRRate Ht_ID S₁_opt) ∧
      lam * (harvestedEnergy Ht_EH S₁_opt - Γ_EH) = 0 ∧
      mu * (Γ_S2_val - (RCLike.re S₁_opt⁻¹.trace + (d : ℝ) / p₀_opt)) = 0 ∧
      nu * (P - (RCLike.re S₁_opt.trace + (d : ℝ) * p₀_opt)) = 0 := by
  let E_sp := WithLp 2 (Matrix.HermFrobenius (Fin r) × ℝ)
  let mat : E_sp → Matrix (Fin r) (Fin r) ℂ := fun x ↦ (WithLp.ofLp x).1.toMatrix
  let scl : E_sp → ℝ := fun x ↦ (WithLp.ofLp x).2
  have hmat_r : ∀ (a b : ℝ) (x y : E_sp), mat (a • x + b • y) = a • mat x + b • mat y := by
    intro a b x y
    have h1 : (WithLp.ofLp (a • x + b • y)).1 =
        a • (WithLp.ofLp x).1 + b • (WithLp.ofLp y).1 := rfl
    dsimp only [mat]; rw [h1, map_add, map_smul, map_smul]
  have hre_lin : ∀ (C : Matrix (Fin r) (Fin r) ℂ) (a b : ℝ) (x y : E_sp),
      RCLike.re (C * mat (a • x + b • y)).trace =
        a * RCLike.re (C * mat x).trace + b * RCLike.re (C * mat y).trace := fun C a b x y ↦ by
    have hmc : mat (a • x + b • y) = (a : ℂ) • mat x + (b : ℂ) • mat y := by
      rw [hmat_r]; ext i j; simp [Complex.real_smul]
    rw [hmc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, re_lin_comb_trace]
  let Ω : Set E_sp := {x | (mat x).PosDef ∧ 0 ≤ scl x ∧ (0 < d → 0 < scl x)}
  have hΩ_conv : Convex ℝ Ω := by
    rintro x ⟨hx₁, hx₂, hxd⟩ y ⟨hy₁, hy₂, hyd⟩ a b ha hb hab
    refine ⟨?_, by change 0 ≤ a * scl x + b * scl y; nlinarith, fun hd ↦ ?_⟩
    · rw [hmat_r]; rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hy₁
      · exact (hx₁.smul ha_pos).add_posSemidef (hy₁.posSemidef.smul hb)
    · change 0 < a * scl x + b * scl y; rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simpa using hyd hd
      · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hxd hd)) (mul_nonneg hb hy₂)
  have hcc : ∀ (c a b : ℝ), a + b = 1 → a * c + b * c = c := fun c a b hab ↦ by
    rw [← add_mul, hab, one_mul]
  let f : E_sp → ℝ := fun x ↦ lowSNRRate Ht_ID (mat x)
  have hf_conc : ConcaveOn ℝ Ω f := ⟨hΩ_conv, fun x _ y _ a b _ _ _ ↦ by
    dsimp only [f]
    simp only [lowSNRRate_eq_trace_conjTranspose_mul, hre_lin, smul_eq_mul, le_rfl]⟩
  let g_EH : E_sp → ℝ := fun x ↦ Γ_EH - harvestedEnergy Ht_EH (mat x)
  let g_CRB : E_sp → ℝ := fun x ↦ RCLike.re (mat x)⁻¹.trace + (d : ℝ) / scl x - Γ_S2_val
  let g_Tr : E_sp → ℝ := fun x ↦ RCLike.re (mat x).trace + (d : ℝ) * scl x - P
  have hg_EH : ConvexOn ℝ Ω g_EH := ⟨hΩ_conv, fun x _ y _ a b _ _ hab ↦ by
    dsimp only [g_EH]
    simp only [harvestedEnergy_eq_trace_conjTranspose_mul, hre_lin, smul_eq_mul]
    linarith [hcc Γ_EH a b hab]⟩
  have hg_CRB : ConvexOn ℝ Ω g_CRB := ⟨hΩ_conv, fun x hx y hy a b ha hb hab ↦ by
    have hinv := (convexOn_re_trace_inv_posDef r).2 hx.1 hy.1 ha hb hab
    rw [← hmat_r a b x y, smul_eq_mul, smul_eq_mul] at hinv; dsimp only [g_CRB] at hinv ⊢
    have hd_conv :
        (d : ℝ) / scl (a • x + b • y) ≤ a * ((d : ℝ) / scl x) + b * ((d : ℝ) / scl y) := by
      change (d : ℝ) / (a * scl x + b * scl y) ≤ _; rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have h2 := mul_le_mul_of_nonneg_left (inv_convex_on_pos ha hb hab (hx.2.2 hd) (hy.2.2 hd))
          (Nat.cast_nonneg d)
        linarith [show (d : ℝ) * (1 / (a * scl x + b * scl y)) = (d : ℝ) / (a * scl x + b * scl y)
          from by ring, show (d : ℝ) * (a / scl x + b / scl y) = a * ((d : ℝ) / scl x) +
          b * ((d : ℝ) / scl y) from by ring]
    simp only [smul_eq_mul]; linarith [hcc Γ_S2_val a b hab]⟩
  have hg_Tr : ConvexOn ℝ Ω g_Tr := ⟨hΩ_conv, fun x _ y _ a b _ _ hab ↦ by
    have htr := hre_lin 1 a b x y; simp only [Matrix.one_mul] at htr
    dsimp only [g_Tr]; change _ ≤ a * (RCLike.re (mat x).trace + (d : ℝ) * scl x - P) +
      b * (RCLike.re (mat y).trace + (d : ℝ) * scl y - P)
    change RCLike.re (mat (a • x + b • y)).trace + (d : ℝ) * (a * scl x + b * scl y) - P ≤ _
    rw [htr]; linarith [hcc P a b hab]⟩
  let x₀ : E_sp := WithLp.toLp 2 (Matrix.HermFrobenius.ofIsHermitian S₀ hS₀_pd.isHermitian, p₀0)
  have hx₀ : x₀ ∈ Ω := ⟨by simpa [mat, x₀] using hS₀_pd, hp₀0_nn, hp₀0_d⟩
  let p_star := lowSNRRate Ht_ID S₁_opt
  let g₀ : E_sp → ℝ := if Γ_EH ≤ 0 then fun _ ↦ -1 else g_EH
  have hg₀_conv : ConvexOn ℝ Ω g₀ := by
    by_cases hΓ : Γ_EH ≤ 0 <;> simp only [g₀, hΓ, ↓reduceIte]
    · exact convexOn_const (-1 : ℝ) hΩ_conv
    · exact hg_EH
  let g : Fin 3 → E_sp → ℝ := fun i ↦ if i = 0 then g₀ else if i = 1 then g_CRB else g_Tr
  have hg0 : g 0 = g₀ := by simp [g]
  have hg1 : g 1 = g_CRB := by simp [g]
  have hg2 : g 2 = g_Tr := by simp [g]
  let forall3 (P : Fin 3 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := fun ⟨n, hn⟩ ↦ by
    rcases n with _ | _ | _ | _ <;> [exact h0; exact h1; exact h2; omega]
  have hlt0 : g 0 x₀ < 0 := by
    rw [hg0]; dsimp only [g₀]; split_ifs with hΓ
    · norm_num
    · change Γ_EH - harvestedEnergy Ht_EH S₀ < 0; linarith [hSlater_EH.resolve_right hΓ]
  have hg₀_lt : ∀ i : Fin 3, g i x₀ < 0 := forall3 (fun i ↦ g i x₀ < 0) hlt0
    (by rw [hg1]; change RCLike.re S₀⁻¹.trace + (d : ℝ) / p₀0 - Γ_S2_val < 0; linarith)
    (by rw [hg2]; change RCLike.re S₀.trace + (d : ℝ) * p₀0 - P < 0; linarith)
  obtain ⟨y, hy, hlag⟩ := exists_dual_multipliers_scalar_of_slater hΩ_conv hf_conc
    (forall3 (fun i ↦ ConvexOn ℝ Ω (g i)) (hg0 ▸ hg₀_conv) (hg1 ▸ hg_CRB) (hg2 ▸ hg_Tr))
    hx₀ hg₀_lt fun x hx hgx ↦ by
      have h0 : g₀ x ≤ 0 := hg0 ▸ hgx 0
      have h1 : g_CRB x ≤ 0 := hg1 ▸ hgx 1
      have h2 : g_Tr x ≤ 0 := hg2 ▸ hgx 2
      have hEH : Γ_EH ≤ harvestedEnergy Ht_EH (mat x) := by
        by_cases hΓ : Γ_EH ≤ 0
        · exact hΓ.trans (harvestedEnergy_nonneg Ht_EH hx.1.posSemidef)
        · simp only [g₀, hΓ, ↓reduceIte, g_EH] at h0; linarith
      exact hOpt.2 _ _ ⟨hx.1, hx.2.1, hx.2.2, hEH, by linarith, by linarith⟩
  let lam := if Γ_EH ≤ 0 then 0 else y 0
  have hlam : 0 ≤ lam := by by_cases hΓ : Γ_EH ≤ 0 <;> simp [lam, hΓ, hy 0]
  have hy0_zero : Γ_EH ≤ 0 → y 0 = 0 := fun hΓ ↦ by
    let x_opt : E_sp := WithLp.toLp 2
      (Matrix.HermFrobenius.ofIsHermitian S₁_opt hOpt.1.1.isHermitian, p₀_opt)
    have h1 := hlag x_opt ⟨by simpa [mat, x_opt] using hOpt.1.1, hOpt.1.2.1, hOpt.1.2.2.1⟩
    rw [Fin.sum_univ_three, hg0, hg1, hg2] at h1; dsimp only [f, g₀, g_CRB, g_Tr] at h1
    simp only [hΓ, ↓reduceIte] at h1
    rw [show mat x_opt = S₁_opt from by simp [mat, x_opt], show scl x_opt = p₀_opt from rfl] at h1
    have ht1 := mul_nonpos_of_nonneg_of_nonpos (hy 1) (sub_nonpos.mpr hOpt.1.2.2.2.2.1)
    have ht2 := mul_nonpos_of_nonneg_of_nonpos (hy 2) (sub_nonpos.mpr hOpt.1.2.2.2.2.2)
    linarith [hy 0]
  have hbound : ∀ (S₁ : Matrix (Fin r) (Fin r) ℂ) (p₀ : ℝ), S₁.PosDef → 0 ≤ p₀ →
      (0 < d → 0 < p₀) → lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁ p₀ lam (y 1) (y 2) ≤
        p_star := fun S₁ p₀ hS₁ hp₀ hp₀_d ↦ by
    let x : E_sp := WithLp.toLp 2 (Matrix.HermFrobenius.ofIsHermitian S₁ hS₁.isHermitian, p₀)
    have h1 := hlag x ⟨by simpa [mat, x] using hS₁, hp₀, hp₀_d⟩
    rw [Fin.sum_univ_three, hg0, hg1, hg2] at h1; dsimp only [f, g_CRB, g_Tr] at h1
    have hy0g : y 0 * g₀ x = -(lam * (harvestedEnergy Ht_EH S₁ - Γ_EH)) := by
      dsimp only [g₀]; by_cases hΓ : Γ_EH ≤ 0
      · simp only [lam, hΓ, ↓reduceIte, hy0_zero hΓ, zero_mul, neg_zero]
      · simp only [lam, hΓ, ↓reduceIte, g_EH]; rw [show mat x = S₁ from by simp [mat, x]]; ring
    rw [hy0g, show mat x = S₁ from by simp [mat, x], show scl x = p₀ from rfl] at h1
    rw [lowSNRLagrangian_eq_primal_form]; linarith
  have hE_psd := lem4_lowSNRDualE_posSemidef_of_bddAbove d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam (y 1)
    (y 2) (hy 1)
    ⟨p_star, by rintro v ⟨S₁, p₀, hS₁, hp₀, hp₀_d, rfl⟩; exact hbound S₁ p₀ hS₁ hp₀ hp₀_d⟩
  have hL_eq : lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam (y 1) (y 2) =
      lowSNRRate Ht_ID S₁_opt :=
    le_antisymm (hbound S₁_opt p₀_opt hOpt.1.1 hOpt.1.2.1 hOpt.1.2.2.1)
      (lowSNRRate_le_lowSNRLagrangian_of_isFeasibleP3 d Ht_ID Ht_EH hOpt.1 hlam (hy 1) (hy 2))
  have hL_p := hL_eq; rw [lowSNRLagrangian_eq_primal_form] at hL_p
  have hs1 := mul_nonneg hlam (sub_nonneg.mpr hOpt.1.2.2.2.1)
  have hs2 := mul_nonneg (hy 1) (sub_nonneg.mpr hOpt.1.2.2.2.2.1)
  have hs3 := mul_nonneg (hy 2) (sub_nonneg.mpr hOpt.1.2.2.2.2.2)
  exact ⟨lam, y 1, y 2, hlam, hy 1, hy 2, hE_psd, hL_eq, hbound,
    by linarith, by linarith, by linarith⟩

/-- **Proposition 4** (`\label{prop5}`, rigorous version for $r < M$, i.e. $d > 0$, and
$\widetilde{\boldsymbol{H}}_{\mathrm{ID}} \neq \boldsymbol{0}$). -/
theorem prop4_optimalP3 {r N_ID N_EH : ℕ} (d : ℕ) (hd : 0 < d)
    (Ht_ID : Matrix (Fin N_ID) (Fin r) ℂ) (hHt_ID : Ht_ID ≠ 0)
    (Ht_EH : Matrix (Fin N_EH) (Fin r) ℂ) {Γ_EH Γ_S2_val P : ℝ}
    {S₀ : Matrix (Fin r) (Fin r) ℂ} {p₀0 : ℝ}
    (hS₀_pd : S₀.PosDef) (hp₀0_nn : 0 ≤ p₀0) (hp₀0_d : 0 < d → 0 < p₀0)
    (hSlater_EH : Γ_EH < harvestedEnergy Ht_EH S₀ ∨ Γ_EH ≤ 0)
    (hSlater_CRB : RCLike.re S₀⁻¹.trace + (d : ℝ) / p₀0 < Γ_S2_val)
    (hSlater_Tr : RCLike.re S₀.trace + (d : ℝ) * p₀0 < P)
    {S₁_opt : Matrix (Fin r) (Fin r) ℂ} {p₀_opt : ℝ}
    (hOpt : IsOptimalP3 d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt) :
    ∃ lam mu nu : ℝ, 0 ≤ lam ∧ 0 < mu ∧ 0 < nu ∧ (lowSNRDualE Ht_ID Ht_EH lam nu).PosDef ∧
      ∀ (Q_e : Matrix (Fin r) (Fin r) ℂ) (σ_e : Fin r → ℝ),
        Q_eᴴ * Q_e = 1 → Q_e * Q_eᴴ = 1 → (∀ k, 0 < σ_e k) →
        lowSNRDualE Ht_ID Ht_EH lam nu =
          Q_e * Matrix.diagonal (fun k ↦ (σ_e k : ℂ)) * Q_eᴴ →
        S₁_opt = lowSNRS1Opt Q_e σ_e mu ∧ p₀_opt = lowSNRP0Opt mu nu := by
  obtain ⟨lam, mu, nu, hlam, hmu_nn, hnu_nn, hE_psd, hL_eq, hbound, _, _, _⟩ :=
    exists_strong_duality_multipliers_P3 d Ht_ID Ht_EH hS₀_pd hp₀0_nn hp₀0_d
      hSlater_EH hSlater_CRB hSlater_Tr hOpt
  let E := lowSNRDualE Ht_ID Ht_EH lam nu
  have hnu_pos : 0 < nu := by
    obtain ⟨i₀, j₀, hij₀⟩ : ∃ i j, Ht_ID i j ≠ 0 := by
      by_contra h0; push Not at h0; exact hHt_ID (Matrix.ext fun i j ↦ h0 i j)
    have htr_id : 0 < RCLike.re (Ht_IDᴴ * Ht_ID).trace := by
      rw [show RCLike.re (Ht_IDᴴ * Ht_ID).trace = ∑ j : Fin r, ∑ i : Fin N_ID, ‖Ht_ID i j‖ ^ 2 by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          map_sum, RCLike.re_to_complex, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]]
      exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨j₀, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hij₀)⟩⟩
    have hE_tr : 0 ≤ RCLike.re E.trace := (RCLike.nonneg_iff.mp hE_psd.trace_nonneg).1
    have hEH_tr : 0 ≤ lam * RCLike.re (Ht_EHᴴ * Ht_EH).trace := mul_nonneg hlam
      (RCLike.nonneg_iff.mp (posSemidef_conjTranspose_mul_self Ht_EH).trace_nonneg).1
    have hre_tr : RCLike.re E.trace + RCLike.re (Ht_IDᴴ * Ht_ID).trace +
        lam * RCLike.re (Ht_EHᴴ * Ht_EH).trace = nu * (r : ℝ) := by
      simpa [Matrix.trace_add, map_add, re_ofReal_mul_trace, Matrix.trace_one] using
        congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ RCLike.re M.trace)
          (show E + Ht_IDᴴ * Ht_ID + (lam : ℂ) • (Ht_EHᴴ * Ht_EH) = (nu : ℂ) • 1 by
            simp only [E, lowSNRDualE_def]; abel)
    by_contra hnu0
    linarith [show nu * (r : ℝ) = 0 by rw [le_antisymm (le_of_not_gt hnu0) hnu_nn, zero_mul]]
  have hmu_pos : 0 < mu := by
    by_contra hmu0; have hmu_eq : mu = 0 := le_antisymm (le_of_not_gt hmu0) hmu_nn
    have hp₀_pos := hOpt.1.2.2.1 hd
    have hhalf := hbound S₁_opt (p₀_opt / 2) hOpt.1.1 (by linarith) (fun _ ↦ by linarith)
    rw [← hL_eq, lowSNRLagrangian_def, lowSNRLagrangian_def, hmu_eq] at hhalf
    have : 0 < (d : ℝ) * nu * (p₀_opt / 2) := by positivity
    linarith
  have hE_pd : E.PosDef := by
    by_contra hnot_pd; rw [Matrix.posDef_iff_dotProduct_mulVec] at hnot_pd
    push Not at hnot_pd; obtain ⟨v, hv_ne, hv_not⟩ := hnot_pd hE_psd.isHermitian
    have hv_re : RCLike.re (star v ⬝ᵥ (E *ᵥ v)) = 0 := le_antisymm
      (le_of_not_gt fun hgt ↦ hv_not (Complex.pos_iff.mpr ⟨hgt,
        by simpa [RCLike.im] using (hE_psd.isHermitian.im_star_dotProduct_mulVec_self v).symm⟩))
      (hE_psd.re_dotProduct_nonneg v)
    have hsm := inv_posDef_add_smul_vecMulVec hOpt.1.1 zero_le_one v
    let S₁' := S₁_opt + ((1 : ℝ) : ℂ) • Matrix.vecMulVec v (star v); let w := S₁_opt⁻¹ *ᵥ v
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv_ne <| by
      have hdet := (Matrix.isUnit_iff_isUnit_det S₁_opt).mp hOpt.1.1.isUnit
      rw [← Matrix.one_mulVec v, ← Matrix.mul_nonsing_inv S₁_opt hdet, ← Matrix.mulVec_mulVec]
      change S₁_opt *ᵥ w = 0; rw [hw0, Matrix.mulVec_zero]
    have hww_pos : 0 < RCLike.re (star w ⬝ᵥ w) := by
      simpa [Matrix.one_mulVec] using (Matrix.PosDef.one (n := Fin r)).re_dotProduct_pos hw_ne
    have htr_inv_lt : RCLike.re S₁'⁻¹.trace < RCLike.re S₁_opt⁻¹.trace := by
      have h1 := hsm.2.2.2; have hq := hsm.2.2.1 hv_ne
      have hc : 0 < 1 / (1 + 1 * RCLike.re (star v ⬝ᵥ w)) := by positivity
      change RCLike.re S₁'⁻¹.trace = RCLike.re S₁_opt⁻¹.trace -
        (1 / (1 + 1 * RCLike.re (star v ⬝ᵥ w))) * RCLike.re (star w ⬝ᵥ w) at h1; nlinarith
    have htr_E_eq : RCLike.re (E * S₁').trace = RCLike.re (E * S₁_opt).trace := by
      rw [show E * S₁' = E * S₁_opt + ((1 : ℝ) : ℂ) • (E * Matrix.vecMulVec v (star v)) by
        simp only [S₁', Matrix.mul_add, Matrix.mul_smul]]
      rw [re_add_ofReal_smul_trace, trace_mul_vecMulVec_star, hv_re, mul_zero, add_zero]
    have hle := hbound S₁' p₀_opt hsm.1 hOpt.1.2.1 hOpt.1.2.2.1
    rw [← hL_eq, lowSNRLagrangian_def, lowSNRLagrangian_def, htr_E_eq] at hle; nlinarith
  refine ⟨lam, mu, nu, hlam, hmu_pos, hnu_pos, hE_pd, fun Q_e σ_e hQ₁ hQ₂ hσ hE_evd ↦ ?_⟩
  have hmax := prop4_lagrangian_max_eq_Slow d Ht_ID Ht_EH Γ_EH Γ_S2_val P lam mu nu hmu_pos
    hnu_pos hQ₁ hQ₂ hσ hE_evd
  have h := hmax.2.2.2 S₁_opt p₀_opt hOpt.1.1 hOpt.1.2.1 hOpt.1.2.2.1
  have heq : lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P S₁_opt p₀_opt lam mu nu =
      lowSNRLagrangian d Ht_ID Ht_EH Γ_EH Γ_S2_val P (lowSNRS1Opt Q_e σ_e mu)
        (lowSNRP0Opt mu nu) lam mu nu :=
    le_antisymm h.1 (hL_eq ▸ hbound _ _ hmax.1 hmax.2.1.le fun _ ↦ hmax.2.1)
  exact ⟨(h.2 heq).1, (h.2 heq).2 hd⟩

/-- Full rank of the reconstructed low-SNR covariance $\boldsymbol{S}^{\mathrm{low}}$ in
Section V-B. -/
theorem posDef_reconstructP2Cov_lowSNROpt {M r d : ℕ}
    {V₁ : Matrix (Fin M) (Fin r) ℂ} {V₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : V₁ᴴ * V₁ = 1) (h₀₀ : V₀ᴴ * V₀ = 1) (h₁₀ : V₁ᴴ * V₀ = 0) (h₀₁ : V₀ᴴ * V₁ = 0)
    (hsum : V₁ * V₁ᴴ + V₀ * V₀ᴴ = 1) {Q_e : Matrix (Fin r) (Fin r) ℂ} {σ_e : Fin r → ℝ}
    {mu nu : ℝ} (hQ₂ : Q_e * Q_eᴴ = 1) (hσ : ∀ k, 0 < σ_e k) (hmu : 0 < mu) (hnu : 0 < nu) :
    (reconstructP2Cov V₁ V₀ (lowSNRS1Opt Q_e σ_e mu) (lowSNRP0Opt mu nu)).PosDef :=
  (posDef_reconstructP2Cov_iff h₁₁ h₀₀ h₁₀ h₀₁ hsum _ _).mpr
    ⟨posDef_lowSNRS1Opt hQ₂ hσ hmu, fun _ ↦ pos_lowSNRP0Opt hmu hnu⟩

/-- **Section V-B / Appendix C erratum counterexample** (Proposition 4): for
$r = M = 2$ ($d = 0$), $\widetilde{\boldsymbol{H}}_{\mathrm{ID}} = \boldsymbol{I}_2$,
$\widetilde{\boldsymbol{H}}_{\mathrm{EH}} = \boldsymbol{0}$, $\Gamma_{\mathrm{EH}} = 0$, $P = 2$,
$\Gamma_{\mathrm{S},2} = 10$, $\boldsymbol{S}_1^* = \boldsymbol{I}_2$ is optimal for
$(\mathrm{P}3)$ with strictly slack CRB $\mathrm{tr}((\boldsymbol{S}_1^*)^{-1}) = 2 < 10$,
Slater holds at $\frac{1}{2}\boldsymbol{I}_2$, every strong-duality multiplier tuple has
$\mu^* = 0$, $\nu^* = 1$, $\boldsymbol{E}^* = \boldsymbol{0}$, eq. (33) gives the zero matrix,
and $\mathrm{diag}(3/2, 1/2)$ is also optimal. -/
theorem erratum_r_eq_M_slack_crb_counterexample :
    let Ht_ID : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Ht_EH : Matrix (Fin 1) (Fin 2) ℂ := 0
    let S₁_opt : Matrix (Fin 2) (Fin 2) ℂ := 1
    let S₁_alt : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(3 / 2 : ℂ), (1 / 2 : ℂ)]
    let S₀ : Matrix (Fin 2) (Fin 2) ℂ := ((1 / 2 : ℝ) : ℂ) • 1
    IsOptimalP3 0 Ht_ID Ht_EH 0 10 2 S₁_opt 0 ∧ IsOptimalP3 0 Ht_ID Ht_EH 0 10 2 S₁_alt 0 ∧
    S₁_alt ≠ S₁_opt ∧ RCLike.re S₁_opt⁻¹.trace < 10 ∧
    (S₀.PosDef ∧ RCLike.re S₀⁻¹.trace + (0 : ℝ) / 0 < 10 ∧
      RCLike.re S₀.trace + (0 : ℝ) * 0 < 2) ∧
    (∀ lam mu nu : ℝ, 0 ≤ lam → 0 ≤ mu → 0 ≤ nu →
      (∀ (S₁ : Matrix (Fin 2) (Fin 2) ℂ) (p₀ : ℝ), S₁.PosDef → 0 ≤ p₀ → (0 < 0 → 0 < p₀) →
        lowSNRLagrangian 0 Ht_ID Ht_EH 0 10 2 S₁ p₀ lam mu nu ≤ lowSNRRate Ht_ID S₁_opt) →
      mu = 0 ∧ nu = 1 ∧ lowSNRDualE Ht_ID Ht_EH lam nu = 0 ∧
        ¬ (lowSNRDualE Ht_ID Ht_EH lam nu).PosDef ∧
        ∀ (Q_e : Matrix (Fin 2) (Fin 2) ℂ) (σ_e : Fin 2 → ℝ),
          ¬ (lowSNRS1Opt Q_e σ_e mu).PosDef) := by
  intro Ht_ID Ht_EH S₁_opt S₁_alt S₀
  have hrate_id : ∀ S₁ : Matrix (Fin 2) (Fin 2) ℂ, lowSNRRate Ht_ID S₁ = RCLike.re S₁.trace :=
    fun S₁ ↦ by rw [lowSNRRate_def]; simp [Ht_ID]
  have hopt1 : IsOptimalP3 0 Ht_ID Ht_EH 0 10 2 S₁_opt 0 :=
    ⟨⟨Matrix.PosDef.one, le_rfl, fun h ↦ absurd h (Nat.lt_irrefl 0),
      by rw [harvestedEnergy_def]; simp [Ht_EH], by simp [S₁_opt]; norm_num, by simp [S₁_opt]⟩,
      fun S₁' p₀' hF' ↦ by rw [hrate_id, hrate_id]; simpa [S₁_opt] using hF'.2.2.2.2.2⟩
  have hS₁_alt_pd : S₁_alt.PosDef := (Matrix.posDef_diagonal_iff).mpr fun i ↦ by
    fin_cases i <;> norm_num
  have hS₁_alt_inv : S₁_alt⁻¹ = Matrix.diagonal ![(2 / 3 : ℂ), (2 : ℂ)] :=
    Matrix.inv_eq_right_inv <| by
      rw [show S₁_alt = Matrix.diagonal ![(3 / 2 : ℂ), (1 / 2 : ℂ)] from rfl,
        Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hopt_alt : IsOptimalP3 0 Ht_ID Ht_EH 0 10 2 S₁_alt 0 := by
    refine ⟨⟨hS₁_alt_pd, le_rfl, fun h ↦ absurd h (Nat.lt_irrefl 0),
      by rw [harvestedEnergy_def]; simp [Ht_EH],
      by rw [hS₁_alt_inv]; simp [Fin.sum_univ_two]; norm_num,
      by simp [S₁_alt, Fin.sum_univ_two]; norm_num⟩, fun S₁' p₀' hF' ↦ ?_⟩
    have hFtr := hF'.2.2.2.2.2; simp only [Nat.cast_zero, zero_mul, add_zero] at hFtr
    have h2 : RCLike.re S₁_alt.trace = 2 := by simp [S₁_alt]; norm_num
    rw [hrate_id, hrate_id, h2]; exact hFtr
  have hne : S₁_alt ≠ S₁_opt := fun heq ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) heq
    simp [S₁_alt, S₁_opt] at h00; norm_num at h00
  have hS₀_pd : S₀.PosDef := (Matrix.PosDef.one (n := Fin 2)).smul (by norm_num)
  have hS₀_inv : S₀⁻¹ = ((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    Matrix.inv_eq_right_inv <| by ext i j; fin_cases i <;> fin_cases j <;> simp [S₀]
  refine ⟨hopt1, hopt_alt, hne, by simp [S₁_opt]; norm_num,
    ⟨hS₀_pd, by rw [hS₀_inv]; simp; norm_num, by simp [S₀]⟩, fun lam mu nu _ hmu hnu hbound ↦ ?_⟩
  have hre2 : RCLike.re (2 : ℂ) = 2 := by norm_num
  have hb1 := hbound 1 0 Matrix.PosDef.one le_rfl (fun h ↦ absurd h (Nat.lt_irrefl 0))
  dsimp [S₁_opt] at hb1; rw [lowSNRLagrangian_eq_primal_form, hrate_id] at hb1
  simp only [harvestedEnergy_def, Ht_EH, Matrix.zero_mul, Matrix.trace_zero, map_zero, mul_zero,
    add_zero, inv_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, Nat.cast_zero,
    zero_div, sub_self, hre2] at hb1
  have hmu0 : mu = 0 := by linarith
  have hscale : ∀ t : ℝ, 0 < t →
      lowSNRLagrangian 0 Ht_ID Ht_EH 0 10 2 ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0
        lam 0 nu = 2 * nu + 2 * (1 - nu) * t := fun t _ ↦ by
    rw [lowSNRLagrangian_eq_primal_form, hrate_id, harvestedEnergy_def]; simp [Ht_EH]; ring
  have htwo_pd : (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef :=
    (Matrix.PosDef.one (n := Fin 2)).smul (by norm_num)
  have hb_half := hbound (((1 / 2 : ℝ) : ℂ) • 1) 0 hS₀_pd le_rfl
    (fun h ↦ absurd h (Nat.lt_irrefl 0))
  have hb_two := hbound (((2 : ℝ) : ℂ) • 1) 0 htwo_pd le_rfl (fun h ↦ absurd h (Nat.lt_irrefl 0))
  rw [hmu0, hscale (1 / 2) (by norm_num), hrate_id] at hb_half
  rw [hmu0, hscale 2 (by norm_num), hrate_id] at hb_two
  simp only [S₁_opt, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, hre2] at hb_half hb_two
  have hnu1 : nu = 1 := by linarith
  have hE0 : lowSNRDualE Ht_ID Ht_EH lam nu = 0 := by
    rw [lowSNRDualE_def]; simp [Ht_ID, Ht_EH, hnu1]
  refine ⟨hmu0, hnu1, hE0, ?_, fun Q_e σ_e hpd ↦ ?_⟩
  · rw [hE0]; intro hpd; exact absurd (Complex.pos_iff.mp (hpd.diag_pos (i := 0))).1 (by simp)
  · have hz : lowSNRS1Opt Q_e σ_e mu = 0 := by rw [lowSNRS1Opt_def]; simp [hmu0]
    rw [hz] at hpd; exact absurd (Complex.pos_iff.mp (hpd.diag_pos (i := 0))).1 (by simp)

end Papers.arxiv_2211_10605
