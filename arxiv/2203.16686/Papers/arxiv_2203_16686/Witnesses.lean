module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin, Oleg.
   O. Khamisov, Pavel Dvurechensky, Alexander Gasnikov, "Decentralized convex optimization under
   affine constraints for power systems control", arXiv:2203.16686 (v1),
   https://arxiv.org/abs/2203.16686. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16686.ConvergenceRates

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Source-Discrepancy Counterexamples for Sections 4.1 (`eq:cpc:p:W`) and 7 (`L_ζ`, `z = 0`)

Source-discrepancy refutations for Section 4.1 (`eq:cpc:p:W`, `main.tex:284-285`) and Section 7
(`main.tex:693, 718`), together with reusable complete-graph Laplacian, symmetric-box radius,
and quadratic-model lemmas (`arXiv:2203.16686v1`).

## Main declarations

- **Complete-graph, radius, and quadratic helpers**: `connected_top`, `topLapMatrix_lambdaMinPos`,
  `topLapMatrix_l2_opNorm`, `l2_opNorm_fin_one`, `minPosSingularValue_fin_one`,
  `minPosSingularValue_one_one_col`, `box_radius_eq_of_symm`, `shared_box_radius_eq_of_symm`,
  `stacked_private_radius_eq_of_uniform`, `hasSmoothConvexObj_quad_shift`, and
  `ballAlgWeightedAvg_one_apply`.
- **Source-discrepancy counterexamples**: `eq_cpc_p_W_sign_counterexample`,
  `section7_Lzeta_factor2_counterexample`, and `section7_z0_substitution_counterexample`.

## Source correspondence

- Section 4.1 (`eq:cpc:p:W`, `main.tex:284-285`) and Section 7 (`main.tex:689-720`) of
  `main.tex` (`arXiv:2203.16686v1`).

## Formalization Notes

Refutes the `+ b̃, + d̃` sign typo (`eq:cpc:p:W`), the `2`-factor consensus terms in `L_ζ`
(`main.tex:693`), and the `z = 0` substitution (`main.tex:718`).
-/

public section

open Module InnerProductSpace
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2203_16686

section GraphAndBlockHelpers

/-- Connectedness of the complete graph `⊤` on `Fin l` for `l ≥ 2`. -/
theorem connected_top {l : ℕ} (hl : 2 ≤ l) : (⊤ : SimpleGraph (Fin l)).Connected where
  preconnected i j :=
    if h : i = j then h ▸ SimpleGraph.Reachable.refl _ else SimpleGraph.Adj.reachable h
  nonempty := ⟨⟨0, by omega⟩⟩

/-- Complete-graph Laplacian as `l • centeringProj (Fin l)`. -/
theorem topLapMatrix_eq_smul_centeringProj {l : ℕ} [NeZero l] :
    (⊤ : SimpleGraph (Fin l)).lapMatrix ℝ = (l : ℝ) • Matrix.centeringProj (Fin l) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  ext i j
  rw [SimpleGraph.lapMatrix_top, Matrix.sub_apply, Matrix.natCast_apply, Fintype.card_fin,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.centeringProj_apply, Fintype.card_fin]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Pi.one_apply]
    field_simp [hl_pos.ne']
  · simp only [hij, ↓reduceIte, Pi.one_apply]
    field_simp [hl_pos.ne']
    ring

/-- Coordinate action of the complete-graph Laplacian. -/
theorem topLapMatrix_mulVec {l : ℕ} [NeZero l] (v : Fin l → ℝ) (i : Fin l) :
    ((⊤ : SimpleGraph (Fin l)).lapMatrix ℝ *ᵥ v) i = (l : ℝ) * v i - ∑ j : Fin l, v j := by
  rw [topLapMatrix_eq_smul_centeringProj, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.centeringProj_mulVec_apply, Fintype.card_fin, mul_sub,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (NeZero.ne l))]

/-- Smallest positive eigenvalue of the complete-graph Laplacian `K_l.lapMatrix` (`l ≥ 2`) is `l`.
-/
theorem topLapMatrix_lambdaMinPos {l : ℕ} (hl : 2 ≤ l) :
    ((⊤ : SimpleGraph (Fin l)).lapMatrix ℝ).lambdaMinPos = l := by
  have : NeZero l := ⟨by omega⟩
  let W := (⊤ : SimpleGraph (Fin l)).lapMatrix ℝ
  have hspec : {μ : ℝ | μ ∈ spectrum ℝ W ∧ 0 < μ} = {(l : ℝ)} := by
    ext μ; simp only [Set.mem_ofPred_eq, Matrix.mem_spectrum_real_iff_exists_mulVec,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨v, hv0, hmul⟩, hμ_pos⟩
      have hsum : ∑ i : Fin l, (W *ᵥ v) i = 0 := by
        have hW := connected_lapMatrix_isCommMatrix (connected_top hl)
        calc ∑ i : Fin l, (W *ᵥ v) i
            = ∑ i : Fin l, ∑ j : Fin l, W i j * v j :=
              Finset.sum_congr rfl fun _ _ ↦ rfl
          _ = ∑ j : Fin l, (∑ i : Fin l, W i j) * v j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
          _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hW.sum_col_eq_zero j, zero_mul]
      have hsum_v : ∑ i : Fin l, v i = 0 := by
        have hmu : (∑ i : Fin l, (W *ᵥ v) i) = μ * ∑ i : Fin l, v i := by
          simp_rw [RCLike.ofReal_real_eq_id, id_eq] at hmul
          simp_rw [hmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [hsum] at hmu
        exact (mul_eq_zero.mp hmu.symm).resolve_left hμ_pos.ne'
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
      simp only [Pi.zero_apply] at hi₀
      simp_rw [RCLike.ofReal_real_eq_id, id_eq] at hmul
      have hi := congr_fun hmul i₀
      rw [topLapMatrix_mulVec, hsum_v, sub_zero, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_right_cancel₀ hi₀ hi.symm
    · rintro rfl
      let v : Fin l → ℝ := fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0
      have hv0 : v ≠ 0 := fun h ↦ by
        have h0 := congr_fun h ⟨0, by omega⟩
        simp only [v, Pi.zero_apply, ↓reduceIte] at h0
        norm_num at h0
      have h01 : (⟨0, by omega⟩ : Fin l) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      have hsum_v : ∑ j : Fin l, v j = 0 := by
        rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ ⟨0, by omega⟩),
          ← Finset.add_sum_erase _ v (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ j ∈ (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩, v j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj1 : j ≠ ⟨1, by omega⟩ := (Finset.mem_erase.mp hj).1
            have hj0 : j ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
            have hv0' : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
            have hv1' : j.val ≠ 1 := fun h ↦ hj1 (Fin.ext h)
            simp only [v, hv0', ↓reduceIte, hv1']
        rw [hrest, add_zero]
        simp [v]
      refine ⟨⟨v, hv0, funext fun i ↦ ?_⟩, Nat.cast_pos.mpr (by omega)⟩
      rw [topLapMatrix_mulVec, hsum_v, sub_zero, RCLike.ofReal_real_eq_id, id_eq,
        Pi.smul_apply, smul_eq_mul]
  rw [Matrix.lambdaMinPos_def, hspec, csInf_singleton]

/-- Operator norm of the complete-graph Laplacian `K_l.lapMatrix` (`l ≥ 2`) is `l`. -/
theorem topLapMatrix_l2_opNorm {l : ℕ} (hl : 2 ≤ l) :
    ‖(⊤ : SimpleGraph (Fin l)).lapMatrix ℝ‖ = l := by
  have : NeZero l := ⟨by omega⟩
  let W := (⊤ : SimpleGraph (Fin l)).lapMatrix ℝ
  have hW : IsCommMatrix (⊤ : SimpleGraph (Fin l)) W :=
    connected_lapMatrix_isCommMatrix (connected_top hl)
  have hle_proj : ‖Matrix.centeringProj (Fin l)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simpa [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] using
      Matrix.sum_sq_centeringProj_mulVec_le (Fin l) x.ofLp
  have hle : ‖W‖ ≤ l := by
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    dsimp [W]
    rw [topLapMatrix_eq_smul_centeringProj, norm_smul, Real.norm_of_nonneg hl0]
    exact (mul_le_mul_of_nonneg_left hle_proj hl0).trans_eq (mul_one _)
  have hge : (l : ℝ) ≤ ‖W‖ := by
    rw [← topLapMatrix_lambdaMinPos hl]
    exact hW.isHermitian.lambdaMinPos_le_opNorm
  exact le_antisymm hle hge

/-- Operator norm of a `1 × 1` real matrix equals `|c|`. -/
theorem l2_opNorm_fin_one (c : ℝ) : ‖Matrix.of (fun _ _ : Fin 1 ↦ c)‖ = |c| := by
  have heq : Matrix.of (fun _ _ : Fin 1 ↦ c) = Matrix.diagonal (fun _ ↦ c) := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [heq, Matrix.l2_opNorm_diagonal]
  simp [Pi.norm_def]

/-- Operator norm of a `1`-column real matrix whose Gram matrix `Mᴴ * M` has entry `s ≥ 0`. -/
theorem l2_opNorm_transpose_fin_one_col {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α (Fin 1) ℝ) {s : ℝ} (hs : 0 ≤ s)
    (hgram : Mᴴ * M = Matrix.of (fun _ _ : Fin 1 ↦ s)) :
    ‖Mᵀ‖ = Real.sqrt s := by
  have hnorm_eq : ‖Mᵀ‖ = ‖M‖ := by
    have hst : Mᵀ = Mᴴ := Matrix.ext fun _ _ ↦ rfl
    rw [hst, Matrix.l2_opNorm_conjTranspose]
  have hmul : ‖M‖ * ‖M‖ = s := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self M, hgram, l2_opNorm_fin_one, abs_of_nonneg hs]
  rw [hnorm_eq]
  exact ((Real.sqrt_eq_iff_mul_self_eq hs (norm_nonneg M)).mpr hmul.symm).symm

/-- Minimum positive singular value of a nonzero `1 × 1` real matrix equals `|c|`. -/
theorem minPosSingularValue_fin_one {c : ℝ} (hc : c ≠ 0) :
    (Matrix.of (fun _ _ : Fin 1 ↦ c)).minPosSingularValue = |c| := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ c)
  have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) 0
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, zero_apply, PiLp.zero_apply, M, Matrix.of_apply,
      Matrix.cons_val_fin_one, mul_one, e₀, WithLp.ofLp_toLp] at h0'
    exact hc h0'
  obtain ⟨v, -, hv_norm, hv_app⟩ :=
    M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hM_ne
  rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hv_app
  have hv_abs : |v 0| = 1 := by
    have h1 : ‖v‖ = 1 := hv_norm
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs] at h1
    exact h1
  have hMv : ‖M.toEuclideanLin v‖ = |c| := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, M, Matrix.of_apply, abs_mul, hv_abs, mul_one]
  exact hv_app.symm.trans hMv

/-- Minimum positive singular value of the `1 × (Fin 1 ⊕ Fin 1)` all-ones matrix equals `√2`. -/
theorem minPosSingularValue_one_one_col :
    (Matrix.of (fun _ : Fin 1 ↦ Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))) :
      Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ).minPosSingularValue = Real.sqrt 2 := by
  let M : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of (fun _ ↦ Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)))
  have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
    let e₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ 0))
    have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) 0
    simp [M, e₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] at h0'
  obtain ⟨v, hv_ker, hv_norm, hv_app⟩ :=
    M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hM_ne
  rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hv_app
  let kvec : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    WithLp.toLp 2 (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
  have hk_mem : kvec ∈ LinearMap.ker M.toEuclideanLin := by
    rw [LinearMap.mem_ker]; ext i; fin_cases i
    simp [M, kvec, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hv_eq : v (.inl 0) = v (.inr 0) := by
    rw [Submodule.mem_orthogonal] at hv_ker
    have horth := hv_ker kvec hk_mem
    simp [PiLp.inner_apply, Fintype.sum_sum_type, kvec] at horth
    linarith
  have hv_sq : 2 * v (.inl 0) ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [← hv_eq] at h1
    linarith
  have hMv : ‖M.toEuclideanLin v‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.norm_eq_abs, sq_abs, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_one, M, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      one_mul]
    rw [← hv_eq]
    nlinarith [hv_sq]
  exact hv_app.symm.trans hMv

/-- Euclidean radius of a symmetric `1`-dimensional private box `[-R, R]` equals `R`. -/
theorem box_radius_eq_of_symm {l : ℕ} (P : DistributedProgram l) (k : Fin l) {R : ℝ}
    (hR : 0 ≤ R) (hcard : P.n k = 1)
    (hlo : ∀ i, P.xLo k i = -R) (hhi : ∀ i, P.xHi k i = R) :
    privateRadius P k = R := by
  have hne : (privateBox P k).Nonempty := nonempty_privateBox_iff.mpr fun i ↦ by
    rw [hlo i, hhi i]; linarith
  rw [privateRadius_def]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) hR, PiLp.norm_sq_eq_of_L2]
    have hmem : ∀ i : Fin (P.n k), |x i| ≤ R := fun i ↦ by
      have hi := (mem_privateBox_iff.mp hx) i
      rw [hlo i, hhi i] at hi; exact abs_le.mpr hi
    calc ∑ i : Fin (P.n k), ‖x i‖ ^ 2
        ≤ ∑ _ : Fin (P.n k), R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hmem i) 2
      _ = R ^ 2 := by simp [hcard]
  · let x₀ : EuclideanSpace ℝ (Fin (P.n k)) := WithLp.toLp 2 fun _ ↦ R
    have hx₀ : x₀ ∈ privateBox P k := mem_privateBox_iff.mpr fun i ↦ by
      simp only [x₀, hlo i, hhi i]; exact ⟨by linarith, le_rfl⟩
    have hx₀_norm : ‖x₀‖ = R := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hR, PiLp.norm_sq_eq_of_L2]
      simp [x₀, hcard, Real.norm_eq_abs, sq_abs]
    rw [← privateRadius_def]
    exact hx₀_norm ▸ norm_le_privateRadius hx₀

/-- Euclidean radius of a symmetric `d`-dimensional shared box `[-R, R]^d` equals `√d * R`. -/
theorem shared_box_radius_eq_of_symm {l : ℕ} (P : DistributedProgram l) {R : ℝ}
    (hR : 0 ≤ R) {d : ℕ} (hd : P.nShared = d)
    (hlo : ∀ i, P.xTildeLo i = -R) (hhi : ∀ i, P.xTildeHi i = R) :
    sharedRadius P = Real.sqrt d * R := by
  have hne : (sharedBox P).Nonempty := nonempty_sharedBox_iff.mpr fun i ↦ by
    rw [hlo i, hhi i]; linarith
  rw [sharedRadius_def]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨tx, htx, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d), PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin P.nShared, ‖tx i‖ ^ 2
        ≤ ∑ _ : Fin P.nShared, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi := (mem_sharedBox_iff.mp htx) i
          rw [hlo i, hhi i] at hi
          simpa only [Real.norm_eq_abs, sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hi) 2
      _ = (d : ℝ) * R ^ 2 := by simp [hd]
  · let tx₀ : SharedSpace P := WithLp.toLp 2 fun _ ↦ R
    have htx₀ : tx₀ ∈ sharedBox P := mem_sharedBox_iff.mpr fun i ↦ by
      simp only [tx₀, hlo i, hhi i]; exact ⟨by linarith, le_rfl⟩
    have htx₀_norm : ‖tx₀‖ = Real.sqrt d * R := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg d), PiLp.norm_sq_eq_of_L2]
      simp [tx₀, hd, Real.norm_eq_abs, sq_abs]
    rw [← sharedRadius_def]
    exact htx₀_norm ▸ norm_le_sharedRadius htx₀

/-- Stacked Euclidean radius of `l` uniform symmetric boxes `[-R, R]` equals `√l * R`. -/
theorem stacked_private_radius_eq_of_uniform {l : ℕ} (P : DistributedProgram l) {R : ℝ}
    (hR : 0 ≤ R) (hn : ∀ k, P.n k = 1)
    (hlo : ∀ k i, P.xLo k i = -R) (hhi : ∀ k i, P.xHi k i = R) :
    stackedPrivateRadius P = Real.sqrt l * R := by
  have hne : (privateBoxSet P).Nonempty := Optimization.nonempty_productSet_iff.mpr fun k ↦
    nonempty_privateBox_iff.mpr fun i ↦ by rw [hlo k i, hhi k i]; linarith
  rw [stackedPrivateRadius_def]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨bx, hbx, rfl⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg l), PiLp.norm_sq_eq_of_L2]
    calc ∑ k : Fin l, ‖bx k‖ ^ 2
        ≤ ∑ _ : Fin l, R ^ 2 := Finset.sum_le_sum fun k _ ↦ by
          have hk := norm_le_privateRadius (hbx k)
          rw [box_radius_eq_of_symm P k hR (hn k) (hlo k) (hhi k)] at hk
          exact pow_le_pow_left₀ (norm_nonneg _) hk 2
      _ = (l : ℝ) * R ^ 2 := by simp
  · let bx₀ : PrivateSpace P := WithLp.toLp 2 fun k ↦ WithLp.toLp 2 fun _ ↦ R
    have hbx₀ : bx₀ ∈ privateBoxSet P := fun k i ↦ by
      simp only [bx₀, hlo k i, hhi k i]; exact ⟨by linarith, le_rfl⟩
    have hbx₀_norm : ‖bx₀‖ = Real.sqrt l * R := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hR), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg l), PiLp.norm_sq_eq_of_L2]
      have hterm (k : Fin l) : ‖bx₀ k‖ ^ 2 = R ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [bx₀, hn k, Real.norm_eq_abs, sq_abs]
      simp [hterm]
    rw [← stackedPrivateRadius_def]
    exact hbx₀_norm ▸ norm_le_stackedPrivateRadius hbx₀

private lemma convexOn_quad_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Set E) (hs : Convex ℝ s) {α : ℝ} (hα : 0 ≤ α) (c g : E) (r₀ : ℝ) :
    ConvexOn ℝ s (fun z ↦ (α / 2) * ‖z - c‖ ^ 2 + ⟪g, z⟫_ℝ + r₀) := by
  refine ⟨hs, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  have hz : a • z₁ + b • z₂ - c = a • (z₁ - c) + b • (z₂ - c) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  have hnorm : ‖a • (z₁ - c) + b • (z₂ - c)‖ ^ 2 =
      a * ‖z₁ - c‖ ^ 2 + b * ‖z₂ - c‖ ^ 2 - a * b * ‖(z₁ - c) - (z₂ - c)‖ ^ 2 := by
    have h1 : a ^ 2 * ‖z₁ - c‖ ^ 2 = a * ‖z₁ - c‖ ^ 2 - a * b * ‖z₁ - c‖ ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    have h2 : b ^ 2 * ‖z₂ - c‖ ^ 2 = b * ‖z₂ - c‖ ^ 2 - a * b * ‖z₂ - c‖ ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    have hadd := norm_add_sq_real (a • (z₁ - c)) (b • (z₂ - c))
    have hsub' := norm_sub_sq_real (z₁ - c) (z₂ - c)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right] at hadd
    rw [hadd, h1, h2, hsub']; ring
  have hsub : 0 ≤ (α / 2) * (a * b * ‖(z₁ - c) - (z₂ - c)‖ ^ 2) := by positivity
  simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
  rw [hz, hnorm]
  linarith [show a * ((α / 2) * ‖z₁ - c‖ ^ 2 + ⟪g, z₁⟫_ℝ + r₀) +
      b * ((α / 2) * ‖z₂ - c‖ ^ 2 + ⟪g, z₂⟫_ℝ + r₀) =
      (α / 2) * (a * ‖z₁ - c‖ ^ 2 + b * ‖z₂ - c‖ ^ 2) +
        (a * ⟪g, z₁⟫_ℝ + b * ⟪g, z₂⟫_ℝ) + (a + b) * r₀ by ring,
    show (a + b) * r₀ = r₀ by rw [hab, one_mul]]

private lemma hasGradientAt_quad_shift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (α : ℝ) (c g : E) (r₀ : ℝ) (z : E) :
    HasGradientAt (fun w ↦ (α / 2) * ‖w - c‖ ^ 2 + ⟪g, w⟫_ℝ + r₀) (α • (z - c) + g) z := by
  have h1 : HasFDerivAt (fun w : E ↦ (α / 2) * ‖w - c‖ ^ 2)
      ((α / 2) • (2 • (innerSL ℝ (z - c)))) z := by
    have hsq := ((hasFDerivAt_id z).sub_const c).norm_sq
    simpa only [Function.comp_def, id_eq, Pi.smul_def, smul_eq_mul,
      ContinuousLinearMap.comp_id] using hsq.const_smul (α / 2)
  have h2 := (innerSL ℝ g).hasFDerivAt (x := z)
  have htot := (h1.add h2).add_const r₀
  rw [hasGradientAt_iff_hasFDerivAt]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [add_apply, smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_left, real_inner_smul_left]
  ring

/-- `HasSmoothConvexObj` constructor for `α`-smooth shifted-quadratic-plus-linear objectives. -/
theorem hasSmoothConvexObj_quad_shift {l : ℕ} (P : DistributedProgram l)
    {α : ℝ} (hα : 0 ≤ α)
    (c : ∀ k : Fin l, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P))
    (lin : ∀ k : Fin l, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P))
    (r₀ : Fin l → ℝ)
    (hf : ∀ k x tx, P.f k x tx =
      (α / 2) * ‖WithLp.toLp 2 (x, tx) - c k‖ ^ 2 +
        ⟪lin k, WithLp.toLp 2 (x, tx)⟫_ℝ + r₀ k)
    (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
    (hgX : ∀ k x tx, gX k x tx = α • (x - (c k).fst) + (lin k).fst)
    (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (hgTx : ∀ k x tx, gTx k x tx = α • (tx - (c k).snd) + (lin k).snd) :
    HasSmoothConvexObj P gX gTx (fun _ ↦ α) where
  nonneg_L _ := hα
  convexOn k := by
    have hs : Convex ℝ {z : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) |
        z.fst ∈ privateBox P k ∧ z.snd ∈ sharedBox P} :=
      fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦
        ⟨convex_privateBox P k hz₁.1 hz₂.1 ha hb hab,
          convex_sharedBox P hz₁.2 hz₂.2 ha hb hab⟩
    have hcv := convexOn_quad_shift _ hs hα (c k) (lin k) (r₀ k)
    refine ⟨hs, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
    have hzp (w : WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P)) :
        WithLp.toLp 2 (w.fst, w.snd) = w := rfl
    have hlin := hcv.2 hz₁ hz₂ ha hb hab
    simpa only [hf, hzp, smul_eq_mul] using hlin
  hasGradientAt k x tx := by
    let Z := WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P)
    let z₀ : Z := WithLp.toLp 2 (x, tx)
    have hg := hasGradientAt_quad_shift α (c k) (lin k) (r₀ k) z₀
    have hfun : (fun z : Z ↦ P.f k z.fst z.snd) =
        fun w : Z ↦ (α / 2) * ‖w - c k‖ ^ 2 + ⟪lin k, w⟫_ℝ + r₀ k :=
      funext fun w ↦ hf k w.fst w.snd
    have hgrad : WithLp.toLp 2 (gX k x tx, gTx k x tx) = α • (z₀ - c k) + lin k := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by rw [hgX]; rfl) (by rw [hgTx]; rfl)
    rw [hfun, hgrad]
    exact hg
  grad_lipschitz k x₁ tx₁ x₂ tx₂ _ _ _ _ := by
    have hdiff : WithLp.toLp 2 (gX k x₁ tx₁ - gX k x₂ tx₂, gTx k x₁ tx₁ - gTx k x₂ tx₂) =
        α • (WithLp.toLp 2 (x₁, tx₁) - WithLp.toLp 2 (x₂, tx₂)) := by
      apply WithLp.ofLp_injective 2
      ext <;> simp [hgX, hgTx, smul_sub]
    rw [hdiff, norm_smul, Real.norm_of_nonneg hα]
    rfl

/-- Coordinatewise `N = 1` formula for `ballAlgWeightedAvg` as a single `metricProj` half-step.
-/
theorem ballAlgWeightedAvg_one_apply {l : ℕ} [NeZero l] {P : DistributedProgram l}
    (W : Matrix (Fin l) (Fin l) ℝ)
    (gX : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P →
      EuclideanSpace ℝ (Fin (P.n k)))
    (gTx : ∀ k : Fin l, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
    (L : Fin l → ℝ) {r_x r_tbx r_z r_y r_ty r_tz Rhat_z Rhat_y Rhat_ty Rhat_tz : ℝ}
    (hrx : 0 < r_x) (hrtbx : 0 < r_tbx) (hrz : 0 < r_z)
    (hry : 0 < r_y) (hrty : 0 < r_ty) (hrtz : 0 < r_tz)
    (hRz : 0 ≤ Rhat_z) (hRy : 0 ≤ Rhat_y) (hRty : 0 ≤ Rhat_ty) (hRtz : 0 ≤ Rhat_tz)
    {bx₀ : PrivateSpace P} (hbx₀ : bx₀ ∈ privateBoxSet P)
    {tbx₀ : SharedCopies P} (htbx₀ : tbx₀ ∈ sharedCopiesBox P)
    (idx : Fin 3 ⊕ Fin 3) :
    let L_ζ := opWeightedLipschitz P W L r_x r_tbx r_z r_y r_ty r_tz
    let w := saddleBlockWeights r_x r_tbx r_z r_y r_ty r_tz
    let z₀ := decentralizedInit P bx₀ tbx₀
    ballAlgWeightedAvg P W gX gTx L r_x r_tbx r_z r_y r_ty r_tz
        Rhat_z Rhat_y Rhat_ty Rhat_tz bx₀ tbx₀ 1 idx =
      Optimization.metricProj
        (Sum.rec (motive := fun k ↦ Set (SaddleBlockType P k))
          (ballAlgPrimalBlocks P Rhat_z) (ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz) idx)
        (z₀ idx - ((1 / L_ζ) / w idx) • distSaddleOp P W gX gTx z₀ idx) := by
  intro L_ζ w z₀
  have hx : ∀ k i, P.xLo k i ≤ P.xHi k i := fun k i ↦ (hbx₀ k i).1.trans (hbx₀ k i).2
  have htx : ∀ i, P.xTildeLo i ≤ P.xTildeHi i := fun i ↦ (htbx₀ 0 i).1.trans (htbx₀ 0 i).2
  have hne : ∀ k : Fin 3 ⊕ Fin 3,
      (Sum.rec (motive := fun j ↦ Set (SaddleBlockType P j))
        (ballAlgPrimalBlocks P Rhat_z) (ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz) k).Nonempty
    | .inl i => nonempty_ballAlgPrimalBlocks hx htx hRz i
    | .inr j => nonempty_ballAlgDualBlocks P hRy hRty hRtz j
  have hcl : ∀ k : Fin 3 ⊕ Fin 3,
      IsClosed (Sum.rec (motive := fun j ↦ Set (SaddleBlockType P j))
        (ballAlgPrimalBlocks P Rhat_z) (ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz) k)
    | .inl i => isClosed_ballAlgPrimalBlocks P Rhat_z i
    | .inr j => isClosed_ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz j
  have hcv : ∀ k : Fin 3 ⊕ Fin 3,
      Convex ℝ (Sum.rec (motive := fun j ↦ Set (SaddleBlockType P j))
        (ballAlgPrimalBlocks P Rhat_z) (ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz) k)
    | .inl i => convex_ballAlgPrimalBlocks P Rhat_z i
    | .inr j => convex_ballAlgDualBlocks P Rhat_y Rhat_ty Rhat_tz j
  rw [ballAlgWeightedAvg_def, Optimization.weightedExtragradientAvg_def, Finset.range_one,
    Finset.sum_singleton, Optimization.weightedExtragradientHalfSeq_def,
    Optimization.weightedExtragradientSeq_zero, Nat.cast_one, inv_one, one_smul,
    ballAlgSaddleSet_def]
  exact Optimization.weightedExtragradientHalf_productSet_apply hne hcl hcv
    (saddleBlockWeights_pos hrx hrtbx hrz hry hrty hrtz) (1 / L_ζ)
    (distSaddleOp P W gX gTx) z₀ idx

end GraphAndBlockHelpers

/-! ### 1. Section 4.1 Sign Mismatch (`eq:cpc:p:W`) -/

section Section4SignMismatch

/-- **Source-discrepancy witness (`main.tex:284-285`)**: in `eq:cpc:p:W`, the replicated shared
affine constraints print `+ b̃` and `+ d̃` (`Ã x̃^k + b̃ = 0`, `C̃ x̃^k + d̃ ≤ 0`) in contrast to
`eq:cpc:p` (`main.tex:163-164`) and `eq:sf-sp:d` (`main.tex:301-302`). On `l = 1` with `Ã = 1`,
`b̃ = 1`, `C̃ = 1`, `d̃ = 1`, `x̃ = 1` is feasible for `sharedEqResidual` / `sharedIneqResidual`
while the literal `+ b̃, + d̃` expressions equal `2 > 0`. -/
theorem eq_cpc_p_W_sign_counterexample :
    ∃ (P : DistributedProgram 1) (tx : SharedSpace P),
      tx ∈ sharedBox P ∧ sharedEqResidual P tx = 0 ∧ (∀ j, sharedIneqResidual P tx j ≤ 0) ∧
      (∃ i : Fin P.mShared, (P.ATilde *ᵥ tx.ofLp + P.bTilde) i = 2) ∧
      (∃ j : Fin P.hShared, 2 ≤ (P.CTilde *ᵥ tx.ofLp + P.dTilde) j) := by
  let P : DistributedProgram 1 :=
    { n := fun _ ↦ 0, nShared := 1, m := 0, h := 0, mShared := 1, hShared := 1
      f := fun _ _ _ ↦ 0, A := fun _ ↦ 0, b := fun _ ↦ isEmptyElim
      C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
      ATilde := 1, bTilde := ![1], CTilde := 1, dTilde := ![1]
      xLo := fun _ ↦ isEmptyElim, xHi := fun _ ↦ isEmptyElim
      xTildeLo := fun _ ↦ -2, xTildeHi := fun _ ↦ 2 }
  let tx : SharedSpace P := WithLp.toLp 2 ![1]
  refine ⟨P, tx, ?_, ?_, ?_, ⟨0, ?_⟩, ⟨0, ?_⟩⟩
  · intro i; fin_cases i
    exact ⟨by change (-2 : ℝ) ≤ 1; norm_num, by change (1 : ℝ) ≤ 2; norm_num⟩
  · ext i; fin_cases i; simp [sharedEqResidual_def, P, tx]
  · intro j; fin_cases j; simp [sharedIneqResidual_def, P, tx]
  · simp [P, tx]; norm_num
  · simp [P, tx]; norm_num

end Section4SignMismatch

/-! ### 2. Section 7 `L_ζ` Factor-2 and `z = 0` Substitution Counterexamples -/

section Section7LzetaAndZ0

/-- **Source-discrepancy counterexample (`main.tex:693`)**: on `l = 9` agents with `G = ⊤`,
`W = G.lapMatrix ℝ`, `f^k(x) = x`, `A^k = ![1]`, `b^0 = ![1000]`, `b^1 = ![-1000]`,
`b^k = 0` (`k ≥ 2`), and `X^k = [-1/1000, 1/1000]`, all standing assumptions hold with
interior saddle point `(bx* = 0, y* = -1 ∈ (ker Aᵀ)ᗮ)`, yet the literal `L_ζ` formula printed
in `main.tex:693` (using factor `2` instead of `√(2l)`) is strictly smaller than the true
block-weighted Lipschitz constant of `distSaddleOp` (witnessed on dual-consensus perturbations
`(0, 0, e₀)` and `(0, 0, e₁)`). -/
theorem section7_Lzeta_factor2_counterexample :
    ∃ (G : SimpleGraph (Fin 9)) (W : Matrix (Fin 9) (Fin 9) ℝ) (P : DistributedProgram 9)
      (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 9 → ℝ) (u₁ u₂ : PrimalState P) (v : DualState P),
      P.nShared = 0 ∧ P.mShared = 0 ∧ P.hShared = 0 ∧
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      (∃ y, IsCentralSaddlePoint P 0 0 y 0 ∧ (0 : PrivateSpace P) ∈ interior (privateBoxSet P) ∧
        y ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ) ∧
      u₁ ∈ algPrimalSet P ∧ u₂ ∈ algPrimalSet P ∧ v ∈ algDualSet P ∧
      let r_x := stackedPrivateRadius P
      let r_z := consRadiusZ P W
      let r_y := dualRadiusY P gX
      let L_lit := 2 * max (r_x ^ 2 * smoothLxx L)
        (Real.sqrt 2 * r_x * r_y * smoothLxy P + 2 * boundGradY P * r_y * (‖W‖ / W.lambdaMinPos))
      L_lit < canonicalOpWeightedLipschitz P W gX gTx L ∧
      L_lit ^ 2 * (Optimization.piLpBlockWeightedNormSq
          (fun i ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inl i)) (u₁ - u₂) +
          Optimization.piLpBlockWeightedNormSq
            (fun j ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inr j)) (v - v)) <
        Optimization.blockWeightedDualNormSq
            (fun i ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inl i))
            (distPrimalGrad P W gX gTx u₁ v - distPrimalGrad P W gX gTx u₂ v) +
          Optimization.blockWeightedDualNormSq
            (fun j ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inr j))
            (distDualNegGrad P W u₁ v - distDualNegGrad P W u₂ v) := by
  let G : SimpleGraph (Fin 9) := ⊤
  have hG : G.Connected := connected_top (by norm_num)
  let W : Matrix (Fin 9) (Fin 9) ℝ := G.lapMatrix ℝ
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hW_lam : W.lambdaMinPos = 9 := topLapMatrix_lambdaMinPos (by norm_num)
  have hW_norm : ‖W‖ = 9 := topLapMatrix_l2_opNorm (by norm_num)
  let P : DistributedProgram 9 :=
    { n := fun _ ↦ 1, nShared := 0, m := 1, h := 0, mShared := 0, hShared := 0
      f := fun _ x _ ↦ x 0
      A := fun _ ↦ 1
      b := fun k _ ↦ if k = 0 then 1000 else if k = 1 then -1000 else 0
      C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
      ATilde := 0, bTilde := isEmptyElim, CTilde := 0, dTilde := isEmptyElim
      xLo := fun _ _ ↦ -(1 / 1000 : ℝ), xHi := fun _ _ ↦ (1 / 1000 : ℝ)
      xTildeLo := isEmptyElim, xTildeHi := isEmptyElim }
  let gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)) :=
    fun _ _ _ ↦ WithLp.toLp 2 ![1]
  let gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P := fun _ _ _ ↦ 0
  let L : Fin 9 → ℝ := fun _ ↦ 0
  let c0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) := fun _ ↦ 0
  let lin0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
    fun k ↦ WithLp.toLp 2 (WithLp.toLp 2 ![1], 0)
  have hObj : HasSmoothConvexObj P gX gTx L :=
    hasSmoothConvexObj_quad_shift P le_rfl c0 lin0 (fun _ ↦ 0)
      (fun k x tx ↦ by simp [P, lin0, WithLp.prod_inner_apply, PiLp.inner_apply])
      gX (fun _ _ _ ↦ by simp [gX, lin0]) gTx (fun _ _ _ ↦ by simp [gTx, lin0])
  let yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
    WithLp.toLp 2 (Sum.elim ![-1] isEmptyElim)
  have hbx_int : (0 : PrivateSpace P) ∈ interior (privateBoxSet P) := by
    rw [mem_interior]
    refine ⟨Metric.ball 0 (1 / 2000), fun bx hbx k i ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hbx
    have hi : |bx k i| ≤ ‖bx‖ := by
      have h1 : ‖bx k i‖ ≤ ‖bx k‖ := PiLp.norm_apply_le (bx k) i
      have h2 : ‖bx k‖ ≤ ‖bx‖ := PiLp.norm_apply_le bx k
      simpa only [Real.norm_eq_abs] using h1.trans h2
    have hlt := abs_lt.mp (hi.trans_lt hbx)
    exact ⟨by change -(1 / 1000 : ℝ) ≤ bx k i; linarith,
      by change bx k i ≤ (1 / 1000 : ℝ); linarith⟩
  have hsp_c : IsCentralSaddlePoint P 0 0 yStar 0 := by
    have hres0 : coupledResidual P 0 = 0 := by
      ext r; rcases r with i | j
      · fin_cases i
        rw [coupledResidual_inl, coupledEqResidual_def, Finset.sum_apply]
        simp only [localEqResidual_def, P, Fin.sum_univ_succ, Fin.ext_iff, Fin.val_succ,
          Fin.val_zero, Fin.val_one]
        norm_num
      · exact isEmptyElim j
    refine ⟨⟨fun _ _ ↦ ⟨by change -(1 / 1000 : ℝ) ≤ 0; norm_num,
        by change (0 : ℝ) ≤ 1 / 1000; norm_num⟩, fun i ↦ isEmptyElim i⟩,
      ⟨fun j ↦ isEmptyElim j, fun j ↦ isEmptyElim j⟩, fun ⟨bx', tx'⟩ _ ⟨y', ty'⟩ _ ↦ ?_⟩
    have hL0 : centralLagrangian P (0, 0) (y', ty') = 0 := by
      have hs0 : sharedResidual P 0 = 0 := Subsingleton.elim _ _
      simp [centralLagrangian_def, primalObj_def, P, hres0, hs0]
    have hL1 : centralLagrangian P (bx', tx') (yStar, 0) = 0 := by
      rw [centralLagrangian_def, inner_zero_left, add_zero, primalObj_def, PiLp.inner_apply,
        Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
      have hcr : (coupledResidual P bx').ofLp (.inl 0) = coupledEqResidual P bx' 0 :=
        coupledResidual_inl P bx' 0
      rw [RCLike.inner_apply, conj_trivial, hcr, coupledEqResidual_def, Finset.sum_apply]
      simp only [yStar, Sum.elim_inl, Matrix.cons_val_zero, localEqResidual_def,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, P]
      rw [Fin.sum_univ_succ, Fin.sum_univ_eight, Fin.sum_univ_succ, Fin.sum_univ_eight]
      simp only [Fin.ext_iff, Fin.val_succ, Fin.val_zero, Fin.val_one]
      norm_num; ring
    linarith
  have hy_orth : yStar ∈ (LinearMap.ker (coupledConMatrix P)ᵀ.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro z hz
    rw [LinearMap.mem_ker, coupledConMatrix_transpose_toEuclideanLin_eq,
      LinearIsometryEquiv.map_eq_zero_iff] at hz
    have hz0 : z (.inl 0) = 0 := by
      have h0 := congr_fun (congrArg WithLp.ofLp (congr_fun (congrArg WithLp.ofLp hz) 0)) 0
      dsimp only [WithLp.ofLp_toLp] at h0
      rw [localAdjoint_def] at h0
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.transpose_apply, localConMatrix_inl, PiLp.zero_apply] at h0
      simpa [P] using h0
    rw [PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero]
    simp [hz0]
  have hrx : stackedPrivateRadius P = 3 / 1000 := by
    rw [stacked_private_radius_eq_of_uniform P (R := 1 / 1000) (by norm_num) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), Nat.cast_ofNat]
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
  have hsc : sharedCopiesRadius P = 0 := by
    rw [sharedCopiesRadius_eq_sqrt_mul_sharedRadius
        (⟨0, fun i ↦ isEmptyElim i⟩ : (sharedBox P).Nonempty),
      shared_box_radius_eq_of_symm P (R := 0) le_rfl (d := 0) rfl
        (fun i ↦ isEmptyElim i) (fun i ↦ isEmptyElim i), mul_zero, mul_zero]
  have hrty : dualRadiusTildeY P gTx = 0 := by
    have h0 : maxGradNormTx P gTx = 0 := by
      rw [maxGradNormTx_def]
      refine le_antisymm (csSup_le ⟨_, ⟨(0, 0), hsp_c.1, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨_, _, rfl⟩; simp [gTx]
      · rw [← maxGradNormTx_def]; exact maxGradNormTx_nonneg P gTx
    simp [dualRadiusTildeY_def, h0]
  have hrtz : consRadiusTildeZ P W gTx = 0 := by
    have hmax : maxLocalGradNormTx P gTx = 0 := by
      rw [maxLocalGradNormTx_def]
      refine le_antisymm (csSup_le ⟨_, ⟨0, 0, hsp_c.1.1 0, 0, hsp_c.1.2, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨k, x, _, tx, _, rfl⟩; simp [gTx]
      · rw [← maxLocalGradNormTx_def]; exact maxLocalGradNormTx_nonneg P gTx
    have h0 : maxGradNormTx P gTx = 0 := by
      rw [maxGradNormTx_def]
      refine le_antisymm (csSup_le ⟨_, ⟨(0, 0), hsp_c.1, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨_, _, rfl⟩; simp [gTx]
      · rw [← maxGradNormTx_def]; exact maxGradNormTx_nonneg P gTx
    simp [consRadiusTildeZ_def, boundGradTx_def, hmax, dualRadiusTildeY_def, h0]
  have hmax_bx : maxGradNormBx P gX = 3 := by
    refine le_antisymm ?_ ?_
    · rw [maxGradNormBx_def]
      refine csSup_le ⟨_, ⟨(0, 0), hsp_c.1, rfl⟩⟩ ?_
      rintro _ ⟨⟨bx, tx⟩, _, rfl⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
      have hterm (k : Fin 9) : ‖gX k (bx k) tx‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
      simp [hterm]; norm_num
    · have hnorm3 : ‖WithLp.toLp 2 (fun k ↦ gX k ((0 : PrivateSpace P) k) 0)‖ = 3 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2]
        have hterm (k : Fin 9) (x : EuclideanSpace ℝ (Fin (P.n k))) : ‖gX k x 0‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
        simp_rw [hterm]
        norm_num
      exact hnorm3 ▸ norm_gradBx_le_maxGradNormBx hObj hsp_c.1.1 hsp_c.1.2
  have hσ_c : ((coupledConMatrix P)ᵀ).minPosSingularValue = 3 := by
    let M := (coupledConMatrix P)ᵀ
    have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
      let e₀ : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
        WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
      have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) ⟨0, 0⟩
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, zero_apply, PiLp.zero_apply, M, Matrix.transpose_apply,
        coupledConMatrix_apply, localConMatrix_inl, e₀] at h0'
      simp [P] at h0'
    obtain ⟨w, -, hw_norm, hw_app⟩ :=
      M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
        hM_ne
    rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hw_app
    have hw_sq : w (.inl 0) ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hMw : ‖M.toEuclideanLin w‖ = 3 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
      have hterm (k : Fin 9) : ∑ j : Fin (P.n k), ‖(M.toEuclideanLin w) ⟨k, j⟩‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_one]
        have heval : (M.toEuclideanLin w) ⟨k, 0⟩ = w (.inl 0) := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            M, Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl]
          simp [P]
        rw [heval, Real.norm_eq_abs, sq_abs, hw_sq]
      rw [Finset.sum_congr rfl fun k _ ↦ hterm k]; norm_num
    exact hw_app.symm.trans hMw
  have hry : dualRadiusY P gX = 3 := by
    rw [dualRadiusY_def, hmax_bx, hσ_c, Nat.cast_ofNat, show Real.sqrt 9 = 3 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    norm_num
  have hm_norm (k : Fin 9) : ‖(localConMatrix P k)ᵀ‖ = 1 := by
    classical
    simpa only [Real.sqrt_one] using l2_opNorm_transpose_fin_one_col (localConMatrix P k)
      zero_le_one (by
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
          Matrix.conjTranspose_apply, star_trivial]
        change localConMatrix P k (.inl 0) 0 * localConMatrix P k (.inl 0) 0 = 1
        rw [localConMatrix_inl]; simp [P])
  have hMy : boundGradY P = 1000 + 1 / 1000 := by
    have hrk (k : Fin 9) : privateRadius P k = 1 / 1000 :=
      box_radius_eq_of_symm P k (by norm_num) rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hrhs0 : ‖localConRhs P 0‖ = 1000 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, localConRhs_def]
      simp [P]
    have hrhs_le (k : Fin 9) : ‖localConRhs P k‖ ≤ 1000 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, localConRhs_def]
      simp only [Sum.elim_inl, Real.norm_eq_abs, sq_abs, P]
      split_ifs <;> norm_num
    refine le_antisymm ?_ ?_
    · rw [boundGradY_def]
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨k, rfl⟩
      dsimp only; rw [hm_norm k, one_mul, hrk k]; linarith [hrhs_le k]
    · have h0 := le_boundGradY P 0
      rw [hm_norm 0, one_mul, hrk 0, hrhs0] at h0; linarith
  have hLxx : smoothLxx L = 0 := by
    refine le_antisymm ?_ (smoothLxx_nonneg (fun _ ↦ le_rfl))
    rw [smoothLxx_def]; exact csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨_, h⟩ ↦ h ▸ le_rfl
  have hLxy : smoothLxy P = 1 := by
    have hsh : ‖(sharedConMatrix P)ᵀ‖ = 0 := by
      have h0 : (sharedConMatrix P)ᵀ = 0 := Subsingleton.elim _ _
      rw [h0, norm_zero]
    have hsup : sSup (Set.range fun k : Fin 9 ↦ ‖(localConMatrix P k)ᵀ‖) = 1 := by
      refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_) ?_
      · rintro _ ⟨k, rfl⟩; exact le_of_eq (hm_norm k)
      · exact hm_norm 0 ▸ le_csSup (Set.finite_range _).bddAbove ⟨0, rfl⟩
    rw [smoothLxy_def, hsup, hsh, max_eq_left zero_le_one]
  have hrz : consRadiusZ P W = Real.sqrt 2 / 3 * boundGradY P := by
    rw [consRadiusZ_def, hW_lam, show ((2 : ℝ) * (9 : ℕ)) = 3 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  let bz₁ : DistDualSpace 9 P.m P.h :=
    WithLp.toLp 2 fun k ↦ if k = 0 then WithLp.toLp 2 (Sum.elim ![1] isEmptyElim) else 0
  let bz₂ : DistDualSpace 9 P.m P.h :=
    WithLp.toLp 2 fun k ↦ if k = 1 then WithLp.toLp 2 (Sum.elim ![1] isEmptyElim) else 0
  let u₁ : PrimalState P := mkPrimalState P 0 0 bz₁
  let u₂ : PrimalState P := mkPrimalState P 0 0 bz₂
  let v : DualState P := 0
  have hu₁ : u₁ ∈ algPrimalSet P := mem_algPrimalSet_iff.mpr
    ⟨by simpa [u₁] using hsp_c.1.1, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩
  have hu₂ : u₂ ∈ algPrimalSet P := mem_algPrimalSet_iff.mpr
    ⟨by simpa [u₂] using hsp_c.1.1, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩
  have hv : v ∈ algDualSet P :=
    mem_algDualSet_iff.mpr ⟨fun _ j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩
  let r_x := stackedPrivateRadius P
  let r_z := consRadiusZ P W
  let r_y := dualRadiusY P gX
  let L_lit := 2 * max (r_x ^ 2 * smoothLxx L)
    (Real.sqrt 2 * r_x * r_y * smoothLxy P + 2 * boundGradY P * r_y * (‖W‖ / W.lambdaMinPos))
  have hLlit_eq : L_lit = 18 * Real.sqrt 2 / 1000 + 12 * boundGradY P := by
    dsimp [L_lit, r_x, r_y]
    rw [hrx, hry, hLxx, hLxy, hW_norm, hW_lam, mul_zero, div_self (by norm_num),
      max_eq_right (by positivity)]
    ring
  have hLlit_lt : L_lit < canonicalOpWeightedLipschitz P W gX gTx L := by
    rw [canonicalOpWeightedLipschitz_eq, primalCombinedRadius_def, dualCombinedRadius_def, hsc,
      hrty, hrtz, zero_pow (by norm_num), add_zero, add_zero,
      Real.sqrt_sq (stackedPrivateRadius_nonneg P), Real.sqrt_sq (dualRadiusY_nonneg P gX),
      hLxx, hLxy, hW_norm, hrz, hry, mul_zero, zero_mul, zero_mul, add_zero, mul_one]
    rw [max_eq_right (by positivity), hLlit_eq, hrx]
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [hrt2, hMy]
  have hbz_norm : ‖bz₁ - bz₂‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, Fin.sum_univ_eight]
    change ‖(bz₁ - bz₂) 0‖ ^ 2 + (‖(bz₁ - bz₂) 1‖ ^ 2 + ‖(bz₁ - bz₂) 2‖ ^ 2 +
      ‖(bz₁ - bz₂) 3‖ ^ 2 + ‖(bz₁ - bz₂) 4‖ ^ 2 + ‖(bz₁ - bz₂) 5‖ ^ 2 +
      ‖(bz₁ - bz₂) 6‖ ^ 2 + ‖(bz₁ - bz₂) 7‖ ^ 2 + ‖(bz₁ - bz₂) 8‖ ^ 2) = 2
    have h0 : ‖(bz₁ - bz₂) 0‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      simp [bz₁, bz₂]
    have h1 : ‖(bz₁ - bz₂) 1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      simp [bz₁, bz₂]
    have hk (k : Fin 9) (hk0 : k ≠ 0) (hk1 : k ≠ 1) : ‖(bz₁ - bz₂) k‖ ^ 2 = 0 := by
      simp [bz₁, bz₂, hk0, hk1]
    rw [h0, h1, hk 2 (by decide) (by decide), hk 3 (by decide) (by decide),
      hk 4 (by decide) (by decide), hk 5 (by decide) (by decide), hk 6 (by decide) (by decide),
      hk 7 (by decide) (by decide), hk 8 (by decide) (by decide)]
    norm_num
  have hcomm_bz : commAction W (bz₁ - bz₂) = (9 : ℝ) • (bz₁ - bz₂) := by
    ext k (i | j)
    · fin_cases i
      rw [commAction_apply_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul]
      change (W *ᵥ fun j ↦ (bz₁ - bz₂) j (.inl 0)) k = 9 * (bz₁ - bz₂) k (.inl 0)
      rw [topLapMatrix_mulVec]
      have hsum : ∑ j : Fin 9, (bz₁ - bz₂) j (.inl 0) = 0 := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
        change (bz₁ - bz₂) 0 (.inl 0) + ((bz₁ - bz₂) 1 (.inl 0) + (bz₁ - bz₂) 2 (.inl 0) +
          (bz₁ - bz₂) 3 (.inl 0) + (bz₁ - bz₂) 4 (.inl 0) + (bz₁ - bz₂) 5 (.inl 0) +
          (bz₁ - bz₂) 6 (.inl 0) + (bz₁ - bz₂) 7 (.inl 0) + (bz₁ - bz₂) 8 (.inl 0)) = 0
        simp [bz₁, bz₂]
      rw [hsum, sub_zero, Nat.cast_ofNat]
    · exact isEmptyElim j
  have hprim_eq : distPrimalGrad P W gX gTx u₁ v - distPrimalGrad P W gX gTx u₂ v = 0 := by
    ext idx
    fin_cases idx <;> simp [u₁, u₂, v, distPrimalGrad_zero, distPrimalGrad_one,
      distPrimalGrad_two]
  have hdual_norm :
      Optimization.blockWeightedDualNormSq
          (fun j ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inr j))
          (distDualNegGrad P W u₁ v - distDualNegGrad P W u₂ v) =
        9 * 162 := by
    rw [blockWeightedDualNormSq_saddleBlockWeights_dual]
    have hd0 : (distDualNegGrad P W u₁ v - distDualNegGrad P W u₂ v) 0 =
        -(9 : ℝ) • (bz₁ - bz₂) := by
      have hsub : (distDualNegGrad P W u₁ v - distDualNegGrad P W u₂ v) 0 =
          -commAction W (bz₁ - bz₂) := by
        ext k r
        simp only [PiLp.sub_apply, distDualNegGrad_zero, PiLp.neg_apply, PiLp.add_apply, u₁, u₂,
          mkPrimalState_zero, mkPrimalState_two, commAction_sub]
        ring
      rw [hsub, hcomm_bz, neg_smul]
    have hd1 : (distDualNegGrad P W u₁ v - distDualNegGrad P W u₂ v) 1 = 0 :=
      Subsingleton.elim _ _
    have hd2 : (distDualNegGrad P W u₁ v - distDualNegGrad P W u₂ v) 2 = 0 :=
      Subsingleton.elim _ _
    simp only [hd0, hd1, hd2, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, hbz_norm]
    dsimp [r_y]; rw [hry]; norm_num
  have hLHS_lt : L_lit ^ 2 * (Optimization.piLpBlockWeightedNormSq
        (fun i ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inl i)) (u₁ - u₂) +
        Optimization.piLpBlockWeightedNormSq
          (fun j ↦ saddleBlockWeights r_x 1 r_z r_y 1 1 (.inr j)) (v - v)) < 9 * 162 := by
    rw [sub_self, blockWeightedNormSq_saddleBlockWeights_dual]
    simp only [PiLp.zero_apply, norm_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    rw [blockWeightedNormSq_saddleBlockWeights_primal]
    have hu0 : (u₁ - u₂) 0 = 0 := by simp [u₁, u₂]
    have hu1 : (u₁ - u₂) 1 = 0 := by simp [u₁, u₂]
    have hu2 : (u₁ - u₂) 2 = bz₁ - bz₂ := by simp [u₁, u₂]
    simp only [hu0, hu1, hu2, norm_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, div_pow, hbz_norm]
    have hrz2 : r_z ^ 2 = (2 / 9 : ℝ) * boundGradY P ^ 2 := by
      dsimp [r_z]; rw [hrz, mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hLlit_bnd : L_lit < (121 / 10) * boundGradY P := by nlinarith [hLlit_eq, hMy, hrt2]
    have hLlit0 : 0 ≤ L_lit := by positivity
    have hLsq : L_lit ^ 2 < ((121 / 10 : ℝ) * boundGradY P) ^ 2 :=
      pow_lt_pow_left₀ hLlit_bnd hLlit0 (by norm_num)
    have hM_pos : 0 < boundGradY P := by rw [hMy]; norm_num
    rw [hrz2]
    calc L_lit ^ 2 * (2 / (2 / 9 * boundGradY P ^ 2))
        = 9 * (L_lit ^ 2 / boundGradY P ^ 2) := by field_simp [hM_pos.ne']
      _ < 9 * (((121 / 10 : ℝ) * boundGradY P) ^ 2 / boundGradY P ^ 2) := by
          gcongr
      _ < 9 * 162 := by field_simp [hM_pos.ne']; norm_num
  refine ⟨G, W, P, gX, gTx, L, u₁, u₂, v, rfl, rfl, rfl, hG, hW, hObj,
    ⟨yStar, hsp_c, hbx_int, hy_orth⟩, hu₁, hu₂, hv, hLlit_lt, ?_⟩
  rw [hprim_eq, blockWeightedDualNormSq_saddleBlockWeights_primal]
  simp only [PiLp.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero, zero_add]
  simpa only [r_x, r_z, r_y, L_lit, hdual_norm] using hLHS_lt

/-- **Source-discrepancy counterexample (`main.tex:718`)**: substituting `bz = 0` instead of
`bz = bz*` in the ergodic saddle-point duality gap (`main.tex:716`) fails at `N = 1` starting from
`(bx*, tbx*)` whenever `localResidual P 0 (bx* 0) ≠ 0`: on `l = 2` agents with `f^k(x) = x`,
`A^k = 1`, `b^0 = ![1]`, `b^1 = ![-1]`, and `X^k = [-1, 1]`, we have
`primalObj P bx* tx* < distSaddlePhi P W (mkPrimalState P bx* (constSharedCopies P tx*) 0) avg_v`
(so the `bz = 0` saddle gap strictly underestimates `distPrimalObj - primalObj*`), whereas the
repaired substitution `bz = bz*` satisfies `distSaddlePhi P W u* avg_v ≤ primalObj P bx* tx*` and
`distPrimalObj (avg_u 0) (avg_u 1) - primalObj bx* tx* ≤ 3 * L_ζ / 2`. -/
theorem section7_z0_substitution_counterexample :
    ∃ (G : SimpleGraph (Fin 2)) (W : Matrix (Fin 2) (Fin 2) ℝ) (P : DistributedProgram 2)
      (gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)))
      (gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P)
      (L : Fin 2 → ℝ) (bxStar : PrivateSpace P) (txStar : SharedSpace P)
      (bzStar : DistDualSpace 2 P.m P.h) (byStar : DistDualSpace 2 P.m P.h)
      (tbyStar : DistDualSpace 2 P.mShared P.hShared) (tbzStar : SharedCopies P),
      G.Connected ∧ IsCommMatrix G W ∧ HasSmoothConvexObj P gX gTx L ∧
      IsDistSaddlePoint P W bxStar (constSharedCopies P txStar) bzStar byStar tbyStar tbzStar ∧
      localResidual P 0 (bxStar 0) ≠ 0 ∧
      0 < stackedPrivateRadius P ∧ 0 < consRadiusZ P W ∧ 0 < dualRadiusY P gX ∧
      ‖bzStar‖ ≤ consRadiusZ P W ∧ ‖byStar‖ ≤ dualRadiusY P gX ∧
      let r_x := stackedPrivateRadius P
      let r_z := consRadiusZ P W
      let r_y := dualRadiusY P gX
      let L_ζ := opWeightedLipschitz P W L r_x 1 r_z r_y 1 1
      let avg := ballAlgWeightedAvg P W gX gTx L r_x 1 r_z r_y 1 1
        (2 * r_z) (2 * r_y) 2 2 bxStar (constSharedCopies P txStar) 1
      let avg_u := Optimization.sumLeftPiLp avg
      let avg_v := Optimization.sumRightPiLp avg
      0 < L_ζ ∧
      primalObj P bxStar txStar <
        distSaddlePhi P W (mkPrimalState P bxStar (constSharedCopies P txStar) 0) avg_v ∧
      distSaddlePhi P W avg_u 0 -
          distSaddlePhi P W (mkPrimalState P bxStar (constSharedCopies P txStar) 0) avg_v <
        distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ∧
      distSaddlePhi P W (mkPrimalState P bxStar (constSharedCopies P txStar) bzStar) avg_v ≤
        primalObj P bxStar txStar ∧
      distPrimalObj P (avg_u 0) (avg_u 1) - primalObj P bxStar txStar ≤ 3 * L_ζ / 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hG : G.Connected := connected_top le_rfl
  let W : Matrix (Fin 2) (Fin 2) ℝ := G.lapMatrix ℝ
  have hW : IsCommMatrix G W := connected_lapMatrix_isCommMatrix hG
  have hW_lam : W.lambdaMinPos = 2 := topLapMatrix_lambdaMinPos le_rfl
  have hW_norm : ‖W‖ = 2 := topLapMatrix_l2_opNorm le_rfl
  let P : DistributedProgram 2 :=
    { n := fun _ ↦ 1, nShared := 0, m := 1, h := 0, mShared := 0, hShared := 0
      f := fun _ x _ ↦ x 0
      A := fun _ ↦ 1
      b := fun k _ ↦ if k = 0 then 1 else -1
      C := fun _ ↦ 0, d := fun _ ↦ isEmptyElim
      ATilde := 0, bTilde := isEmptyElim, CTilde := 0, dTilde := isEmptyElim
      xLo := fun _ _ ↦ -1, xHi := fun _ _ ↦ 1
      xTildeLo := isEmptyElim, xTildeHi := isEmptyElim }
  let gX : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → EuclideanSpace ℝ (Fin (P.n k)) :=
    fun _ _ _ ↦ WithLp.toLp 2 ![1]
  let gTx : ∀ k, EuclideanSpace ℝ (Fin (P.n k)) → SharedSpace P → SharedSpace P := fun _ _ _ ↦ 0
  let L : Fin 2 → ℝ := fun _ ↦ 0
  let c0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) := fun _ ↦ 0
  let lin0 : ∀ k, WithLp 2 (EuclideanSpace ℝ (Fin (P.n k)) × SharedSpace P) :=
    fun k ↦ WithLp.toLp 2 (WithLp.toLp 2 ![1], 0)
  have hObj : HasSmoothConvexObj P gX gTx L :=
    hasSmoothConvexObj_quad_shift P le_rfl c0 lin0 (fun _ ↦ 0)
      (fun k x tx ↦ by simp [P, lin0, WithLp.prod_inner_apply, PiLp.inner_apply])
      gX (fun _ _ _ ↦ by simp [gX, lin0]) gTx (fun _ _ _ ↦ by simp [gTx, lin0])
  let yStar : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
    WithLp.toLp 2 (Sum.elim ![-1] isEmptyElim)
  let byStar : DistDualSpace 2 P.m P.h := constDistDual 2 yStar
  let bzStar : DistDualSpace 2 P.m P.h :=
    WithLp.toLp 2 fun k ↦ WithLp.toLp 2 (Sum.elim (if k = 0 then ![1 / 2] else ![-(1 / 2)])
      isEmptyElim)
  have hres0 (k : Fin 2) : localResidual P k (0 : EuclideanSpace ℝ (Fin 1)) =
      WithLp.toLp 2 (Sum.elim (if k = 0 then ![-1] else ![1]) isEmptyElim) := by
    ext (i | j)
    · fin_cases i
      change (localResidual P k 0) (.inl 0) = _
      rw [localResidual_inl, localEqResidual_def]
      fin_cases k <;> simp [P]
    · exact isEmptyElim j
  have hres0_ne : localResidual P 0 (0 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h0 ↦ by
    have h0' := congr_fun (congrArg WithLp.ofLp h0) (.inl 0)
    rw [hres0 0] at h0'; simp at h0'
  have hcomm_bz : commAction W bzStar = WithLp.toLp 2
      (fun k ↦ WithLp.toLp 2 (Sum.elim (if k = 0 then ![1] else ![-1]) isEmptyElim)) := by
    ext k (i | j)
    · fin_cases i
      rw [commAction_apply_apply]
      change (W *ᵥ fun j ↦ bzStar j (.inl 0)) k = _
      rw [topLapMatrix_mulVec]
      fin_cases k <;> simp [Fin.sum_univ_two, bzStar]
    · exact isEmptyElim j
  have hsp : IsDistSaddlePoint P W 0 (constSharedCopies P 0) bzStar byStar 0 0 := by
    refine ⟨⟨fun _ _ ↦ ⟨by change (-1 : ℝ) ≤ 0; norm_num, by change (0 : ℝ) ≤ 1; norm_num⟩,
        fun _ i ↦ isEmptyElim i, Set.mem_univ _⟩,
      ⟨fun _ j ↦ isEmptyElim j, fun _ j ↦ isEmptyElim j, Set.mem_univ _⟩,
      fun ⟨bx', tbx', bz'⟩ _ ⟨by', tby', tbz'⟩ _ ↦ ?_⟩
    have hL1 : distLagrangian P W (0, constSharedCopies P 0, bzStar) (by', tby', tbz') = 0 := by
      have hts : constSharedCopies P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
      have hs0 : sharedResidual P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
      have hcomm_eq : ⟪bzStar, commAction W by'⟫_ℝ = ⟪commAction W bzStar, by'⟫_ℝ :=
        inner_commAction_comm hW.isSymm bzStar by'
      have hr_in (k : Fin 2) : ⟪by' k, localResidual P k 0⟫_ℝ =
          (if k = 0 then -1 else 1) * by' k (.inl 0) := by
        rw [hres0 k, PiLp.inner_apply, Fintype.sum_sum_type]
        simp only [P, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, RCLike.inner_apply,
          conj_trivial, Sum.elim_inl]
        fin_cases k <;> simp
      have hc_in : ⟪commAction W bzStar, by'⟫_ℝ = by' 0 (.inl 0) - by' 1 (.inl 0) := by
        rw [hcomm_bz, PiLp.inner_apply, Fin.sum_univ_two]
        simp [PiLp.inner_apply, Fintype.sum_sum_type, P, RCLike.inner_apply, conj_trivial]
        ring
      have hf0 (k : Fin 2) : P.f k 0 0 = 0 := by simp [P]
      rw [distLagrangian_def, hts, commAction_zero, inner_zero_right, add_zero, hcomm_eq, hc_in,
        Fin.sum_univ_two]
      simp_rw [PiLp.zero_apply, hs0, inner_zero_right, add_zero, hr_in, hf0]
      norm_num
    have hL2 : distLagrangian P W (bx', tbx', bz') (byStar, 0, 0) = 0 := by
      have hs0 (tx : SharedSpace P) : sharedResidual P tx = 0 := Subsingleton.elim _ _
      have hlr (k : Fin 2) :
          (localResidual P k (bx' k)) (.inl 0) = bx' k 0 - if k = 0 then 1 else -1 := by
        rw [localResidual_inl, localEqResidual_def]
        fin_cases k <;> simp [P]
      have hy_in (k : Fin 2) : ⟪byStar k, localResidual P k (bx' k)⟫_ℝ =
          -(bx' k 0 - if k = 0 then 1 else -1) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type]
        have hP0 : (Finset.univ : Finset (Fin P.h)) = ∅ := rfl
        have hP1 : (Finset.univ : Finset (Fin P.m)) = {0} := by
          ext i; fin_cases i; simp
        simp only [byStar, constDistDual_apply, RCLike.inner_apply, conj_trivial, hP0, hP1,
          Finset.sum_empty, Finset.sum_singleton, add_zero, yStar, Sum.elim_inl,
          Matrix.cons_val_zero, hlr k]
        ring
      have hf (k : Fin 2) : P.f k (bx' k) (tbx' k) = bx' k 0 := rfl
      rw [distLagrangian_def, commAction_constDistDual hW, inner_zero_right, add_zero,
        Fin.sum_univ_two]
      simp_rw [hs0, inner_zero_right, inner_zero_left, add_zero, hy_in, hf]
      norm_num
    linarith
  have hrx : stackedPrivateRadius P = Real.sqrt 2 := by
    rw [stacked_private_radius_eq_of_uniform P zero_le_one (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl), mul_one, Nat.cast_ofNat]
  have hmax_bx : maxGradNormBx P gX = Real.sqrt 2 := by
    refine le_antisymm ?_ ?_
    · rw [maxGradNormBx_def]
      refine csSup_le ⟨_, ⟨(0, 0), ⟨hsp.1.1, fun i ↦ isEmptyElim i⟩, rfl⟩⟩ ?_
      rintro _ ⟨⟨bx, tx⟩, _, rfl⟩
      rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hterm (k : Fin 2) : ‖gX k (bx k) tx‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
      rw [hterm 0]; norm_num
    · have hnorm : ‖WithLp.toLp 2 (fun k ↦ gX k ((0 : PrivateSpace P) k) 0)‖ = Real.sqrt 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have hterm (k : Fin 2) : ‖gX k ((0 : PrivateSpace P) k) 0‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2]; simp [gX]
        rw [hterm 0]; norm_num
      exact hnorm ▸ norm_gradBx_le_maxGradNormBx hObj (tx := 0) hsp.1.1 (fun i ↦ isEmptyElim i)
  have hσ_c : ((coupledConMatrix P)ᵀ).minPosSingularValue = Real.sqrt 2 := by
    let M := (coupledConMatrix P)ᵀ
    have hM_ne : M.toEuclideanLin.toContinuousLinearMap ≠ 0 := fun h0 ↦ by
      let e₀ : EuclideanSpace ℝ (Fin P.m ⊕ Fin P.h) :=
        WithLp.toLp 2 (Sum.elim ![1] isEmptyElim)
      have h0' := congr_fun (congrArg WithLp.ofLp (ContinuousLinearMap.ext_iff.mp h0 e₀)) ⟨0, 0⟩
      simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_sum_type, zero_apply, PiLp.zero_apply, M, Matrix.transpose_apply,
        coupledConMatrix_apply, localConMatrix_inl, e₀] at h0'
      simp [P] at h0'
    obtain ⟨w, -, hw_norm, hw_app⟩ :=
      M.toEuclideanLin.toContinuousLinearMap.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq
        hM_ne
    rw [← Matrix.minPosSingularValue_eq_smallestNonzeroSingularValue] at hw_app
    have hw_sq : w (.inl 0) ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hw_norm, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have hMw : ‖M.toEuclideanLin w‖ = Real.sqrt 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, Fin.sum_univ_two]
      have hterm (k : Fin 2) : ∑ j : Fin (P.n k), ‖(M.toEuclideanLin w) ⟨k, j⟩‖ ^ 2 = 1 := by
        rw [Fin.sum_univ_one]
        have heval : (M.toEuclideanLin w) ⟨k, 0⟩ = w (.inl 0) := by
          simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M,
            Matrix.transpose_apply, coupledConMatrix_apply, localConMatrix_inl]
          simp [P]
        rw [heval, Real.norm_eq_abs, sq_abs, hw_sq]
      rw [hterm 0, hterm 1]; norm_num
    exact hw_app.symm.trans hMw
  have hry : dualRadiusY P gX = Real.sqrt 2 := by
    rw [dualRadiusY_def, hmax_bx, hσ_c, Nat.cast_ofNat, mul_div_cancel_right₀ _
      (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hm_norm (k : Fin 2) : ‖(localConMatrix P k)ᵀ‖ = 1 := by
    classical
    simpa only [Real.sqrt_one] using l2_opNorm_transpose_fin_one_col (localConMatrix P k)
      zero_le_one (by
        ext i j; fin_cases i; fin_cases j
        rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero, add_zero,
          Matrix.conjTranspose_apply, star_trivial]
        change localConMatrix P k (.inl 0) 0 * localConMatrix P k (.inl 0) 0 = 1
        rw [localConMatrix_inl]; simp [P])
  have hMy : boundGradY P = 2 := by
    have hrk (k : Fin 2) : privateRadius P k = 1 :=
      box_radius_eq_of_symm P k zero_le_one rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hrhs (k : Fin 2) : ‖localConRhs P k‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
        Fin.sum_univ_one, Fin.sum_univ_zero, add_zero, localConRhs_def]
      fin_cases k <;> simp [P]
    refine le_antisymm ?_ ?_
    · rw [boundGradY_def]
      refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
      rintro _ ⟨k, rfl⟩; dsimp only; rw [hm_norm k, hrk k, hrhs k]; norm_num
    · have h0 := le_boundGradY P 0
      rw [hm_norm 0, hrk 0, hrhs 0] at h0; linarith
  have hrz : consRadiusZ P W = 2 := by
    rw [consRadiusZ_def, hMy, hW_lam, Nat.cast_ofNat,
      show Real.sqrt (2 * 2) = 2 by rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq
        (by norm_num)]]
    norm_num
  have hbz_le : ‖bzStar‖ ≤ consRadiusZ P W := by
    rw [hrz, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖bzStar 0‖ ^ 2 = 1 / 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      simp [bzStar]; norm_num
    have h1 : ‖bzStar 1‖ ^ 2 = 1 / 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      simp [bzStar]; norm_num
    rw [h0, h1]; norm_num
  have hby_le : ‖byStar‖ ≤ dualRadiusY P gX := by
    rw [hry, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have hk (k : Fin 2) : ‖byStar k‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]
      simp [byStar, yStar]
    rw [hk 0, hk 1]; norm_num
  let r_x := stackedPrivateRadius P
  let r_z := consRadiusZ P W
  let r_y := dualRadiusY P gX
  let L_ζ := opWeightedLipschitz P W L r_x 1 r_z r_y 1 1
  have hr_x : 0 < r_x := by change 0 < stackedPrivateRadius P; rw [hrx]; positivity
  have hr_z : 0 < r_z := by change 0 < consRadiusZ P W; rw [hrz]; norm_num
  have hr_y : 0 < r_y := by change 0 < dualRadiusY P gX; rw [hry]; positivity
  have hL_ge : 8 * Real.sqrt 2 ≤ L_ζ := by
    dsimp [L_ζ]; rw [opWeightedLipschitz_def]
    have hle : r_y * r_z * ‖W‖ ≤
        Real.sqrt 2 * Real.sqrt (r_x ^ 2 + 1 ^ 2) * Real.sqrt (r_y ^ 2 + 1 ^ 2) * smoothLxy P +
          1 * 1 * ‖W‖ + r_y * r_z * ‖W‖ := by
      have h1 : 0 ≤ Real.sqrt 2 * Real.sqrt (r_x ^ 2 + 1 ^ 2) *
          Real.sqrt (r_y ^ 2 + 1 ^ 2) * smoothLxy P :=
        mul_nonneg (by positivity) (smoothLxy_nonneg P)
      have h2 : 0 ≤ (1 : ℝ) * 1 * ‖W‖ := by positivity
      linarith
    have hterm : r_y * r_z * ‖W‖ = 4 * Real.sqrt 2 := by
      dsimp [r_y, r_z]; rw [hry, hrz, hW_norm]; ring
    exact (by linarith [hterm] : 8 * Real.sqrt 2 ≤ 2 * (r_y * r_z * ‖W‖)).trans
      (mul_le_mul_of_nonneg_left (hle.trans (le_max_right _ _)) (by norm_num))
  have hL_pos : 0 < L_ζ := lt_of_lt_of_le (by positivity) hL_ge
  let avg := ballAlgWeightedAvg P W gX gTx L r_x 1 r_z r_y 1 1
    (2 * r_z) (2 * r_y) 2 2 0 (constSharedCopies P 0) 1
  let avg_u := Optimization.sumLeftPiLp avg
  let avg_v := Optimization.sumRightPiLp avg
  have hconst0 : constSharedCopies P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
  have havg_v0 : avg_v 0 = (r_y ^ 2 / L_ζ) •
      WithLp.toLp 2 (fun k : Fin 2 ↦ localResidual P k (0 : EuclideanSpace ℝ (Fin 1))) := by
    let raw : DistDualSpace 2 P.m P.h :=
      (r_y ^ 2 / L_ζ) • WithLp.toLp 2 (fun k : Fin 2 ↦ localResidual P k 0)
    have hnorm_raw : ‖raw‖ ≤ 2 * r_y := by
      have hres_n : ‖WithLp.toLp 2 (fun k : Fin 2 ↦ localResidual P k 0)‖ = Real.sqrt 2 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
          PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        have hk (k : Fin 2) : ‖localResidual P k 0‖ ^ 2 = 1 := by
          rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
            add_zero, hres0 k]
          fin_cases k <;> simp
        rw [hk 0, hk 1]; norm_num
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hres_n]
      have hdiv_le : r_y ^ 2 / L_ζ ≤ 2 / (8 * Real.sqrt 2) := by
        rw [div_le_div_iff₀ hL_pos (by positivity)]
        have hsq : r_y ^ 2 = 2 := by dsimp [r_y]; rw [hry, Real.sq_sqrt (by norm_num)]
        nlinarith [hL_ge]
      calc (r_y ^ 2 / L_ζ) * Real.sqrt 2
          ≤ (2 / (8 * Real.sqrt 2)) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_right hdiv_le (Real.sqrt_nonneg _)
        _ = 1 / 4 := by field_simp; norm_num
        _ ≤ 2 * r_y := by
            dsimp [r_y]; rw [hry]
            have h14 : (1 : ℝ) < Real.sqrt 2 := by
              rw [← sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
              norm_num
            linarith
    have hraw_mem : raw ∈ ballAlgDualBlocks P (2 * r_y) 2 2 0 := by
      rw [ballAlgDualBlocks_zero]
      exact ⟨fun _ j ↦ isEmptyElim j, by simpa using hnorm_raw⟩
    have heval := ballAlgWeightedAvg_one_apply (r_x := r_x) (r_tbx := 1) (r_z := r_z)
      (r_y := r_y) (r_ty := 1) (r_tz := 1) (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
      (Rhat_ty := 2) (Rhat_tz := 2) W gX gTx L hr_x zero_lt_one hr_z hr_y zero_lt_one zero_lt_one
      (by positivity) (by positivity) (by norm_num) (by norm_num)
      hsp.1.1 (tbx₀ := constSharedCopies P 0) (fun _ i ↦ isEmptyElim i) (.inr 0)
    change avg (.inr 0) = _
    dsimp only [avg]
    rw [heval]
    have hstep : decentralizedInit P 0 (constSharedCopies P 0) (.inr 0) -
          ((1 / L_ζ) / saddleBlockWeights r_x 1 r_z r_y 1 1 (.inr 0)) •
            distSaddleOp P W gX gTx (decentralizedInit P 0 (constSharedCopies P 0)) (.inr 0) =
        raw := by
      have hcoef : 1 / L_ζ / (r_y⁻¹ ^ 2) = r_y ^ 2 / L_ζ := by
        have hry0 : r_y ≠ 0 := hr_y.ne'
        field_simp [hry0]
      refine PiLp.ext fun k ↦ ?_
      rw [decentralizedInit_def, PiLp.sub_apply, mkSaddleState_inr_zero, PiLp.zero_apply, zero_sub,
        PiLp.smul_apply, saddleBlockWeights_inr_zero, distSaddleOp_inr_zero_apply,
        mkSaddleState_inl_zero, mkSaddleState_inl_two, commAction_zero]
      simp_rw [PiLp.zero_apply]
      rw [add_zero, smul_neg, neg_neg, hcoef]
      rfl
    rw [hstep, Optimization.metricProj_eq_self hraw_mem]
  have hphi_gt : primalObj P 0 0 <
      distSaddlePhi P W (mkPrimalState P 0 (constSharedCopies P 0) 0) avg_v := by
    have hp0 : primalObj P 0 0 = 0 := by simp [primalObj_def, P]
    have hs0 : sharedResidual P (0 : SharedSpace P) = 0 := Subsingleton.elim _ _
    have hf0 (k : Fin 2) : P.f k 0 0 = 0 := by simp [P]
    rw [hp0, distSaddlePhi_def, distLagrangian_def]
    simp only [mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two, hconst0, PiLp.zero_apply,
      commAction_zero, inner_zero_left, inner_zero_right, add_zero, zero_add, hs0, hf0]
    rw [havg_v0, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, real_inner_smul_left]
    have hsq0 : ⟪localResidual P 0 0, localResidual P 0 0⟫_ℝ = 1 := by
      rw [hres0 0, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]; simp
    have hsq1 : ⟪localResidual P 1 0, localResidual P 1 0⟫_ℝ = 1 := by
      rw [hres0 1, PiLp.inner_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_zero,
        add_zero]; simp
    rw [hsq0, hsq1]
    positivity
  have hrates := decentralized_ergodic_convergence_rates_centered (r_x := r_x) (r_tbx := 1)
    (r_z := r_z) (r_y := r_y) (r_ty := 1) (r_tz := 1) hW hObj hr_x zero_lt_one hr_z hr_y
    zero_lt_one zero_lt_one hsp hbz_le hby_le (by simp) (by simp)
    hsp.1.1 hsp.1.2.1 (by simpa using hr_x.le) (by simp) hL_pos zero_lt_one
  have hrep_le :
      distSaddlePhi P W (mkPrimalState P 0 (constSharedCopies P 0) bzStar) avg_v ≤
        primalObj P 0 0 := by
    have havg_mem := (decentralized_ergodic_convergence_rates (r_x := r_x) (r_tbx := 1)
      (r_z := r_z) (r_y := r_y) (r_ty := 1) (r_tz := 1) (Rhat_z := 2 * r_z) (Rhat_y := 2 * r_y)
      (Rhat_ty := 2) (Rhat_tz := 2) hW hObj hr_x zero_lt_one hr_z hr_y zero_lt_one zero_lt_one
      (by linarith) (by linarith) (by norm_num) (by norm_num) hsp hbz_le hby_le (by simp)
      (by simp) hsp.1.1 hsp.1.2.1 hL_pos zero_lt_one).2.1
    let uStar := mkPrimalState P 0 (constSharedCopies P 0) bzStar
    let vStar := mkDualState P byStar 0 0
    have huStar_mem : uStar ∈ algPrimalSet P := by
      rw [mem_algPrimalSet_iff]
      simp only [uStar, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two]
      exact hsp.1
    have halg_sp :
        IsSaddlePointOn (algPrimalSet P) (algDualSet P) (distSaddlePhi P W) uStar vStar := by
      have h := isSaddlePointOn_algSet_iff_isDistSaddlePoint (P := P) (W := W)
        (u := uStar) (v := vStar)
      simp only [uStar, vStar, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two,
        mkDualState_zero, mkDualState_one, mkDualState_two] at h
      exact (h.mpr hsp).2.2
    have halg := halg_sp uStar huStar_mem avg_v (ballAlgDualSet_subset_algDualSet _ _ _ _ havg_mem)
    have hval : distSaddlePhi P W uStar vStar = primalObj P 0 0 := by
      rw [distSaddlePhi_def]
      simpa only [uStar, vStar, mkPrimalState_zero, mkPrimalState_one, mkPrimalState_two,
        mkDualState_zero, mkDualState_one, mkDualState_two, constSharedCopies_apply] using
        distLagrangian_eq_primalObj_of_isDistSaddlePoint hW hsp
    exact hval ▸ halg
  refine ⟨G, W, P, gX, gTx, L, 0, 0, bzStar, byStar, 0, 0, hG, hW, hObj, hsp, hres0_ne,
    hr_x, hr_z, hr_y, hbz_le, hby_le, hL_pos, hphi_gt, ?_, hrep_le,
    by simpa [r_x, r_z, r_y, L_ζ] using hrates.1⟩
  have hobj_eq : distSaddlePhi P W avg_u 0 = distPrimalObj P (avg_u 0) (avg_u 1) :=
    distSaddlePhi_zero_dual P W avg_u
  rw [hobj_eq]
  linarith

end Section7LzetaAndZ0

end Papers.arxiv_2203_16686

