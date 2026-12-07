module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v2), https://arxiv.org/abs/2211.10605v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10605.PointTargetDual

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# Point-Target Strong Duality, Proposition 2, Remark 1, and Footnote 11

This module formalizes Section IV-C of Yilong Chen, Haocheng Hua, Jie Xu, and Derrick Wing Kwan Ng,
*"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing, Communication, and
Powering"* (`arXiv:2211.10605v2`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* **Section IV-C (Slater strong duality, Footnote 11)**:
  `Papers.arxiv_2211_10605.IsSchurFeasibleP1`, `isSchurFeasibleP1_of_isFeasibleP1`,
  `isFeasibleP1_of_strict_slater_combo`, `slater_strong_duality_P1`, `prop2_optimalP1_iff`,
  `remark1_posDef_dualD_collapse`, `footnote11_kernel_and_span_decomposition`.
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Matrix and Hermitian Helpers -/

private lemma conj_fromCols_eq_fromRows {m r d : ℕ}
    (Q₁ : Matrix (Fin m) (Fin r) ℂ) (Q₀ : Matrix (Fin m) (Fin d) ℂ) :
    (Matrix.fromCols Q₁ Q₀)ᴴ = Matrix.fromRows Q₁ᴴ Q₀ᴴ := by
  have h := congrArg Matrix.conjTranspose
    (Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose Q₁ᴴ Q₀ᴴ)
  simpa [Matrix.conjTranspose_conjTranspose] using h.symm


private lemma posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℂ} (hS : S.PosSemidef) {x : Fin n → ℂ}
    (h0 : RCLike.re (star x ⬝ᵥ (S *ᵥ x)) = 0) : S *ᵥ x = 0 := by
  open scoped MatrixOrder in
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hS.nonneg
  have hdot : star (X *ᵥ x) ⬝ᵥ (X *ᵥ x) = star x ⬝ᵥ ((star X * X) *ᵥ x) := by
    rw [show star X = Xᴴ from rfl, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec]
  have him : (star (X *ᵥ x) ⬝ᵥ (X *ᵥ x)).im = 0 :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (X *ᵥ x))).2.symm
  have hXx : X *ᵥ x = 0 := dotProduct_star_self_eq_zero.mp (Complex.ext (by rwa [hdot]) him)
  rw [show star X = Xᴴ from rfl, ← Matrix.mulVec_mulVec, hXx, Matrix.mulVec_zero]


private lemma fromRows_mul_matrix_mul_fromCols {m r d p q : ℕ}
    (A₁ : Matrix (Fin r) (Fin m) ℂ) (A₂ : Matrix (Fin d) (Fin m) ℂ)
    (W : Matrix (Fin m) (Fin m) ℂ) (B₁ : Matrix (Fin m) (Fin p) ℂ)
    (B₂ : Matrix (Fin m) (Fin q) ℂ) :
    Matrix.fromRows A₁ A₂ * W * Matrix.fromCols B₁ B₂ =
      Matrix.fromBlocks (A₁ * W * B₁) (A₁ * W * B₂) (A₂ * W * B₁) (A₂ * W * B₂) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]

private lemma conj_fromCols_fromBlocks_Q1 {M r d : ℕ}
    {Q₁ : Matrix (Fin M) (Fin r) ℂ} {Q₀ : Matrix (Fin M) (Fin d) ℂ}
    (h₁₁ : Q₁ᴴ * Q₁ = 1) (h₁₀ : Q₁ᴴ * Q₀ = 0) (h₀₁ : Q₀ᴴ * Q₁ = 0)
    (S₁₁ : Matrix (Fin r) (Fin r) ℂ) (C : Matrix (Fin r) (Fin d) ℂ)
    (D₂₁ : Matrix (Fin d) (Fin r) ℂ) (S₀₀ : Matrix (Fin d) (Fin d) ℂ) :
    Q₁ᴴ * (Matrix.fromCols Q₁ Q₀ * Matrix.fromBlocks S₁₁ C D₂₁ S₀₀ *
      (Matrix.fromCols Q₁ Q₀)ᴴ) * Q₁ = S₁₁ := by
  have hL1 : Q₁ᴴ * (Q₁ * S₁₁ * Q₁ᴴ) * Q₁ = S₁₁ := by
    simp only [← Matrix.mul_assoc, h₁₁, Matrix.one_mul]; rw [Matrix.mul_assoc, h₁₁, Matrix.mul_one]
  have hL2 : Q₁ᴴ * (Q₁ * C * Q₀ᴴ) * Q₁ = 0 := by
    simp only [Matrix.mul_assoc, h₀₁, Matrix.mul_zero]
  have hL3 : Q₁ᴴ * (Q₀ * D₂₁ * Q₁ᴴ) * Q₁ = 0 := by
    simp only [← Matrix.mul_assoc, h₁₀, Matrix.zero_mul]
  have hL4 : Q₁ᴴ * (Q₀ * S₀₀ * Q₀ᴴ) * Q₁ = 0 := by
    simp only [← Matrix.mul_assoc, h₁₀, Matrix.zero_mul]
  rw [fromCols_mul_fromBlocks_mul_conjTranspose]
  simp only [Matrix.mul_add, Matrix.add_mul, hL1, hL2, hL3, hL4, add_zero]


/-! ### Section IV-C: Slater Strong Duality, Proposition 2, Remark 1, and Footnote 11 -/

/-- Schur-complement convex feasibility predicate for problem $(\mathrm{P}1)$ (eq. (12)). -/
def IsSchurFeasibleP1 {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P ∧
    (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).PosSemidef
theorem isSchurFeasibleP1_def {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S = (S.PosSemidef ∧
      Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P ∧
      (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).PosSemidef) := by rfl
@[simp, grind =]
theorem isSchurFeasibleP1_iff {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S ↔ S.PosSemidef ∧
      Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P ∧
      (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S).PosSemidef := by exact Iff.rfl

/-- Any feasible matrix for $(\mathrm{P}1)$ satisfies `IsSchurFeasibleP1`. -/
theorem isSchurFeasibleP1_of_isFeasibleP1 {M N_S N_EH : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hFeas : IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S)
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) :
    IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S :=
  ⟨hFeas.1, hFeas.2.1, hFeas.2.2.2.2,
    posSemidef_pointCRBSchurMatrix_of_isFeasibleP1 hFeas hσ hα hL hΓ⟩

/-- Any strict interior convex combination `(1 - t) • S + t • S₀` with a Slater point `S₀`
satisfies the strict-denominator feasibility predicate `IsFeasibleP1`. -/
theorem isFeasibleP1_of_strict_slater_combo {M N_S N_EH : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P : ℝ} {S S₀ : Matrix (Fin M) (Fin M) ℂ} {t : ℝ}
    (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hS : IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S)
    (hS₀_pd : S₀.PosDef) (hEH₀ : Γ_EH < harvestedEnergy H_EH S₀) (hTr₀ : RCLike.re S₀.trace < P)
    (hSchur₀ : (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S₀).PosDef)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P ((1 - t) • S + t • S₀) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hPSD := (hS.1.smul h1t).add (hS₀_pd.posSemidef.smul ht0.le)
  have hEH : Γ_EH ≤ harvestedEnergy H_EH ((1 - t) • S + t • S₀) := by
    have hS_eh := hS.2.1; rw [harvestedEnergy_def] at hS_eh hEH₀ ⊢
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_smul, map_add, RCLike.smul_re]; nlinarith
  have hTr : RCLike.re ((1 - t) • S + t • S₀).trace ≤ P := by
    simp only [Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
    nlinarith [hS.2.2.1, hTr₀]
  have hSchur_pd : (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S)
      ((1 - t) • S + t • S₀)).PosDef := by
    rw [isAffine_pointCRBSchurMatrix A Adot _ (sub_add_cancel 1 t), add_comm]
    exact (hSchur₀.smul ht0).add_posSemidef (hS.2.2.2.smul h1t)
  obtain ⟨hDen, hCRB⟩ := (posSemidef_pointCRBSchurMatrix_iff hσ hα hL hΓ
    (crb1TraceAA_pos_of_posDef_schurMatrix hSchur_pd)).mp hSchur_pd.posSemidef
  exact ⟨hPSD, hEH, hDen, hCRB, hTr⟩

private lemma le_pointLagrangian_of_isSchurFeasibleP1 {M N_ID N_S N_EH : ℕ} {σ_ID_sq : ℝ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ} {z₂ : ℂ}
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef)
    (hEH : Γ_EH ≤ harvestedEnergy H_EH S) (hTr : RCLike.re S.trace ≤ P)
    (hSchur : (pointCRBSchurMatrix A Adot Γ_S1 S).PosSemidef)
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hZ : (dualZMatrix z₁ z₂ z₃).PosSemidef) :
    achievableRate σ_ID_sq H_ID S ≤
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S := by
  rw [pointLagrangian_eq_trace_Z _ _ _ _ _ _ _ _ _ _ _ _ _ hS.isHermitian]
  have h1 := mul_nonneg hlam (sub_nonneg.mpr hEH)
  have h2 := mul_nonneg hnu (sub_nonneg.mpr hTr)
  have h3 := re_trace_mul_nonneg_of_posSemidef hZ hSchur
  linarith

private lemma isCompact_schurFeasible_hermFrobenius {M N_S N_EH : ℕ} (σ_S_sq : ℝ) (α : ℂ) (L : ℕ)
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) :
    IsCompact {X : Matrix.HermFrobenius (Fin M) |
      IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P X.toMatrix} := by
  let K : Set (Matrix.HermFrobenius (Fin M)) :=
    {X | IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P X.toMatrix}
  have hcont_entry : ∀ i j, Continuous (fun X : Matrix.HermFrobenius (Fin M) ↦ X.toMatrix i j) :=
    fun i j ↦ (continuous_apply_apply i j).comp Matrix.HermFrobenius.continuous_toMatrix
  have hclosed : IsClosed K := by
    have hK_eq : K = (ProperCone.hermPsdCone (Fin M) : Set (Matrix.HermFrobenius (Fin M))) ∩
        {X | Γ_EH ≤ harvestedEnergy H_EH X.toMatrix} ∩ {X | RCLike.re X.toMatrix.trace ≤ P} ∩
        {X | (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) X.toMatrix).PosSemidef} := by
      ext X
      simp only [K, Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
        ProperCone.mem_hermPsdCone_iff, isSchurFeasibleP1_iff]
      exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
    rw [hK_eq]
    refine (((ProperCone.hermPsdCone (Fin M)).isClosed.inter ?_).inter ?_).inter ?_
    · refine isClosed_le continuous_const ?_
      simp only [harvestedEnergy_def, Matrix.trace, Matrix.diag, Matrix.mul_apply]; fun_prop
    · refine isClosed_le ?_ continuous_const; simp only [Matrix.trace, Matrix.diag]; fun_prop
    · refine isClosed_setOfPred_posSemidef.preimage (continuous_matrix fun i j ↦ ?_)
      fin_cases i <;> fin_cases j <;>
        simp only [pointCRBSchurMatrix_apply, Matrix.of_apply, crb1TraceAdotAdot_def,
          crb1TraceAdotA_def, crb1TraceAA_def] <;> fun_prop
  have hbounded : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max P 0, fun X hX ↦ ?_⟩
    have hnorm_sq : ‖X‖ ^ 2 ≤ (max P 0) ^ 2 := by
      rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq]
      have hentry : ∀ i j : Fin M, Complex.normSq (X.toMatrix i j) ≤
          RCLike.re (X.toMatrix i i) * RCLike.re (X.toMatrix j j) := fun i j ↦ by
        let f : Fin 2 → Fin M := ![i, j]; have hsub := hX.1.submatrix f
        have him : ∀ k : Fin M, (X.toMatrix k k).im = 0 := fun k ↦
          (Complex.le_def.mp (hX.1.diag_nonneg (i := k))).2.symm
        have heq : X.toMatrix.submatrix f f = hermitianTwoByTwo
            (RCLike.re (X.toMatrix i i)) (RCLike.re (X.toMatrix j j)) (X.toMatrix i j) := by
          ext a b; fin_cases a <;> fin_cases b
          · simp [f, hermitianTwoByTwo_apply, Complex.ext_iff, him i]
          · simp [f, hermitianTwoByTwo_apply]
          · have hsym := congrFun (congrFun hX.1.isHermitian.eq j) i
            simp only [Matrix.conjTranspose_apply] at hsym; simp [f, hermitianTwoByTwo_apply, hsym]
          · simp [f, hermitianTwoByTwo_apply, Complex.ext_iff, him j]
        rw [heq, posSemidef_hermitianTwoByTwo_iff] at hsub
        simpa only [Complex.normSq_eq_norm_sq] using hsub.2.2
      have hsum_le : ∑ i : Fin M, ∑ j : Fin M, Complex.normSq (X.toMatrix i j) ≤
          (RCLike.re X.toMatrix.trace) ^ 2 := by
        calc ∑ i : Fin M, ∑ j : Fin M, Complex.normSq (X.toMatrix i j)
            ≤ ∑ i : Fin M, ∑ j : Fin M, RCLike.re (X.toMatrix i i) * RCLike.re (X.toMatrix j j) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
          _ = (RCLike.re X.toMatrix.trace) ^ 2 := by
              simp only [Matrix.trace, Matrix.diag, map_sum, sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      have htr_nonneg : 0 ≤ RCLike.re X.toMatrix.trace := (RCLike.nonneg_iff.mp hX.1.trace_nonneg).1
      have htr_le : RCLike.re X.toMatrix.trace ≤ max P 0 := hX.2.2.1.trans (le_max_left P 0)
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg X) (le_max_right P 0)).mp hnorm_sq
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbounded

/-- **Slater strong duality for $(\mathrm{P}1)$**: under Slater's strict feasibility condition,
the optimal value `p_star` of $(\mathrm{P}1)$ is achieved by a Schur-feasible matrix and equals
the Lagrangian dual minimum attained at dual multipliers $(\lambda^*, \nu^*, \boldsymbol{Z}^*)$. -/
theorem slater_strong_duality_P1 {M N_ID N_S N_EH : ℕ} {σ_S_sq σ_ID_sq : ℝ} {α : ℂ} {L : ℕ}
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) {S₀ : Matrix (Fin M) (Fin M) ℂ}
    (hσ_ID : 0 < σ_ID_sq) (hσ_S : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hS₀_pd : S₀.PosDef) (hEH₀ : Γ_EH < harvestedEnergy H_EH S₀) (hTr₀ : RCLike.re S₀.trace < P)
    (hSchur₀ : (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) S₀).PosDef) :
    let p_star := sSup ((achievableRate σ_ID_sq H_ID) ''
      {S : Matrix (Fin M) (Fin M) ℂ | IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S})
    (∃ S_hat : Matrix (Fin M) (Fin M) ℂ,
      IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S_hat ∧
      achievableRate σ_ID_sq H_ID S_hat = p_star ∧
      (∀ S, IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S →
        achievableRate σ_ID_sq H_ID S ≤ p_star) ∧
      (∀ S, IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S →
        achievableRate σ_ID_sq H_ID S ≤ p_star)) ∧
    ∃ (lam_star nu_star z₁_star z₃_star : ℝ) (z₂_star : ℂ),
      0 ≤ lam_star ∧ 0 ≤ nu_star ∧ (dualZMatrix z₁_star z₂_star z₃_star).PosSemidef ∧
      (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
        pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
          lam_star nu_star z₁_star z₃_star z₂_star S ≤ p_star) ∧
      (pointDualD M N_S N_EH A Adot H_EH lam_star nu_star z₁_star z₃_star z₂_star).PosSemidef ∧
      LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range
        (pointDualD M N_S N_EH A Adot H_EH lam_star nu_star z₁_star z₃_star z₂_star).mulVecLin ∧
      pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
        lam_star nu_star z₁_star z₃_star z₂_star = p_star := by
  intro p_star
  let K : Set (Matrix.HermFrobenius (Fin M)) :=
    {X | IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P X.toMatrix}
  let X₀ := Matrix.HermFrobenius.ofIsHermitian S₀ hS₀_pd.isHermitian
  have hS₀_schur : IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S₀ :=
    ⟨hS₀_pd.posSemidef, hEH₀.le, hTr₀.le, hSchur₀.posSemidef⟩
  have hcont_rate : ContinuousOn (fun X : Matrix.HermFrobenius (Fin M) ↦
      achievableRate σ_ID_sq H_ID X.toMatrix) K :=
    (continuousOn_achievableRate hσ_ID H_ID).comp
      Matrix.HermFrobenius.continuous_toMatrix.continuousOn (fun _ hX ↦ hX.1)
  obtain ⟨X_hat, hX_hat_mem, hX_hat_max⟩ :=
    (isCompact_schurFeasible_hermFrobenius σ_S_sq α L A Adot H_EH Γ_EH Γ_S P).exists_isMaxOn
      ⟨X₀, hS₀_schur⟩ hcont_rate
  let S_hat := X_hat.toMatrix
  have hle_Shat : ∀ S, IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_hat := fun S hS ↦
    hX_hat_max (a := Matrix.HermFrobenius.ofIsHermitian S hS.1.isHermitian) hS
  have hle_feas : ∀ S, IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S →
      achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_hat := fun S hS ↦
    hle_Shat S (isSchurFeasibleP1_of_isFeasibleP1 hS hσ_S hα hL hΓ)
  have hS₀_feas : IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S₀ := by
    simpa using isFeasibleP1_of_strict_slater_combo hσ_S hα hL hΓ hS₀_schur hS₀_pd hEH₀ hTr₀ hSchur₀
      zero_lt_one le_rfl
  have hp_le : p_star ≤ achievableRate σ_ID_sq H_ID S_hat :=
    csSup_le ⟨_, ⟨S₀, hS₀_feas, rfl⟩⟩ fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hle_feas S hS
  have hp_ge : achievableRate σ_ID_sq H_ID S_hat ≤ p_star := by
    let seq : ℕ → Matrix (Fin M) (Fin M) ℂ :=
      fun n ↦ (1 - ((n : ℝ) + 1)⁻¹) • S_hat + ((n : ℝ) + 1)⁻¹ • S₀
    have hseq_feas : ∀ n : ℕ, achievableRate σ_ID_sq H_ID (seq n) ≤ p_star := fun n ↦ by
      refine le_csSup ⟨achievableRate σ_ID_sq H_ID S_hat, fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hle_feas S hS⟩
        ⟨seq n, isFeasibleP1_of_strict_slater_combo hσ_S hα hL hΓ hX_hat_mem hS₀_pd hEH₀ hTr₀
          hSchur₀ (inv_pos.mpr (by positivity)) (inv_le_one_of_one_le₀ (by linarith)), rfl⟩
    have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have htend : Filter.Tendsto seq Filter.atTop (nhds S_hat) := by
      simpa [seq] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul (tendsto_const_nhds (x := S_hat))).add
          (hinv.smul (tendsto_const_nhds (x := S₀)))
    have hwithin : Filter.Tendsto seq Filter.atTop
        (nhdsWithin S_hat {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend, Filter.Eventually.of_forall fun n ↦
        (isFeasibleP1_of_strict_slater_combo hσ_S hα hL hΓ hX_hat_mem hS₀_pd hEH₀ hTr₀ hSchur₀
          (inv_pos.mpr (by positivity)) (inv_le_one_of_one_le₀ (by linarith))).1⟩
    exact le_of_tendsto (((continuousOn_achievableRate hσ_ID H_ID).continuousWithinAt
      hX_hat_mem.1).tendsto.comp hwithin) (Filter.Eventually.of_forall hseq_feas)
  have hp_eq : achievableRate σ_ID_sq H_ID S_hat = p_star := le_antisymm hp_ge hp_le
  refine ⟨⟨S_hat, hX_hat_mem, hp_eq, fun S hS ↦ (hle_Shat S hS).trans_eq hp_eq,
    fun S hS ↦ (hle_feas S hS).trans_eq hp_eq⟩, ?_⟩
  let Ω : Set (Matrix.HermFrobenius (Fin M)) := {X | X.toMatrix.PosSemidef}
  have hΩ : Convex ℝ Ω := (ProperCone.hermPsdCone (Fin M)).convex
  let f : Matrix.HermFrobenius (Fin M) → ℝ := fun X ↦ achievableRate σ_ID_sq H_ID X.toMatrix
  have hf : ConcaveOn ℝ Ω f := ⟨hΩ, fun _ hX _ hY _ _ ha hb hab ↦
    (concaveOn_achievableRate hσ_ID H_ID).2 hX hY ha hb hab⟩
  let g : Fin 2 → Matrix.HermFrobenius (Fin M) → ℝ := fun i X ↦
    if i = 0 then Γ_EH - harvestedEnergy H_EH X.toMatrix else RCLike.re X.toMatrix.trace - P
  have hg : ∀ i, ConvexOn ℝ Ω (g i) := fun i ↦ ⟨hΩ, fun X _ Y _ a b _ _ hab ↦ by
    dsimp [g]; rw [map_add, map_smul, map_smul]; split_ifs
    · have hE : harvestedEnergy H_EH (a • X.toMatrix + b • Y.toMatrix) =
          a * harvestedEnergy H_EH X.toMatrix + b * harvestedEnergy H_EH Y.toMatrix := by
        simp only [harvestedEnergy_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
      simp only [harvestedEnergy_def, RCLike.re_to_complex] at hE
      have hG := congrArg (· * Γ_EH) hab; rw [one_mul] at hG; rw [hE]; linarith
    · have hT : RCLike.re (a • X.toMatrix + b • Y.toMatrix).trace =
          a * RCLike.re X.toMatrix.trace + b * RCLike.re Y.toMatrix.trace := by
        simp only [Matrix.trace_add, Matrix.trace_smul, map_add, RCLike.smul_re]
      simp only [RCLike.re_to_complex] at hT
      have hP := congrArg (· * P) hab; rw [one_mul] at hP; rw [hT]; linarith⟩
  let G : Matrix.HermFrobenius (Fin M) → Matrix.HermFrobenius (Fin 2) := fun X ↦
    Matrix.HermFrobenius.ofIsHermitian (pointCRBSchurMatrix A Adot (Γ_S1 σ_S_sq α L Γ_S) X.toMatrix)
      (isHermitian_pointCRBSchurMatrix _ _ _ _)
  have hG : ∀ X ∈ Ω, ∀ Y ∈ Ω, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (G (a • X + b • Y) - (a • G X + b • G Y)).toMatrix.PosSemidef := fun X _ Y _ a b _ _ hab ↦ by
    simp only [map_sub, map_add, map_smul, G, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
    rw [isAffine_pointCRBSchurMatrix A Adot _ hab, sub_self]; exact Matrix.PosSemidef.zero
  obtain ⟨y, Z, hy, hZ_psd, hLag⟩ := exists_dual_multipliers_of_slater hΩ hf hg hG (x₀ := X₀)
    hS₀_pd.posSemidef (fun i ↦ by
      simp only [g, X₀, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
      split_ifs <;> linarith [hEH₀, hTr₀])
    (by simpa [G, X₀] using hSchur₀)
    (fun X hX hgx hGX ↦ (hle_Shat X.toMatrix ⟨hX, by simpa [g] using hgx 0,
      by simpa [g] using hgx 1, hGX⟩).trans_eq hp_eq)
  let z₁_star : ℝ := (Z.toMatrix 0 0).re; let z₂_star : ℂ := Z.toMatrix 0 1
  let z₃_star : ℝ := (Z.toMatrix 1 1).re
  have hZ_eq : Z.toMatrix = dualZMatrix z₁_star z₂_star z₃_star := by
    have h00 : (Z.toMatrix 0 0).im = 0 := (Complex.le_def.mp (hZ_psd.diag_nonneg (i := 0))).2.symm
    have h11 : (Z.toMatrix 1 1).im = 0 := (Complex.le_def.mp (hZ_psd.diag_nonneg (i := 1))).2.symm
    have h10 : Z.toMatrix 1 0 = star z₂_star := by
      simpa [z₂_star, Matrix.conjTranspose_apply] using
        (congrFun (congrFun Z.isHermitian_toMatrix.eq 1) 0).symm
    ext i j; fin_cases i <;> fin_cases j <;> simp only [dualZMatrix_apply, Matrix.of_apply]
    · exact Complex.ext rfl h00
    · rfl
    · exact h10
    · exact Complex.ext rfl h11
  have hLagS : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
        (y 0) (y 1) z₁_star z₃_star z₂_star S ≤ p_star := fun S hS ↦ by
    have hL := hLag (Matrix.HermFrobenius.ofIsHermitian S hS.isHermitian) hS
    rw [pointLagrangian_eq_trace_Z _ _ _ _ _ _ _ _ _ _ _ _ _ hS.isHermitian]
    have hsum_y : ∑ i : Fin 2, y i * g i (Matrix.HermFrobenius.ofIsHermitian S hS.isHermitian) =
        y 0 * (Γ_EH - harvestedEnergy H_EH S) + y 1 * (RCLike.re S.trace - P) := by
      simp [g, Fin.sum_univ_two]
    simp only [f, G, Matrix.HermFrobenius.toMatrix_ofIsHermitian] at hL
    rw [hsum_y, hZ_eq] at hL; linarith
  obtain ⟨hD_psd, hRange⟩ := pointDualD_posSemidef_and_range_of_bddAbove H_ID A Adot H_EH Γ_EH
    (Γ_S1 σ_S_sq α L Γ_S) P (y 0) (y 1) z₁_star z₃_star z₂_star hσ_ID ⟨p_star, hLagS⟩
  have hDual_eq : pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
      (y 0) (y 1) z₁_star z₃_star z₂_star = p_star := by
    rw [pointDualFn_def]
    refine le_antisymm (csSup_le ⟨_, ⟨S_hat, hX_hat_mem.1, rfl⟩⟩ fun _ ⟨S, hS, hEq⟩ ↦
      hEq ▸ hLagS S hS) (le_csSup ⟨p_star, fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hLagS S hS⟩
        ⟨S_hat, hX_hat_mem.1, by
          have h1 := le_pointLagrangian_of_isSchurFeasibleP1 (σ_ID_sq := σ_ID_sq) (H_ID := H_ID)
            hX_hat_mem.1 hX_hat_mem.2.1 hX_hat_mem.2.2.1 hX_hat_mem.2.2.2 (hy 0) (hy 1)
            (hZ_eq ▸ hZ_psd)
          linarith [h1, hp_eq, hLagS S_hat hX_hat_mem.1]⟩)
  exact ⟨y 0, y 1, z₁_star, z₃_star, z₂_star, hy 0, hy 1, hZ_eq ▸ hZ_psd, hLagS, hD_psd, hRange,
    hDual_eq⟩

/-- **Proposition 2 (`\label{prop2}`, eqs. (23)–(24))**: given strong-duality multipliers
$(\lambda^*, \nu^*, \boldsymbol{Z}^*)$, any $(C, S_{00})$ making the partitioned matrix
feasible for $(\mathrm{P}1)$ is optimal; conversely, any optimal $\boldsymbol{S}_{\mathrm{opt}}$
achieving $p^*$ has $\boldsymbol{Q}_1^H \boldsymbol{S}_{\mathrm{opt}} \boldsymbol{Q}_1 =
\boldsymbol{S}_{11}^*$. -/
theorem prop2_optimalP1_iff {M N_ID N_S N_EH r_p d_p r_tilde d₀ : ℕ}
    {σ_S_sq σ_ID_sq : ℝ} {α : ℂ} {L : ℕ} {H_ID : Matrix (Fin N_ID) (Fin M) ℂ}
    {A Adot : Matrix (Fin N_S) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Γ_EH Γ_S P p_star lam_star nu_star z₁_star z₃_star : ℝ} {z₂_star : ℂ}
    {Q₁ : Matrix (Fin M) (Fin r_p) ℂ} {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} {σ_p : Fin r_p → ℝ}
    {U_p : Matrix (Fin N_ID) (Fin r_tilde) ℂ} {V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ}
    {V_p0 : Matrix (Fin r_p) (Fin d₀) ℂ} {lam_p : Fin r_tilde → ℝ}
    (hσ_ID : 0 < σ_ID_sq) (hσ_S : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hlam : 0 ≤ lam_star) (hnu : 0 ≤ nu_star)
    (hZ : (dualZMatrix z₁_star z₂_star z₃_star).PosSemidef)
    (hStrong : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
        lam_star nu_star z₁_star z₃_star z₂_star S ≤ p_star)
    (hShat : ∃ S_hat : Matrix (Fin M) (Fin M) ℂ,
      IsSchurFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S_hat ∧
      achievableRate σ_ID_sq H_ID S_hat = p_star)
    (hUB : ∀ S' : Matrix (Fin M) (Fin M) ℂ,
      IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S' →
        achievableRate σ_ID_sq H_ID S' ≤ p_star)
    (hD_psd :
      (pointDualD M N_S N_EH A Adot H_EH lam_star nu_star z₁_star z₃_star z₂_star).PosSemidef)
    (hRange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range
      (pointDualD M N_S N_EH A Adot H_EH lam_star nu_star z₁_star z₃_star z₂_star).mulVecLin)
    (hσ_pos : ∀ i, 0 < σ_p i) (hQ₁₁ : Q₁ᴴ * Q₁ = 1) (hQ₀₀ : Q₀ᴴ * Q₀ = 1)
    (hQ₁₀ : Q₁ᴴ * Q₀ = 0) (hQ₀₁ : Q₀ᴴ * Q₁ = 0) (hQsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hD_eq : pointDualD M N_S N_EH A Adot H_EH lam_star nu_star z₁_star z₃_star z₂_star =
      Q₁ * Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * Q₁ᴴ)
    (hDQ₀ : pointDualD M N_S N_EH A Adot H_EH lam_star nu_star z₁_star z₃_star z₂_star * Q₀ = 0)
    (hlam_pos : ∀ k, 0 < lam_p k) (hUU : U_pᴴ * U_p = 1) (hVV : V_pᴴ * V_p = 1)
    (hV₀₀ : V_p0ᴴ * V_p0 = 1) (hVV₀ : V_pᴴ * V_p0 = 0) (hV₀V : V_p0ᴴ * V_p = 0)
    (hVsum : V_p * V_pᴴ + V_p0 * V_p0ᴴ = 1)
    (hB_eq : H_ID * Q₁ * Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) =
      U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) :
    let S₁₁_star := prop1S11 σ_ID_sq σ_p V_p lam_p
    (∀ (C : Matrix (Fin r_p) (Fin d_p) ℂ) (S₀₀ : Matrix (Fin d_p) (Fin d_p) ℂ),
      let S := Matrix.fromCols Q₁ Q₀ * Matrix.fromBlocks S₁₁_star C Cᴴ S₀₀ *
        (Matrix.fromCols Q₁ Q₀)ᴴ
      IsFeasibleP1 σ_S_sq α L A Adot H_EH Γ_EH Γ_S P S →
        IsOptimalP1 σ_S_sq σ_ID_sq α L A Adot H_ID H_EH Γ_EH Γ_S P S) ∧
    (∀ S_opt : Matrix (Fin M) (Fin M) ℂ,
      IsOptimalP1 σ_S_sq σ_ID_sq α L A Adot H_ID H_EH Γ_EH Γ_S P S_opt →
      achievableRate σ_ID_sq H_ID S_opt = p_star →
      Q₁ᴴ * S_opt * Q₁ = S₁₁_star ∧
      S_opt = Matrix.fromCols Q₁ Q₀ *
        Matrix.fromBlocks S₁₁_star (Q₁ᴴ * S_opt * Q₀) (Q₁ᴴ * S_opt * Q₀)ᴴ (Q₀ᴴ * S_opt * Q₀) *
        (Matrix.fromCols Q₁ Q₀)ᴴ) := by
  intro S₁₁_star
  rcases prop1_pointLagrangian_opt_and_unique (Γ_EH := Γ_EH) (Γ_S1 := Γ_S1 σ_S_sq α L Γ_S)
    (P := P) hσ_ID hD_psd hRange hσ_pos hQ₁₁ hQsum hD_eq hDQ₀ hlam_pos hUU hVV hV₀₀ hVV₀ hV₀V
    hVsum hB_eq with ⟨hS_base_psd, _, hMax, hEq_iff, _⟩
  rcases hShat with ⟨S_hat, hS_hat_schur, hS_hat_rate⟩
  have hS_hat_lag : pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
      lam_star nu_star z₁_star z₃_star z₂_star S_hat = p_star := by
    have h1 := le_pointLagrangian_of_isSchurFeasibleP1 (σ_ID_sq := σ_ID_sq) (H_ID := H_ID)
      hS_hat_schur.1 hS_hat_schur.2.1 hS_hat_schur.2.2.1 hS_hat_schur.2.2.2 hlam hnu hZ
    linarith [hStrong S_hat hS_hat_schur.1]
  have hBase_lag : pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
      lam_star nu_star z₁_star z₃_star z₂_star (Q₁ * S₁₁_star * Q₁ᴴ) = p_star :=
    le_antisymm (hStrong _ hS_base_psd) (hS_hat_lag ▸ hMax S_hat hS_hat_schur.1)
  have hS_hat_proj : Q₁ᴴ * S_hat * Q₁ = S₁₁_star :=
    (hEq_iff S_hat hS_hat_schur.1).mp (hS_hat_lag.trans hBase_lag.symm)
  refine ⟨?_, ?_⟩
  · intro C S₀₀ S hFeas
    refine ⟨hFeas, fun S' hFeas' ↦ ?_⟩
    have hproj : Q₁ᴴ * S * Q₁ = S₁₁_star :=
      conj_fromCols_fromBlocks_Q1 hQ₁₁ hQ₁₀ hQ₀₁ S₁₁_star C Cᴴ S₀₀
    have hHS_eq : H_ID * S * H_IDᴴ = H_ID * S_hat * H_IDᴴ := by
      rw [(appendixA_block_reduction hD_psd hQsum hD_eq hDQ₀ hRange S).1,
        (appendixA_block_reduction hD_psd hQsum hD_eq hDQ₀ hRange S_hat).1, hproj, hS_hat_proj]
    have hrate_eq : achievableRate σ_ID_sq H_ID S = p_star := by
      rw [← hS_hat_rate, achievableRate_def, achievableRate_def, hHS_eq]
    exact (hUB S' hFeas').trans_eq hrate_eq.symm
  · intro S_opt hOpt hRate
    have hLag_opt : pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH (Γ_S1 σ_S_sq α L Γ_S) P
        lam_star nu_star z₁_star z₃_star z₂_star S_opt = p_star := by
      have h1 := le_pointLagrangian_of_isFeasibleP1 (σ_ID_sq := σ_ID_sq) (H_ID := H_ID)
        hOpt.1 hσ_S hα hL hΓ hlam hnu hZ
      linarith [hStrong S_opt hOpt.1.1]
    have hproj : Q₁ᴴ * S_opt * Q₁ = S₁₁_star :=
      (hEq_iff S_opt hOpt.1.1).mp (hLag_opt.trans hBase_lag.symm)
    refine ⟨hproj, ?_⟩
    let Q_full := Matrix.fromCols Q₁ Q₀
    have hQ_unit := fromCols_conjTranspose_mul_self hQ₁₁ hQ₀₀ hQ₁₀ hQ₀₁ hQsum
    have hblocks : Q_fullᴴ * S_opt * Q_full =
        Matrix.fromBlocks S₁₁_star (Q₁ᴴ * S_opt * Q₀) (Q₁ᴴ * S_opt * Q₀)ᴴ (Q₀ᴴ * S_opt * Q₀) := by
      rw [conj_fromCols_eq_fromRows, fromRows_mul_matrix_mul_fromCols, hproj]; congr 1
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hOpt.1.1.isHermitian.eq,
        Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    calc S_opt = (Q_full * Q_fullᴴ) * S_opt * (Q_full * Q_fullᴴ) := by
          rw [hQ_unit.2, Matrix.one_mul, Matrix.mul_one]
      _ = Q_full * (Q_fullᴴ * S_opt * Q_full) * Q_fullᴴ := by simp only [Matrix.mul_assoc]
      _ = Q_full * Matrix.fromBlocks S₁₁_star (Q₁ᴴ * S_opt * Q₀) (Q₁ᴴ * S_opt * Q₀)ᴴ
            (Q₀ᴴ * S_opt * Q₀) * Q_fullᴴ := by rw [hblocks]

/-- **Remark 1**: when $\boldsymbol{D}^* \succ \boldsymbol{0}$, $\boldsymbol{Q}_0
= \boldsymbol{0}$ and any optimal matrix collapses to $\boldsymbol{Q}_1 \boldsymbol{S}_{11}^*
\boldsymbol{Q}_1^H$. -/
theorem remark1_posDef_dualD_collapse {M r_p d_p : ℕ} {D S_opt : Matrix (Fin M) (Fin M) ℂ}
    {Q₁ : Matrix (Fin M) (Fin r_p) ℂ} {Q₀ : Matrix (Fin M) (Fin d_p) ℂ}
    {S₁₁_star : Matrix (Fin r_p) (Fin r_p) ℂ}
    (hD_pd : D.PosDef) (hDQ₀ : D * Q₀ = 0) (hQsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hproj : Q₁ᴴ * S_opt * Q₁ = S₁₁_star) :
    Q₀ = 0 ∧ Q₁ * Q₁ᴴ = 1 ∧ S_opt = Q₁ * S₁₁_star * Q₁ᴴ := by
  have hQ₀ : Q₀ = 0 := by
    ext r k
    have hcol : D *ᵥ Q₀.col k = 0 := by ext i; exact congrFun (congrFun hDQ₀ i) k
    by_contra hne
    have hpos := hD_pd.re_dotProduct_pos (fun h0 : Q₀.col k = 0 ↦ hne (congrFun h0 r))
    rw [hcol, dotProduct_zero, map_zero] at hpos; exact lt_irrefl 0 hpos
  have hQ₁ : Q₁ * Q₁ᴴ = 1 := by simpa [hQ₀] using hQsum
  refine ⟨hQ₀, hQ₁, ?_⟩
  calc S_opt = (Q₁ * Q₁ᴴ) * S_opt * (Q₁ * Q₁ᴴ) := by rw [hQ₁, Matrix.one_mul, Matrix.mul_one]
    _ = Q₁ * (Q₁ᴴ * S_opt * Q₁) * Q₁ᴴ := by simp only [Matrix.mul_assoc]
    _ = Q₁ * S₁₁_star * Q₁ᴴ := by rw [hproj]

/-- **Footnote 11**: when $\nu^* > 0$, any vector orthogonal to $\boldsymbol{a}_t^\dag$,
$\boldsymbol{\dot{a}}_t^\dag$, and the rows of $\boldsymbol{H}_{\mathrm{ID}},
\boldsymbol{H}_{\mathrm{EH}}$ lies in $\ker(\boldsymbol{S}_{\mathrm{opt}})$, so
$\boldsymbol{S}_{\mathrm{opt}} = \boldsymbol{F}\boldsymbol{\Xi}\boldsymbol{F}^H$ for a
semi-unitary matrix $\boldsymbol{F}$ whose columns form an orthonormal basis of
$\mathrm{span}\{\boldsymbol{a}_t^\dag, \boldsymbol{\dot{a}}_t^\dag,
\mathrm{cols}(\boldsymbol{H}_{\mathrm{ID}}^H), \mathrm{cols}(\boldsymbol{H}_{\mathrm{EH}}^H)\}$
and $\boldsymbol{\Xi} \succeq \boldsymbol{0}$. -/
theorem footnote11_kernel_and_span_decomposition {M N_ID N_S N_EH r_p d_p r_tilde : ℕ}
    {σ_ID_sq θ lam_star nu_star z₁_star z₃_star : ℝ} {z₂_star : ℂ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {Q₁ : Matrix (Fin M) (Fin r_p) ℂ} {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} {σ_p : Fin r_p → ℝ}
    {U_p : Matrix (Fin N_ID) (Fin r_tilde) ℂ} {V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ}
    {lam_p : Fin r_tilde → ℝ} {S_opt : Matrix (Fin M) (Fin M) ℂ}
    (hnu : 0 < nu_star) (hS_psd : S_opt.PosSemidef) (hQsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hD_eq : pointDualD M N_S N_EH (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) H_EH lam_star nu_star z₁_star z₃_star z₂_star =
      Q₁ * Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * Q₁ᴴ)
    (hQ₀D : Q₀ᴴ * pointDualD M N_S N_EH (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) H_EH lam_star nu_star z₁_star z₃_star z₂_star = 0)
    (hQ₁₁ : Q₁ᴴ * Q₁ = 1) (hσ_pos : ∀ i, 0 < σ_p i) (hlam_pos : ∀ k, 0 < lam_p k)
    (hUU : U_pᴴ * U_p = 1)
    (hB_eq : H_ID * Q₁ * Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) =
      U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ)
    (hproj : Q₁ᴴ * S_opt * Q₁ = prop1S11 σ_ID_sq σ_p V_p lam_p) :
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin M)) := Submodule.span ℂ
      ({WithLp.toLp 2 (star (ulaSteeringVec M θ)),
        WithLp.toLp 2 (star (ulaSteeringDerivVec M θ))} ∪
       Set.range (fun i : Fin N_ID ↦ WithLp.toLp 2 (H_IDᴴ.col i)) ∪
       Set.range (fun i : Fin N_EH ↦ WithLp.toLp 2 (H_EHᴴ.col i)))
    (∀ x : Fin M → ℂ, H_ID *ᵥ x = 0 → H_EH *ᵥ x = 0 →
      ulaSteeringVec M θ ⬝ᵥ x = 0 → ulaSteeringDerivVec M θ ⬝ᵥ x = 0 → S_opt *ᵥ x = 0) ∧
    ∃ (k : ℕ) (F : Matrix (Fin M) (Fin k) ℂ) (Ξ : Matrix (Fin k) (Fin k) ℂ),
      Fᴴ * F = 1 ∧ Ξ.PosSemidef ∧ S_opt = F * Ξ * Fᴴ ∧
      (∀ colIdx : Fin k, WithLp.toLp 2 (F.col colIdx) ∈ W) ∧
      Orthonormal ℂ (fun colIdx : Fin k ↦ WithLp.toLp 2 (F.col colIdx)) ∧
      Submodule.span ℂ (Set.range (fun colIdx : Fin k ↦ WithLp.toLp 2 (F.col colIdx))) = W := by
  intro W
  let D := pointDualD M N_S N_EH (pointTargetSteeringMatrix M N_S θ)
    (pointTargetDerivMatrix M N_S θ) H_EH lam_star nu_star z₁_star z₃_star z₂_star
  have hker : ∀ x : Fin M → ℂ, H_ID *ᵥ x = 0 → H_EH *ᵥ x = 0 →
      ulaSteeringVec M θ ⬝ᵥ x = 0 → ulaSteeringDerivVec M θ ⬝ᵥ x = 0 → S_opt *ᵥ x = 0 := by
    intro x hxID hxEH hxA hxAdot
    have hDx : D *ᵥ x = (nu_star : ℂ) • x := by
      dsimp [D]; rw [pointDualD_ula]
      have hvmv : ∀ u v : Fin M → ℂ, v ⬝ᵥ x = 0 → Matrix.vecMulVec u v *ᵥ x = 0 := by
        intro u v hv; ext i
        rw [dotProduct] at hv
        simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, mul_assoc, ← Finset.mul_sum, hv,
          mul_zero, Pi.zero_apply]
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.add_mulVec,
        ← Matrix.mulVec_mulVec, hxEH, Matrix.mulVec_zero, hvmv _ _ hxA, hvmv _ _ hxAdot,
        smul_zero, add_zero, sub_zero]; rfl
    have hQ₀x : Q₀ᴴ *ᵥ x = 0 := by
      have h0 : Q₀ᴴ *ᵥ ((nu_star : ℂ) • x) = 0 := by
        rw [← hDx, Matrix.mulVec_mulVec]; dsimp [D]; rw [hQ₀D, Matrix.zero_mulVec]
      rw [Matrix.mulVec_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hnu.ne')
    let y : Fin r_p → ℂ := Q₁ᴴ *ᵥ x
    have hx_eq : x = Q₁ *ᵥ y := by
      calc x = (Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ) *ᵥ x := by rw [hQsum, Matrix.one_mulVec]
        _ = Q₁ *ᵥ y + Q₀ *ᵥ (Q₀ᴴ *ᵥ x) := by simp [Matrix.add_mulVec, Matrix.mulVec_mulVec, y]
        _ = Q₁ *ᵥ y := by rw [hQ₀x, Matrix.mulVec_zero, add_zero]
    have hsig_y : ∀ i : Fin r_p, (σ_p i : ℂ) * y i = (nu_star : ℂ) * y i := fun i ↦ by
      have h1 : Q₁ᴴ *ᵥ (D *ᵥ x) = Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) *ᵥ y := by
        calc Q₁ᴴ *ᵥ (D *ᵥ x) = (Q₁ᴴ * (Q₁ * Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * Q₁ᴴ)) *ᵥ x := by
              dsimp [D]; rw [hD_eq, Matrix.mulVec_mulVec]
          _ = ((Q₁ᴴ * Q₁) * Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * Q₁ᴴ) *ᵥ x := by
              simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) *ᵥ y := by
              rw [hQ₁₁, Matrix.one_mul, ← Matrix.mulVec_mulVec]
      have h2 : Q₁ᴴ *ᵥ (D *ᵥ x) = (nu_star : ℂ) • y := by rw [hDx, Matrix.mulVec_smul]
      simpa [Matrix.mulVec_diagonal] using congrFun (h1.symm.trans h2) i
    let S_inv := Matrix.diagonal (fun i : Fin r_p ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ))
    let z : Fin r_p → ℂ := ((Real.sqrt nu_star : ℝ) : ℂ) • y
    have hSinv_z : S_inv *ᵥ z = y := by
      ext i; simp only [S_inv, z, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hyi : y i = 0
      · simp [hyi]
      · have hσi : nu_star = σ_p i :=
          (Complex.ofReal_inj.mp (mul_right_cancel₀ hyi (hsig_y i))).symm
        rw [hσi, ← mul_assoc, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (Real.sqrt_pos.mpr (hσ_pos i)).ne', Complex.ofReal_one, one_mul]
    have hSinv_y : S_inv *ᵥ y = (((Real.sqrt nu_star)⁻¹ : ℝ) : ℂ) • y := by
      ext i; simp only [S_inv, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hyi : y i = 0
      · simp [hyi]
      · rw [Complex.ofReal_inj.mp (mul_right_cancel₀ hyi (hsig_y i))]
    have hVpy : V_pᴴ *ᵥ y = 0 := by
      have h0 : (U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) *ᵥ z = 0 := by
        rw [← hB_eq]; change ((H_ID * Q₁) * S_inv) *ᵥ z = 0
        rw [← Matrix.mulVec_mulVec, hSinv_z, ← Matrix.mulVec_mulVec, ← hx_eq, hxID]
      have h1 : (Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) *ᵥ z = 0 := by
        calc (Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) *ᵥ z
            = (U_pᴴ * (U_p * (Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ))) *ᵥ z := by
              rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
          _ = U_pᴴ *ᵥ ((U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) *ᵥ z) := by
              rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hVz : V_pᴴ *ᵥ z = 0 := by
        ext k; have hk := congrFun h1 k
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hk
        exact (mul_eq_zero.mp hk).resolve_left (Complex.ofReal_ne_zero.mpr (hlam_pos k).ne')
      rw [Matrix.mulVec_smul] at hVz
      exact (smul_eq_zero.mp hVz).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hnu).ne')
    have hquad0 : star x ⬝ᵥ (S_opt *ᵥ x) = 0 := by
      calc star x ⬝ᵥ (S_opt *ᵥ x)
          = (star y ᵥ* Q₁ᴴ) ⬝ᵥ ((S_opt * Q₁) *ᵥ y) := by
            rw [hx_eq, Matrix.star_mulVec, Matrix.mulVec_mulVec]
        _ = star y ⬝ᵥ (Q₁ᴴ *ᵥ ((S_opt * Q₁) *ᵥ y)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = star y ⬝ᵥ ((Q₁ᴴ * S_opt * Q₁) *ᵥ y) := by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = star y ⬝ᵥ (prop1S11 σ_ID_sq σ_p V_p lam_p *ᵥ y) := by rw [hproj]
        _ = 0 := by
            rw [prop1S11_def]
            change star y ⬝ᵥ (((S_inv * V_p * _) * V_pᴴ * S_inv) *ᵥ y) = 0
            simp only [← Matrix.mulVec_mulVec, hSinv_y, Matrix.mulVec_smul, hVpy, smul_zero,
              Matrix.mulVec_zero, dotProduct_zero]
    exact posSemidef_mulVec_eq_zero_of_re_dotProduct_eq_zero hS_psd (by rw [hquad0, map_zero])
  let k := Module.finrank ℂ W; let b := stdOrthonormalBasis ℂ W
  let F : Matrix (Fin M) (Fin k) ℂ := fun i j ↦ (b j : EuclideanSpace ℂ (Fin M)) i
  have hFcol : ∀ colIdx : Fin k,
      WithLp.toLp 2 (F.col colIdx) = (b colIdx : EuclideanSpace ℂ (Fin M)) := fun colIdx ↦ by
    ext; rfl
  have hFF : Fᴴ * F = 1 := by
    ext i j
    have hdot : (Fᴴ * F) i j = inner ℂ (b i : W) (b j : W) := by
      rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.conjTranspose_apply]; dsimp [F]; exact mul_comm _ _
    rw [hdot, b.inner_eq_ite i j]; simp [Matrix.one_apply]
  have hS_eq : S_opt = F * (Fᴴ * S_opt * F) * Fᴴ := by
    have hmul : S_opt * (1 - F * Fᴴ) = 0 := by
      ext i j
      let x := (1 - F * Fᴴ) *ᵥ Pi.single j 1
      have hFx : Fᴴ *ᵥ x = 0 := by
        dsimp [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
          hFF, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
      have horth : ∀ u : Fin M → ℂ, WithLp.toLp 2 u ∈ W → star u ⬝ᵥ x = 0 := fun u hu ↦ by
        let w : W := ⟨WithLp.toLp 2 u, hu⟩
        have hw : (w : EuclideanSpace ℂ (Fin M)) =
            ∑ r : Fin k, inner ℂ (b r) w • (b r : EuclideanSpace ℂ (Fin M)) := by
          simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
            congrArg Subtype.val (b.sum_repr' w).symm
        have h1 : inner ℂ (w : EuclideanSpace ℂ (Fin M)) (WithLp.toLp 2 x) = 0 := by
          rw [hw, sum_inner]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          rw [inner_smul_left]
          have h0 : inner ℂ (b r : EuclideanSpace ℂ (Fin M)) (WithLp.toLp 2 x) = 0 := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
            have hFxr := congrFun hFx r
            rw [Matrix.mulVec] at hFxr
            refine Eq.trans ?_ hFxr
            exact Finset.sum_congr rfl fun m _ ↦ by dsimp only; rw [Matrix.conjTranspose_apply]; rfl
          rw [h0, mul_zero]
        rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
      have hcol : S_opt *ᵥ x = 0 := by
        refine hker x ?_ ?_ ?_ ?_
        · ext r; simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using
            horth (H_IDᴴ.col r) (Submodule.subset_span (Or.inl (Or.inr ⟨r, rfl⟩)))
        · ext r; simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] using
            horth (H_EHᴴ.col r) (Submodule.subset_span (Or.inr ⟨r, rfl⟩))
        · simpa using horth (star (ulaSteeringVec M θ))
            (Submodule.subset_span (Or.inl (Or.inl (Or.inl rfl))))
        · simpa using horth (star (ulaSteeringDerivVec M θ))
            (Submodule.subset_span (Or.inl (Or.inl (Or.inr rfl))))
      have hsingle : S_opt *ᵥ x = (S_opt * (1 - F * Fᴴ)).col j := by
        dsimp [x]; rw [Matrix.mulVec_mulVec]; ext r; simp [Matrix.mulVec_single]
      rw [hsingle] at hcol; exact congrFun hcol i
    have hR : S_opt = S_opt * (F * Fᴴ) := by
      have := sub_eq_zero.mp (by rwa [Matrix.mul_sub, Matrix.mul_one] at hmul); exact this
    have hL : S_opt = (F * Fᴴ) * S_opt := by
      have h := congrArg Matrix.conjTranspose hR
      rw [hS_psd.isHermitian.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hS_psd.isHermitian.eq] at h
      exact h
    calc S_opt = (F * Fᴴ) * S_opt := hL
      _ = (F * Fᴴ) * (S_opt * (F * Fᴴ)) := by conv_lhs => rw [hR]
      _ = F * (Fᴴ * S_opt * F) * Fᴴ := by simp only [Matrix.mul_assoc]
  have hF_orth : Orthonormal ℂ (fun colIdx : Fin k ↦ WithLp.toLp 2 (F.col colIdx)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hFcol i, hFcol j, ← Submodule.coe_inner, b.inner_eq_ite]
  have hF_span :
      Submodule.span ℂ (Set.range (fun colIdx : Fin k ↦ WithLp.toLp 2 (F.col colIdx))) = W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) fun x hx ↦ ?_
    · rintro _ ⟨colIdx, rfl⟩
      dsimp only
      rw [hFcol]
      exact (b colIdx).2
    · have hx_repr : x = ∑ colIdx : Fin k,
          inner ℂ (b colIdx) ⟨x, hx⟩ • (b colIdx : EuclideanSpace ℂ (Fin M)) := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (b.sum_repr' ⟨x, hx⟩).symm
      rw [hx_repr]
      refine Submodule.sum_mem _ fun colIdx _ ↦ Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨colIdx, hFcol colIdx⟩
  exact ⟨hker, k, F, Fᴴ * S_opt * F, hFF, by
    simpa only [Matrix.conjTranspose_conjTranspose] using hS_psd.mul_mul_conjTranspose_same Fᴴ,
    hS_eq, fun colIdx ↦ by rw [hFcol]; exact (b colIdx).2, hF_orth, hF_span⟩


end Papers.arxiv_2211_10605
