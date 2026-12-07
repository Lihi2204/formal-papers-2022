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

public import Papers.arxiv_2211_10605.PointTarget
public import Papers.arxiv_2211_10605.ConvexDuality

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Point-Target Dual Function, Proposition 1, and Dual Subgradients

This module formalizes Sections IV-A and IV-B and Appendix A of Yilong Chen, Haocheng Hua,
Jie Xu, and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating
Sensing, Communication, and Powering"* (`arXiv:2211.10605v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section IV-A & Appendix A (`\label{prop1}`, eqs. (17)–(22), (34)–(37))**:
  `Papers.arxiv_2211_10605.pointDualFn`, `prop1S11`, `posSemidef_prop1S11`,
  `mul_Q0_eq_zero_of_range_le`, `appendixA_block_reduction`, `prop1_pointLagrangian_opt_and_unique`.
* **Section IV-B (Dual subgradients & missing-$j$ errata, lines 295–312)**:
  `Papers.arxiv_2211_10605.dualVecInner`, `pointDualSubgradObj`, `pointDualSubgradD`,
  `pointDualSubgradZ`, `pointDualFn_subgrad_ineq`, `pointDualD_minEig_subgrad_ineq`,
  `dualZMatrix_minEig_subgrad_ineq`, `pointDualSubgrad_literal_im_zero_and_counterexample`.

## Formalization Notes

* Section IV-B (lines 300, 305, 310): the printed $z_2$-components omit the outer imaginary unit
  $j$ on the imaginary part $(w + w^\dag) + j \cdot [j(w - w^\dag)]$, collapsing to real scalars
  and violating the subgradient inequality along $j$ when $\mathrm{Im}(w) \neq 0$.
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Matrix, Hermitian, and Pairing Helpers -/

private lemma posSemidef_diagonal_ofReal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]; intro i; simpa [Complex.le_def] using hd i

private lemma herm_diagonal_ofReal {n : ℕ} (f : Fin n → ℝ) :
    (Matrix.diagonal (fun i ↦ (f i : ℂ)))ᴴ = Matrix.diagonal (fun i ↦ (f i : ℂ)) := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma conj_fromCols_eq_fromRows {m r d : ℕ}
    (Q₁ : Matrix (Fin m) (Fin r) ℂ) (Q₀ : Matrix (Fin m) (Fin d) ℂ) :
    (Matrix.fromCols Q₁ Q₀)ᴴ = Matrix.fromRows Q₁ᴴ Q₀ᴴ := by
  have h := congrArg Matrix.conjTranspose
    (Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose Q₁ᴴ Q₀ᴴ)
  simpa [Matrix.conjTranspose_conjTranspose] using h.symm

private lemma eq_zero_of_posSemidef_of_re_trace_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (htr : RCLike.re S.trace = 0) : S = 0 := by
  have h1 := ((Matrix.PosDef.one (R := ℂ) (n := Fin n)).posSemidef
    |>.hermTraceInner_eq_zero_iff_mul_eq_zero hS).mp
  have htr' : Matrix.hermTraceInner (1 : Matrix (Fin n) (Fin n) ℂ) S = 0 := by
    rw [Matrix.hermTraceInner_def, Matrix.one_mul]; exact htr
  simpa only [Matrix.one_mul] using h1 htr'

private lemma fromBlocks_offDiag_eq_zero_of_zero_snd {r d : ℕ}
    {S₁₁ : Matrix (Fin r) (Fin r) ℂ} {K : Matrix (Fin r) (Fin d) ℂ}
    (hPSD : (Matrix.fromBlocks S₁₁ K Kᴴ 0).PosSemidef) : K = 0 := by
  ext i j; let f : Fin 2 → Fin r ⊕ Fin d := ![Sum.inl i, Sum.inr j]
  have hsub := hPSD.submatrix f
  have hS₁₁ : (S₁₁ i i).im = 0 :=
    (Complex.le_def.mp ((hPSD.submatrix Sum.inl).diag_nonneg (i := i))).2.symm
  have heq : (Matrix.fromBlocks S₁₁ K Kᴴ 0).submatrix f f =
      hermitianTwoByTwo (RCLike.re (S₁₁ i i)) 0 (K i j) := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [f, hermitianTwoByTwo_apply, Complex.ext_iff, hS₁₁]
  rw [heq, posSemidef_hermitianTwoByTwo_iff] at hsub
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (by simpa [mul_zero] using hsub.2.2) (sq_nonneg _)))


private lemma re_ofReal_mul {c : ℝ} (z : ℂ) : RCLike.re ((c : ℂ) * z) = c * RCLike.re z := by
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl

private lemma re_z_mul_sub_eq_inner (z₂' z₂ w : ℂ) :
    RCLike.re (z₂' * w + star z₂' * star w) - RCLike.re (z₂ * w + star z₂ * star w) =
      inner ℝ (2 * star w) (z₂' - z₂) := by
  rw [Complex.inner, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma fromRows_mul_matrix_mul_fromCols {m r d p q : ℕ}
    (A₁ : Matrix (Fin r) (Fin m) ℂ) (A₂ : Matrix (Fin d) (Fin m) ℂ)
    (W : Matrix (Fin m) (Fin m) ℂ) (B₁ : Matrix (Fin m) (Fin p) ℂ)
    (B₂ : Matrix (Fin m) (Fin q) ℂ) :
    Matrix.fromRows A₁ A₂ * W * Matrix.fromCols B₁ B₂ =
      Matrix.fromBlocks (A₁ * W * B₁) (A₁ * W * B₂) (A₂ * W * B₁) (A₂ * W * B₂) := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.mul_apply, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr]


/-! ### Section IV-A & Appendix A: Dual Function and Proposition 1 -/

/-- Dual function $g(\lambda, \nu, \boldsymbol{Z}) = \sup_{\boldsymbol{S} \succeq \boldsymbol{0}}
\mathcal{L}(\boldsymbol{S}, \lambda, \nu, \boldsymbol{Z})$ of problem $(\mathrm{P}1)$. -/
noncomputable def pointDualFn {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ) : ℝ :=
  sSup ((fun S ↦ pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S) ''
    {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef})
theorem pointDualFn_def {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ) :
    pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ =
      sSup ((fun S ↦ pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S) ''
        {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}) := by rfl
@[simp, grind =]
theorem pointDualFn_apply {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ) (z₂ : ℂ) :
    pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ =
      sSup ((fun S ↦ pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S) ''
        {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}) := by rfl

/-- Any PSD maximizer `S_star` of `pointLagrangian` attains `pointDualFn`. -/
theorem pointDualFn_eq_of_isMax {M N_ID N_S N_EH : ℕ} {σ_ID_sq : ℝ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ} {z₂ : ℂ}
    {S_star : Matrix (Fin M) (Fin M) ℂ} (hS_star : S_star.PosSemidef)
    (hMax : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S ≤
        pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_star) :
    pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ =
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_star := by
  rw [pointDualFn_def]
  have hBdd : BddAbove ((fun S ↦ pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu
      z₁ z₃ z₂ S) '' {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef}) :=
    ⟨_, fun _ ⟨S, hS, hEq⟩ ↦ by rw [← hEq]; exact hMax S hS⟩
  exact le_antisymm
    (csSup_le ⟨_, ⟨S_star, hS_star, rfl⟩⟩ fun _ ⟨S, hS, hEq⟩ ↦ by rw [← hEq]; exact hMax S hS)
    (le_csSup hBdd ⟨S_star, hS_star, rfl⟩)

/-- Optimal upper-left waterfilling block $\boldsymbol{S}_{11}^*$ in Proposition 1
(eqs. (21)–(22)). -/
noncomputable def prop1S11 {r_p r_tilde : ℕ} (σ_ID_sq : ℝ) (σ_p : Fin r_p → ℝ)
    (V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ) (lam_p : Fin r_tilde → ℝ) :
    Matrix (Fin r_p) (Fin r_p) ℂ :=
  Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) * V_p *
    Matrix.diagonal (fun k ↦ ((max 0 ((Real.log 2)⁻¹ - σ_ID_sq / (lam_p k) ^ 2) : ℝ) : ℂ)) *
    V_pᴴ * Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ))
theorem prop1S11_def {r_p r_tilde : ℕ} (σ_ID_sq : ℝ) (σ_p : Fin r_p → ℝ)
    (V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ) (lam_p : Fin r_tilde → ℝ) :
    prop1S11 σ_ID_sq σ_p V_p lam_p =
      Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) * V_p *
        Matrix.diagonal (fun k ↦ ((max 0 ((Real.log 2)⁻¹ - σ_ID_sq / (lam_p k) ^ 2) : ℝ) : ℂ)) *
        V_pᴴ * Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) := by rfl
@[simp, grind =]
theorem prop1S11_apply {r_p r_tilde : ℕ} (σ_ID_sq : ℝ) (σ_p : Fin r_p → ℝ)
    (V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ) (lam_p : Fin r_tilde → ℝ) (i j : Fin r_p) :
    prop1S11 σ_ID_sq σ_p V_p lam_p i j =
      (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ) *
        (∑ k : Fin r_tilde, V_p i k *
          ((max 0 ((Real.log 2)⁻¹ - σ_ID_sq / (lam_p k) ^ 2) : ℝ) : ℂ) * star (V_p j k)) *
        (((Real.sqrt (σ_p j))⁻¹ : ℝ) : ℂ) := by
  rw [prop1S11_def, Matrix.mul_diagonal, Matrix.mul_assoc _ V_p, Matrix.mul_assoc _ (V_p * _),
    Matrix.diagonal_mul, Matrix.mul_apply]
  congr 1; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

/-- `prop1S11` is always positive semidefinite. -/
theorem posSemidef_prop1S11 {r_p r_tilde : ℕ} (σ_ID_sq : ℝ) (σ_p : Fin r_p → ℝ)
    (V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ) (lam_p : Fin r_tilde → ℝ) :
    (prop1S11 σ_ID_sq σ_p V_p lam_p).PosSemidef := by
  let S_inv := Matrix.diagonal (fun i : Fin r_p ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ))
  let P_diag := Matrix.diagonal
    (fun k : Fin r_tilde ↦ ((max 0 ((Real.log 2)⁻¹ - σ_ID_sq / (lam_p k) ^ 2) : ℝ) : ℂ))
  have heq : prop1S11 σ_ID_sq σ_p V_p lam_p = (S_inv * V_p) * P_diag * (S_inv * V_p)ᴴ := by
    rw [prop1S11_def, Matrix.conjTranspose_mul, herm_diagonal_ofReal]; simp only [S_inv, P_diag,
      Matrix.mul_assoc]
  rw [heq]; exact (posSemidef_diagonal_ofReal fun _ ↦ le_max_left _ _).mul_mul_conjTranspose_same _

/-- Under $\mathcal{R}(\boldsymbol{H}_{\mathrm{ID}}^H) \subseteq \mathcal{R}(\boldsymbol{D})$ and
$\boldsymbol{D}\boldsymbol{Q}_0 = \boldsymbol{0}$, $\boldsymbol{H}_{\mathrm{ID}}\boldsymbol{Q}_0
= \boldsymbol{0}$. -/
theorem mul_Q0_eq_zero_of_range_le {M N_ID d_p : ℕ} {H_ID : Matrix (Fin N_ID) (Fin M) ℂ}
    {D : Matrix (Fin M) (Fin M) ℂ} {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} (hD : D.PosSemidef)
    (hDQ₀ : D * Q₀ = 0)
    (hRange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin) :
    H_ID * Q₀ = 0 := by
  have hker := (range_conjTranspose_le_range_iff_ker_le H_ID hD.isHermitian).mp hRange
  ext i k; exact (congrFun (hker (Q₀.col k) (by ext r; exact congrFun (congrFun hDQ₀ r) k)) i)

/-- **Appendix A block reduction**: whenever $\boldsymbol{D} \succeq \boldsymbol{0}$ and
$\mathcal{R}(\boldsymbol{H}_{\mathrm{ID}}^H) \subseteq \mathcal{R}(\boldsymbol{D})$, both the
ID quadratic term and dual trace penalty depend only on $\boldsymbol{S}_{11} =
\boldsymbol{Q}_1^H \boldsymbol{S} \boldsymbol{Q}_1$. -/
theorem appendixA_block_reduction {M N_ID r_p d_p : ℕ} {H_ID : Matrix (Fin N_ID) (Fin M) ℂ}
    {D : Matrix (Fin M) (Fin M) ℂ} {Q₁ : Matrix (Fin M) (Fin r_p) ℂ}
    {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} {σ_p : Fin r_p → ℝ} (hD : D.PosSemidef)
    (hsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hD_eq : D = Q₁ * Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * Q₁ᴴ) (hDQ₀ : D * Q₀ = 0)
    (hRange : LinearMap.range H_IDᴴ.mulVecLin ≤ LinearMap.range D.mulVecLin)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    H_ID * S * H_IDᴴ = (H_ID * Q₁) * (Q₁ᴴ * S * Q₁) * (H_ID * Q₁)ᴴ ∧
      (D * S).trace = (Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * (Q₁ᴴ * S * Q₁)).trace := by
  have hHQ₀ := mul_Q0_eq_zero_of_range_le hD hDQ₀ hRange
  have hH_eq : H_ID = (H_ID * Q₁) * Q₁ᴴ := by
    calc H_ID = H_ID * (Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ) := by rw [hsum, Matrix.mul_one]
      _ = (H_ID * Q₁) * Q₁ᴴ + (H_ID * Q₀) * Q₀ᴴ := by
          rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = (H_ID * Q₁) * Q₁ᴴ := by rw [hHQ₀, Matrix.zero_mul, add_zero]
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [hH_eq]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  · rw [hD_eq, Matrix.mul_assoc (Q₁ * Matrix.diagonal _), Matrix.mul_assoc Q₁,
      Matrix.trace_mul_comm Q₁, ← Matrix.mul_assoc (Matrix.diagonal _)]
    simp only [Matrix.mul_assoc]

/-- **Proposition 1 (`\label{prop1}`, eqs. (17)–(22), Appendix A)**: under
$\boldsymbol{D} \succeq \boldsymbol{0}$ and $\mathcal{R}(\boldsymbol{H}_{\mathrm{ID}}^H)
\subseteq \mathcal{R}(\boldsymbol{D})$, $\boldsymbol{S}_{\mathrm{base}} =
\boldsymbol{Q}_1 \boldsymbol{S}_{11}^* \boldsymbol{Q}_1^H$ maximizes the Lagrangian over
$\boldsymbol{S} \succeq \boldsymbol{0}$, and optimality holds iff
$\boldsymbol{Q}_1^H \boldsymbol{S} \boldsymbol{Q}_1 = \boldsymbol{S}_{11}^*$. -/
theorem prop1_pointLagrangian_opt_and_unique {M N_ID N_S N_EH r_p d_p r_tilde d₀ : ℕ}
    {σ_ID_sq : ℝ} {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S1 P lam nu z₁ z₃ : ℝ} {z₂ : ℂ}
    {Q₁ : Matrix (Fin M) (Fin r_p) ℂ} {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} {σ_p : Fin r_p → ℝ}
    {U_p : Matrix (Fin N_ID) (Fin r_tilde) ℂ} {V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ}
    {V_p0 : Matrix (Fin r_p) (Fin d₀) ℂ} {lam_p : Fin r_tilde → ℝ}
    (hσ : 0 < σ_ID_sq) (hD_psd : (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂).PosSemidef)
    (hRange : LinearMap.range H_IDᴴ.mulVecLin ≤
      LinearMap.range (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂).mulVecLin)
    (hσ_pos : ∀ i, 0 < σ_p i) (hQ₁₁ : Q₁ᴴ * Q₁ = 1) (hQsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hD_eq : pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ =
      Q₁ * Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) * Q₁ᴴ)
    (hDQ₀ : pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ * Q₀ = 0)
    (hlam_pos : ∀ k, 0 < lam_p k) (hUU : U_pᴴ * U_p = 1) (hVV : V_pᴴ * V_p = 1)
    (hV₀₀ : V_p0ᴴ * V_p0 = 1) (hVV₀ : V_pᴴ * V_p0 = 0) (hV₀V : V_p0ᴴ * V_p = 0)
    (hVsum : V_p * V_pᴴ + V_p0 * V_p0ᴴ = 1)
    (hB_eq : H_ID * Q₁ * Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) =
      U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) :
    let S₁₁_star := prop1S11 σ_ID_sq σ_p V_p lam_p
    let S_base := Q₁ * S₁₁_star * Q₁ᴴ
    S_base.PosSemidef ∧ Q₁ᴴ * S_base * Q₁ = S₁₁_star ∧
    (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S ≤
        pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_base) ∧
    (∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      (pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
        pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_base ↔
          Q₁ᴴ * S * Q₁ = S₁₁_star)) ∧
    pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ =
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_base := by
  intro S₁₁_star S_base
  let S_sqrt := Matrix.diagonal (fun i : Fin r_p ↦ (Real.sqrt (σ_p i) : ℂ))
  let S_inv := Matrix.diagonal (fun i : Fin r_p ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ))
  let D_lam := Matrix.diagonal (fun k : Fin r_tilde ↦ (lam_p k : ℂ))
  let D_g := Matrix.diagonal (fun k : Fin r_tilde ↦ (((lam_p k) ^ 2 : ℝ) : ℂ))
  have hS_sqrt_h : S_sqrtᴴ = S_sqrt := herm_diagonal_ofReal _
  have hS_mul : S_sqrt * S_inv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [(Real.sqrt_pos.mpr (hσ_pos i)).ne']
    · simp [hij]
  have hS_mul' : S_inv * S_sqrt = 1 := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [(Real.sqrt_pos.mpr (hσ_pos i)).ne']
    · simp [hij]
  have hS_sq : S_sqrt * S_sqrt = Matrix.diagonal (fun i ↦ (σ_p i : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]
      exact_mod_cast Real.mul_self_sqrt (hσ_pos i).le
    · simp [hij]
  have hDlam_sq : D_lam * D_lam = D_g := by
    rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp [D_g, sq, Complex.ofReal_mul]
    · simp [D_g, hij]
  let c₀ := -lam * Γ_EH + nu * P - z₁ / Γ_S1
  obtain ⟨_, hwf_val, hwf_opt⟩ := waterfilling_unconstrained_opt_and_unique
    (g := fun k ↦ (lam_p k) ^ 2) (fun k ↦ sq_pos_of_pos (hlam_pos k)) hσ
  let P_tilde := Matrix.diagonal
    (fun k : Fin r_tilde ↦ ((max 0 (1 / Real.log 2 - σ_ID_sq / (lam_p k) ^ 2) : ℝ) : ℂ))
  have hS₁₁_eq : S₁₁_star = S_inv * V_p * P_tilde * V_pᴴ * S_inv := by
    dsimp [S₁₁_star, P_tilde, S_inv]; rw [prop1S11_def]; simp only [one_div]
  have hBase_psd : S_base.PosSemidef :=
    (posSemidef_prop1S11 σ_ID_sq σ_p V_p lam_p).mul_mul_conjTranspose_same Q₁
  have hBase_proj : Q₁ᴴ * S_base * Q₁ = S₁₁_star := by
    dsimp [S_base]; simp only [← Matrix.mul_assoc, hQ₁₁, Matrix.one_mul]
    rw [Matrix.mul_assoc, hQ₁₁, Matrix.mul_one]
  let optSum := ∑ k : Fin r_tilde, (Real.logb 2 (1 + (lam_p k) ^ 2 / σ_ID_sq *
    max 0 (1 / Real.log 2 - σ_ID_sq / (lam_p k) ^ 2)) -
    max 0 (1 / Real.log 2 - σ_ID_sq / (lam_p k) ^ 2))
  have hL_decomp : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      let W := S_sqrt * (Q₁ᴴ * S * Q₁) * S_sqrt
      let S_t11 := V_pᴴ * W * V_p
      let S_t00 := V_p0ᴴ * W * V_p0
      W.PosSemidef ∧ S_t11.PosSemidef ∧ S_t00.PosSemidef ∧
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
        (Real.logb 2 (RCLike.re (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S_t11)).det) -
          RCLike.re S_t11.trace) - RCLike.re S_t00.trace + c₀ := by
    intro S hS W S_t11 S_t00
    have hW_psd : W.PosSemidef := by
      simpa only [hS_sqrt_h, Matrix.conjTranspose_conjTranspose] using
        (hS.mul_mul_conjTranspose_same Q₁ᴴ).mul_mul_conjTranspose_same S_sqrt
    have hSt11_psd : S_t11.PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hW_psd.mul_mul_conjTranspose_same V_pᴴ
    have hSt00_psd : S_t00.PosSemidef := by
      simpa only [Matrix.conjTranspose_conjTranspose] using hW_psd.mul_mul_conjTranspose_same V_p0ᴴ
    obtain ⟨hHS, hDS⟩ := appendixA_block_reduction hD_psd hQsum hD_eq hDQ₀ hRange S
    have hDS_eq : (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ * S).trace = W.trace := by
      rw [hDS, ← hS_sq, Matrix.mul_assoc, Matrix.trace_mul_comm S_sqrt, ← Matrix.mul_assoc]
      dsimp [W]; simp only [Matrix.mul_assoc]
    have hW_tr : W.trace = S_t11.trace + S_t00.trace := by
      have h1 : S_t11.trace = (W * (V_p * V_pᴴ)).trace := by
        dsimp [S_t11]; rw [Matrix.trace_mul_comm (V_pᴴ * W) V_p, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (V_p * V_pᴴ) W]
      have h0 : S_t00.trace = (W * (V_p0 * V_p0ᴴ)).trace := by
        dsimp [S_t00]; rw [Matrix.trace_mul_comm (V_p0ᴴ * W) V_p0, ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (V_p0 * V_p0ᴴ) W]
      rw [h1, h0, ← Matrix.trace_add, ← Matrix.mul_add, hVsum, Matrix.mul_one]
    have hBWB : H_ID * S * H_IDᴴ = U_p * (D_lam * S_t11 * D_lam) * U_pᴴ := by
      have hHQ₁ : H_ID * Q₁ = (H_ID * Q₁ * S_inv) * S_sqrt := by
        calc H_ID * Q₁ = (H_ID * Q₁) * (S_inv * S_sqrt) := by rw [hS_mul', Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hHS, hHQ₁, Matrix.conjTranspose_mul, hS_sqrt_h]
      calc (H_ID * Q₁ * S_inv) * S_sqrt * (Q₁ᴴ * S * Q₁) * (S_sqrt * (H_ID * Q₁ * S_inv)ᴴ)
          = (H_ID * Q₁ * S_inv) * W * (H_ID * Q₁ * S_inv)ᴴ := by
            dsimp [W]; simp only [Matrix.mul_assoc]
        _ = U_p * (D_lam * S_t11 * D_lam) * U_pᴴ := by
            rw [hB_eq]; dsimp [S_t11]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, herm_diagonal_ofReal]
            simp only [Matrix.mul_assoc]; rfl
    have hdet_eq : (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (H_ID * S * H_IDᴴ)).det =
        (1 + ((1 / σ_ID_sq : ℝ) : ℂ) • (D_g * S_t11)).det := by
      let c : ℂ := ((1 / σ_ID_sq : ℝ) : ℂ); rw [hBWB]
      calc (1 + c • (U_p * (D_lam * S_t11 * D_lam) * U_pᴴ)).det
          = (1 + (U_p * (c • (D_lam * S_t11 * D_lam))) * U_pᴴ).det := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (1 + U_pᴴ * (U_p * (c • (D_lam * S_t11 * D_lam)))).det := by
            rw [Matrix.det_one_add_mul_comm]
        _ = (1 + (c • (D_lam * S_t11)) * D_lam).det := by
            rw [← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
              ← Matrix.smul_mul]
        _ = (1 + D_lam * (c • (D_lam * S_t11))).det := by rw [Matrix.det_one_add_mul_comm]
        _ = (1 + c • (D_g * S_t11)).det := by rw [Matrix.mul_smul, ← Matrix.mul_assoc, hDlam_sq]
    refine ⟨hW_psd, hSt11_psd, hSt00_psd, ?_⟩
    rw [pointLagrangian_def, achievableRate_def, hdet_eq, hDS_eq, hW_tr, map_add]
    dsimp [c₀]; ring
  have hL_le : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S ≤ optSum + c₀ := by
    intro S hS; obtain ⟨_, hSt11_psd, hSt00_psd, hL_eq⟩ := hL_decomp S hS
    have h1 := (hwf_opt _ hSt11_psd).1
    have h2 : 0 ≤ RCLike.re (V_p0ᴴ * (S_sqrt * (Q₁ᴴ * S * Q₁) * S_sqrt) * V_p0).trace :=
      (RCLike.nonneg_iff.mp hSt00_psd.trace_nonneg).1
    rw [hL_eq]; dsimp only [D_g, optSum] at *; linarith
  have hL_eq_iff : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      (pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S = optSum + c₀ ↔
        Q₁ᴴ * S * Q₁ = S₁₁_star) := by
    intro S hS; obtain ⟨hW_psd, hSt11_psd, hSt00_psd, hL_eq⟩ := hL_decomp S hS
    let S₁₁ := Q₁ᴴ * S * Q₁; let W := S_sqrt * S₁₁ * S_sqrt
    let S_t11 := V_pᴴ * W * V_p; let S_t00 := V_p0ᴴ * W * V_p0
    have h1 := (hwf_opt S_t11 hSt11_psd).1
    have h2 : 0 ≤ RCLike.re S_t00.trace := (RCLike.nonneg_iff.mp hSt00_psd.trace_nonneg).1
    constructor
    · intro heq; rw [hL_eq] at heq
      dsimp only [D_g, W, S₁₁, S_t11, S_t00, optSum] at heq h1 h2
      have hSt11_eq : S_t11 = P_tilde := (hwf_opt S_t11 hSt11_psd).2 (by linarith)
      have hSt00_eq : S_t00 = 0 :=
        eq_zero_of_posSemidef_of_re_trace_zero hSt00_psd (by linarith)
      let V_full := Matrix.fromCols V_p V_p0
      have hV_unit := fromCols_conjTranspose_mul_self hVV hV₀₀ hVV₀ hV₀V hVsum
      have hblocks_eq : V_fullᴴ * W * V_full =
          Matrix.fromBlocks S_t11 (V_pᴴ * W * V_p0) (V_pᴴ * W * V_p0)ᴴ S_t00 := by
        rw [conj_fromCols_eq_fromRows, fromRows_mul_matrix_mul_fromCols]; congr 1
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hW_psd.isHermitian.eq,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      have hK0 : V_pᴴ * W * V_p0 = 0 := by
        refine fromBlocks_offDiag_eq_zero_of_zero_snd (S₁₁ := S_t11) ?_
        rw [← hSt00_eq, ← hblocks_eq]
        simpa only [Matrix.conjTranspose_conjTranspose] using
          hW_psd.mul_mul_conjTranspose_same V_fullᴴ
      have hW_eq : W = V_p * P_tilde * V_pᴴ := by
        have h1' : V_full * (V_fullᴴ * W * V_full) * V_fullᴴ = W := by
          calc V_full * (V_fullᴴ * W * V_full) * V_fullᴴ
              = (V_full * V_fullᴴ) * W * (V_full * V_fullᴴ) := by simp only [Matrix.mul_assoc]
            _ = W := by rw [hV_unit.2, Matrix.one_mul, Matrix.mul_one]
        rw [← h1', hblocks_eq, hSt11_eq, hSt00_eq, hK0, Matrix.conjTranspose_zero,
          fromCols_mul_fromBlocks_mul_conjTranspose]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero]
      calc S₁₁ = (S_inv * S_sqrt) * S₁₁ * (S_sqrt * S_inv) := by
            rw [hS_mul', hS_mul, Matrix.one_mul, Matrix.mul_one]
        _ = S_inv * W * S_inv := by dsimp [W]; simp only [Matrix.mul_assoc]
        _ = S_inv * V_p * P_tilde * V_pᴴ * S_inv := by rw [hW_eq]; simp only [Matrix.mul_assoc]
        _ = S₁₁_star := hS₁₁_eq.symm
    · intro hproj
      have hW_eq : W = V_p * P_tilde * V_pᴴ := by
        dsimp [W, S₁₁]; rw [hproj, hS₁₁_eq]
        calc S_sqrt * (S_inv * V_p * P_tilde * V_pᴴ * S_inv) * S_sqrt
            = (S_sqrt * S_inv) * V_p * P_tilde * V_pᴴ * (S_inv * S_sqrt) := by
              simp only [Matrix.mul_assoc]
          _ = V_p * P_tilde * V_pᴴ := by rw [hS_mul, hS_mul', Matrix.one_mul, Matrix.mul_one]
      have hSt11_eq : S_t11 = P_tilde := by
        dsimp [S_t11]; rw [hW_eq]; simp only [← Matrix.mul_assoc, hVV, Matrix.one_mul]
        rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
      have hSt00_eq : S_t00 = 0 := by
        dsimp [S_t00]; rw [hW_eq]; simp only [← Matrix.mul_assoc, hV₀V, Matrix.zero_mul]
      rw [hL_eq]; dsimp only [D_g, P_tilde, W, S₁₁, S_t11, S_t00, optSum] at hSt11_eq hSt00_eq ⊢
      rw [hSt11_eq, hSt00_eq, Matrix.trace_zero, map_zero, sub_zero, hwf_val]
  have hBase_val := (hL_eq_iff S_base hBase_psd).mpr hBase_proj
  have hMax : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S ≤
        pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_base :=
    fun S hS ↦ (hL_le S hS).trans_eq hBase_val.symm
  refine ⟨hBase_psd, hBase_proj, hMax, fun S hS ↦ by rw [hBase_val]; exact hL_eq_iff S hS,
    pointDualFn_eq_of_isMax hBase_psd hMax⟩

/-! ### Section IV-B: Subgradients of Dual Problem (D1) and Missing-j Errata -/

/-- Real Euclidean inner product on $\mathbb{R}^3 \times \mathbb{C} \times \mathbb{R}$
representing $(\lambda, \nu, z_1, z_2, z_3)$. -/
noncomputable def dualVecInner (u v : ℝ × ℝ × ℝ × ℂ × ℝ) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 +
    inner ℝ u.2.2.2.1 v.2.2.2.1 + u.2.2.2.2 * v.2.2.2.2
theorem dualVecInner_def (u v : ℝ × ℝ × ℝ × ℂ × ℝ) :
    dualVecInner u v = u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 +
      inner ℝ u.2.2.2.1 v.2.2.2.1 + u.2.2.2.2 * v.2.2.2.2 := by rfl
@[simp, grind =]
theorem dualVecInner_apply (u v : ℝ × ℝ × ℝ × ℂ × ℝ) :
    dualVecInner u v = u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 +
      inner ℝ u.2.2.2.1 v.2.2.2.1 + u.2.2.2.2 * v.2.2.2.2 := by rfl

/-- Repaired subgradient of $g(\lambda, \nu, \boldsymbol{Z})$ at $(\lambda, \nu, z_1, z_2, z_3)$
for a maximizer $\boldsymbol{S}^*$ of $\mathcal{L}$. -/
noncomputable def pointDualSubgradObj {M N_S N_EH : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    ℝ × ℝ × ℝ × ℂ × ℝ :=
  (harvestedEnergy H_EH S - Γ_EH, P - RCLike.re S.trace,
    crb1TraceAdotAdot Adot S - Γ_S1⁻¹, 2 * star (crb1TraceAdotA A Adot S), crb1TraceAA A S)
theorem pointDualSubgradObj_def {M N_S N_EH : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    pointDualSubgradObj A Adot H_EH Γ_EH Γ_S1 P S =
      (harvestedEnergy H_EH S - Γ_EH, P - RCLike.re S.trace,
        crb1TraceAdotAdot Adot S - Γ_S1⁻¹, 2 * star (crb1TraceAdotA A Adot S),
        crb1TraceAA A S) := by rfl
@[simp, grind =]
theorem pointDualSubgradObj_apply {M N_S N_EH : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    pointDualSubgradObj A Adot H_EH Γ_EH Γ_S1 P S =
      (harvestedEnergy H_EH S - Γ_EH, P - RCLike.re S.trace,
        crb1TraceAdotAdot Adot S - Γ_S1⁻¹, 2 * star (crb1TraceAdotA A Adot S),
        crb1TraceAA A S) := by rfl

/-- Repaired subgradient of $-\lambda_{\min}(\boldsymbol{D}) \le 0$ at a unit eigenvector
$\boldsymbol{q}_1$ of $\boldsymbol{D}$. -/
noncomputable def pointDualSubgradD {M N_S N_EH : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (q₁ : Fin M → ℂ) : ℝ × ℝ × ℝ × ℂ × ℝ :=
  (RCLike.re (star q₁ ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ q₁)), -1,
    RCLike.re (star q₁ ⬝ᵥ ((Adotᴴ * Adot) *ᵥ q₁)), 2 * star (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁)),
    RCLike.re (star q₁ ⬝ᵥ ((Aᴴ * A) *ᵥ q₁)))
theorem pointDualSubgradD_def {M N_S N_EH : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (q₁ : Fin M → ℂ) :
    pointDualSubgradD A Adot H_EH q₁ =
      (RCLike.re (star q₁ ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ q₁)), -1,
        RCLike.re (star q₁ ⬝ᵥ ((Adotᴴ * Adot) *ᵥ q₁)),
        2 * star (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁)),
        RCLike.re (star q₁ ⬝ᵥ ((Aᴴ * A) *ᵥ q₁))) := by rfl
@[simp, grind =]
theorem pointDualSubgradD_apply {M N_S N_EH : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (q₁ : Fin M → ℂ) :
    pointDualSubgradD A Adot H_EH q₁ =
      (RCLike.re (star q₁ ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ q₁)), -1,
        RCLike.re (star q₁ ⬝ᵥ ((Adotᴴ * Adot) *ᵥ q₁)),
        2 * star (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁)),
        RCLike.re (star q₁ ⬝ᵥ ((Aᴴ * A) *ᵥ q₁))) := by rfl

/-- Repaired subgradient of $-\lambda_{\min}(\boldsymbol{Z}) \le 0$ at a unit eigenvector
$\boldsymbol{q}_2 = [q_{2,1}, q_{2,2}]^T$ of $\boldsymbol{Z}$. -/
noncomputable def pointDualSubgradZ (q₂ : Fin 2 → ℂ) : ℝ × ℝ × ℝ × ℂ × ℝ :=
  (0, 0, -(‖q₂ 0‖ ^ 2), -2 * star (star (q₂ 0) * q₂ 1), -(‖q₂ 1‖ ^ 2))
theorem pointDualSubgradZ_def (q₂ : Fin 2 → ℂ) :
    pointDualSubgradZ q₂ =
      (0, 0, -(‖q₂ 0‖ ^ 2), -2 * star (star (q₂ 0) * q₂ 1), -(‖q₂ 1‖ ^ 2)) := by rfl
@[simp, grind =]
theorem pointDualSubgradZ_apply (q₂ : Fin 2 → ℂ) :
    pointDualSubgradZ q₂ =
      (0, 0, -(‖q₂ 0‖ ^ 2), -2 * star (star (q₂ 0) * q₂ 1), -(‖q₂ 1‖ ^ 2)) := by rfl

/-- Exact affine pairing identity for `pointLagrangian` with respect to $(\lambda, \nu, z_1, z_2,
z_3)$. -/
theorem pointLagrangian_sub_eq_dualVecInner {M N_ID N_S N_EH : ℕ} (σ_ID_sq : ℝ)
    (H_ID : Matrix (Fin N_ID) (Fin M) ℂ) (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S1 P : ℝ)
    (lam' nu' z₁' z₃' lam nu z₁ z₃ : ℝ) (z₂' z₂ : ℂ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.IsHermitian) :
    pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam' nu' z₁' z₃' z₂' S -
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S =
      dualVecInner (pointDualSubgradObj A Adot H_EH Γ_EH Γ_S1 P S)
        (lam' - lam, nu' - nu, z₁' - z₁, z₂' - z₂, z₃' - z₃) := by
  have hstar : (Aᴴ * Adot * S).trace = star (Adotᴴ * A * S).trace := by
    symm; rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hS.eq]; exact Matrix.trace_mul_comm _ _
  rw [pointLagrangian_eq_expanded, pointLagrangian_eq_expanded, dualVecInner_def,
    pointDualSubgradObj_def]
  have hre := re_z_mul_sub_eq_inner z₂' z₂ (Adotᴴ * A * S).trace
  rw [hstar, crb1TraceAdotA_def] at *; simp only [one_div] at *; linarith

/-- Exact subgradient inequality for `pointDualFn` at any PSD maximizer `S_star`. -/
theorem pointDualFn_subgrad_ineq {M N_ID N_S N_EH : ℕ} {σ_ID_sq : ℝ}
    {H_ID : Matrix (Fin N_ID) (Fin M) ℂ} {A Adot : Matrix (Fin N_S) (Fin M) ℂ}
    {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {Γ_EH Γ_S1 P : ℝ}
    {lam nu z₁ z₃ lam' nu' z₁' z₃' : ℝ} {z₂ z₂' : ℂ}
    {S_star : Matrix (Fin M) (Fin M) ℂ} (hS_star : S_star.PosSemidef)
    (hMax : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S ≤
        pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ S_star)
    (hBdd' : BddAbove ((fun S ↦
      pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam' nu' z₁' z₃' z₂' S) ''
        {S : Matrix (Fin M) (Fin M) ℂ | S.PosSemidef})) :
    pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam nu z₁ z₃ z₂ +
      dualVecInner (pointDualSubgradObj A Adot H_EH Γ_EH Γ_S1 P S_star)
        (lam' - lam, nu' - nu, z₁' - z₁, z₂' - z₂, z₃' - z₃) ≤
      pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam' nu' z₁' z₃' z₂' := by
  rw [pointDualFn_eq_of_isMax hS_star hMax,
    ← pointLagrangian_sub_eq_dualVecInner σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P
      lam' nu' z₁' z₃' lam nu z₁ z₃ z₂' z₂ hS_star.isHermitian]
  have hle : pointLagrangian σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam' nu' z₁' z₃' z₂' S_star ≤
      pointDualFn σ_ID_sq H_ID A Adot H_EH Γ_EH Γ_S1 P lam' nu' z₁' z₃' z₂' := by
    rw [pointDualFn_def]; exact le_csSup hBdd' ⟨S_star, hS_star, rfl⟩
  linarith

/-- Exact affine pairing identity for $- \mathrm{Re}(\boldsymbol{q}_1^H \boldsymbol{D}
\boldsymbol{q}_1)$ along a unit vector $\boldsymbol{q}_1$. -/
theorem neg_re_quadForm_pointDualD_sub_eq_dualVecInner {M N_S N_EH : ℕ}
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (lam' nu' z₁' z₃' lam nu z₁ z₃ : ℝ) (z₂' z₂ : ℂ)
    {q₁ : Fin M → ℂ} (hq₁ : star q₁ ⬝ᵥ q₁ = 1) :
    -RCLike.re (star q₁ ⬝ᵥ (pointDualD M N_S N_EH A Adot H_EH lam' nu' z₁' z₃' z₂' *ᵥ q₁)) -
      (-RCLike.re (star q₁ ⬝ᵥ (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ *ᵥ q₁))) =
      dualVecInner (pointDualSubgradD A Adot H_EH q₁)
        (lam' - lam, nu' - nu, z₁' - z₁, z₂' - z₂, z₃' - z₃) := by
  have hquad : ∀ (l n a c : ℝ) (b : ℂ),
      -RCLike.re (star q₁ ⬝ᵥ (pointDualD M N_S N_EH A Adot H_EH l n a c b *ᵥ q₁)) =
        l * RCLike.re (star q₁ ⬝ᵥ ((H_EHᴴ * H_EH) *ᵥ q₁)) - n +
          a * RCLike.re (star q₁ ⬝ᵥ ((Adotᴴ * Adot) *ᵥ q₁)) +
          RCLike.re (b * (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁)) +
            star b * (star q₁ ⬝ᵥ ((Aᴴ * Adot) *ᵥ q₁))) +
          c * RCLike.re (star q₁ ⬝ᵥ ((Aᴴ * A) *ᵥ q₁)) := fun l n a c b ↦ by
    rw [pointDualD_def]; simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hq₁, mul_one, map_sub, map_add, re_ofReal_mul]
    rw [RCLike.re_to_complex, Complex.ofReal_re]; ring
  have hstar_q : star q₁ ⬝ᵥ ((Aᴴ * Adot) *ᵥ q₁) = star (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁)) := by
    symm; rw [star_dotProduct, star_star, Matrix.star_mulVec, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  rw [hquad, hquad, hstar_q, dualVecInner_def, pointDualSubgradD_def]
  have hre := re_z_mul_sub_eq_inner z₂' z₂ (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁))
  dsimp only [] at *; linarith

/-- Minimum-eigenvalue subgradient inequality for $\boldsymbol{D} \succeq \boldsymbol{0}$. -/
theorem pointDualD_minEig_subgrad_ineq {M N_S N_EH : ℕ}
    (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    {lam nu z₁ z₃ lam' nu' z₁' z₃' : ℝ} {z₂ z₂' : ℂ} {q₁ : Fin M → ℂ}
    (hq₁ : star q₁ ⬝ᵥ q₁ = 1) {μ μ' : ℝ}
    (hμ : μ = RCLike.re (star q₁ ⬝ᵥ (pointDualD M N_S N_EH A Adot H_EH lam nu z₁ z₃ z₂ *ᵥ q₁)))
    (hμ' : ∀ q : Fin M → ℂ, star q ⬝ᵥ q = 1 →
      μ' ≤ RCLike.re (star q ⬝ᵥ (pointDualD M N_S N_EH A Adot H_EH lam' nu' z₁' z₃' z₂' *ᵥ q))) :
    -μ + dualVecInner (pointDualSubgradD A Adot H_EH q₁)
        (lam' - lam, nu' - nu, z₁' - z₁, z₂' - z₂, z₃' - z₃) ≤ -μ' := by
  rw [hμ, ← neg_re_quadForm_pointDualD_sub_eq_dualVecInner A Adot H_EH
    lam' nu' z₁' z₃' lam nu z₁ z₃ z₂' z₂ hq₁]; linarith [hμ' q₁ hq₁]

private lemma re_quad_dualZ (a c : ℝ) (b : ℂ) (q : Fin 2 → ℂ) :
    RCLike.re (star q ⬝ᵥ (dualZMatrix a b c *ᵥ q)) =
      a * ‖q 0‖ ^ 2 + RCLike.re (b * (star (q 0) * q 1) +
        star b * star (star (q 0) * q 1)) + c * ‖q 1‖ ^ 2 := by
  rw [dualZMatrix_def]; simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply,
    hermitianTwoByTwo_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.re_to_complex, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring

private lemma re_quad_diag2 (d₀ d₁ : ℝ) (q : Fin 2 → ℂ) :
    RCLike.re (star q ⬝ᵥ (Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] *ᵥ q)) =
      d₀ * ‖q 0‖ ^ 2 + d₁ * ‖q 1‖ ^ 2 := by
  simp only [dotProduct, mulVec_diagonal, Fin.sum_univ_two, Pi.star_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_add, RCLike.re_to_complex,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma unit_normSq_sum_fin2 {q : Fin 2 → ℂ} (hq : star q ⬝ᵥ q = 1) :
    ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 = 1 := by
  have h := congrArg RCLike.re hq
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, map_add, RCLike.re_to_complex,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.one_re] at h
  exact h

/-- Exact affine pairing identity for $- \mathrm{Re}(\boldsymbol{q}_2^H \boldsymbol{Z}
\boldsymbol{q}_2)$ on $\mathbb{C}^2$. -/
theorem neg_re_quadForm_dualZMatrix_sub_eq_dualVecInner
    (lam' nu' z₁' z₃' lam nu z₁ z₃ : ℝ) (z₂' z₂ : ℂ) (q₂ : Fin 2 → ℂ) :
    -RCLike.re (star q₂ ⬝ᵥ (dualZMatrix z₁' z₂' z₃' *ᵥ q₂)) -
      (-RCLike.re (star q₂ ⬝ᵥ (dualZMatrix z₁ z₂ z₃ *ᵥ q₂))) =
      dualVecInner (pointDualSubgradZ q₂)
        (lam' - lam, nu' - nu, z₁' - z₁, z₂' - z₂, z₃' - z₃) := by
  rw [re_quad_dualZ, re_quad_dualZ, dualVecInner_def, pointDualSubgradZ_def]
  have hre := re_z_mul_sub_eq_inner z₂' z₂ (star (q₂ 0) * q₂ 1)
  have hi : inner ℝ (-2 * star (star (q₂ 0) * q₂ 1)) (z₂' - z₂) =
      -inner ℝ (2 * star (star (q₂ 0) * q₂ 1)) (z₂' - z₂) := by
    rw [show (-2 : ℂ) * star (star (q₂ 0) * q₂ 1) = -(2 * star (star (q₂ 0) * q₂ 1)) by ring,
      inner_neg_left]
  dsimp only [] at *; linarith

/-- Minimum-eigenvalue subgradient inequality for $\boldsymbol{Z} \succeq \boldsymbol{0}$. -/
theorem dualZMatrix_minEig_subgrad_ineq
    {lam nu z₁ z₃ lam' nu' z₁' z₃' : ℝ} {z₂ z₂' : ℂ} {q₂ : Fin 2 → ℂ} {μ μ' : ℝ}
    (hμ : μ = RCLike.re (star q₂ ⬝ᵥ (dualZMatrix z₁ z₂ z₃ *ᵥ q₂)))
    (hμ' : ∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 →
      μ' ≤ RCLike.re (star q ⬝ᵥ (dualZMatrix z₁' z₂' z₃' *ᵥ q)))
    (hq₂ : star q₂ ⬝ᵥ q₂ = 1) :
    -μ + dualVecInner (pointDualSubgradZ q₂)
        (lam' - lam, nu' - nu, z₁' - z₁, z₂' - z₂, z₃' - z₃) ≤ -μ' := by
  rw [hμ, ← neg_re_quadForm_dualZMatrix_sub_eq_dualVecInner lam' nu' z₁' z₃' lam nu z₁ z₃ z₂' z₂ q₂]
  linarith [hμ' q₂ hq₂]

/-- Literal $z_2$-component printed at line 300 for $g(\lambda, \nu, \boldsymbol{Z})$. -/
noncomputable def pointDualSubgradObjLiteralZ2 {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) : ℂ :=
  (Adotᴴ * A * S + Aᴴ * Adot * S).trace + Complex.I * (Adotᴴ * A * S - Aᴴ * Adot * S).trace
theorem pointDualSubgradObjLiteralZ2_def {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    pointDualSubgradObjLiteralZ2 A Adot S = (Adotᴴ * A * S + Aᴴ * Adot * S).trace +
      Complex.I * (Adotᴴ * A * S - Aᴴ * Adot * S).trace := by rfl
@[simp, grind =]
theorem pointDualSubgradObjLiteralZ2_apply {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    pointDualSubgradObjLiteralZ2 A Adot S = (Adotᴴ * A * S + Aᴴ * Adot * S).trace +
      Complex.I * (Adotᴴ * A * S - Aᴴ * Adot * S).trace := by rfl

/-- Literal $z_2$-component printed at line 305 for $\boldsymbol{D} \succeq \boldsymbol{0}$. -/
noncomputable def pointDualSubgradDLiteralZ2 {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (q₁ : Fin M → ℂ) : ℂ :=
  (star q₁ ⬝ᵥ ((Adotᴴ * A + Aᴴ * Adot) *ᵥ q₁)) +
    Complex.I * (star q₁ ⬝ᵥ ((Adotᴴ * A - Aᴴ * Adot) *ᵥ q₁))
theorem pointDualSubgradDLiteralZ2_def {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (q₁ : Fin M → ℂ) :
    pointDualSubgradDLiteralZ2 A Adot q₁ = (star q₁ ⬝ᵥ ((Adotᴴ * A + Aᴴ * Adot) *ᵥ q₁)) +
      Complex.I * (star q₁ ⬝ᵥ ((Adotᴴ * A - Aᴴ * Adot) *ᵥ q₁)) := by rfl
@[simp, grind =]
theorem pointDualSubgradDLiteralZ2_apply {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
    (q₁ : Fin M → ℂ) :
    pointDualSubgradDLiteralZ2 A Adot q₁ = (star q₁ ⬝ᵥ ((Adotᴴ * A + Aᴴ * Adot) *ᵥ q₁)) +
      Complex.I * (star q₁ ⬝ᵥ ((Adotᴴ * A - Aᴴ * Adot) *ᵥ q₁)) := by rfl

/-- Literal $z_2$-component printed at line 310 for $\boldsymbol{Z} \succeq \boldsymbol{0}$. -/
noncomputable def pointDualSubgradZLiteralZ2 (q₂ : Fin 2 → ℂ) : ℂ :=
  -(star (q₂ 0) * q₂ 1 + star (q₂ 1) * q₂ 0) -
    Complex.I * (star (q₂ 0) * q₂ 1 - star (q₂ 1) * q₂ 0)
theorem pointDualSubgradZLiteralZ2_def (q₂ : Fin 2 → ℂ) :
    pointDualSubgradZLiteralZ2 q₂ = -(star (q₂ 0) * q₂ 1 + star (q₂ 1) * q₂ 0) -
      Complex.I * (star (q₂ 0) * q₂ 1 - star (q₂ 1) * q₂ 0) := by rfl
@[simp, grind =]
theorem pointDualSubgradZLiteralZ2_apply (q₂ : Fin 2 → ℂ) :
    pointDualSubgradZLiteralZ2 q₂ = -(star (q₂ 0) * q₂ 1 + star (q₂ 1) * q₂ 0) -
      Complex.I * (star (q₂ 0) * q₂ 1 - star (q₂ 1) * q₂ 0) := by rfl

private lemma literal_z2_eq_real (w : ℂ) :
    (w + star w) + Complex.I * (w - star w) = ((2 * w.re - 2 * w.im : ℝ) : ℂ) := by
  apply Complex.ext <;> simp; ring

private lemma inner_real_of_im_zero_mul_I {s : ℂ} (hs : s.im = 0) (t : ℝ) :
    inner ℝ s ((t : ℂ) * Complex.I) = 0 := by
  rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, hs]; simp

private lemma logb2_linear_bound {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    let p := (a * Real.log 2)⁻¹ - 1 / 2
    0 < p → Real.logb 2 (1 + 2 * x) - a * x ≤ Real.logb 2 (1 + 2 * p) - a * p := by
  intro p hp; have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1p : 1 + 2 * p = 2 / (a * Real.log 2) := by
    dsimp [p]; field_simp [ha.ne', hlog2.ne']; ring
  have h1p_pos : 0 < 1 + 2 * p := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 + 2 * x) h1p_pos)
  rw [Real.log_div (by linarith) h1p_pos.ne'] at hlog
  have hfrac : (1 + 2 * x) / (1 + 2 * p) - 1 = a * Real.log 2 * (x - p) := by
    dsimp [p]; rw [h1p]; field_simp [ha.ne', hlog2.ne']; ring
  rw [hfrac] at hlog
  have hdiv := div_le_div_of_nonneg_right hlog hlog2.le
  simp only [Real.logb, sub_div] at *
  rw [mul_right_comm, mul_div_cancel_right₀ _ hlog2.ne'] at hdiv; linarith

private lemma ulaSteeringVec_two_zero : ulaSteeringVec 2 0 = ![1, 1] := by
  ext k; fin_cases k <;> simp [ulaSteeringVec_apply]

private lemma ulaSteeringDerivVec_two_zero :
    ulaSteeringDerivVec 2 0 =
      ![((-Real.pi / 2 : ℝ) : ℂ) * Complex.I, ((Real.pi / 2 : ℝ) : ℂ) * Complex.I] := by
  ext k; fin_cases k <;> simp [ulaSteeringDerivVec_apply, ulaPhaseOffset_apply, mul_comm] <;> ring

private lemma pointDualD_ula2_diag (c : ℝ) :
    pointDualD 2 2 1 (pointTargetSteeringMatrix 2 2 0) (pointTargetDerivMatrix 2 2 0) 0 0 1 0 0
      ((c : ℂ) * Complex.I) =
      Matrix.diagonal ![(1 + 2 * c * Real.pi : ℂ), (1 - 2 * c * Real.pi : ℂ)] := by
  rw [pointDualD_ula, ulaSteeringVec_two_zero, ulaSteeringDerivVec_two_zero]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [map_ofNat] <;> ring_nf <;> simp [Complex.I_sq]

/-- **Section IV-B Erratum (lines 300, 305, 310)**: all three literal printed $z_2$ subgradient
formulas have zero imaginary part and violate the complex subgradient inequality along
`Complex.I`, with concrete ULA and $2 \times 2$ counterexample witnesses. -/
theorem pointDualSubgrad_literal_im_zero_and_counterexample :
    (∀ {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ) {S : Matrix (Fin M) (Fin M) ℂ},
      S.IsHermitian → (pointDualSubgradObjLiteralZ2 A Adot S).im = 0) ∧
    (∀ {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (q₁ : Fin M → ℂ),
      (pointDualSubgradDLiteralZ2 A Adot q₁).im = 0) ∧
    (∀ q₂ : Fin 2 → ℂ, (pointDualSubgradZLiteralZ2 q₂).im = 0) ∧
    (∃ (H_ID : Matrix (Fin 1) (Fin 2) ℂ) (H_EH : Matrix (Fin 1) (Fin 2) ℂ)
      (S_star : Matrix (Fin 2) (Fin 2) ℂ) (z₂' : ℂ),
      let A := pointTargetSteeringMatrix 2 2 0; let Adot := pointTargetDerivMatrix 2 2 0
      S_star.PosSemidef ∧ (∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
        pointLagrangian (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 0 S ≤
          pointLagrangian (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 0 S_star) ∧
      pointDualFn (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 z₂' <
        pointDualFn (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 0 +
          inner ℝ (pointDualSubgradObjLiteralZ2 A Adot S_star) (z₂' - 0)) ∧
    (∃ (H_EH : Matrix (Fin 1) (Fin 2) ℂ) (q₁ : Fin 2 → ℂ) (z₂' : ℂ) (μ μ' : ℝ),
      let A := pointTargetSteeringMatrix 2 2 0; let Adot := pointTargetDerivMatrix 2 2 0
      let D := pointDualD 2 2 1 A Adot H_EH (1 / 2) 1 0 0 0
      let D' := pointDualD 2 2 1 A Adot H_EH (1 / 2) 1 0 0 z₂'
      star q₁ ⬝ᵥ q₁ = 1 ∧ μ = RCLike.re (star q₁ ⬝ᵥ (D *ᵥ q₁)) ∧
      (∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 → μ ≤ RCLike.re (star q ⬝ᵥ (D *ᵥ q))) ∧
      (∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 → μ' ≤ RCLike.re (star q ⬝ᵥ (D' *ᵥ q))) ∧
      -μ' < -μ + inner ℝ (pointDualSubgradDLiteralZ2 A Adot q₁) (z₂' - 0)) ∧
    (∃ (q₂ : Fin 2 → ℂ) (z₂' : ℂ) (μ μ' : ℝ),
      let Z := dualZMatrix 1 (Complex.I / 2) 1; let Z' := dualZMatrix 1 z₂' 1
      star q₂ ⬝ᵥ q₂ = 1 ∧ μ = RCLike.re (star q₂ ⬝ᵥ (Z *ᵥ q₂)) ∧
      (∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 → μ ≤ RCLike.re (star q ⬝ᵥ (Z *ᵥ q))) ∧
      (∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 → μ' ≤ RCLike.re (star q ⬝ᵥ (Z' *ᵥ q))) ∧
      -μ' < -μ + inner ℝ (pointDualSubgradZLiteralZ2 q₂) (z₂' - Complex.I / 2)) := by
  have him1 : ∀ {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ)
      {S : Matrix (Fin M) (Fin M) ℂ},
      S.IsHermitian → (pointDualSubgradObjLiteralZ2 A Adot S).im = 0 := by
    intro M N_S A Adot S hS
    have hstar : (Aᴴ * Adot * S).trace = star (Adotᴴ * A * S).trace := by
      symm; rw [← Matrix.trace_conjTranspose, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, hS.eq]; exact Matrix.trace_mul_comm _ _
    rw [pointDualSubgradObjLiteralZ2_def, Matrix.trace_add, Matrix.trace_sub, hstar,
      literal_z2_eq_real, Complex.ofReal_im]
  have him2 : ∀ {M N_S : ℕ} (A Adot : Matrix (Fin N_S) (Fin M) ℂ) (q₁ : Fin M → ℂ),
      (pointDualSubgradDLiteralZ2 A Adot q₁).im = 0 := fun A Adot q₁ ↦ by
    have hstar : star q₁ ⬝ᵥ ((Aᴴ * Adot) *ᵥ q₁) = star (star q₁ ⬝ᵥ ((Adotᴴ * A) *ᵥ q₁)) := by
      symm; rw [star_dotProduct, star_star, Matrix.star_mulVec, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
    rw [pointDualSubgradDLiteralZ2_def, Matrix.add_mulVec, Matrix.sub_mulVec, dotProduct_add,
      dotProduct_sub, hstar, literal_z2_eq_real, Complex.ofReal_im]
  have him3 : ∀ q₂ : Fin 2 → ℂ, (pointDualSubgradZLiteralZ2 q₂).im = 0 := fun q₂ ↦ by
    have hstar : star (q₂ 1) * q₂ 0 = star (star (q₂ 0) * q₂ 1) := by
      rw [star_mul, star_star, mul_comm]
    rw [pointDualSubgradZLiteralZ2_def, hstar,
      show -(star (q₂ 0) * q₂ 1 + star (star (q₂ 0) * q₂ 1)) -
        Complex.I * (star (q₂ 0) * q₂ 1 - star (star (q₂ 0) * q₂ 1)) =
        -((star (q₂ 0) * q₂ 1 + star (star (q₂ 0) * q₂ 1)) +
          Complex.I * (star (q₂ 0) * q₂ 1 - star (star (q₂ 0) * q₂ 1))) by ring,
      literal_z2_eq_real, ← Complex.ofReal_neg, Complex.ofReal_im]
  refine ⟨him1, him2, him3, ?_, ?_, ?_⟩
  · let H_ID : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]; let H_EH : Matrix (Fin 1) (Fin 2) ℂ := 0
    let A := pointTargetSteeringMatrix 2 2 0; let Adot := pointTargetDerivMatrix 2 2 0
    let p0 : ℝ := (Real.log 2)⁻¹ - 1 / 2
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_lt : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (one_ne_zero)])
    have hp0_pos : 0 < p0 := by
      have : 1 < (Real.log 2)⁻¹ := (one_lt_inv₀ hlog2).mpr hlog_lt
      dsimp [p0]; linarith
    let S_star : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(p0 : ℂ), 0]
    have hS_star_psd : S_star.PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> simp [hp0_pos.le]
    have hrate_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
        achievableRate (1 / 2) H_ID S = Real.logb 2 (1 + 2 * RCLike.re (S 0 0)) := fun S hS ↦ by
      have him : (S 0 0).im = 0 := (Complex.le_def.mp (hS.diag_nonneg (i := 0))).2.symm
      have hmat_entry : (H_ID * S * H_IDᴴ) 0 0 = S 0 0 := by
        simp only [H_ID, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, one_mul, zero_mul,
          add_zero, star_one, star_zero, mul_one, mul_zero]
      have hmat : 1 + ((1 / (1 / 2 : ℝ) : ℝ) : ℂ) • (H_ID * S * H_IDᴴ) =
          !![((1 + 2 * RCLike.re (S 0 0) : ℝ) : ℂ)] := by
        ext i j; obtain rfl : i = 0 := Fin.eq_zero i; obtain rfl : j = 0 := Fin.eq_zero j
        rw [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, hmat_entry, smul_eq_mul]
        apply Complex.ext <;> simp [him]
      rw [achievableRate_def, hmat, Matrix.det_fin_one]; simp
    have hD0 : pointDualD 2 2 1 A Adot H_EH 0 1 0 0 0 = 1 := by
      dsimp [A, Adot, H_EH]
      rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) * Complex.I by simp, pointDualD_ula2_diag 0]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hMax : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef →
        pointLagrangian (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 0 S ≤
          pointLagrangian (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 0 S_star := fun S hS ↦ by
      have h00 : 0 ≤ RCLike.re (S 0 0) := (Complex.le_def.mp (hS.diag_nonneg (i := 0))).1
      have h11 : 0 ≤ RCLike.re (S 1 1) := (Complex.le_def.mp (hS.diag_nonneg (i := 1))).1
      have htr : RCLike.re S.trace = RCLike.re (S 0 0) + RCLike.re (S 1 1) := by
        simp [Matrix.trace, Fin.sum_univ_two]
      have htr_s : RCLike.re S_star.trace = p0 := by simp [S_star, Matrix.trace, Fin.sum_univ_two]
      have h00_s : RCLike.re (S_star 0 0) = p0 := by simp [S_star]
      rw [pointLagrangian_def, pointLagrangian_def, hD0, Matrix.one_mul, Matrix.one_mul,
        hrate_eq S hS, hrate_eq S_star hS_star_psd, htr, htr_s, h00_s]
      have hbd := logb2_linear_bound zero_lt_one h00 (by simpa [one_mul, p0] using hp0_pos)
      dsimp only [p0] at *; simp only [one_mul, zero_mul, zero_div, sub_zero] at hbd ⊢; linarith
    let c : ℝ := 1 / 16; let z₂' : ℂ := ((c : ℝ) : ℂ) * Complex.I
    let d₀ : ℝ := 1 + 2 * c * Real.pi; let d₁ : ℝ := 1 - 2 * c * Real.pi
    have hd₀_gt : 1 < d₀ := by dsimp [d₀, c]; linarith [Real.pi_pos]
    have hd₁_pos : 0 < d₁ := by dsimp [d₁, c]; linarith [Real.pi_lt_four]
    have hD' : pointDualD 2 2 1 A Adot H_EH 0 1 0 0 z₂' =
        Matrix.diagonal ![(d₀ : ℂ), (d₁ : ℂ)] := by
      dsimp [A, Adot, H_EH, z₂', d₀, d₁]; rw [pointDualD_ula2_diag c]; push_cast; rfl
    let p' : ℝ := (d₀ * Real.log 2)⁻¹ - 1 / 2
    have hp'_pos : 0 < p' := by
      have hd₀_lt : d₀ < 3 / 2 := by dsimp [d₀, c]; linarith [Real.pi_lt_four]
      have hprod : d₀ * Real.log 2 < 2 := by nlinarith
      have hinv : 1 / 2 < (d₀ * Real.log 2)⁻¹ := by
        rw [← one_div]
        exact (one_div_lt_one_div (by norm_num) (mul_pos (by linarith) hlog2)).mpr hprod
      dsimp [p']; linarith
    have hdual' : pointDualFn (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 z₂' ≤
        Real.logb 2 (1 + 2 * p') - d₀ * p' + 1 := by
      rw [pointDualFn_def]; refine csSup_le ⟨_, ⟨0, Matrix.PosSemidef.zero, rfl⟩⟩ ?_
      rintro _ ⟨S, hS, rfl⟩
      have h00 : 0 ≤ RCLike.re (S 0 0) := (Complex.le_def.mp (hS.diag_nonneg (i := 0))).1
      have h11 : 0 ≤ RCLike.re (S 1 1) := (Complex.le_def.mp (hS.diag_nonneg (i := 1))).1
      have htr : RCLike.re (pointDualD 2 2 1 A Adot H_EH 0 1 0 0 z₂' * S).trace =
          d₀ * RCLike.re (S 0 0) + d₁ * RCLike.re (S 1 1) := by
        rw [hD']; simp [Matrix.trace, Fin.sum_univ_two]
      dsimp only []; rw [pointLagrangian_def, hrate_eq S hS, htr]
      simp only [zero_mul, one_mul, zero_div, sub_zero]
      have hbd := logb2_linear_bound (by linarith : 0 < d₀) h00 hp'_pos
      dsimp only [p']; linarith [hbd, mul_nonneg hd₁_pos.le h11]
    have hstrict : Real.logb 2 (1 + 2 * p') - d₀ * p' < Real.logb 2 (1 + 2 * p0) - 1 * p0 := by
      have h1 := logb2_linear_bound zero_lt_one hp'_pos.le (by simpa [one_mul, p0] using hp0_pos)
      have h2 : 1 * p' < d₀ * p' := mul_lt_mul_of_pos_right hd₀_gt hp'_pos
      simp only [one_mul] at h1 ⊢; dsimp only [p0]; linarith
    have hL_star : pointLagrangian (1 / 2) H_ID A Adot H_EH 0 1 1 0 1 0 0 0 S_star =
        Real.logb 2 (1 + 2 * p0) - 1 * p0 + 1 := by
      rw [pointLagrangian_def, hD0, Matrix.one_mul, hrate_eq S_star hS_star_psd]
      simp [S_star, Matrix.trace, Fin.sum_univ_two]
    refine ⟨H_ID, H_EH, S_star, z₂', hS_star_psd, hMax, ?_⟩
    rw [pointDualFn_eq_of_isMax hS_star_psd hMax, sub_zero,
      inner_real_of_im_zero_mul_I (him1 A Adot hS_star_psd.isHermitian) c, add_zero, hL_star]
    linarith
  · let H_EH : Matrix (Fin 1) (Fin 2) ℂ := !![0, 1]; let q₁ : Fin 2 → ℂ := ![0, 1]
    let c : ℝ := -1 / 16; let z₂' : ℂ := ((c : ℝ) : ℂ) * Complex.I
    let A := pointTargetSteeringMatrix 2 2 0; let Adot := pointTargetDerivMatrix 2 2 0
    let D := pointDualD 2 2 1 A Adot H_EH (1 / 2) 1 0 0 0
    let D' := pointDualD 2 2 1 A Adot H_EH (1 / 2) 1 0 0 z₂'
    have hq₁ : star q₁ ⬝ᵥ q₁ = 1 := by simp [q₁, dotProduct]
    have hD_sub : ∀ (z : ℂ), pointDualD 2 2 1 A Adot H_EH (1 / 2) 1 0 0 z =
        pointDualD 2 2 1 A Adot 0 0 1 0 0 z -
          (((1 / 2 : ℝ) : ℂ) • (H_EHᴴ * H_EH)) := fun z ↦ by
      rw [pointDualD_def, pointDualD_def]
      simp only [Complex.ofReal_zero, zero_smul, sub_zero]; abel
    have hHH : (((1 / 2 : ℝ) : ℂ) • (H_EHᴴ * H_EH)) = Matrix.diagonal ![0, (1 / 2 : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [H_EH, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hD_eq : D = Matrix.diagonal ![((1 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] := by
      dsimp [D, A, Adot]
      rw [hD_sub, hHH, show (0 : ℂ) = ((0 : ℝ) : ℂ) * Complex.I by simp, pointDualD_ula2_diag 0]
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    have hD'_eq : D' = Matrix.diagonal
        ![((1 - Real.pi / 8 : ℝ) : ℂ), ((1 / 2 + Real.pi / 8 : ℝ) : ℂ)] := by
      dsimp [D', A, Adot]; rw [hD_sub, hHH, pointDualD_ula2_diag c]
      ext i j; fin_cases i <;> fin_cases j <;> simp [c] <;> ring
    have hmin : ∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 →
        (1 / 2 : ℝ) ≤ RCLike.re (star q ⬝ᵥ (D *ᵥ q)) := fun q hq ↦ by
      have hsum := unit_normSq_sum_fin2 hq
      rw [hD_eq, re_quad_diag2]; linarith [sq_nonneg ‖q 0‖]
    have hmin' : ∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 →
        (1 - Real.pi / 8 : ℝ) ≤ RCLike.re (star q ⬝ᵥ (D' *ᵥ q)) := fun q hq ↦ by
      have hsum := unit_normSq_sum_fin2 hq
      rw [hD'_eq, re_quad_diag2]; nlinarith [sq_nonneg ‖q 1‖, Real.pi_gt_three]
    refine ⟨H_EH, q₁, z₂', 1 / 2, 1 - Real.pi / 8, hq₁,
      by change 1 / 2 = RCLike.re (star q₁ ⬝ᵥ (D *ᵥ q₁)); rw [hD_eq]; simp [q₁, dotProduct, mulVec],
      hmin, hmin', ?_⟩
    change -(1 - Real.pi / 8) < -(1 / 2) + inner ℝ (pointDualSubgradDLiteralZ2 A Adot q₁) (z₂' - 0)
    rw [sub_zero, inner_real_of_im_zero_mul_I (him2 A Adot q₁) c, add_zero]
    linarith [Real.pi_lt_four]
  · let s2 := (Real.sqrt 2)⁻¹; let q₂ : Fin 2 → ℂ := ![(s2 : ℂ), (s2 : ℂ) * Complex.I]
    let Z := dualZMatrix 1 (Complex.I / 2) 1; let Z' := dualZMatrix 1 0 1
    have hs2_sq : s2 ^ 2 = 1 / 2 := by
      dsimp [s2]; rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hq₂ : star q₂ ⬝ᵥ q₂ = 1 := by
      simp only [q₂, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
      rw [show (s2 : ℂ) * (s2 : ℂ) + (s2 : ℂ) * (-Complex.I) * ((s2 : ℂ) * Complex.I) =
        ((2 * s2 ^ 2 : ℝ) : ℂ) by push_cast; linear_combination -((s2 : ℂ) ^ 2) * Complex.I_sq,
        hs2_sq]; norm_num
    have hZ_quad : ∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 →
        RCLike.re (star q ⬝ᵥ (Z *ᵥ q)) = (1 + ‖q 0 + Complex.I * q 1‖ ^ 2) / 2 := fun q hq ↦ by
      have hsum := unit_normSq_sum_fin2 hq
      have hnorm : ‖q 0 + Complex.I * q 1‖ ^ 2 =
          ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 + 2 * RCLike.re (Complex.I * (star (q 0) * q 1)) := by
        simp only [Complex.sq_norm, Complex.normSq_apply, RCLike.re_to_complex, Complex.add_re,
          Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
      have hmid : RCLike.re ((Complex.I / 2) * (star (q 0) * q 1) +
          star (Complex.I / 2) * star (star (q 0) * q 1)) =
          RCLike.re (Complex.I * (star (q 0) * q 1)) := by
        simp only [RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.I_re, Complex.I_im]; ring
      rw [re_quad_dualZ, hmid]; linarith
    have hZ_q₂ : RCLike.re (star q₂ ⬝ᵥ (Z *ᵥ q₂)) = 1 / 2 := by
      rw [hZ_quad q₂ hq₂, show q₂ 0 + Complex.I * q₂ 1 = 0 by
        simp only [q₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (s2 : ℂ) * Complex.I_sq]
      simp
    have hZ'_q : ∀ q : Fin 2 → ℂ, star q ⬝ᵥ q = 1 →
        (1 : ℝ) ≤ RCLike.re (star q ⬝ᵥ (Z' *ᵥ q)) := fun q hq ↦ by
      rw [re_quad_dualZ, zero_mul, star_zero, zero_mul, add_zero, map_zero, add_zero, one_mul,
        one_mul, unit_normSq_sum_fin2 hq]
    refine ⟨q₂, 0, 1 / 2, 1, hq₂, hZ_q₂.symm, fun q hq ↦ by
      change 1 / 2 ≤ RCLike.re (star q ⬝ᵥ (Z *ᵥ q))
      rw [← hZ_q₂, hZ_quad q hq]; linarith [sq_nonneg ‖q 0 + Complex.I * q 1‖], hZ'_q, ?_⟩
    rw [zero_sub, show -(Complex.I / 2) = ((-1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      inner_real_of_im_zero_mul_I (him3 q₂) (-1 / 2), add_zero]
    norm_num


end Papers.arxiv_2211_10605
