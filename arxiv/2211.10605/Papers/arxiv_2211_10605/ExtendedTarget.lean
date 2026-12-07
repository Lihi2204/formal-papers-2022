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

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2211_10605.SystemModel

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Extended-Target Matrix Inequalities, CRB Reformulation, and Global C-min Optimality

This module formalizes the extended-target Cramér–Rao bound threshold reformulation (Section V-A,
eq. (27)), the block-diagonal and diagonal inverse-trace inequalities (Appendix B, Lemmas 2 & 3),
and global extended-target C-min optimality (Section III-A) of Yilong Chen, Haocheng Hua, Jie Xu,
and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
Communication, and Powering"* (`arXiv:2211.10605v2`) in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_10605.re_det_le_of_posDef_le`, `posDef_fromBlocks_diag`,
  `posDef_fromBlocks_diag_iff`, `posDef_smul_one_iff`, `div_le_sum_inv_of_pos`,
  `two_mul_sqrt_le_mul_add_div`, `mul_add_div_sqrt_eq`:
  positive-definite determinant monotonicity, block-diagonal positive definiteness, harmonic
  inequality, and scalar AM-GM bounds.
* `Papers.arxiv_2211_10605.Γ_S2`, `Γ_S2_def`, `extendedTargetCRB_le_iff`:
  inverse-trace CRB threshold reformulation $\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}^{-1}) \le
  \Gamma_{\mathrm{S},2}$.
* `Papers.arxiv_2211_10605.trace_inv_fromBlocks_diag`, `trace_inv_fromBlocks_diag_smul_one`,
  `trace_inv_fromBlocks_diag_le`, `trace_inv_fromBlocks_diag_lt`:
  block-diagonal inverse-trace splitting, Lemma 2, and strict inequality for nonzero coupling.
* `Papers.arxiv_2211_10605.trace_inv_diagonal_le_trace_inv`,
  `trace_inv_diagonal_matrix_le_trace_inv`, `div_re_trace_le_re_trace_inv`:
  Lemma 3 diagonal inverse-trace inequality and its diagonal-averaging corollary.
* `Papers.arxiv_2211_10605.extendedCMinValue_le_extendedTargetCRB`,
  `extendedTargetCRB_eq_extendedCMinValue_iff`,
  `extendedTargetCRB_eq_extendedCMinValue_iff_diag`,
  `extendedCMinValue_lt_extendedTargetCRB_of_ne`,
  `extendedCMinValue_lt_extendedTargetCRB_of_trace_lt`:
  general extended-target C-min optimality $\mathrm{CRB}_{\mathrm{min},2} \le
  \mathrm{CRB}_2(\boldsymbol{S})$, equality iff $\boldsymbol{S} = \frac{P}{M}\boldsymbol{I}_M$,
  and strictness away from the C-min covariance or under strict power budget slack.

## Source correspondence

* Section III-A: `extendedCMinValue_le_extendedTargetCRB`,
  `extendedTargetCRB_eq_extendedCMinValue_iff`,
  `extendedTargetCRB_eq_extendedCMinValue_iff_diag`,
  `extendedCMinValue_lt_extendedTargetCRB_of_ne`,
  `extendedCMinValue_lt_extendedTargetCRB_of_trace_lt`
* Section V-A, eq. (27): `Γ_S2`, `Γ_S2_def`,
  `extendedTargetCRB_le_iff`
* Appendix B, Lemmas 2 & 3: `posDef_fromBlocks_diag`,
  `posDef_fromBlocks_diag_iff`, `trace_inv_fromBlocks_diag`, `trace_inv_fromBlocks_diag_smul_one`,
  `trace_inv_fromBlocks_diag_le`, `trace_inv_fromBlocks_diag_lt`,
  `trace_inv_diagonal_le_trace_inv`, `trace_inv_diagonal_matrix_le_trace_inv`,
  `div_re_trace_le_re_trace_inv`
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder MatrixOrder

/-! ### Helper Matrix, Determinant, and Scalar Inequalities -/

private theorem posDef_iff_re_diag_of_diagonal {n : Type*} [DecidableEq n]
    {d : n → ℝ} : (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosDef ↔ ∀ i, 0 < d i := by
  rw [Matrix.posDef_diagonal_iff]
  refine forall_congr' fun i ↦ ?_
  change (0 : ℂ) < (d i : ℂ) ↔ 0 < d i
  simp [Complex.pos_iff]

/-- Determinant monotonicity on positive definite matrices: if $\boldsymbol{0} \prec
\boldsymbol{A} \preceq \boldsymbol{B}$, then $\mathrm{Re}\,\det(\boldsymbol{A}) \le
\mathrm{Re}\,\det(\boldsymbol{B})$. -/
theorem re_det_le_of_posDef_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.PosDef) (hAB : (B - A).PosSemidef) :
    RCLike.re A.det ≤ RCLike.re B.det := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.isHermitian.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary
  have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  let lam := hA.isHermitian.eigenvalues
  have hlam : ∀ i : Fin n, 0 < lam i := fun i ↦ hA.eigenvalues_pos i
  let DinvSqrt : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal (fun i ↦ (((Real.sqrt (lam i))⁻¹ : ℝ) : ℂ))
  let R : Matrix (Fin n) (Fin n) ℂ := U * DinvSqrt * star U
  have hR_herm : R.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose]
    have hD_herm : DinvSqrtᴴ = DinvSqrt := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [DinvSqrt]
      · simp [DinvSqrt, hij, Ne.symm hij]
    rw [hD_herm, ← Matrix.mul_assoc, ← star_eq_conjTranspose]
  have hA_spec : A = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * star U := by
    conv_lhs => rw [hA.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hRAR : R * A * R = 1 := by
    calc
      R * A * R
        = (U * DinvSqrt * (star U * U) * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * (star U * U) *
            DinvSqrt * star U) := by simp only [R, hA_spec, Matrix.mul_assoc]
      _ = U * (DinvSqrt * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * DinvSqrt) * star U := by
          rw [hU_mul', Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * star U := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one with i
          have hli : 0 < lam i := hlam i
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1
          rw [mul_assoc, mul_left_comm, ← pow_two, inv_pow, Real.sq_sqrt hli.le,
            mul_inv_cancel₀ hli.ne']
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hRBR : R * B * R = 1 + R * (B - A) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hRAR, add_sub_cancel]
  have hpsd_diff : (R * (B - A) * R).PosSemidef := by
    simpa [hR_herm.eq] using hAB.mul_mul_conjTranspose_same R
  have hdet_one_le : 1 ≤ RCLike.re (R * B * R).det := by
    rw [hRBR]; exact one_le_re_det_one_add_of_posSemidef hpsd_diff
  have hR_det : R.det = (((∏ i : Fin n, (Real.sqrt (lam i))⁻¹ : ℝ) : ℂ)) := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU_mul, Matrix.det_one,
      one_mul, Matrix.det_diagonal]; simp
  have hA_det : A.det = (((∏ i : Fin n, lam i : ℝ) : ℂ)) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]; simp [lam]
  have hprod_pos : 0 < ∏ i : Fin n, lam i := Finset.prod_pos fun i _ ↦ hlam i
  have hR_sq_det : R.det * R.det = A.det⁻¹ := by
    rw [hR_det, hA_det, ← Complex.ofReal_mul, ← Complex.ofReal_inv]
    congr 1
    rw [← Finset.prod_mul_distrib, (Finset.prod_inv_distrib (f := lam)).symm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (hlam i).le]
  have hRBR_det : (R * B * R).det = A.det⁻¹ * B.det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hR_sq_det]
  have hRBR_re : RCLike.re (R * B * R).det = (∏ i : Fin n, lam i)⁻¹ * RCLike.re B.det := by
    rw [hRBR_det, hA_det, ← Complex.ofReal_inv, RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl
  rw [hRBR_re] at hdet_one_le
  have hA_re : RCLike.re A.det = ∏ i : Fin n, lam i := by rw [hA_det]; rfl
  rw [hA_re]
  calc
    ∏ i : Fin n, lam i = (∏ i : Fin n, lam i) * 1 := (mul_one _).symm
    _ ≤ (∏ i : Fin n, lam i) * ((∏ i : Fin n, lam i)⁻¹ * RCLike.re B.det) :=
        mul_le_mul_of_nonneg_left hdet_one_le hprod_pos.le
    _ = RCLike.re B.det := by rw [← mul_assoc, mul_inv_cancel₀ hprod_pos.ne', one_mul]

private theorem trace_fromBlocks {l m : Type*} [Fintype l] [Fintype m]
    (A : Matrix l l ℂ) (B : Matrix l m ℂ) (C : Matrix m l ℂ) (D : Matrix m m ℂ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- The top-left diagonal block of a positive definite block matrix is positive definite. -/
theorem posDef_fromBlocks_fst {r d : ℕ} {S₁ : Matrix (Fin r) (Fin r) ℂ}
    {B : Matrix (Fin r) (Fin d) ℂ} {C : Matrix (Fin d) (Fin r) ℂ} {S₀ : Matrix (Fin d) (Fin d) ℂ}
    (hPos : (Matrix.fromBlocks S₁ B C S₀).PosDef) : S₁.PosDef :=
  (show (Matrix.fromBlocks S₁ B C S₀).submatrix Sum.inl Sum.inl = S₁ from by ext; rfl) ▸
    hPos.submatrix Sum.inl_injective

/-- The bottom-right diagonal block of a positive definite block matrix is positive definite. -/
theorem posDef_fromBlocks_snd {r d : ℕ} {S₁ : Matrix (Fin r) (Fin r) ℂ}
    {B : Matrix (Fin r) (Fin d) ℂ} {C : Matrix (Fin d) (Fin r) ℂ} {S₀ : Matrix (Fin d) (Fin d) ℂ}
    (hPos : (Matrix.fromBlocks S₁ B C S₀).PosDef) : S₀.PosDef :=
  (show (Matrix.fromBlocks S₁ B C S₀).submatrix Sum.inr Sum.inr = S₀ from by ext; rfl) ▸
    hPos.submatrix Sum.inr_injective

/-- Block-diagonal positive definiteness: if $\boldsymbol{S}_1 \succ \boldsymbol{0}$ and
$\boldsymbol{S}_0 \succ \boldsymbol{0}$, then $\mathrm{diag}(\boldsymbol{S}_1, \boldsymbol{S}_0)
\succ \boldsymbol{0}$. -/
theorem posDef_fromBlocks_diag {r d : ℕ} {S₁ : Matrix (Fin r) (Fin r) ℂ}
    {S₀ : Matrix (Fin d) (Fin d) ℂ} (hS₁ : S₁.PosDef) (hS₀ : S₀.PosDef) :
    (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ) 0 S₀).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · simp only [IsHermitian, fromBlocks_conjTranspose, conjTranspose_zero, hS₁.isHermitian.eq,
      hS₀.isHermitian.eq]
  · simp only [fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add, dotProduct_block]
    change 0 < star (x ∘ Sum.inl) ⬝ᵥ (S₁ *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ (S₀ *ᵥ (x ∘ Sum.inr))
    rcases ne_or_eq (x ∘ Sum.inl) 0 with hx₁ | hx₁
    · exact add_pos_of_pos_of_nonneg (hS₁.dotProduct_mulVec_pos hx₁)
        (hS₀.posSemidef.dotProduct_mulVec_nonneg _)
    · have hx₂ : x ∘ Sum.inr ≠ 0 := by
        intro h2
        apply hx
        ext (i | j)
        · exact congrFun hx₁ i
        · exact congrFun h2 j
      exact add_pos_of_nonneg_of_pos (hS₁.posSemidef.dotProduct_mulVec_nonneg _)
        (hS₀.dotProduct_mulVec_pos hx₂)

/-- A block-diagonal matrix $\mathrm{diag}(\boldsymbol{S}_1, \boldsymbol{S}_0)$ is positive
definite if and only if both diagonal blocks $\boldsymbol{S}_1$ and $\boldsymbol{S}_0$ are
positive definite. -/
theorem posDef_fromBlocks_diag_iff {r d : ℕ} {S₁ : Matrix (Fin r) (Fin r) ℂ}
    {S₀ : Matrix (Fin d) (Fin d) ℂ} :
    (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ) 0 S₀).PosDef ↔
      S₁.PosDef ∧ S₀.PosDef :=
  ⟨fun h ↦ ⟨posDef_fromBlocks_fst h, posDef_fromBlocks_snd h⟩,
    fun ⟨h₁, h₀⟩ ↦ posDef_fromBlocks_diag h₁ h₀⟩

/-- For $d > 0$, the scaled identity matrix $p_0 \boldsymbol{I}_d$ is positive definite if and
only if $p_0 > 0$. -/
theorem posDef_smul_one_iff {d : ℕ} (hd : 0 < d) (p₀ : ℝ) :
    ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef ↔ 0 < p₀ := by
  have hdiag : (p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun _ : Fin d ↦ (p₀ : ℂ)) := Matrix.smul_one_eq_diagonal (p₀ : ℂ)
  rw [hdiag, posDef_iff_re_diag_of_diagonal]
  exact ⟨fun h ↦ h ⟨0, hd⟩, fun hp _ ↦ hp⟩

/-- Harmonic inequality for positive finite sequences: for $d > 0$ and $p_i > 0$,
$\frac{d}{p_0} \le \sum_{i=1}^d p_i^{-1}$ where $p_0 = \frac{1}{d}\sum_{i=1}^d p_i$. -/
theorem div_le_sum_inv_of_pos {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ} (hp : ∀ i : Fin d, 0 < p i) :
    let p₀ := (∑ i : Fin d, p i) / (d : ℝ)
    (d : ℝ) / p₀ ≤ ∑ i : Fin d, (p i)⁻¹ ∧ ∑ _i : Fin d, p₀ = ∑ i : Fin d, p i := by
  intro p₀
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hsum_pos : 0 < ∑ i : Fin d, p i := Finset.sum_pos (fun i _ ↦ hp i) Finset.univ_nonempty
  have htitu : (d : ℝ) ^ 2 / ∑ i : Fin d, p i ≤ ∑ i : Fin d, (1 : ℝ) ^ 2 / p i := by
    simpa using Finset.sq_sum_div_le_sum_sq_div (s := Finset.univ)
      (fun _ : Fin d ↦ (1 : ℝ)) (g := p) (fun i _ ↦ hp i)
  refine ⟨?_, ?_⟩
  · calc
      (d : ℝ) / p₀ = (d : ℝ) ^ 2 / ∑ i : Fin d, p i := by
        dsimp [p₀]; field_simp [hd_pos.ne', hsum_pos.ne']
      _ ≤ ∑ i : Fin d, (1 : ℝ) ^ 2 / p i := htitu
      _ = ∑ i : Fin d, (p i)⁻¹ := by simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, p₀]
    exact mul_div_cancel₀ _ hd_pos.ne'

/-- Scalar AM-GM inequality $2\sqrt{\mu\sigma} \le \sigma x + \mu / x$ for $\mu \ge 0$,
$\sigma \ge 0$, and $x > 0$. -/
theorem two_mul_sqrt_le_mul_add_div {μ σ x : ℝ} (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (hx : 0 < x) :
    2 * Real.sqrt (μ * σ) ≤ σ * x + μ / x := by
  have hsq : 0 ≤ (Real.sqrt (σ * x) - Real.sqrt (μ / x)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (σ * x) ^ 2 = σ * x := Real.sq_sqrt (mul_nonneg hσ hx.le)
  have h2 : Real.sqrt (μ / x) ^ 2 = μ / x := Real.sq_sqrt (div_nonneg hμ hx.le)
  have hprod : Real.sqrt (σ * x) * Real.sqrt (μ / x) = Real.sqrt (μ * σ) := by
    rw [← Real.sqrt_mul (mul_nonneg hσ hx.le)]
    congr 1
    field_simp [hx.ne']
  linarith [show (Real.sqrt (σ * x) - Real.sqrt (μ / x)) ^ 2 =
      Real.sqrt (σ * x) ^ 2 + Real.sqrt (μ / x) ^ 2 -
        2 * (Real.sqrt (σ * x) * Real.sqrt (μ / x)) by ring]

/-- Equality in the scalar AM-GM bound holds at $x = \sqrt{\mu / \sigma}$ when $\mu > 0$ and
$\sigma > 0$. -/
theorem mul_add_div_sqrt_eq {μ σ : ℝ} (hμ : 0 < μ) (hσ : 0 < σ) :
    σ * Real.sqrt (μ / σ) + μ / Real.sqrt (μ / σ) = 2 * Real.sqrt (μ * σ) := by
  have h1 : σ * Real.sqrt (μ / σ) = Real.sqrt (μ * σ) := by
    calc
      σ * Real.sqrt (μ / σ) = Real.sqrt (σ ^ 2) * Real.sqrt (μ / σ) := by
        rw [Real.sqrt_sq hσ.le]
      _ = Real.sqrt (σ ^ 2 * (μ / σ)) := (Real.sqrt_mul (sq_nonneg σ) _).symm
      _ = Real.sqrt (μ * σ) := by congr 1; field_simp [hσ.ne']
  have h2 : μ / Real.sqrt (μ / σ) = Real.sqrt (μ * σ) := by
    calc
      μ / Real.sqrt (μ / σ) = Real.sqrt (μ ^ 2) / Real.sqrt (μ / σ) := by
        rw [Real.sqrt_sq hμ.le]
      _ = Real.sqrt (μ ^ 2 / (μ / σ)) := (Real.sqrt_div (sq_nonneg μ) _).symm
      _ = Real.sqrt (μ * σ) := by congr 1; field_simp [hμ.ne', hσ.ne']
  linarith

/-! ### Section V-A & Appendix B: CRB Reformulation, Lemmas 2 & 3, and Proposition 3 -/

/-- Inverse-trace CRB threshold $\Gamma_{\mathrm{S},2} = \frac{L}{\sigma_{\mathrm{S}}^2
N_{\mathrm{S}}} \Gamma_{\mathrm{S}}$ from eq. (27). -/
noncomputable def Γ_S2 (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (Γ_S : ℝ) : ℝ :=
  (L : ℝ) / (σ_S_sq * (N_S : ℝ)) * Γ_S

theorem Γ_S2_def (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (Γ_S : ℝ) :
    Γ_S2 N_S σ_S_sq L Γ_S = (L : ℝ) / (σ_S_sq * (N_S : ℝ)) * Γ_S := by rfl

@[simp, grind =]
theorem Γ_S2_apply (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (Γ_S : ℝ) :
    Γ_S2 N_S σ_S_sq L Γ_S = (L : ℝ) / (σ_S_sq * (N_S : ℝ)) * Γ_S := by rfl

/-- Threshold reformulation: $\mathrm{CRB}_2(\boldsymbol{S}) \le \Gamma_{\mathrm{S}}$ if and
only if $\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}^{-1}) \le \Gamma_{\mathrm{S},2}$. -/
theorem extendedTargetCRB_le_iff {M : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (L : ℕ) (Γ_S : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) (hNS : 0 < N_S) (hσ : 0 < σ_S_sq) (hL : 0 < L) :
    extendedTargetCRB N_S σ_S_sq L S ≤ Γ_S ↔
      RCLike.re S⁻¹.trace ≤ Γ_S2 N_S σ_S_sq L Γ_S := by
  have hc_pos : 0 < σ_S_sq * (N_S : ℝ) / (L : ℝ) :=
    div_pos (mul_pos hσ (Nat.cast_pos.mpr hNS)) (Nat.cast_pos.mpr hL)
  rw [extendedTargetCRB_def, Γ_S2_def, mul_comm _ (RCLike.re S⁻¹.trace), ← le_div_iff₀ hc_pos,
    div_eq_inv_mul, inv_div]

/-- Trace of the inverse of a positive-definite block-diagonal matrix splits as the sum of the
inverse traces of its diagonal blocks. -/
theorem trace_inv_fromBlocks_diag {r d : ℕ} {S₁ : Matrix (Fin r) (Fin r) ℂ}
    {S₀ : Matrix (Fin d) (Fin d) ℂ} (hS₁ : S₁.PosDef) (hS₀ : S₀.PosDef) :
    RCLike.re (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ) 0 S₀)⁻¹.trace =
      RCLike.re S₁⁻¹.trace + RCLike.re S₀⁻¹.trace := by
  rw [inv_fromBlocks_zero₂₁_of_isUnit_iff S₁ 0 S₀ ⟨fun _ ↦ hS₀.isUnit, fun _ ↦ hS₁.isUnit⟩]
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, trace_fromBlocks, map_add]

/-- Inverse trace of a block-diagonal matrix with scaled-identity lower block
$p_0 \boldsymbol{I}_d$ ($p_0 > 0$) equals $\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}_1^{-1}) +
d / p_0$. -/
theorem trace_inv_fromBlocks_diag_smul_one {r d : ℕ} {S₁ : Matrix (Fin r) (Fin r) ℂ}
    {p₀ : ℝ} (hS₁ : S₁.PosDef) (hp₀ : 0 < p₀) :
    RCLike.re (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ) 0
        ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))⁻¹.trace =
      RCLike.re S₁⁻¹.trace + (d : ℝ) / p₀ := by
  have hS₀ : ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef := by
    change (p₀ • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef
    exact PosDef.one.smul hp₀
  rw [trace_inv_fromBlocks_diag hS₁ hS₀]
  have hinv : ((p₀ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))⁻¹ =
      ((p₀⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hp₀.ne', Complex.ofReal_one, one_smul]
  rw [hinv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  simp only [RCLike.re_to_complex, Complex.ofReal_re, inv_mul_eq_div]

private theorem fromBlocks_inv_trace_eq {r d : ℕ} (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ)
    (hPos : (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef) :
    RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace =
      RCLike.re S₁⁻¹.trace + RCLike.re S₀⁻¹.trace +
        RCLike.re ((S₁⁻¹ * B) * (S₀ - Bᴴ * S₁⁻¹ * B)⁻¹ * (S₁⁻¹ * B)ᴴ).trace +
        RCLike.re ((S₀⁻¹ * Bᴴ) * (S₁ - B * S₀⁻¹ * Bᴴ)⁻¹ * (S₀⁻¹ * Bᴴ)ᴴ).trace ∧
      (S₀ - Bᴴ * S₁⁻¹ * B).PosDef ∧
      (S₁ - B * S₀⁻¹ * Bᴴ).PosDef := by
  have hS₁ : S₁.PosDef := posDef_fromBlocks_fst hPos
  have hS₀ : S₀.PosDef := posDef_fromBlocks_snd hPos
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  let _ : Invertible S₀ := hS₀.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks S₁ B Bᴴ S₀) := hPos.isUnit.invertible
  let _ : Invertible (S₀ - Bᴴ * ⅟S₁ * B) := invertibleOfFromBlocks₁₁Invertible S₁ B Bᴴ S₀
  let _ : Invertible (S₁ - B * ⅟S₀ * Bᴴ) := invertibleOfFromBlocks₂₂Invertible S₁ B Bᴴ S₀
  have hF₁_psd : (S₀ - Bᴴ * S₁⁻¹ * B).PosSemidef :=
    (PosDef.fromBlocks₁₁ B S₀ hS₁).mp hPos.posSemidef
  have hF₁_pd : (S₀ - Bᴴ * S₁⁻¹ * B).PosDef := by
    rw [hF₁_psd.posDef_iff_isUnit, ← invOf_eq_nonsing_inv S₁]
    exact isUnit_of_invertible (S₀ - Bᴴ * ⅟S₁ * B)
  have hF₀_psd : (S₁ - B * S₀⁻¹ * Bᴴ).PosSemidef :=
    (PosDef.fromBlocks₂₂ S₁ B hS₀).mp hPos.posSemidef
  have hF₀_pd : (S₁ - B * S₀⁻¹ * Bᴴ).PosDef := by
    rw [hF₀_psd.posDef_iff_isUnit, ← invOf_eq_nonsing_inv S₀]
    exact isUnit_of_invertible (S₁ - B * ⅟S₀ * Bᴴ)
  have h11 : (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.toBlocks₁₁ =
      S₁⁻¹ + S₁⁻¹ * B * (S₀ - Bᴴ * S₁⁻¹ * B)⁻¹ * Bᴴ * S₁⁻¹ := by
    simpa [invOf_eq_nonsing_inv] using
      congrArg Matrix.toBlocks₁₁ (invOf_fromBlocks₁₁_eq S₁ B Bᴴ S₀)
  have h22 : (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.toBlocks₂₂ =
      S₀⁻¹ + S₀⁻¹ * Bᴴ * (S₁ - B * S₀⁻¹ * Bᴴ)⁻¹ * B * S₀⁻¹ := by
    simpa [invOf_eq_nonsing_inv] using
      congrArg Matrix.toBlocks₂₂ (invOf_fromBlocks₂₂_eq S₁ B Bᴴ S₀)
  have hX : (S₁⁻¹ * B)ᴴ = Bᴴ * S₁⁻¹ := by
    rw [conjTranspose_mul, hS₁.inv.isHermitian.eq]
  have hY : (S₀⁻¹ * Bᴴ)ᴴ = B * S₀⁻¹ := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hS₀.inv.isHermitian.eq]
  refine ⟨?_, hF₁_pd, hF₀_pd⟩
  conv_lhs => rw [← fromBlocks_toBlocks (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹]
  rw [trace_fromBlocks, h11, h22, Matrix.trace_add, Matrix.trace_add, map_add, map_add, map_add]
  simp only [Matrix.mul_assoc, hX, hY]
  ring

/-- Block-diagonal inverse-trace inequality (Lemma 2): removing off-diagonal coupling blocks
$\boldsymbol{B}$ from a positive definite block matrix reduces or preserves the inverse trace. -/
theorem trace_inv_fromBlocks_diag_le {r d : ℕ} (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ)
    (hPos : (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef) :
    RCLike.re (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ) 0 S₀)⁻¹.trace ≤
      RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace := by
  obtain ⟨htr, hF₁_pd, hF₀_pd⟩ := fromBlocks_inv_trace_eq S₁ B S₀ hPos
  have h1 : 0 ≤ RCLike.re ((S₁⁻¹ * B) * (S₀ - Bᴴ * S₁⁻¹ * B)⁻¹ * (S₁⁻¹ * B)ᴴ).trace :=
    (RCLike.nonneg_iff.mp
      (hF₁_pd.inv.posSemidef.mul_mul_conjTranspose_same (S₁⁻¹ * B)).trace_nonneg).1
  have h2 : 0 ≤ RCLike.re ((S₀⁻¹ * Bᴴ) * (S₁ - B * S₀⁻¹ * Bᴴ)⁻¹ * (S₀⁻¹ * Bᴴ)ᴴ).trace :=
    (RCLike.nonneg_iff.mp
      (hF₀_pd.inv.posSemidef.mul_mul_conjTranspose_same (S₀⁻¹ * Bᴴ)).trace_nonneg).1
  rw [trace_inv_fromBlocks_diag (posDef_fromBlocks_fst hPos) (posDef_fromBlocks_snd hPos), htr]
  linarith

/-- Strict inequality in Lemma 2 holds whenever the off-diagonal coupling block $\boldsymbol{B}$
is nonzero. -/
theorem trace_inv_fromBlocks_diag_lt {r d : ℕ} (S₁ : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin d) ℂ) (S₀ : Matrix (Fin d) (Fin d) ℂ)
    (hPos : (Matrix.fromBlocks S₁ B Bᴴ S₀).PosDef) (hB : B ≠ 0) :
    RCLike.re (Matrix.fromBlocks S₁ (0 : Matrix (Fin r) (Fin d) ℂ) 0 S₀)⁻¹.trace <
      RCLike.re (Matrix.fromBlocks S₁ B Bᴴ S₀)⁻¹.trace := by
  obtain ⟨htr, hF₁_pd, hF₀_pd⟩ := fromBlocks_inv_trace_eq S₁ B S₀ hPos
  have hS₁ : S₁.PosDef := posDef_fromBlocks_fst hPos
  let _ : Invertible S₁ := hS₁.isUnit.invertible
  let X : Matrix (Fin r) (Fin d) ℂ := S₁⁻¹ * B
  let F₁ : Matrix (Fin d) (Fin d) ℂ := S₀ - Bᴴ * S₁⁻¹ * B
  have hX_ne : X ≠ 0 := fun h0 ↦ hB (by
    calc B = S₁ * S₁⁻¹ * B := by rw [Matrix.mul_inv_of_invertible S₁, Matrix.one_mul]
      _ = S₁ * X := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [h0, Matrix.mul_zero])
  have h_psd1 : (X * F₁⁻¹ * Xᴴ).PosSemidef := hF₁_pd.inv.posSemidef.mul_mul_conjTranspose_same X
  have htr1_pos : 0 < RCLike.re (X * F₁⁻¹ * Xᴴ).trace := by
    have hnz : ∃ i j, X i j ≠ 0 := by by_contra! h; exact hX_ne (Matrix.ext fun i j ↦ h i j)
    obtain ⟨i, j, hij⟩ := hnz
    let v : Fin d → ℂ := star (X i)
    have hv_ne : v ≠ 0 := fun hv ↦ hij (by simpa [v] using congrFun hv j)
    have hdiag_pos : 0 < RCLike.re ((X * F₁⁻¹ * Xᴴ) i i) := by
      have hquad := hF₁_pd.inv.re_dotProduct_pos hv_ne
      have heq : star v ⬝ᵥ (F₁⁻¹ *ᵥ v) = (X * F₁⁻¹ * Xᴴ) i i := by
        simp only [v, dotProduct, mulVec, Matrix.mul_apply, conjTranspose_apply, Pi.star_apply,
          star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
      rwa [heq] at hquad
    simp only [Matrix.trace, Matrix.diag_apply, map_sum]
    exact Finset.sum_pos' (fun k _ ↦ (RCLike.nonneg_iff.mp (h_psd1.diag_nonneg (i := k))).1)
      ⟨i, Finset.mem_univ i, hdiag_pos⟩
  have h2 : 0 ≤ RCLike.re ((S₀⁻¹ * Bᴴ) * (S₁ - B * S₀⁻¹ * Bᴴ)⁻¹ * (S₀⁻¹ * Bᴴ)ᴴ).trace :=
    (RCLike.nonneg_iff.mp
      (hF₀_pd.inv.posSemidef.mul_mul_conjTranspose_same (S₀⁻¹ * Bᴴ)).trace_nonneg).1
  rw [trace_inv_fromBlocks_diag hS₁ (posDef_fromBlocks_snd hPos), htr]
  linarith

/-- All diagonal entries of a positive definite matrix have strictly positive real part. -/
theorem diag_re_pos_of_posDef {k : ℕ} {S₀ : Matrix (Fin k) (Fin k) ℂ}
    (hS₀ : S₀.PosDef) (i : Fin k) : 0 < RCLike.re (S₀ i i) :=
  (Complex.pos_iff.mp hS₀.diag_pos).1

/-- The diagonal extraction $\mathrm{diag}(S_{0,11}, \dots, S_{0,kk})$ of a positive definite
matrix is positive definite. -/
theorem posDef_diagonal_re_diag {k : ℕ} {S₀ : Matrix (Fin k) (Fin k) ℂ} (hS₀ : S₀.PosDef) :
    (Matrix.diagonal (fun i ↦ ((RCLike.re (S₀ i i) : ℝ) : ℂ))).PosDef :=
  posDef_iff_re_diag_of_diagonal.mpr (diag_re_pos_of_posDef hS₀)

/-- Diagonal inverse-trace inequality (Lemma 3): for any positive definite matrix
$\boldsymbol{S}_0 \succ \boldsymbol{0}$, $\sum_{i} (\mathrm{Re}\, S_{0,ii})^{-1} \le
\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}_0^{-1})$. -/
theorem trace_inv_diagonal_le_trace_inv :
    ∀ {k : ℕ} (S₀ : Matrix (Fin k) (Fin k) ℂ), S₀.PosDef →
      ∑ i : Fin k, (RCLike.re (S₀ i i))⁻¹ ≤ RCLike.re S₀⁻¹.trace
  | 0, _, _ => by simp
  | k + 1, S₀, hS₀ => by
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let M : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ := S₀.submatrix e e
    have hM_pd : M.PosDef := hS₀.submatrix e.injective
    let M₁₁ := M.toBlocks₁₁
    let M₁₂ := M.toBlocks₁₂
    let M₂₂ := M.toBlocks₂₂
    have hM_eq : M = Matrix.fromBlocks M₁₁ M₁₂ M₁₂ᴴ M₂₂ := by
      have hM₂₁ : M.toBlocks₂₁ = M₁₂ᴴ := by
        ext i j
        simp only [toBlocks₂₁, of_apply, conjTranspose_apply]
        exact (hM_pd.isHermitian.apply _ _).symm
      rw [← hM₂₁]
      exact (fromBlocks_toBlocks M).symm
    have hM₁₁_pd : M₁₁.PosDef :=
      (show M.submatrix Sum.inl Sum.inl = M₁₁ from by ext; rfl) ▸
        hM_pd.submatrix Sum.inl_injective
    have hM₂₂_pd : M₂₂.PosDef :=
      (show M.submatrix Sum.inr Sum.inr = M₂₂ from by ext; rfl) ▸
        hM_pd.submatrix Sum.inr_injective
    have hL2 := trace_inv_fromBlocks_diag_le M₁₁ M₁₂ M₂₂ (hM_eq ▸ hM_pd)
    rw [trace_inv_fromBlocks_diag hM₁₁_pd hM₂₂_pd, ← hM_eq] at hL2
    have hMinv : M⁻¹ = S₀⁻¹.submatrix e e := Matrix.inv_submatrix_equiv S₀ e e
    have hM_tr : M⁻¹.trace = S₀⁻¹.trace := by
      rw [hMinv]
      exact Equiv.sum_comp e (fun j ↦ S₀⁻¹ j j)
    have hIH := trace_inv_diagonal_le_trace_inv M₁₁ hM₁₁_pd
    have hM₁₁_diag : ∀ i : Fin k, M₁₁ i i = S₀ i.castSucc i.castSucc := by
      intro i
      have hcast : Fin.castAdd 1 i = i.castSucc := by ext; simp
      simp [M₁₁, toBlocks₁₁, M, e, finSumFinEquiv_apply_left, hcast]
    have hM₂₂_eq : M₂₂ = Matrix.diagonal (fun _ : Fin 1 ↦ M₂₂ 0 0) := by
      ext i j; fin_cases i; fin_cases j; simp
    have hM₂₂_diag_re : 0 < RCLike.re (M₂₂ 0 0) := diag_re_pos_of_posDef hM₂₂_pd 0
    have hM₂₂_im : (M₂₂ 0 0).im = 0 := (Complex.pos_iff.mp hM₂₂_pd.diag_pos).2.symm
    have hM₂₂_val : M₂₂ 0 0 = ((RCLike.re (M₂₂ 0 0) : ℝ) : ℂ) := Complex.ext rfl hM₂₂_im
    have hM₂₂_inv :
        M₂₂⁻¹ = Matrix.diagonal (fun _ : Fin 1 ↦ (((RCLike.re (M₂₂ 0 0))⁻¹ : ℝ) : ℂ)) := by
      refine Matrix.inv_eq_left_inv ?_
      conv_lhs => rhs; rw [hM₂₂_eq]
      rw [Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      conv_lhs => rhs; rw [hM₂₂_val]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hM₂₂_diag_re.ne', Complex.ofReal_one]
    have hM₂₂_tr : RCLike.re M₂₂⁻¹.trace = (RCLike.re (S₀ (Fin.last k) (Fin.last k)))⁻¹ := by
      rw [hM₂₂_inv, Matrix.trace_diagonal, Fintype.sum_unique]
      have hlast : M₂₂ 0 0 = S₀ (Fin.last k) (Fin.last k) := by
        have hlast_idx : Fin.natAdd k 0 = Fin.last k := by ext; simp
        simp [M₂₂, toBlocks₂₂, M, e, finSumFinEquiv_apply_right, hlast_idx]
      rw [hlast]; rfl
    rw [Fin.sum_univ_castSucc]
    calc
      ∑ i : Fin k, (RCLike.re (S₀ i.castSucc i.castSucc))⁻¹ +
          (RCLike.re (S₀ (Fin.last k) (Fin.last k)))⁻¹
        = ∑ i : Fin k, (RCLike.re (M₁₁ i i))⁻¹ + RCLike.re M₂₂⁻¹.trace := by
          simp_rw [hM₁₁_diag, hM₂₂_tr]
      _ ≤ RCLike.re M₁₁⁻¹.trace + RCLike.re M₂₂⁻¹.trace := add_le_add hIH le_rfl
      _ ≤ RCLike.re M⁻¹.trace := hL2
      _ = RCLike.re S₀⁻¹.trace := by rw [hM_tr]

/-- Equivalent matrix-diagonal form of Lemma 3:
$\mathrm{Re}\,\mathrm{tr}\big(\mathrm{diag}(\boldsymbol{S}_0)^{-1}\big) \le
\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}_0^{-1})$. -/
theorem trace_inv_diagonal_matrix_le_trace_inv {k : ℕ} (S₀ : Matrix (Fin k) (Fin k) ℂ)
    (hS₀ : S₀.PosDef) :
    RCLike.re (Matrix.diagonal (fun i ↦ S₀ i i))⁻¹.trace ≤ RCLike.re S₀⁻¹.trace := by
  have hdiag_eq : Matrix.diagonal (fun i ↦ S₀ i i) =
      Matrix.diagonal (fun i ↦ ((RCLike.re (S₀ i i) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have him : (S₀ i i).im = 0 := (Complex.pos_iff.mp hS₀.diag_pos).2.symm
      simp [Complex.ext_iff, him]
    · simp [hij]
  have hinv : (Matrix.diagonal (fun i ↦ S₀ i i))⁻¹ =
      Matrix.diagonal (fun i ↦ (((RCLike.re (S₀ i i))⁻¹ : ℝ) : ℂ)) := by
    rw [hdiag_eq]
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with i
    exact_mod_cast inv_mul_cancel₀ (diag_re_pos_of_posDef hS₀ i).ne'
  rw [hinv, Matrix.trace_diagonal]
  simp only [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
  exact trace_inv_diagonal_le_trace_inv S₀ hS₀

/-- Diagonal-averaging corollary of Lemma 3 and the harmonic inequality (Appendix B):
for $d > 0$ and $\boldsymbol{S}_0 \succ \boldsymbol{0}$, $\frac{d}{\mathrm{Re}\,\mathrm{tr}
(\boldsymbol{S}_0)/d} \le \mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}_0^{-1})$. -/
theorem div_re_trace_le_re_trace_inv {d : ℕ} (hd : 0 < d) (S₀ : Matrix (Fin d) (Fin d) ℂ)
    (hS₀ : S₀.PosDef) :
    (d : ℝ) / (RCLike.re S₀.trace / (d : ℝ)) ≤ RCLike.re S₀⁻¹.trace := by
  have hharm := (div_le_sum_inv_of_pos hd (diag_re_pos_of_posDef hS₀)).1
  have htr : ∑ i : Fin d, RCLike.re (S₀ i i) = RCLike.re S₀.trace := by
    simp [Matrix.trace, Matrix.diag]
  rw [htr] at hharm
  exact hharm.trans (trace_inv_diagonal_le_trace_inv S₀ hS₀)

/-! ### Section III-A: General Extended-Target C-min Optimality -/

/-- Global C-min optimality for the extended-target case (Section III-A): for any positive
definite transmit covariance $\boldsymbol{S} \succ \boldsymbol{0}$ satisfying the power budget
$\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}) \le P$, $\mathrm{CRB}_{\mathrm{min},2} \le
\mathrm{CRB}_2(\boldsymbol{S})$. -/
theorem extendedCMinValue_le_extendedTargetCRB {M N_S L : ℕ} {σ_S_sq P : ℝ}
    (hM : 0 < M) (hσ : 0 ≤ σ_S_sq) (hP : 0 < P)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef) (hTr : RCLike.re S.trace ≤ P) :
    extendedCMinValue M N_S σ_S_sq L P ≤ extendedTargetCRB N_S σ_S_sq L S := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have htr_pos : 0 < RCLike.re S.trace := (Complex.pos_iff.mp hS.trace_pos).1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have h1 : (M : ℝ) ^ 2 / RCLike.re S.trace ≤ RCLike.re S⁻¹.trace := by
    calc (M : ℝ) ^ 2 / RCLike.re S.trace
        = (M : ℝ) / (RCLike.re S.trace / (M : ℝ)) := by field_simp [hM_pos.ne', htr_pos.ne']
      _ ≤ RCLike.re S⁻¹.trace := div_re_trace_le_re_trace_inv hM S hS
  have hbound : (M : ℝ) ^ 2 / P ≤ RCLike.re S⁻¹.trace :=
    (div_le_iff₀ hP).mpr (((div_le_iff₀ htr_pos).mp h1).trans
      (mul_le_mul_of_nonneg_left hTr (RCLike.nonneg_iff.mp hS.inv.posSemidef.trace_nonneg).1))
  rw [extendedCMinValue_def, extendedTargetCRB_def]
  calc σ_S_sq * (N_S : ℝ) * (M : ℝ) ^ 2 / ((L : ℝ) * P)
      = (σ_S_sq * (N_S : ℝ) / (L : ℝ)) * ((M : ℝ) ^ 2 / P) := by ring
    _ ≤ (σ_S_sq * (N_S : ℝ) / (L : ℝ)) * RCLike.re S⁻¹.trace :=
      mul_le_mul_of_nonneg_left hbound
        (div_nonneg (mul_nonneg hσ (Nat.cast_nonneg N_S)) (Nat.cast_nonneg L))

/-- Equality in the extended-target C-min optimality bound holds if and only if
$\boldsymbol{S} = \frac{P}{M}\boldsymbol{I}_M$. -/
theorem extendedTargetCRB_eq_extendedCMinValue_iff {M N_S L : ℕ} {σ_S_sq P : ℝ}
    (hM : 0 < M) (hNS : 0 < N_S) (hσ : 0 < σ_S_sq) (hL : 0 < L) (hP : 0 < P)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef) (hTr : RCLike.re S.trace ≤ P) :
    extendedTargetCRB N_S σ_S_sq L S = extendedCMinValue M N_S σ_S_sq L P ↔
      S = extendedCMinCovariance M P := by
  constructor
  · intro heq
    have hc₀_pos : 0 < σ_S_sq * (N_S : ℝ) / (L : ℝ) :=
      div_pos (mul_pos hσ (Nat.cast_pos.mpr hNS)) (Nat.cast_pos.mpr hL)
    rw [extendedTargetCRB_def, extendedCMinValue_def] at heq
    have hinv_tr : RCLike.re S⁻¹.trace = (M : ℝ) ^ 2 / P :=
      mul_left_cancel₀ hc₀_pos.ne' (by rw [heq]; ring)
    let U : Matrix (Fin M) (Fin M) ℂ := hS.isHermitian.eigenvectorUnitary
    have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hS.isHermitian.eigenvectorUnitary
    have hU_mul' : star U * U = 1 := Unitary.coe_star_mul_self hS.isHermitian.eigenvectorUnitary
    let lam : Fin M → ℝ := hS.isHermitian.eigenvalues
    have hlam : ∀ i : Fin M, 0 < lam i := fun i ↦ hS.eigenvalues_pos i
    have hS_spec : S = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * star U := by
      conv_lhs => rw [hS.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
      rfl
    have hS_tr_eq : RCLike.re S.trace = ∑ i : Fin M, lam i := by
      conv_lhs => rw [hS_spec]
      rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
      simp only [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
    have hS_inv : S⁻¹ = U * Matrix.diagonal (fun i ↦ (((lam i)⁻¹ : ℝ) : ℂ)) * star U := by
      refine Matrix.inv_eq_left_inv ?_
      conv_lhs => rhs; rw [hS_spec]
      calc U * Matrix.diagonal (fun i ↦ (((lam i)⁻¹ : ℝ) : ℂ)) * star U *
            (U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * star U)
          = U * (Matrix.diagonal (fun i ↦ (((lam i)⁻¹ : ℝ) : ℂ)) * (star U * U) *
              Matrix.diagonal (fun i ↦ (lam i : ℂ))) * star U := by simp only [Matrix.mul_assoc]
        _ = U * 1 * star U := by
            rw [hU_mul', Matrix.mul_one, Matrix.diagonal_mul_diagonal]
            congr 2; convert Matrix.diagonal_one with i
            rw [← Complex.ofReal_mul, inv_mul_cancel₀ (hlam i).ne', Complex.ofReal_one]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    have hS_inv_tr_eq : RCLike.re S⁻¹.trace = ∑ i : Fin M, (lam i)⁻¹ := by
      rw [hS_inv, Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
      simp only [← Complex.ofReal_sum, RCLike.re_to_complex, Complex.ofReal_re]
    let c : ℝ := P / (M : ℝ)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hterm : ∀ i : Fin M,
        (lam i - c) ^ 2 / lam i = lam i - 2 * c + c ^ 2 * (lam i)⁻¹ := fun i ↦ by
      field_simp [(hlam i).ne']; ring
    have hsum_eq : ∑ i : Fin M, (lam i - c) ^ 2 / lam i =
        (∑ i : Fin M, lam i) - 2 * P + (P ^ 2 / (M : ℝ) ^ 2) * ∑ i : Fin M, (lam i)⁻¹ := by
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      dsimp [c]; field_simp [hM_ne]
    have hcancel : P ^ 2 / (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 / P) = P := by field_simp [hM_ne, hP.ne']
    have hsum_zero : ∑ i : Fin M, (lam i - c) ^ 2 / lam i = 0 :=
      le_antisymm (by rw [hsum_eq, ← hS_tr_eq, ← hS_inv_tr_eq, hinv_tr, hcancel]; linarith)
        (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (hlam i).le)
    have hlam_eq : ∀ i : Fin M, lam i = c := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦
        div_nonneg (sq_nonneg _) (hlam j).le)).mp hsum_zero i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hi).resolve_right (hlam i).ne'))
    calc S = U * Matrix.diagonal (fun i ↦ (lam i : ℂ)) * star U := hS_spec
      _ = U * (((P / (M : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * star U := by
          congr 2; rw [Matrix.smul_one_eq_diagonal]
          ext i j; by_cases hij : i = j <;> simp [hij, hlam_eq, c]
      _ = ((P / (M : ℝ) : ℝ) : ℂ) • (U * 1 * star U) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = extendedCMinCovariance M P := by
          rw [Matrix.mul_one, hU_mul, extendedCMinCovariance_def]
  · rintro rfl
    exact extendedTargetCRB_extendedCMinCovariance N_S σ_S_sq L P hM hP

/-- Equality criterion for positive diagonal transmit covariance matrices: for $d_k > 0$ with
$\sum_k d_k \le P$, $\mathrm{CRB}_2(\mathrm{diag}(d_1, \dots, d_M)) =
\mathrm{CRB}_{\mathrm{min},2}$ if and only if $d_k = P / M$ for all $k$. -/
theorem extendedTargetCRB_eq_extendedCMinValue_iff_diag {M N_S L : ℕ} {σ_S_sq P : ℝ}
    {d : Fin M → ℝ} (hM : 0 < M) (hNS : 0 < N_S) (hσ : 0 < σ_S_sq) (hL : 0 < L) (hP : 0 < P)
    (hd : ∀ k : Fin M, 0 < d k) (hsum : ∑ k : Fin M, d k ≤ P) :
    extendedTargetCRB N_S σ_S_sq L (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ))) =
        extendedCMinValue M N_S σ_S_sq L P ↔
      ∀ k : Fin M, d k = P / (M : ℝ) := by
  have hS : (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ))).PosDef :=
    posDef_iff_re_diag_of_diagonal.mpr hd
  have hTr : RCLike.re (Matrix.diagonal (fun k : Fin M ↦ (d k : ℂ))).trace ≤ P := by
    rw [Matrix.trace_diagonal]
    simpa [← Complex.ofReal_sum] using hsum
  rw [extendedTargetCRB_eq_extendedCMinValue_iff hM hNS hσ hL hP hS hTr,
    extendedCMinCovariance_def, Matrix.smul_one_eq_diagonal]
  constructor
  · intro h k
    have hkk := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A k k) h
    simp only [Matrix.diagonal_apply_eq] at hkk
    exact Complex.ofReal_injective hkk
  · intro h
    ext i j
    by_cases hij : i = j <;> simp [hij, h]

/-- Strict extended-target CRB optimality away from $\boldsymbol{S}_{\mathrm{S},2} =
\frac{P}{M}\boldsymbol{I}_M$. -/
theorem extendedCMinValue_lt_extendedTargetCRB_of_ne {M N_S L : ℕ} {σ_S_sq P : ℝ}
    (hM : 0 < M) (hNS : 0 < N_S) (hσ : 0 < σ_S_sq) (hL : 0 < L) (hP : 0 < P)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef) (hTr : RCLike.re S.trace ≤ P)
    (hne : S ≠ extendedCMinCovariance M P) :
    extendedCMinValue M N_S σ_S_sq L P < extendedTargetCRB N_S σ_S_sq L S := by
  refine lt_of_le_of_ne (extendedCMinValue_le_extendedTargetCRB hM hσ.le hP hS hTr) ?_
  intro hEq
  exact hne ((extendedTargetCRB_eq_extendedCMinValue_iff hM hNS hσ hL hP hS hTr).mp hEq.symm)

/-- Strict extended-target CRB optimality whenever the transmit power budget is not saturated
($\mathrm{Re}\,\mathrm{tr}(\boldsymbol{S}) < P$). -/
theorem extendedCMinValue_lt_extendedTargetCRB_of_trace_lt {M N_S L : ℕ} {σ_S_sq P : ℝ}
    (hM : 0 < M) (hNS : 0 < N_S) (hσ : 0 < σ_S_sq) (hL : 0 < L)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef) (hTr : RCLike.re S.trace < P) :
    extendedCMinValue M N_S σ_S_sq L P < extendedTargetCRB N_S σ_S_sq L S := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hP : 0 < P := (Complex.pos_iff.mp hS.trace_pos).1.trans hTr
  refine extendedCMinValue_lt_extendedTargetCRB_of_ne hM hNS hσ hL hP hS hTr.le ?_
  intro heq
  rw [heq, trace_extendedCMinCovariance hM] at hTr
  exact lt_irrefl P hTr

end Papers.arxiv_2211_10605
