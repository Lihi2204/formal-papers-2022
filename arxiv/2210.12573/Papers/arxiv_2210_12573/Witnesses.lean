module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan He, Shifan Zhao, Ziyuan Tang, Joyce C
   Ho, Yousef Saad, Yuanzhe Xi, "An Efficient Nonlinear Acceleration method that Exploits
   Symmetry of the Hessian", arXiv:2210.12573 (v1), https://arxiv.org/abs/2210.12573. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12573.Defs
public import Papers.arxiv_2210_12573.LinearTGCR
public import Papers.arxiv_2210_12573.LinearChebyshev
public import Papers.arxiv_2210_12573.QuasiNewton
public import Papers.arxiv_2210_12573.GlobalConvergence
public import Papers.arxiv_2210_12573.Superlinear

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2210.12573v1`)

Concrete finite-dimensional joint-hypothesis non-vacuity witness theorems on `EuclideanSpace ℝ I`
and `Matrix I J ℝ` for the main results of Sections 3.1–3.3 of `arXiv:2210.12573v1`, proved under
standard Lean axioms inside `namespace Papers.«arxiv-2210.12573»`.

## Main declarations

- `Papers.«arxiv-2210.12573».exists_inexact_newton_global_superlinear_and_quadratic_witness`
- `Papers.«arxiv-2210.12573».exists_nlTgcrQuasiNewtonG_isLeast_invJacobian_witness`
- `Papers.«arxiv-2210.12573».exists_norm_tgcrR_le_chebyshev_indefinite_witness`
- `Papers.«arxiv-2210.12573».exists_tgcrX_nonsymmetric_optimality_witness`
-/

public section

namespace Papers.arxiv_2210_12573

open Filter Metric Set Topology Asymptotics
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal RealInnerProductSpace

section Helpers

private lemma inner2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![x₁, y₁] : EuclideanSpace ℝ (Fin 2)),
      WithLp.toLp 2 ![x₂, y₂]⟫_ℝ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm2_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma nonneg_le_of_sq_le {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hlt; push Not at hlt
  linarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < a + b),
    show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring]

private lemma inner_inv_norm_smul_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (r w u : E) :
    ⟪r, ‖w‖⁻¹ • w⟫_ℝ • (‖w‖⁻¹ • u) = (⟪r, w⟫_ℝ / ⟪w, w⟫_ℝ) • u := by
  rw [inner_smul_right, smul_smul, real_inner_self_eq_norm_sq, div_eq_mul_inv, sq, mul_inv]
  congr 1; ring

end Helpers

/-! ### 1. Combined Global-to-Local Superlinear and Quadratic Convergence Witness -/

section GlobalSuperlinearWitness

private lemma diag23_apply (v : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.diagonal ![(2 : ℝ), 3]).toEuclideanLin v =
      WithLp.toLp 2 ![2 * v.ofLp 0, 3 * v.ofLp 1] := by
  apply WithLp.ofLp_injective 2; ext i
  change (Matrix.diagonal ![(2 : ℝ), 3] *ᵥ v.ofLp) i = _
  rw [Matrix.mulVec_diagonal]; fin_cases i <;> rfl

/-- Concrete `Fin 2` non-vacuity witness for `inexact_newton_global_superlinear_and_quadratic`
with `Ns = 0`, `A = Matrix.diagonal ![2, 3]`, `F y = A.toEuclideanLin y`, `x 0 = ![2, 1]`,
`x 1 = ![1, 1 / 2]`, `x (n + 2) = 0`, `ηSeq 0 = 1 / 2`, and `ηSeq (n + 1) = 0`, establishing
both superlinear and quadratic convergence to `0`. -/
theorem exists_inexact_newton_global_superlinear_and_quadratic_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ A.toEuclideanLin y
    let J : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ A
    let x : ℕ → EuclideanSpace ℝ (Fin 2)
      | 0 => WithLp.toLp 2 ![2, 1]
      | 1 => WithLp.toLp 2 ![1, 1 / 2]
      | _ + 2 => 0
    let p : ℕ → EuclideanSpace ℝ (Fin 2)
      | 0 => -(1 / 2 : ℝ) • WithLp.toLp 2 ![2, 1]
      | 1 => -WithLp.toLp 2 ![1, 1 / 2]
      | _ + 2 => 0
    let ηSeq : ℕ → ℝ
      | 0 => 1 / 2
      | _ + 1 => 0
    F 0 = 0 ∧ F (x 0) ≠ 0 ∧ F (x 1) ≠ 0 ∧
      ContDiff ℝ 1 F ∧
      (∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n)) ∧
      (∀ n, ηSeq n ≤ (1 / 2 : ℝ)) ∧
      (∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n) (p n)) ∧
      (∀ n, IsUnit (J n)) ∧
      (∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ (1 / 2 : ℝ)) ∧
      (∀ n ≥ 0, x (n + 1) = x n + p n ∧
        meritPhi F (x n + p n) ≤
          meritPhi F (x n) + (1 / 4 : ℝ) * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ) ∧
      Tendsto ηSeq atTop (𝓝 0) ∧
      LipschitzOnWith 0 (fderiv ℝ F) (Metric.ball 0 1) ∧
      ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖ ^ 2) ∧
      (∃ xStar : EuclideanSpace ℝ (Fin 2),
        F xStar = 0 ∧ meritPhi F xStar = 0 ∧ Tendsto x atTop (𝓝 xStar) ∧
        (∃ N : ℕ, ∀ n ≥ N,
          meritPhi F (x n) + (3 / 4 : ℝ) * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ ≤
            meritPhi F (x n + p n) ∧
          meritPhi F (x n + p n) ≤
            meritPhi F (x n) + (1 / 4 : ℝ) * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ) ∧
        (fun n ↦ x (n + 1) - xStar) =o[atTop] (fun n ↦ x n - xStar) ∧
        (fun n ↦ ‖x (n + 1) - xStar‖) =O[atTop] (fun n ↦ ‖x n - xStar‖ ^ 2)) := by
  intro A F J x p ηSeq
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hFT : F = T := by ext w i; rfl
  have hF0 : F 0 = 0 := by simp [F]
  have hFx0_val : F (x 0) = WithLp.toLp 2 ![4, 3] := by
    dsimp only [F]; rw [diag23_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [x]
  have hFx1_val : F (x 1) = WithLp.toLp 2 ![2, 3 / 2] := by
    dsimp only [F]; rw [diag23_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [x]
  have hFx0 : F (x 0) ≠ 0 := fun h0 ↦ by
    have hc := congrFun (congrArg WithLp.ofLp (hFx0_val.symm.trans h0)) 0
    norm_num at hc
  have hFx1 : F (x 1) ≠ 0 := fun h0 ↦ by
    have hc := congrFun (congrArg WithLp.ofLp (hFx1_val.symm.trans h0)) 0
    norm_num at hc
  have hF_c1 : ContDiff ℝ 1 F := by rw [hFT]; exact T.contDiff
  have hDeriv : ∀ n, HasFDerivAt F (Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)) (x n) :=
    fun n ↦ by change HasFDerivAt F T (x n); rw [hFT]; exact T.hasFDerivAt
  have hη : ∀ n, ηSeq n ≤ (1 / 2 : ℝ) := by
    intro n; cases n with
    | zero => norm_num [ηSeq]
    | succ k => norm_num [ηSeq]
  have hp0_val : p 0 = WithLp.toLp 2 ![-1, -1 / 2] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [p]; norm_num
  have hp1_val : p 1 = WithLp.toLp 2 ![-1, -1 / 2] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [p]; norm_num
  have hres : ∀ n, SatisfiesResidualCheck F (J n).toEuclideanLin (ηSeq n) (x n) (p n) := by
    intro n
    rw [satisfiesResidualCheck_iff]
    rcases n with _ | _ | k
    · have hJpF : (J 0).toEuclideanLin (p 0) + F (x 0) = WithLp.toLp 2 ![2, 3 / 2] := by
        dsimp only [J]; rw [hp0_val, diag23_apply, hFx0_val]
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
      rw [hJpF, hFx0_val]
      refine nonneg_le_of_sq_le (by positivity) ?_
      rw [mul_pow, norm2_sq, norm2_sq]
      norm_num
    · have hJpF : (J 1).toEuclideanLin (p 1) + F (x 1) = 0 := by
        dsimp only [J]; rw [hp1_val, diag23_apply, hFx1_val]
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
      rw [hJpF, norm_zero]
      exact mul_nonneg (by norm_num [ηSeq]) (norm_nonneg _)
    · simp [J, F, x, p, ηSeq]
  have hA_unit : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal]; norm_num
  have hinv : ∀ n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (J n)⁻¹‖ ≤ (1 / 2 : ℝ) := fun _ ↦ by
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1 / 3]
    have hAB : A * B = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hA_inv : A⁻¹ = B := by
      rw [← one_mul B, ← Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA_unit),
        Matrix.mul_assoc, hAB, mul_one]
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹‖ ≤ (1 / 2 : ℝ)
    rw [hA_inv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦
      nonneg_le_of_sq_le (by positivity) ?_
    rw [mul_pow, norm2_sq, norm2_sq]
    have hB0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) B w).ofLp 0 = (1 / 2 : ℝ) * w.ofLp 0 := by
      change (B *ᵥ w.ofLp) 0 = _; simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hB1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) B w).ofLp 1 = (1 / 3 : ℝ) * w.ofLp 1 := by
      change (B *ᵥ w.ofLp) 1 = _; simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hB0, hB1]; nlinarith [sq_nonneg (w.ofLp 1)]
  have hAT : Aᵀ = A := (Matrix.isSymm_diagonal _).eq
  have hupd_unit : ∀ n ≥ 0, x (n + 1) = x n + p n ∧
      meritPhi F (x n + p n) ≤
        meritPhi F (x n) + (1 / 4 : ℝ) * ⟪(J n)ᵀ.toEuclideanLin (F (x n)), p n⟫_ℝ := by
    intro n _
    refine ⟨?_, ?_⟩
    · rcases n with _ | _ | k
      · rw [hp0_val]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x] <;> norm_num
      · rw [hp1_val]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x]; norm_num
      · simp [x, p]
    · rcases n with _ | _ | k
      · have hx01 : x 0 + p 0 = WithLp.toLp 2 ![1, 1 / 2] := by
          rw [hp0_val]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x] <;> norm_num
        have hF1' : F (x 0 + p 0) = WithLp.toLp 2 ![2, 3 / 2] := by
          rw [hx01]; dsimp only [F]; rw [diag23_apply]
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
        have hJ0F : (J 0)ᵀ.toEuclideanLin (F (x 0)) = WithLp.toLp 2 ![8, 9] := by
          dsimp only [J]; rw [hAT, hFx0_val, diag23_apply]
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
        rw [meritPhi_def, meritPhi_def, hF1', hJ0F, hFx0_val, hp0_val, norm2_sq, norm2_sq, inner2]
        norm_num
      · have hx12 : x 1 + p 1 = 0 := by
          rw [hp1_val]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [x]; norm_num
        have hJ1F : (J 1)ᵀ.toEuclideanLin (F (x 1)) = WithLp.toLp 2 ![4, 9 / 2] := by
          dsimp only [J]; rw [hAT, hFx1_val, diag23_apply]
          apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
        change meritPhi F (x 1 + p 1) ≤
          meritPhi F (x 1) + (1 / 4 : ℝ) * ⟪(J 1)ᵀ.toEuclideanLin (F (x 1)), p 1⟫_ℝ
        rw [hx12, meritPhi_def, meritPhi_def, hF0, norm_zero, sq, mul_zero, mul_zero,
          hJ1F, hFx1_val, hp1_val, norm2_sq, inner2]
        norm_num
      · simp [J, F, x, p]
  have hη_lim : Tendsto ηSeq atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ by
      rcases n with _ | k
      · omega
      · rfl
  have hLip : LipschitzOnWith 0 (fderiv ℝ F) (Metric.ball 0 1) := by
    have hconst : fderiv ℝ F = fun _ ↦ T := by rw [hFT]; ext z v; simp
    rw [hconst]
    exact (LipschitzWith.const T).lipschitzOnWith
  have hη_sq : ηSeq =O[atTop] (fun n ↦ ‖F (x n)‖ ^ 2) :=
    Asymptotics.isBigO_iff.mpr ⟨0, eventually_atTop.mpr ⟨1, fun n hn ↦ by
      rcases n with _ | k
      · omega
      · simp [ηSeq]⟩⟩
  have hmain := inexact_newton_global_superlinear_and_quadratic (Ns := 0)
    (α := 1 / 4) (β := 3 / 4) (εStar := 1 / 2) (θMin := 1 / 2) (θMax := 1 / 2)
    (η := 1 / 2) (M := 1 / 2) hF_c1 hDeriv (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hη hres (fun _ ↦ hA_unit) hinv
    (fun n hn ↦ by omega) hupd_unit
  rcases hmain with ⟨xStar, hFxStar, hphiStar, hxStar, hSuper, hQuad⟩
  obtain ⟨hGold, hLittleO⟩ := hSuper hη_lim
  have hxStar_zero : xStar = 0 := by
    have hx_lim0 : Tendsto x atTop (𝓝 0) :=
      tendsto_atTop_of_eventually_const (i₀ := 2) fun n hn ↦ by
        rcases n with _ | _ | k <;> [omega; omega; rfl]
    exact tendsto_nhds_unique hxStar hx_lim0
  have hLip_star : LipschitzOnWith 0 (fderiv ℝ F) (Metric.ball xStar 1) := by
    rw [hxStar_zero]; exact hLip
  have hBigO := hQuad ⟨1, zero_lt_one, 0, hLip_star⟩ (Or.inl hη_sq)
  exact ⟨hF0, hFx0, hFx1, hF_c1, hDeriv, hη, hres, fun _ ↦ hA_unit, hinv, hupd_unit,
    hη_lim, hLip, hη_sq, xStar, hFxStar, hphiStar, hxStar, hGold, hLittleO, hBigO⟩

end GlobalSuperlinearWitness

/-! ### 2. Quasi-Newton Inverse-Jacobian Minimality Witness -/

section QuasiNewtonWitness

/-- Concrete `Fin 2` (`K = Fin 1`) non-zero witness for
`nlTgcrQuasiNewtonG_isLeast_invJacobian_on_rowRange` and `nlTgcrQuasiNewtonG_isLeast_frobenius_norm`
with `VMat = ![1, 0]ᵀ`, `PMat = ![1 / 2, 1 / 3]ᵀ`, and `J_i = Matrix.diagonal ![2, 3]`. -/
theorem exists_nlTgcrQuasiNewtonG_isLeast_invJacobian_witness :
    let PMat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1 / 2], ![1 / 3]]
    let VMat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let J_i : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
    let G_j := nlTgcrQuasiNewtonG PMat VMat
    let S := {G : Matrix (Fin 2) (Fin 2) ℝ |
      G * VMat = PMat ∧ LinearMap.range Gᵀ.toEuclideanLin ≤ LinearMap.range VMat.toEuclideanLin}
    VMatᵀ * VMat = 1 ∧ G_j ≠ 0 ∧
      (IsLeast ((fun G ↦ ‖G * J_i - 1‖) '' S) ‖G_j * J_i - 1‖ ∧
        ∀ G ∈ S, ‖G * J_i - 1‖ ≤ ‖G_j * J_i - 1‖ → G = G_j) ∧
      (IsLeast ((fun G : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖G‖) '' {G | G * VMat = PMat}) ‖G_j‖ ∧
        ∀ G : Matrix (Fin 2) (Fin 2) ℝ, G * VMat = PMat → (‖G‖ ≤ ‖G_j‖ ↔ G = G_j)) := by
  intro PMat VMat J_i G_j S
  have hOrtho : VMatᵀ * VMat = 1 := by
    ext r c; fin_cases r; fin_cases c
    simp [VMat, Matrix.mul_apply]
  have hG_ne : G_j ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    change (nlTgcrQuasiNewtonG PMat VMat) 0 0 = 0 at h00
    rw [nlTgcrQuasiNewtonG_def, Matrix.mul_apply, Fin.sum_univ_one] at h00
    norm_num [PMat, VMat] at h00
  exact ⟨hOrtho, hG_ne,
    nlTgcrQuasiNewtonG_isLeast_invJacobian_on_rowRange PMat hOrtho J_i,
    nlTgcrQuasiNewtonG_isLeast_frobenius_norm PMat hOrtho⟩

end QuasiNewtonWitness

/-! ### 3. Symmetric Indefinite Two-Interval Chebyshev Convergence Witness -/

section IndefiniteChebyshevWitness

private lemma diagIndef_apply (v : EuclideanSpace ℝ (Fin 4)) :
    (Matrix.diagonal (![-3, -2, 2, 3] : Fin 4 → ℝ)).toEuclideanLin v =
      WithLp.toLp 2 ![-3 * v.ofLp 0, -2 * v.ofLp 1, 2 * v.ofLp 2, 3 * v.ofLp 3] := by
  apply WithLp.ofLp_injective 2; ext i
  change (Matrix.diagonal (![-3, -2, 2, 3] : Fin 4 → ℝ) *ᵥ v.ofLp) i = _
  rw [Matrix.mulVec_diagonal]; fin_cases i <;> rfl

private lemma inner4 (a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂, a₃] : EuclideanSpace ℝ (Fin 4)),
      WithLp.toLp 2 ![b₀, b₁, b₂, b₃]⟫_ℝ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ + a₃ * b₃ := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Concrete `Fin 4` non-degenerate two-interval symmetric indefinite witness for
`norm_tgcrR_le_chebyshev_indefinite_of_alpha_ne_zero` with spectrum `{-3, -2, 2, 3} ⊆ [-3, -2] ∪
[2, 3]`, `k = 1`, `m = 2` (`m > k`), `tgcrAlpha A b 0 1 0 = 9 / Real.sqrt 45`, and
`tgcrAlpha A b 0 1 1 = -(4 / Real.sqrt 5)`. -/
theorem exists_norm_tgcrR_le_chebyshev_indefinite_witness :
    let d : Fin 4 → ℝ := ![-3, -2, 2, 3]
    let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal d
    let b : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 2]
    ∃ (hA : A.IsSymm),
      IsUnit A ∧
      (3 : ℝ) - 2 = 3 - 2 ∧
      (∀ i : Fin 4, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ∈
        Set.Icc (-(3 : ℝ)) (-2) ∪ Set.Icc (2 : ℝ) 3) ∧
      tgcrAlpha A b 0 1 0 = 9 / Real.sqrt 45 ∧
      tgcrAlpha A b 0 1 1 = -(4 / Real.sqrt 5) ∧
      (∀ i < 2, tgcrAlpha A b 0 1 i ≠ 0) ∧
      ‖tgcrR A b 0 1 2‖ ≤
        2 * ((Real.sqrt ((3 / 2) * (3 / 2)) - 1) /
          (Real.sqrt ((3 / 2) * (3 / 2)) + 1)) ^ (2 / 2) * ‖b‖ := by
  intro d A b
  have hA : A.IsSymm := Matrix.isSymm_diagonal d
  have hAu : IsUnit A := A.isUnit_iff_isUnit_det.mpr (by
    simp only [A, d, Matrix.det_diagonal, Fin.prod_univ_four]; norm_num)
  have heig : ∀ i : Fin 4, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i ∈
      Set.Icc (-(3 : ℝ)) (-2) ∪ Set.Icc (2 : ℝ) 3 := by
    intro i
    set hHerm := Matrix.isHermitian_iff_isSymm.mpr hA
    have hmem : hHerm.eigenvalues i ∈ spectrum ℝ A := by
      rw [hHerm.spectrum_real_eq_range_eigenvalues]; exact ⟨i, rfl⟩
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      show algebraMap ℝ (Matrix (Fin 4) (Fin 4) ℝ) (hHerm.eigenvalues i) - A =
        Matrix.diagonal fun j : Fin 4 ↦ hHerm.eigenvalues i - d j by
        ext r s; fin_cases r <;> fin_cases s <;>
          simp [A, Matrix.algebraMap_eq_diagonal],
      Matrix.det_diagonal, Fin.prod_univ_four] at hmem
    obtain ⟨h01 | h2⟩ | h3 := mul_eq_zero.mp hmem |> Or.imp_left mul_eq_zero.mp
    · obtain h0 | h1 := mul_eq_zero.mp h01
      · left; constructor <;> linarith [show d 0 = -3 from rfl]
      · left; constructor <;> linarith [show d 1 = -2 from rfl]
    · right; constructor <;> linarith [show d 2 = 2 from rfl]
    · right; constructor <;> linarith [show d 3 = 3 from rfl]
  have hAb : A.toEuclideanLin b = WithLp.toLp 2 ![-3, 0, 0, 6] := by
    dsimp only [A, d]; rw [diagIndef_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num [b]
  have hAb_norm : ‖A.toEuclideanLin b‖ = Real.sqrt 45 := by
    rw [hAb, EuclideanSpace.norm_eq, Fin.sum_univ_four]; simp; congr 1; norm_num
  have hα0 : tgcrAlpha A b 0 1 0 = 9 / Real.sqrt 45 := by
    rw [tgcrAlpha_def, tgcrR_zero, tgcrV_zero, Matrix.linearResidual_zero_right,
      inner_smul_right, hAb_norm, hAb, inner4]
    ring
  have hr1 : tgcrR A b 0 1 1 = WithLp.toLp 2 ![8 / 5, 0, 0, 4 / 5] := by
    rw [tgcrR_succ, tgcrAlpha_def, tgcrR_zero, tgcrV_zero, Matrix.linearResidual_zero_right,
      inner_inv_norm_smul_smul, hAb, inner4, inner4]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b] <;> norm_num
  have hAr1 : A.toEuclideanLin (tgcrR A b 0 1 1) = WithLp.toLp 2 ![-24 / 5, 0, 0, 12 / 5] := by
    rw [hr1]; dsimp only [A, d]; rw [diagIndef_apply]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> norm_num
  have hAr1_v0 : ⟪A.toEuclideanLin (tgcrR A b 0 1 1), tgcrV A b 0 1 0⟫_ℝ =
      144 / (5 * Real.sqrt 45) := by
    rw [tgcrV_zero, Matrix.linearResidual_zero_right, inner_smul_right, hAb_norm, hAb, hAr1,
      inner4]
    ring
  have hpre1 : (tgcrPreVec A b 0 1 0).2 = WithLp.toLp 2 ![-72 / 25, 0, 0, -36 / 25] := by
    rw [tgcrPreVec_eq_mgs_v]
    simp only [tgcrMGSLoop_succ, tgcrMGSLoop_zero, add_zero]
    rw [hAr1_v0, hAr1, tgcrV_zero, Matrix.linearResidual_zero_right, hAb_norm, hAb, smul_smul]
    have hs : Real.sqrt 45 ^ 2 = 45 := Real.sq_sqrt (by norm_num)
    have hs_pos : 0 < Real.sqrt 45 := Real.sqrt_pos.mpr (by norm_num)
    have hcoeff : 144 / (5 * Real.sqrt 45) * (Real.sqrt 45)⁻¹ = 16 / 25 := by
      field_simp [hs_pos.ne']; nlinarith [hs]
    rw [hcoeff]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp <;> norm_num
  have hpre1_norm : ‖(tgcrPreVec A b 0 1 0).2‖ = 36 * Real.sqrt 5 / 25 := by
    rw [hpre1, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Real.norm_eq_abs, sq_abs]
    rw [show (-72 / 25 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + (-36 / 25 : ℝ) ^ 2 = (36 / 25 : ℝ) ^ 2 * 5 by
      norm_num, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have hα1 : tgcrAlpha A b 0 1 1 = -(4 / Real.sqrt 5) := by
    rw [tgcrAlpha_def, tgcrV_succ, hr1, hpre1_norm, hpre1, inner_smul_right, inner4]
    ring
  have hnb : ∀ i < 2, tgcrAlpha A b 0 1 i ≠ 0 := by
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi0 | rfl
    · obtain rfl : i = 0 := Nat.lt_one_iff.mp hi0; rw [hα0]; positivity
    · rw [hα1, neg_ne_zero]; positivity
  exact ⟨hA, hAu, rfl, heig, hα0, hα1, hnb,
    norm_tgcrR_le_chebyshev_indefinite_of_alpha_ne_zero hA hAu
      (aNeg := 2) (bNeg := 3) (aPos := 2) (bPos := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl heig b
      (k := 1) zero_lt_one 2 hnb⟩

end IndefiniteChebyshevWitness

/-! ### 4. Nonsymmetric `TGCR(m)` Optimality and `GMRES` Equivalence Witness -/

section NonsymmetricWitness

/-- Concrete `Fin 2` non-symmetric invertible witness for `tgcrX_isLeast_linearResidual_of_le`
and `tgcrX_eq_gmresIterate_of_le` with `A = ![![2, 1], ![0, 3]]`, `b = ![1, 1]`, `m = 2`,
and `j = 1`. -/
theorem exists_tgcrX_nonsymmetric_optimality_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    ¬ A.IsSymm ∧ IsUnit A ∧
      tgcrV A b 0 2 0 ≠ 0 ∧
      IsLeast {t : ℝ | ∃ x : EuclideanSpace ℝ (Fin 2),
        x - 0 ∈ Module.End.krylovSubspace A.toEuclideanLin (A.linearResidual b 0) 1 ∧
        t = ‖b - A.toEuclideanLin x‖} ‖b - A.toEuclideanLin (tgcrX A b 0 2 1)‖ ∧
      tgcrX A b 0 2 1 = A.gmresIterate b 0 1 := by
  intro A b
  have hnsymm : ¬ A.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    simp [A] at h01
  have hAu : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    simp [A]
  have hAb : A.toEuclideanLin (A.linearResidual b 0) = WithLp.toLp 2 ![3, 3] := by
    rw [Matrix.linearResidual_zero_right]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, b, Matrix.toLpLin_apply]; norm_num
  have hv0 : tgcrV A b 0 2 0 ≠ 0 := by
    rw [tgcrV_zero, hAb]
    intro h0
    have hnorm := congrArg norm h0
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (by
      intro hn
      have hc := congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hn)) 0
      norm_num at hc), norm_zero] at hnorm
    norm_num at hnorm
  have hnb : ∀ i < 1, tgcrV A b 0 2 i ≠ 0 := fun i hi ↦ by
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact hv0
  exact ⟨hnsymm, hAu, hv0,
    tgcrX_isLeast_linearResidual_of_le A b 0 (by decide : 1 ≤ 2) hnb,
    tgcrX_eq_gmresIterate_of_le hAu b 0 (by decide : 1 ≤ 2) hnb⟩

end NonsymmetricWitness

end Papers.arxiv_2210_12573
