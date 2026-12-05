module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Papers.arxiv_2205_04080.ControlConcepts
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pure Gaussian State Generation and the Koga–Yamamoto Environment-Engineering Theorem

Formalizes Subsection 4.2 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a
tutorial"*, `arXiv:2205.04080v1`, under standard Lean axioms.

## Main declarations & source correspondence
- Subsection 4.2, `eq:V_graph` and Koga–Yamamoto characterization (lines 1441–1494): `posDefSqrt`,
  `posDefInvSqrt`, `pureGraphSymplectic`, `pureGraphCov`, `symplecticEigenvalues_pureGraphCov`,
  `GeneratesGaussianCov`, `kyHamiltonian`, `kyLambda`, `kyQ`, `koga_yamamoto_pure_gaussian_iff`,
  `kyBosonicSLH`, `generatesGaussianCov_kyBosonicSLH_iff`,
  `exists_squeezed_pure_gaussian_generator_fin1`. Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Matrix Filter Topology
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder
variable {ι κ μ : Type*}
private lemma map_ofReal_inj_pg {p q : Type*} {M N : Matrix p q ℝ} (h : M.map Complex.ofReal = N.map
    Complex.ofReal) : M = N := by
  ext i j; exact Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma map_ofReal_transpose_pg {p q : Type*} (M : Matrix p q ℝ) :
    (Mᵀ).map Complex.ofReal = (M.map Complex.ofReal)ᴴ := by ext i j; simp [conjTranspose_apply]
/-! ### Pure Gaussian Symplectic Graph Decomposition -/
section PureGraphDecomposition
variable [Fintype ι] [DecidableEq ι]
/-- Principal positive-definite matrix square root $Y^{1/2}$. -/
noncomputable def posDefSqrt (Y : Matrix ι ι ℝ) : Matrix ι ι ℝ := CFC.sqrt Y
/-- Inverse positive-definite matrix square root $Y^{-1/2} = (Y^{1/2})^{-1}$. -/
noncomputable def posDefInvSqrt (Y : Matrix ι ι ℝ) : Matrix ι ι ℝ := (CFC.sqrt Y)⁻¹
private lemma posDefSqrt_transpose {Y : Matrix ι ι ℝ} : (posDefSqrt Y)ᵀ = posDefSqrt Y := by
  rw [posDefSqrt, ← conjTranspose_eq_transpose_of_trivial, (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg Y)).isHermitian.eq]
private lemma posDefSqrt_mul_self {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    posDefSqrt Y * posDefSqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg
private lemma isUnit_det_posDefSqrt {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    IsUnit (posDefSqrt Y).det := isUnit_iff_ne_zero.mpr fun h0 ↦ lt_irrefl (0 : ℝ)
  (by have h := hY.det_pos; rw [← posDefSqrt_mul_self hY, det_mul, h0, mul_zero] at h; exact h)
private lemma posDefSqrt_mul_invSqrt {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    posDefSqrt Y * posDefInvSqrt Y = 1 := mul_nonsing_inv _ (isUnit_det_posDefSqrt hY)
private lemma posDefInvSqrt_mul_sqrt {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    posDefInvSqrt Y * posDefSqrt Y = 1 := nonsing_inv_mul _ (isUnit_det_posDefSqrt hY)
private lemma posDefInvSqrt_transpose {Y : Matrix ι ι ℝ} : (posDefInvSqrt Y)ᵀ = posDefInvSqrt Y :=
    by rw [posDefInvSqrt, transpose_nonsing_inv, ← posDefSqrt, posDefSqrt_transpose]
private lemma posDefInvSqrt_mul_self {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    posDefInvSqrt Y * posDefInvSqrt Y = Y⁻¹ :=
  (inv_eq_right_inv <| by
    nth_rw 1 [← posDefSqrt_mul_self hY]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (posDefSqrt Y) (posDefInvSqrt Y),
      posDefSqrt_mul_invSqrt hY, Matrix.one_mul, posDefSqrt_mul_invSqrt hY]).symm
/-- Symplectic graph factor $\mathbb{S}$ of a pure Gaussian covariance matrix. -/
noncomputable def pureGraphSymplectic (X Y : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks
  (posDefInvSqrt Y) 0 (X * posDefInvSqrt Y) (posDefSqrt Y)
/-- Pure Gaussian graph covariance matrix $\mathbb{V} = \frac{1}{2}\mathbb{S}\mathbb{S}^\top$. -/
noncomputable def pureGraphCov (X Y : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := (1 / 2 : ℝ) •
  (pureGraphSymplectic X Y * (pureGraphSymplectic X Y)ᵀ)
/-- Symplecticity of `pureGraphSymplectic X Y` when $X^\top = X$ and $Y \succ 0$. -/
theorem isRealSymplecticMat_pureGraphSymplectic {X Y : Matrix ι ι ℝ} (hX : X.IsSymm) (hY : Y.PosDef)
    : IsRealSymplecticMat (pureGraphSymplectic X Y) := by
  rw [isRealSymplecticMat_iff_mul_realJSymp]; have h1 := posDefSqrt_mul_invSqrt hY
  have h2 := posDefInvSqrt_mul_sqrt hY
  exact ⟨by
      rw [pureGraphSymplectic, realJSymp_def, fromBlocks_transpose, transpose_zero, transpose_mul,
        hX.eq, posDefSqrt_transpose, posDefInvSqrt_transpose, fromBlocks_multiply,
        fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul,
        neg_zero, add_zero, zero_add, h1, h2]
      rw [← Matrix.mul_assoc (posDefSqrt Y), h1, Matrix.one_mul, Matrix.mul_assoc X, h2,
        Matrix.mul_one, neg_add_cancel],
    by rw [pureGraphSymplectic, realJSymp_def, fromBlocks_transpose, transpose_zero, transpose_mul,
         hX.eq, posDefSqrt_transpose, posDefInvSqrt_transpose, fromBlocks_multiply,
         fromBlocks_multiply]; simp [Matrix.mul_assoc, h1, h2]⟩
/-- Explicit block formula for $\mathbb{S}^{-1} = \mathbb{S}^\sharp$. -/
theorem realSharpAdjoint_pureGraphSymplectic {X Y : Matrix ι ι ℝ} (hX : X.IsSymm) : realSharpAdjoint
    (pureGraphSymplectic X Y) = fromBlocks (posDefSqrt Y) 0 (-posDefInvSqrt Y * X) (posDefInvSqrt Y)
    := by
  rw [realSharpAdjoint_def, pureGraphSymplectic, realJSymp_def, fromBlocks_transpose,
    transpose_zero, transpose_mul, hX.eq, posDefSqrt_transpose, posDefInvSqrt_transpose,
    fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]; simp
/-- Unit determinant $\det(\mathbb{S}) = 1$ of `pureGraphSymplectic X Y`. -/
theorem det_pureGraphSymplectic (X : Matrix ι ι ℝ) {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    (pureGraphSymplectic X Y).det = 1 := by
  rw [pureGraphSymplectic, det_fromBlocks_zero₁₂, ← det_mul, posDefInvSqrt_mul_sqrt hY, det_one]
/-- Positive definiteness of `pureGraphCov X Y` for any $X$ and $Y \succ 0$. -/
theorem pureGraphCov_posDef (X : Matrix ι ι ℝ) {Y : Matrix ι ι ℝ} (hY : Y.PosDef) : (pureGraphCov X
    Y).PosDef := by
  have hS_unit : IsUnit (pureGraphSymplectic X Y)ᵀ :=
    (by rw [isUnit_iff_isUnit_det, det_transpose, det_pureGraphSymplectic X hY]; exact isUnit_one);
    refine (?_ : (pureGraphSymplectic X Y * (pureGraphSymplectic X Y)ᵀ).PosDef).smul (by norm_num);
    rw [show pureGraphSymplectic X Y * (pureGraphSymplectic X Y)ᵀ = ((pureGraphSymplectic X Y)ᵀ)ᴴ *
    1 * (pureGraphSymplectic X Y)ᵀ
    by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one]]; exact
    PosDef.one.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS_unit)
/-- Symmetry, positivity, $\det = (1/2)^{2|\iota|}$, and $\mathbb{V} \pm
\frac{\imath}{2}\mathbb{J}_\iota \succeq 0$. -/
theorem pureGraphCov_properties {X Y : Matrix ι ι ℝ} (hX : X.IsSymm) (hY : Y.PosDef) : (pureGraphCov
    X Y).IsSymm ∧ (pureGraphCov X Y).PosDef ∧ (pureGraphCov X Y).det = (1 / 2 : ℝ) ^ (2 *
    Fintype.card ι) ∧ (((pureGraphCov X Y).map Complex.ofReal) + (Complex.I / 2) • jSymp
    ι).PosSemidef ∧ (((pureGraphCov X Y).map Complex.ofReal) - (Complex.I / 2) • jSymp ι).PosSemidef
    := by
  let S := pureGraphSymplectic X Y; let Sc : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := S.map Complex.ofReal; have
    hSJ : Sc * ((Complex.I / 2 : ℂ) • jSymp ι) * Scᴴ = (Complex.I / 2 : ℂ) • jSymp ι := (by
    rw [Matrix.mul_smul, Matrix.smul_mul, show Sc * jSymp ι * Scᴴ = jSymp ι by
      simpa [Sc, map_ofReal_mul, map_ofReal_transpose_pg] using congrArg (·.map Complex.ofReal)
        (((isRealSymplecticMat_iff_mul_realJSymp S).mp (isRealSymplecticMat_pureGraphSymplectic hX
        hY)).1)]); have hVmap : (pureGraphCov X Y).map Complex.ofReal = Sc * ((1 / 2 : ℂ) • 1) * Scᴴ
    := (by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]; ext i j; simp [pureGraphCov, S, Sc, ←
      map_ofReal_transpose_pg, Matrix.mul_apply]); have hJ : (quadratureUnitary ι)ᴴ * ((Complex.I /
    2 : ℂ) • jSymp ι) * quadratureUnitary ι = (1 / 2 : ℂ) • jDiag ι := (by
    simpa [Matrix.mul_smul, Matrix.smul_mul, smul_smul, div_eq_mul_inv, mul_comm] using congrArg ((1
      / 2 : ℂ) • ·) (conjTranspose_jSymp_quadratureUnitary (ι := ι))); have hback : ∀ M : Matrix (ι
    ⊕ ι) (ι ⊕ ι) ℂ, ((quadratureUnitary ι)ᴴ * M * quadratureUnitary ι).PosSemidef → M.PosSemidef :=
    (fun M hM ↦
    by simpa [Matrix.mul_assoc] using hM.mul_mul_conjTranspose_same (quadratureUnitary ι))
  have hpm : ∀ s : ℂ, s = 1 ∨ s = -1 → (((1 / 2 : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) + s •
    ((Complex.I / 2) • jSymp ι)).PosSemidef) := (fun s hs ↦ hback _ (by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul _ s, Matrix.smul_mul s, hJ,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, conjTranspose_mul_quadratureUnitary,
      show ((1 / 2 : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) + s • ((1 / 2 : ℂ) • jDiag ι)) =
        diagonal (Sum.elim (fun _ ↦ (1 + s) / 2) (fun _ ↦ (1 - s) / 2))
        by ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [jDiag_def, h] <;> ring]
    exact PosSemidef.diagonal fun x ↦ by rcases hs with rfl | rfl <;> cases x <;> norm_num))
  exact ⟨by simp [pureGraphCov, Matrix.IsSymm, transpose_smul, transpose_mul], pureGraphCov_posDef X
    hY, by
    rw [pureGraphCov, det_smul, det_mul, det_transpose, det_pureGraphSymplectic X hY,
      Fintype.card_sum, two_mul, mul_one, mul_one], by
    rw [hVmap, ← hSJ]; simpa [Matrix.mul_add, Matrix.add_mul] using (hpm 1 (.inl
      rfl)).mul_mul_conjTranspose_same Sc, by
    rw [hVmap, ← hSJ]; simpa [Matrix.mul_add, Matrix.add_mul, sub_eq_add_neg] using (hpm (-1) (.inr
      rfl)).mul_mul_conjTranspose_same Sc⟩
end PureGraphDecomposition
/-- On `Fin n`, all Williamson symplectic eigenvalues of `pureGraphCov X Y` equal $\frac{1}{2}$. -/
theorem symplecticEigenvalues_pureGraphCov {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (hY : Y.PosDef) : (pureGraphCov_posDef X hY).symplecticEigenvalues = fun _ : Fin n ↦ (1 / 2 : ℝ)
    := by
  have hS : pureGraphSymplectic X Y ∈ Matrix.symplecticGroup (Fin n) ℝ :=
    (isRealSymplecticMat_iff_mem_symplecticGroup _).mp (isRealSymplecticMat_pureGraphSymplectic hX
    hY); have hhalf : ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosDef :=
    PosDef.one.smul (by norm_num); have heq : pureGraphCov X Y = pureGraphSymplectic X Y * ((1 / 2 :
    ℝ) • 1) * (pureGraphSymplectic X Y)ᵀ :=
    (by rw [pureGraphCov, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]); rw
    [PosDef.symplecticEigenvalues_congr heq (pureGraphCov_posDef X hY) (heq ▸ pureGraphCov_posDef X
    hY), hhalf.symplecticEigenvalues_mul_mul_transpose hS, PosDef.one.symplecticEigenvalues_smul
    (by norm_num) hhalf, PosDef.one.symplecticEigenvalues_one]; ext; ring
/-! ### Steady-State Gaussian Generation Criterion -/
section GenerationCriterion
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- `P` asymptotically generates `V` if means decay to `0` and OU covariances converge to `V`. -/
def GeneratesGaussianCov (P : QuadratureSLH ι κ) (V : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Prop := (∀ x₀ : ι
  ⊕ ι → ℝ, Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • realSysA P) *ᵥ x₀) atTop (𝓝 0)) ∧ (∀ V₀ :
  Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, Tendsto (Matrix.ouCovariance (realSysA P) ((1 / Real.sqrt 2 : ℝ) •
  realSysB P) V₀) atTop (𝓝 V))
private lemma isHurwitzStable_of_forall_tendsto_exp_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hlim : ∀ x₀ : n → ℝ, Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) *ᵥ x₀)
    atTop (𝓝 0)) : A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; have hcoe : (algebraMap ℝ ℂ : ℝ → ℂ) =
    Complex.ofReal := rfl; intro z v hv hAv; rw [hcoe] at hAv
  have hpow : ∀ (t : ℝ) (k : ℕ), ((t • A).map Complex.ofReal) ^ k *ᵥ v = ((t : ℂ) * z) ^ k • v :=
    fun t ↦
    have hsm : (t • A).map Complex.ofReal = (t : ℂ) • A.map Complex.ofReal := (by ext; simp)
    Nat.rec (by simp) fun k ih ↦ by
      rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hsm, smul_mulVec, hAv, smul_smul, smul_smul,
        pow_succ']; congr 1; ring
  have hexp_v : ∀ t : ℝ, (NormedSpace.exp (t • A)).map Complex.ofReal *ᵥ v = Complex.exp ((t : ℂ) *
    z) • v := fun t ↦ by
    have hmap := Matrix.exp_map_ofReal (t • A); rw [hcoe] at hmap; rw [hmap]
    open scoped Matrix.Norms.L2Operator in
    let _ : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _; let L : Matrix n n ℂ →L[ℝ] (n
      → ℂ) := { toFun := fun M ↦ M *ᵥ v, map_add' := fun M N ↦ add_mulVec M N v, map_smul' := fun c
      M ↦ smul_mulVec c M v, cont := (continuous_id : Continuous fun M : Matrix n n ℂ ↦
        M).matrix_mulVec continuous_const }; have hs1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 :=
      ℚ) ((t • A).map Complex.ofReal)).map L.toAddMonoidHom L.continuous; have hs2_sc :=
      NormedSpace.expSeries_div_hasSum_exp ((t : ℂ) * z); rw [Complex.exp_eq_exp_ℂ]; let S : ℂ →L[ℂ]
      (n → ℂ) := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v; refine (?_ : HasSum (fun k : ℕ ↦
      (((t : ℂ) * z) ^ k / (k.factorial : ℂ)) • v) (L.toAddMonoidHom (NormedSpace.exp ((t • A).map
      Complex.ofReal)))).unique (hs2_sc.map S.toAddMonoidHom S.continuous)
    convert hs1 using 1; ext k i
    change (((t : ℂ) * z) ^ k / (k.factorial : ℂ) * v i) = ((((k.factorial⁻¹ : ℚ) : ℝ) • ((t •
      A).map Complex.ofReal ^ k)) *ᵥ v) i; rw [show ((((k.factorial⁻¹ : ℚ) : ℝ) • ((t • A).map
      Complex.ofReal ^ k)) *ᵥ v) i = (((k.factorial⁻¹ : ℚ) : ℝ) • (((t • A).map Complex.ofReal ^ k)
      *ᵥ v)) i by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc], hpow t k, ←
      Complex.coe_smul, smul_smul]; push_cast; simp only [Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv; have hvi_pos : 0 < ‖v i‖ := norm_pos_iff.mpr hvi; let vr
    : n → ℝ := (fun j ↦ (v j).re); let vi : n → ℝ := (fun j ↦ (v j).im); have hsplit : ∀ t : ℝ,
    ((NormedSpace.exp (t • A)).map Complex.ofReal *ᵥ v) i = (((NormedSpace.exp (t • A) *ᵥ vr) i : ℝ)
    : ℂ) + Complex.I * (((NormedSpace.exp (t • A) *ᵥ vi) i : ℝ) : ℂ) := (fun t ↦ by
    apply Complex.ext <;> simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum, vr, vi]);
    have hlim_i : Tendsto (fun t : ℝ ↦ ‖Complex.exp ((t : ℂ) * z) * v i‖) atTop (𝓝 0) := (by
    have hc1 := Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp (hlim vr))
      i); have hc2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp
      (hlim vi)) i)).const_mul Complex.I; have hc := (hc1.add hc2).norm; simp only [Pi.zero_apply,
      Complex.ofReal_zero, mul_zero, add_zero, norm_zero] at hc; exact hc.congr (fun t ↦
      by dsimp only [Function.comp_apply]; rw [← hsplit t, congrFun (hexp_v t) i]; rfl)); by_contra
    hz_nn; have hz0 : 0 ≤ z.re := not_lt.mp hz_nn; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
    hlim_i) (‖v i‖ / 2) (by positivity); let T := max N 0; have hlt := hN T (le_max_left N 0); rw
    [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, Complex.norm_exp] at hlt; have
    hge : ‖v i‖ ≤ Real.exp (((T : ℂ) * z).re) * ‖v i‖ := (by
    rw [show ((T : ℂ) * z).re = T * z.re by simp [Complex.mul_re]]; exact le_mul_of_one_le_left
      hvi_pos.le (Real.one_le_exp (mul_nonneg (le_max_right N 0) hz0))); linarith
/-- `GeneratesGaussianCov P V` iff `P` is Hurwitz stable and solves the steady Lyapunov equation. -/
theorem generatesGaussianCov_iff_isHurwitzStable_and_lyapunov (P : QuadratureSLH ι κ) (V : Matrix (ι
    ⊕ ι) (ι ⊕ ι) ℝ) : GeneratesGaussianCov P V ↔ P.IsHurwitzStable ∧ realSysA P * V + V * (realSysA
    P)ᵀ + (1 / 2 : ℝ) • (realSysB P * (realSysB P)ᵀ) = 0 := by
  let B' := (1 / Real.sqrt 2 : ℝ) • realSysB P; have hBB : B' * B'ᵀ = (1 / 2 : ℝ) • (realSysB P *
    (realSysB P)ᵀ) := (by
    dsimp [B']; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num)])
  exact ⟨fun ⟨hmean, hcov⟩ ↦ by
      have hH : P.IsHurwitzStable := isHurwitzStable_of_forall_tendsto_exp_mulVec hmean; refine ⟨hH,
        ?_⟩
      rw [tendsto_nhds_unique (hcov 0) (hH.tendsto_ouCovariance B' 0), ← hBB,
        hH.mul_infiniteControllabilityGramian_add_mul_transpose B', neg_add_cancel],
    fun ⟨hH, hLyap⟩ ↦ by
      have hLyap' : (realSysA P * V + V * (realSysA P)ᵀ) + B' * B'ᵀ = 0 := (by rwa [hBB]); refine
        ⟨hH.tendsto_exp_realSysA_mulVec_zero, fun V₀ ↦ ?_⟩; rw
        [hH.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq
        (eq_neg_of_add_eq_zero_left hLyap')]
      exact hH.tendsto_ouCovariance B' V₀⟩
end GenerationCriterion
/-! ### Koga–Yamamoto Characterization of Pure Gaussian State Generation -/
section KogaYamamoto
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
private lemma passiveA_unfold_pg (Ωm : Matrix ι ι ℂ) (Cm : Matrix κ ι ℂ) : passiveA Ωm Cm =
  -Complex.I • Ωm - (1 / 2 : ℂ) • (Cmᴴ * Cm) := rfl
private lemma quadH_unfold_pg (B : BosonicSLH ι κ μ) : quadH B = quadratureUnitary ι * omegaMat B *
  (quadratureUnitary ι)ᴴ := rfl
private lemma quadD_unfold_pg (B : BosonicSLH ι κ μ) : quadD B = quadratureUnitary κ * sysD B *
  (quadratureUnitary κ)ᴴ := rfl
private lemma quadC_unfold_pg (B : BosonicSLH ι κ μ) : quadC B = quadratureUnitary κ * sysC B *
  (quadratureUnitary ι)ᴴ := rfl
private lemma quadB_unfold_pg (B : BosonicSLH ι κ μ) : quadB B = quadratureUnitary ι * sysB B *
  (quadratureUnitary κ)ᴴ := rfl
private lemma quadA_unfold_pg (B : BosonicSLH ι κ μ) : quadA B = quadratureUnitary ι * sysA B *
  (quadratureUnitary ι)ᴴ := rfl
private noncomputable abbrev invSqrt2C_pg : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
private noncomputable abbrev sqrt2C_pg : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
/-- Koga–Yamamoto Hamiltonian matrix $\mathbb{H}$ parameterized by $(X, Y, R, \Gamma)$. -/
noncomputable def kyHamiltonian (X Y R Γ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks (X
  * R * X + Y * R * Y - Γ * Y⁻¹ * X - X * Y⁻¹ * Γᵀ) (-X * R + Γ * Y⁻¹) (-R * X + Y⁻¹ * Γᵀ) R
/-- Koga–Yamamoto coupling matrix $\Lambda = P^\top [-Z \quad I]$ where $Z = X + \imath Y$. -/
def kyLambda (X Y : Matrix ι ι ℝ) (P : Matrix ι κ ℂ) : Matrix κ (ι ⊕ ι) ℂ := Pᵀ * fromCols (-(X.map
  Complex.ofReal + Complex.I • Y.map Complex.ofReal)) 1
/-- Koga–Yamamoto complex drift matrix $Q = -\imath R Y + Y^{-1} \Gamma$. -/
noncomputable def kyQ (Y R Γ : Matrix ι ι ℝ) : Matrix ι ι ℂ := -Complex.I • (R * Y).map
  Complex.ofReal + (Y⁻¹ * Γ).map Complex.ofReal
private lemma conjTranspose_doubledUp {p q : Type*} (U V : Matrix p q ℂ) :
    (doubledUp U V)ᴴ = doubledUp Uᴴ Vᵀ := by simp [doubledUp_def, fromBlocks_conjTranspose]
private lemma fromCols_mul_fromBlocks_eq {p q r s : Type*} [Fintype q] [Fintype r] (A : Matrix p q
    ℂ) (B : Matrix p r ℂ) (M₁₁ : Matrix q s ℂ) (M₁₂ : Matrix q s ℂ) (M₂₁ : Matrix r s ℂ) (M₂₂ :
    Matrix r s ℂ) : fromCols A B * fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ = fromCols (A * M₁₁ + B * M₂₁) (A *
    M₁₂ + B * M₂₂) := by ext i (j | j) <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
private lemma mul_fromCols_eq {p q r s : Type*} [Fintype q]
    (M : Matrix p q ℂ) (A : Matrix q r ℂ) (B : Matrix q s ℂ) :
    M * fromCols A B = fromCols (M * A) (M * B) := by ext i (j | j) <;> simp [Matrix.mul_apply]
omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
private lemma isDoubledUp_quad_conj_real (H : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    IsDoubledUp ((quadratureUnitary ι)ᴴ * H.map Complex.ofReal * quadratureUnitary ι) :=
  (isDoubledUp_iff_conjMat_quadrature _).mpr <| by
    rw [show quadratureUnitary ι * ((quadratureUnitary ι)ᴴ * H.map Complex.ofReal *
      quadratureUnitary ι) * (quadratureUnitary ι)ᴴ = H.map Complex.ofReal by
      simp [Matrix.mul_assoc]]
    ext i j; simp
private lemma isDoubledUp_conjTranspose_pg {p q : Type*} {M : Matrix (p ⊕ p) (q ⊕ q) ℂ} (h :
    IsDoubledUp M) : IsDoubledUp Mᴴ := by
  rcases h with ⟨U, V, rfl⟩; rw [conjTranspose_doubledUp]; exact isDoubledUp_doubledUp _ _
private noncomputable def symplecticTransformSLH (B : BosonicSLH ι κ μ)
    (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) (hS : IsRealSymplecticMat S) : BosonicSLH ι κ μ :=
  let Tb := (bogoliubovMulEquivSymplecticGroup ι).symm
    ⟨S, (isRealSymplecticMat_iff_mem_symplecticGroup S).mp hS⟩
  let Ωt := Tb.1ᴴ * omegaMat B * Tb.1; let Ct := sysC B * Tb.1
  have hdup : IsDoubledUp Ωt :=
    ((isDoubledUp_conjTranspose_pg Tb.2.1).mul (isDoubledUp_omegaMat B)).mul Tb.2.1
  have hherm : Ωt.IsHermitian := by
    change Ωtᴴ = Ωt; simp [Ωt, conjTranspose_mul, (omegaMat_isHermitian B).eq, Matrix.mul_assoc]
  { Ωminus := Ωt.toBlocks₁₁, Ωplus := Ωt.toBlocks₁₂, Cminus := Ct.toBlocks₁₁,
    Cplus := Ct.toBlocks₁₂, S := B.S, K := 0, hS_mul := B.hS_mul, hS_conj_mul := B.hS_conj_mul,
    hΩminus := by ext i j; exact congr_fun (congr_fun (congrArg toBlocks₁₁ hherm.eq) i) j,
    hΩplus := by
      have h12 := congrArg toBlocks₁₂ hherm.eq; conv at h12 => lhs; rw [hdup.eq_doubledUp_toBlocks]
      simpa [doubledUp_def, fromBlocks_conjTranspose] using h12 }
private lemma symplecticTransformSLH_matrices (B : BosonicSLH ι κ μ) (S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)
    (hS : IsRealSymplecticMat S) : let B' := symplecticTransformSLH B S hS;
    (B'.toQuadratureSLH.H = Sᵀ * B.toQuadratureSLH.H * S) ∧ (B'.toQuadratureSLH.C =
      B.toQuadratureSLH.C * S) ∧ (quadLambda B' = quadLambda B * S.map Complex.ofReal) ∧
      (realSysB B'.toQuadratureSLH = realSharpAdjoint S * realSysB B.toQuadratureSLH) ∧
      (realSysA B'.toQuadratureSLH = realSharpAdjoint S * realSysA B.toQuadratureSLH * S) := by
  intro B'; let Tmat : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ := (quadratureUnitary ι)ᴴ * S.map Complex.ofReal *
    quadratureUnitary ι; have hVTV : quadratureUnitary ι * Tmat * (quadratureUnitary ι)ᴴ = S.map
    Complex.ofReal := (by simp [Tmat, Matrix.mul_assoc]); have hVThV : quadratureUnitary ι * Tmatᴴ *
    (quadratureUnitary ι)ᴴ = (Sᵀ).map Complex.ofReal :=
    (by simp [Tmat, conjTranspose_mul, ← map_ofReal_transpose_pg, Matrix.mul_assoc]); have hT_dup :
    IsDoubledUp Tmat := ((bogoliubovMulEquivSymplecticGroup ι).symm ⟨S,
    (isRealSymplecticMat_iff_mem_symplecticGroup S).mp hS⟩).2.1; have hΩ' : omegaMat B' = Tmatᴴ *
    omegaMat B * Tmat := (by
    rw [omegaMat_def]; exact (((isDoubledUp_conjTranspose_pg hT_dup).mul (isDoubledUp_omegaMat
      B)).mul hT_dup).eq_doubledUp_toBlocks.symm); have hC' : sysC B' = sysC B * Tmat :=
    (by rw [sysC_def]; exact ((isDoubledUp_sysC B).mul hT_dup).eq_doubledUp_toBlocks.symm); have hH
    : B'.toQuadratureSLH.H = Sᵀ * B.toQuadratureSLH.H * S := map_ofReal_inj_pg (by
    rw [map_ofReal_toQuadratureSLH_H, map_ofReal_mul, map_ofReal_mul, map_ofReal_toQuadratureSLH_H,
      quadH_unfold_pg, quadH_unfold_pg, hΩ', ← hVThV, ← hVTV]; simp [Matrix.mul_assoc]); have hC :
    B'.toQuadratureSLH.C = B.toQuadratureSLH.C * S := map_ofReal_inj_pg (by
    rw [map_ofReal_toQuadratureSLH_C, map_ofReal_mul, map_ofReal_toQuadratureSLH_C, quadC_unfold_pg,
      quadC_unfold_pg, hC', ← hVTV]; simp [Matrix.mul_assoc]); have hΛ : quadLambda B' = quadLambda
    B * S.map Complex.ofReal := (by
    let E : Matrix κ (κ ⊕ κ) ℂ := fromCols (1 : Matrix κ κ ℂ) (0 : Matrix κ κ ℂ); have hcols : ∀ P₀
      : BosonicSLH ι κ μ, fromCols P₀.Cminus P₀.Cplus = E * sysC P₀ := (fun P₀ ↦ by
      rw [sysC_def, doubledUp_def, show E = fromCols 1 0 from rfl, fromCols_mul_fromBlocks_eq];
        simp); rw [quadLambda_def, hcols B', hC', ← Matrix.mul_assoc E, ← hcols B, show (fromCols
      B.Cminus B.Cplus * Tmat) * (quadratureUnitary ι)ᴴ = fromCols B.Cminus B.Cplus *
      (quadratureUnitary ι)ᴴ * (quadratureUnitary ι * Tmat * (quadratureUnitary ι)ᴴ)
      by simp [Matrix.mul_assoc], hVTV, ← quadLambda_def]); have hD : B'.toQuadratureSLH.D =
    B.toQuadratureSLH.D := (by
    rw [BosonicSLH.toQuadratureSLH_D, BosonicSLH.toQuadratureSLH_D, quadD_unfold_pg,
      quadD_unfold_pg, sysD_def, sysD_def]; rfl); have hB : realSysB B'.toQuadratureSLH =
    realSharpAdjoint S * realSysB B.toQuadratureSLH :=
    (by rw [realSysB_def, realSysB_def, hC, hD, realSharpAdjoint_mul]; simp [Matrix.mul_assoc]);
    have hSJ : realSharpAdjoint S * realJSymp ι = realJSymp ι * Sᵀ :=
    (by rw [realSharpAdjoint_def, Matrix.mul_assoc, realJSymp_mul_self]; simp); have hA : realSysA
    B'.toQuadratureSLH = realSharpAdjoint S * realSysA B.toQuadratureSLH * S := (by
    rw [realSysA_def, realSysA_def, hH, hC, realSharpAdjoint_mul, Matrix.mul_sub, Matrix.sub_mul];
      exact congrArg₂ Sub.sub (by simp only [← Matrix.mul_assoc, hSJ])
      (by simp [Matrix.mul_assoc])); exact ⟨hH, hC, hΛ, hB, hA⟩
private lemma vacuum_lyapunov_iff_isPassive (B₀ : BosonicSLH ι κ μ) : realSysA B₀.toQuadratureSLH +
    (realSysA B₀.toQuadratureSLH)ᵀ + realSysB B₀.toQuadratureSLH * (realSysB B₀.toQuadratureSLH)ᵀ =
    0 ↔ B₀.IsPassive := by
  let Aᵣ := realSysA B₀.toQuadratureSLH; let Bᵣ := realSysB B₀.toQuadratureSLH; have hLHS : (Aᵣ +
    Aᵣᵀ + Bᵣ * Bᵣᵀ).map Complex.ofReal = quadratureUnitary ι * (sysA B₀ + (sysA B₀)ᴴ + sysB B₀ *
    (sysB B₀)ᴴ) * (quadratureUnitary ι)ᴴ := (by
    have hadd_map : ∀ M N : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, (M + N).map Complex.ofReal = M.map
      Complex.ofReal + N.map Complex.ofReal := (fun M N ↦ by ext i j; simp); rw [hadd_map, hadd_map,
      map_ofReal_mul, map_ofReal_transpose_pg, map_ofReal_transpose_pg]; dsimp [Aᵣ, Bᵣ]; rw
      [map_ofReal_realSysA_toQuadratureSLH, map_ofReal_realSysB_toQuadratureSLH]; simp
      [quadA_unfold_pg, quadB_unfold_pg, conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc])
  have hmap_iff : Aᵣ + Aᵣᵀ + Bᵣ * Bᵣᵀ = 0 ↔ sysA B₀ + (sysA B₀)ᴴ + sysB B₀ * (sysB B₀)ᴴ = 0 := ⟨fun
    h ↦ by
      have hc := congrArg (·.map Complex.ofReal) h; rw [hLHS] at hc
      simpa [Matrix.mul_assoc] using congrArg ((quadratureUnitary ι)ᴴ * · * quadratureUnitary ι) hc,
     fun h ↦ map_ofReal_inj_pg (by rw [hLHS, h]; simp)⟩
  change Aᵣ + Aᵣᵀ + Bᵣ * Bᵣᵀ = 0 ↔ _; rw [hmap_iff]; have hDD : sysD B₀ * (sysD B₀)ᴴ = 1 := (by
    have hSc : conjMat B₀.S * (B₀.S)ᵀ = 1 :=
      (by simpa [conjMat_mul, conjMat_conjTranspose] using congrArg conjMat B₀.hS_mul); simp
      [sysD_def, doubledUp_def, fromBlocks_conjTranspose, fromBlocks_multiply, B₀.hS_mul, hSc, ←
      fromBlocks_one]); have hBB : sysB B₀ * (sysB B₀)ᴴ = jDiag ι * (sysC B₀)ᴴ * sysC B₀ * jDiag ι
    := (by
    have hd : ∀ M : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ, sysD B₀ * ((sysD B₀)ᴴ * M) = M := (fun M ↦
      by rw [← Matrix.mul_assoc, hDD, Matrix.one_mul]); have hj : ∀ M : Matrix (κ ⊕ κ) (ι ⊕ ι) ℂ,
      jDiag κ * (jDiag κ * M) = M := (fun M ↦
      by rw [← Matrix.mul_assoc, jDiag_mul_self, Matrix.one_mul]); rw [sysB_def, flatAdjoint_def];
      simp only [conjTranspose_mul, conjTranspose_neg, jDiag_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, hd,
      hj]); have hΩ_part : -Complex.I • (jDiag ι * omegaMat B₀) + (-Complex.I • (jDiag ι * omegaMat
    B₀))ᴴ = fromBlocks 0 ((-2 * Complex.I) • B₀.Ωplus) ((2 * Complex.I) • (B₀.Ωplus)ᴴ) 0 := (by
    rw [conjTranspose_smul, conjTranspose_mul, (omegaMat_isHermitian B₀).eq, jDiag_conjTranspose];
      simp only [omegaMat_def, doubledUp_def, jDiag_def, fromBlocks_multiply, fromBlocks_smul,
      fromBlocks_add, show conjMat B₀.Ωplus = (B₀.Ωplus)ᴴ
      by rw [← transpose_conjMat_eq_conjTranspose, B₀.hΩplus], Complex.star_def];
      ext (i | i) (j | j) <;> simp <;> ring); have hC_part : -((1 / 2 : ℂ) • (flatAdjoint (sysC B₀)
    * sysC B₀)) - ((1 / 2 : ℂ) • (flatAdjoint (sysC B₀) * sysC B₀))ᴴ + jDiag ι * (sysC B₀)ᴴ * sysC
    B₀ * jDiag ι = fromBlocks ((2 : ℂ) • ((B₀.Cplus)ᵀ * conjMat B₀.Cplus)) (-((B₀.Cminus)ᴴ *
    B₀.Cplus + (B₀.Cplus)ᵀ * conjMat B₀.Cminus)) (-((B₀.Cplus)ᴴ * B₀.Cminus + (B₀.Cminus)ᵀ * conjMat
    B₀.Cplus)) ((2 : ℂ) • ((B₀.Cplus)ᴴ * B₀.Cplus)) := (by
    have htrCp : (B₀.Cplus)ᵀᴴ = conjMat B₀.Cplus := rfl; have htrCm : (B₀.Cminus)ᵀᴴ = conjMat
      B₀.Cminus := rfl; rw [sysC_def, flatAdjoint_doubledUp, doubledUp_mul]; simp only
      [doubledUp_def, jDiag_def, sub_eq_add_neg, fromBlocks_conjTranspose, fromBlocks_multiply,
      fromBlocks_smul, fromBlocks_neg, fromBlocks_add, conjTranspose_smul, conjMat_add, conjMat_mul,
      conjMat_neg, conjMat_conjMat, conjMat_conjTranspose, conjTranspose_conjMat];
      ext (i | i) (j | j) <;> simp [htrCp, htrCm] <;> ring); rw [show sysA B₀ + (sysA B₀)ᴴ + sysB B₀
    * (sysB B₀)ᴴ = (-Complex.I • (jDiag ι * omegaMat B₀) + (-Complex.I • (jDiag ι * omegaMat B₀))ᴴ)
    + (-((1 / 2 : ℂ) • (flatAdjoint (sysC B₀) * sysC B₀)) - ((1 / 2 : ℂ) • (flatAdjoint (sysC B₀) *
    sysC B₀))ᴴ + jDiag ι * (sysC B₀)ᴴ * sysC B₀ * jDiag ι)
    by rw [sysA_def, conjTranspose_sub, hBB]; abel, hΩ_part, hC_part, fromBlocks_add,
    BosonicSLH.isPassive_def]; refine ⟨fun h0 ↦ ?_, fun ⟨hC0, hΩ0⟩ ↦
    by rw [hC0, hΩ0]; simp [fromBlocks_zero]⟩; have h22 : (0 : Matrix ι ι ℂ) + (2 : ℂ) •
    ((B₀.Cplus)ᴴ * B₀.Cplus) = 0 := congrArg toBlocks₂₂ h0; rw [zero_add] at h22; have hC0 :
    B₀.Cplus = 0 := conjTranspose_mul_self_eq_zero.mp ((smul_eq_zero.mp h22).resolve_left
    (by norm_num)); have h12 : (-2 * Complex.I) • B₀.Ωplus + -((B₀.Cminus)ᴴ * B₀.Cplus + (B₀.Cplus)ᵀ
    * conjMat B₀.Cminus) = 0 := congrArg toBlocks₁₂ h0; rw [hC0] at h12; simp only [Matrix.mul_zero,
    transpose_zero, Matrix.zero_mul, add_zero, neg_zero] at h12; exact ⟨hC0, (smul_eq_zero.mp
    h12).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)⟩
private lemma passive_isObservable_iff_bosonic {B₀ : BosonicSLH ι κ μ} (hP : B₀.IsPassive) :
    B₀.toQuadratureSLH.IsObservable ↔ Matrix.IsObservable (-Complex.I • B₀.Ωminus) B₀.Cminus := by
  have hfb : Matrix.IsObservable (-Complex.I • B₀.Ωminus) B₀.Cminus ↔ Matrix.IsObservable (passiveA
    B₀.Ωminus B₀.Cminus) B₀.Cminus := (by
    rw [show passiveA B₀.Ωminus B₀.Cminus = -Complex.I • B₀.Ωminus + (-(1 / 2 : ℂ) • (B₀.Cminus)ᴴ) *
      B₀.Cminus by ext i j; simp [passiveA_unfold_pg, Matrix.smul_mul]; ring,
      Matrix.isObservable_add_mul_iff]); rw [hfb, QuadratureSLH.isObservable_iff,
    Matrix.isObservable_real_iff_pbh, Matrix.isObservable_iff_pbh]; have hcoe : (algebraMap ℝ ℂ : ℝ
    → ℂ) = Complex.ofReal := rfl
  exact ⟨fun hobs lam u hu hAu hCu ↦ by
      let z : ι ⊕ ι → ℂ := Sum.elim u 0; let v : ι ⊕ ι → ℂ := quadratureUnitary ι *ᵥ z; have hU :
        (quadratureUnitary ι)ᴴ *ᵥ v = z := (by simp [v, mulVec_mulVec]); have hv : v ≠ 0 := (fun h0
        ↦ hu <| funext fun i ↦ congrFun (by simpa [h0] using hU.symm : z = 0) (Sum.inl i)); have hAz
        : sysA B₀ *ᵥ z = lam • z := (by
        ext (i | i) <;> simp [sysA_eq_doubledUp_passiveA B₀ hP, doubledUp_def, z, fromBlocks_mulVec,
          congrFun hAu i]); have hCz : sysC B₀ *ᵥ z = 0 := (by
        ext (k | k) <;> simp [sysC_def, hP.1, doubledUp_def, z, fromBlocks_mulVec, congrFun hCu k])
      exact hobs lam v hv (by
        rw [hcoe, map_ofReal_realSysA_toQuadratureSLH, quadA_unfold_pg, Matrix.mul_assoc, ←
          mulVec_mulVec, ← mulVec_mulVec v, hU, hAz, mulVec_smul]) (by
        rw [hcoe, map_ofReal_toQuadratureSLH_C, quadC_unfold_pg, Matrix.mul_assoc, ← mulVec_mulVec,
          ← mulVec_mulVec v, hU, hCz, mulVec_zero]),
    fun hobs lam v hv hAv hCv ↦ by
      rw [hcoe, map_ofReal_realSysA_toQuadratureSLH, quadA_unfold_pg] at hAv; rw [hcoe,
        map_ofReal_toQuadratureSLH_C, quadC_unfold_pg] at hCv; let z : ι ⊕ ι → ℂ :=
        (quadratureUnitary ι)ᴴ *ᵥ v
      have hz : z ≠ 0 := fun h0 ↦ hv <| by
        simpa [z, mulVec_mulVec] using congrArg (quadratureUnitary ι *ᵥ ·) h0
      have hAz : sysA B₀ *ᵥ z = lam • z := (by
        simpa [z, mulVec_mulVec, Matrix.mul_assoc, mulVec_smul] using congrArg ((quadratureUnitary
          ι)ᴴ *ᵥ ·) hAv); have hCz : sysC B₀ *ᵥ z = 0 := (by
        simpa [z, mulVec_mulVec, Matrix.mul_assoc] using congrArg ((quadratureUnitary κ)ᴴ *ᵥ ·)
          hCv); rw [sysA_eq_doubledUp_passiveA B₀ hP, doubledUp_def, conjMat_zero] at hAz; rw
        [sysC_def, hP.1, doubledUp_def, conjMat_zero] at hCz; let z₁ : ι → ℂ := z ∘ Sum.inl; let z₂
        : ι → ℂ := z ∘ Sum.inr; have hz_el : Sum.elim z₁ z₂ = z := (by ext (i | i) <;> rfl); simp
        only [← hz_el, fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add] at hAz hCz
      exact if hz₁ : z₁ = 0 then by
        have hz₂ : z₂ ≠ 0 := (fun h2 ↦ hz (by rw [← hz_el, hz₁, h2]; ext (i | i) <;> rfl)); have hA₂
          : passiveA B₀.Ωminus B₀.Cminus *ᵥ star z₂ = star lam • star z₂ := (by
          have hst := congrArg star (funext fun i ↦ congrFun hAz (Sum.inr i) : conjMat (passiveA
            B₀.Ωminus B₀.Cminus) *ᵥ z₂ = lam • z₂); ext i; simpa [Matrix.mulVec, dotProduct,
            conjMat_apply, star_sum, star_mul'] using congrFun hst i); have hC₂ : B₀.Cminus *ᵥ star
          z₂ = 0 := (by
          have hst := congrArg star (funext fun k ↦ congrFun hCz (Sum.inr k) : conjMat B₀.Cminus *ᵥ
            z₂ = 0); ext k; simpa [Matrix.mulVec, dotProduct, conjMat_apply, star_sum, star_mul']
            using congrFun hst k); exact hobs (star lam) (star z₂) (star_ne_zero.mpr hz₂) hA₂ hC₂
      else hobs lam z₁ hz₁ (funext fun i ↦ congrFun hAz (Sum.inl i)) (funext fun k ↦ congrFun hCz
        (Sum.inl k))⟩
private lemma isControllable_conj_smul {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {Q :
    Matrix n n ℂ} {P : Matrix n m ℂ} {G Ginv : Matrix n n ℂ} {c : ℂ} (hGG : G * Ginv = 1) (hc : c ≠
    0) : Matrix.IsControllable (G * Q * Ginv) (c • (G * P)) ↔ Matrix.IsControllable Q P := by
  have hGinvG : Ginv * G = 1 := mul_eq_one_comm.mp hGG; rw [Matrix.isControllable_iff_pbh,
    Matrix.isControllable_iff_pbh]
  exact ⟨fun h lam v hv hQv hPv ↦ by
      let w : n → ℂ := Ginvᵀ *ᵥ v
      have hw : w ≠ 0 := fun h0 ↦ hv <| by
        simpa [w, mulVec_mulVec, ← transpose_mul, hGinvG] using congrArg (Gᵀ *ᵥ ·) h0
      have hcancel : Gᵀ *ᵥ w = v :=
        (by dsimp [w]; rw [mulVec_mulVec, ← transpose_mul, hGinvG]; simp)
      exact h lam w hw (by simp only [transpose_mul, ← mulVec_mulVec, hcancel, hQv, mulVec_smul, w])
        (by
        simp only [transpose_smul, transpose_mul, smul_mulVec, ← mulVec_mulVec, hcancel, hPv,
          smul_zero]),
    fun h lam w hw hAw hBw ↦ by
      let v : n → ℂ := Gᵀ *ᵥ w
      have hv : v ≠ 0 := fun h0 ↦ hw <| by
        simpa [v, mulVec_mulVec, ← transpose_mul, hGG] using congrArg (Ginvᵀ *ᵥ ·) h0
      have hQv : Qᵀ *ᵥ v = lam • v := (by
        have h1 := congrArg (Gᵀ *ᵥ ·) hAw; simp only [transpose_mul, ← mulVec_mulVec, mulVec_smul]
          at h1; rwa [show Gᵀ *ᵥ (Ginvᵀ *ᵥ (Qᵀ *ᵥ (Gᵀ *ᵥ w))) = Qᵀ *ᵥ v
          by dsimp [v]; rw [mulVec_mulVec, ← transpose_mul, hGinvG]; simp] at h1); simp only
        [transpose_smul, transpose_mul, smul_mulVec, ← mulVec_mulVec] at hBw
      exact h lam v hv hQv ((smul_eq_zero.mp hBw).resolve_left hc)⟩
private lemma sInvT_fromBlocks_sInv_eq_kyHamiltonian {X Y : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Y.PosDef) (R Γ : Matrix ι ι ℝ) :
    let SY := posDefSqrt Y; let SYi := posDefInvSqrt Y;
    let Sinv := realSharpAdjoint (pureGraphSymplectic X Y);
    Sinvᵀ * fromBlocks (SY * R * SY) (SYi * Γ * SYi) (SYi * Γ * SYi)ᵀ (SY * R * SY) * Sinv =
      kyHamiltonian X Y R Γ := by
  intro SY SYi Sinv; have hSY_mul : SY * SYi = 1 := posDefSqrt_mul_invSqrt hY; have hSYi_mul : SYi *
    SY = 1 := posDefInvSqrt_mul_sqrt hY; have hSY_sq : SY * SY = Y := posDefSqrt_mul_self hY; have
    hSYi_sq : SYi * SYi = Y⁻¹ := posDefInvSqrt_mul_self hY; have hs1 : ∀ M, SY * (SYi * M) = M :=
    (fun M ↦ by rw [← Matrix.mul_assoc, hSY_mul, Matrix.one_mul]); have hs2 : ∀ M, SYi * (SY * M) =
    M := (fun M ↦ by rw [← Matrix.mul_assoc, hSYi_mul, Matrix.one_mul]); have hs3 : ∀ M, SY * (SY *
    M) = Y * M := (fun M ↦ by rw [← Matrix.mul_assoc, hSY_sq]); have hs4 : ∀ M, SYi * (SYi * M) =
    Y⁻¹ * M := (fun M ↦ by rw [← Matrix.mul_assoc, hSYi_sq]); rw [show Sinv = fromBlocks SY 0 (-SYi
    * X) SYi from realSharpAdjoint_pureGraphSymplectic hX, fromBlocks_transpose, transpose_zero,
    transpose_mul, transpose_neg, hX.eq, show SYᵀ = SY from posDefSqrt_transpose, show SYiᵀ = SYi
    from posDefInvSqrt_transpose, show (SYi * Γ * SYi)ᵀ = SYi * Γᵀ * SYi
    by simp [transpose_mul, show SYiᵀ = SYi from posDefInvSqrt_transpose, Matrix.mul_assoc],
    fromBlocks_multiply, fromBlocks_multiply, kyHamiltonian]; exact congr (congr (congr (congrArg
    fromBlocks (by
    simp only [Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg, Matrix.sub_mul, Matrix.mul_assoc,
      hs1, hs2, hs3, hs4, hSYi_mul, hSY_sq, Matrix.mul_one]; abel)) (by
    simp only [Matrix.mul_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg,
      Matrix.sub_mul, Matrix.mul_assoc, hs1, hs2, hSY_mul, hSYi_sq, Matrix.mul_one]; abel)) (by
    simp only [Matrix.zero_mul, zero_add, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg,
      Matrix.mul_assoc, hs1, hs2, hs4, hSYi_mul, Matrix.mul_one]; abel)) (by
    simp only [Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_assoc, hs2, hSY_mul,
      Matrix.mul_one])
omit [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
private lemma isObservable_bosonic_iff_isControllable_kyQ {Y R Γ : Matrix ι ι ℝ}
    (hY : Y.PosDef) (hR : R.IsSymm) (hΓ : Γᵀ = -Γ) (P : Matrix ι κ ℂ) :
    let SY := posDefSqrt Y; let SYi := posDefInvSqrt Y;
    let Ωm := (SY * R * SY).map Complex.ofReal - Complex.I • (SYi * Γ * SYi).map Complex.ofReal;
    let Cm := (-Complex.I * sqrt2C_pg) • (Pᵀ * SY.map Complex.ofReal);
    Matrix.IsObservable (-Complex.I • Ωm) Cm ↔ Matrix.IsControllable (kyQ Y R Γ) P := by
  intro SY SYi Ωm Cm; let SYc := SY.map Complex.ofReal; let SYic := SYi.map Complex.ofReal; have hGG
    : SYc * SYic = 1 := (by
    rw [← map_ofReal_mul, posDefSqrt_mul_invSqrt hY]; ext i j; by_cases h : i = j <;> simp
      [Matrix.one_apply, h]); have h1t : (SY * R * SY)ᵀ = SY * R * SY :=
    (by simp [transpose_mul, hR.eq, SY, posDefSqrt_transpose, Matrix.mul_assoc]); have h2t : (SYi *
    Γ * SYi)ᵀ = -(SYi * Γ * SYi) :=
    (by simp [transpose_mul, hΓ, SYi, posDefInvSqrt_transpose, Matrix.mul_assoc]); have hΩt :
    (-Complex.I • Ωm)ᵀ = -Complex.I • (SY * R * SY).map Complex.ofReal + (SYi * Γ * SYi).map
    Complex.ofReal := (by
    rw [show Ωm = (SY * R * SY).map Complex.ofReal - Complex.I • (SYi * Γ * SYi).map Complex.ofReal
      from rfl, transpose_smul, transpose_sub, transpose_smul, show ((SY * R * SY).map
      Complex.ofReal)ᵀ = (SY * R * SY)ᵀ.map Complex.ofReal from rfl, show ((SYi * Γ * SYi).map
      Complex.ofReal)ᵀ = (SYi * Γ * SYi)ᵀ.map Complex.ofReal from rfl, h1t, h2t]; ext i j; simp only
      [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.map_apply,
      Complex.ofReal_neg, smul_eq_mul]; linear_combination -(((SYi * Γ * SYi) i j : ℝ) : ℂ) *
      Complex.I_sq); have hQ_conj : SYc * kyQ Y R Γ * SYic = -Complex.I • (SY * R * SY).map
    Complex.ofReal + (SYi * Γ * SYi).map Complex.ofReal := (by
    have h1 : SY * (R * Y) * SYi = SY * R * SY := (by
      dsimp [SY, SYi]; nth_rw 2 [← posDefSqrt_mul_self hY]; simp [Matrix.mul_assoc,
        posDefSqrt_mul_invSqrt hY]); have h2 : SY * (Y⁻¹ * Γ) * SYi = SYi * Γ * SYi := (by
      dsimp [SY, SYi]; rw [← posDefInvSqrt_mul_self hY, ← Matrix.mul_assoc (posDefSqrt Y), ←
        Matrix.mul_assoc (posDefSqrt Y), posDefSqrt_mul_invSqrt hY, Matrix.one_mul,
        Matrix.mul_assoc]); rw [kyQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul]; simp only [SYc, SYic, ← map_ofReal_mul, h1, h2]); have hCmt : Cmᵀ =
    (-Complex.I * sqrt2C_pg) • (SYc * P) := (by
    rw [show Cm = (-Complex.I * sqrt2C_pg) • (Pᵀ * SYc) from rfl, transpose_smul, transpose_mul,
      transpose_transpose, show SYcᵀ = (SYᵀ).map Complex.ofReal from rfl, show SYᵀ = SY from
      posDefSqrt_transpose]); rw [Matrix.isObservable_iff_isControllable_transpose_field, hΩt, ←
    hQ_conj, hCmt]; exact isControllable_conj_smul hGG (mul_ne_zero (neg_ne_zero.mpr
    Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))))
/-- Hurwitz stability and Lyapunov equation for `pureGraphCov X Y` iff $(\mathbb{H}, \Lambda)$ is
KY. -/
theorem isHurwitzStable_and_lyapunov_pureGraphCov_iff (B : BosonicSLH ι κ μ) {X Y : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Y.PosDef) : (B.toQuadratureSLH.IsHurwitzStable ∧ realSysA
    B.toQuadratureSLH * pureGraphCov X Y + pureGraphCov X Y * (realSysA B.toQuadratureSLH)ᵀ + (1 / 2
    : ℝ) • (realSysB B.toQuadratureSLH * (realSysB B.toQuadratureSLH)ᵀ) = 0) ↔ ∃ (R Γ : Matrix ι ι
    ℝ) (P : Matrix ι κ ℂ), R.IsSymm ∧ Γᵀ = -Γ ∧ B.toQuadratureSLH.H = kyHamiltonian X Y R Γ ∧
    quadLambda B = kyLambda X Y P ∧ Matrix.IsControllable (kyQ Y R Γ) P := by
  let S := pureGraphSymplectic X Y; have hS : IsRealSymplecticMat S :=
    isRealSymplecticMat_pureGraphSymplectic hX hY; let Sinv := realSharpAdjoint S; have hSS : S *
    Sinv = 1 := hS.1; have hSinvS : Sinv * S = 1 := hS.2; have hSt1 : Sinvᵀ * Sᵀ = 1 :=
    (by rw [← transpose_mul, hSS, transpose_one]); have hSt2 : Sᵀ * Sinvᵀ = 1 :=
    (by rw [← transpose_mul, hSinvS, transpose_one]); let B' := symplecticTransformSLH B S hS;
    obtain ⟨hH_tr, _, hΛ_tr, hB_tr, hA_tr⟩ := symplecticTransformSLH_matrices B S hS; have hHurw_eq
    : B.toQuadratureSLH.IsHurwitzStable ↔ B'.toQuadratureSLH.IsHurwitzStable := (by
    rw [QuadratureSLH.isHurwitzStable_iff, QuadratureSLH.isHurwitzStable_iff,
      Matrix.isHurwitzStable_iff, Matrix.isHurwitzStable_iff, hA_tr, Matrix.charpoly_mul_comm, ←
      Matrix.mul_assoc, hSS, Matrix.one_mul])
  have hLyap_eq : (realSysA B.toQuadratureSLH * pureGraphCov X Y + pureGraphCov X Y * (realSysA
    B.toQuadratureSLH)ᵀ + (1 / 2 : ℝ) • (realSysB B.toQuadratureSLH * (realSysB B.toQuadratureSLH)ᵀ)
    = 0) ↔ (realSysA B'.toQuadratureSLH + (realSysA B'.toQuadratureSLH)ᵀ + realSysB
    B'.toQuadratureSLH * (realSysB B'.toQuadratureSLH)ᵀ = 0) := by
    have h1 : ∀ M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, M = 0 ↔ (2 : ℝ) • (Sinv * M * Sinvᵀ) = 0 := fun M ↦
      ⟨fun h ↦ by rw [h]; simp, fun h ↦ by
        have hm := congrArg (fun N ↦ S * N * Sᵀ) ((smul_eq_zero.mp h).resolve_left (by norm_num));
          simp only [Matrix.mul_zero, Matrix.zero_mul] at hm; rw [← hm]; simp only [←
          Matrix.mul_assoc, hSS, Matrix.one_mul]
        simp only [Matrix.mul_assoc, hSt1, Matrix.mul_one]⟩
    rw [h1]; have hA_tr' : realSysA B'.toQuadratureSLH = Sinv * realSysA B.toQuadratureSLH * S :=
      hA_tr; have hB_tr' : realSysB B'.toQuadratureSLH = Sinv * realSysB B.toQuadratureSLH := hB_tr;
      rw [show (realSysA B'.toQuadratureSLH)ᵀ = Sᵀ * (realSysA B.toQuadratureSLH)ᵀ * Sinvᵀ
      by rw [hA_tr']; simp [transpose_mul, Matrix.mul_assoc], hA_tr', show (realSysB
      B'.toQuadratureSLH)ᵀ = (realSysB B.toQuadratureSLH)ᵀ * Sinvᵀ by rw [hB_tr', transpose_mul],
      hB_tr', show pureGraphCov X Y = (1 / 2 : ℝ) • (S * Sᵀ) from rfl]; simp only [Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]; norm_num; have hs_inv
      : ∀ M, Sinv * (S * M) = M := (fun M ↦ by rw [← Matrix.mul_assoc, hSinvS, Matrix.one_mul]);
      simp only [Matrix.mul_assoc, hSt2, Matrix.mul_one, hs_inv]
  rw [hHurw_eq, hLyap_eq, vacuum_lyapunov_iff_isPassive]; let SY := posDefSqrt Y; let SYi :=
    posDefInvSqrt Y; let SYc := SY.map Complex.ofReal; let SYic := SYi.map Complex.ofReal; let Xc :=
    X.map Complex.ofReal; let Yc := Y.map Complex.ofReal; have hSY_mul : SY * SYi = 1 :=
    posDefSqrt_mul_invSqrt hY; have hSYi_mul : SYi * SY = 1 := posDefInvSqrt_mul_sqrt hY
  have hsq2 : (sqrt2C_pg * invSqrt2C_pg) = 1 := by
    exact_mod_cast mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  exact ⟨fun ⟨hHurw, hPass⟩ ↦ by
      have hObs : Matrix.IsObservable (-Complex.I • B'.Ωminus) B'.Cminus :=
        (passive_isObservable_iff_bosonic hPass).mp (hPass.isHurwitzStable_iff_isObservable.mp
        hHurw); let Rtilde : Matrix ι ι ℝ := B'.Ωminus.map Complex.re; let Γtilde : Matrix ι ι ℝ :=
        -(B'.Ωminus.map Complex.im); have hRt_symm : Rtilde.IsSymm := (by
        ext i j; simpa [Rtilde, transpose_apply, conjTranspose_apply] using (congrArg Complex.re
          (congr_fun (congr_fun B'.hΩminus.eq j) i)).symm); have hΓt_skew : Γtildeᵀ = -Γtilde := (by
        ext i j; have h := congrArg Complex.im (congr_fun (congr_fun B'.hΩminus.eq j) i); simp only
          [conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; simp [Γtilde,
          transpose_apply]; linarith); have hH'_blocks : B'.toQuadratureSLH.H = fromBlocks Rtilde
        Γtilde Γtildeᵀ Rtilde := map_ofReal_inj_pg (by
        rw [map_ofReal_toQuadratureSLH_H, quadH_unfold_pg, omegaMat_def, hPass.2,
          quadratureUnitary_doubledUp_conjTranspose]; ext (i | i) (j | j) <;> simp [Rtilde, Γtilde,
          hΓt_skew]); let R : Matrix ι ι ℝ := SYi * Rtilde * SYi; let Γ : Matrix ι ι ℝ := SY *
        Γtilde * SY; have hR_symm : R.IsSymm := (by
        simp [R, Matrix.IsSymm, transpose_mul, hRt_symm.eq, SYi, posDefInvSqrt_transpose,
          Matrix.mul_assoc]); have hΓ_skew : Γᵀ = -Γ :=
        (by simp [Γ, transpose_mul, hΓt_skew, SY, posDefSqrt_transpose, Matrix.mul_assoc]); have
        hRt_rec : Rtilde = SY * R * SY := (by
        dsimp [R]; simp only [← Matrix.mul_assoc, hSY_mul, Matrix.one_mul]; simp only
          [Matrix.mul_assoc, hSYi_mul, Matrix.mul_one]); have hΓt_rec : Γtilde = SYi * Γ * SYi :=
        (by
        dsimp [Γ]; simp only [← Matrix.mul_assoc, hSYi_mul, Matrix.one_mul]; simp only
          [Matrix.mul_assoc, hSY_mul, Matrix.mul_one]); have hH_eq : B.toQuadratureSLH.H =
        kyHamiltonian X Y R Γ := (by
        rw [show B.toQuadratureSLH.H = Sinvᵀ * B'.toQuadratureSLH.H * Sinv by
          rw [hH_tr]; simp only [← Matrix.mul_assoc, hSt1, Matrix.one_mul]; simp only
            [Matrix.mul_assoc, hSS, Matrix.mul_one], hH'_blocks, hRt_rec, hΓt_rec]; exact
          sInvT_fromBlocks_sInv_eq_kyHamiltonian hX hY R Γ); let P : Matrix ι κ ℂ := (invSqrt2C_pg *
        Complex.I) • (SYic * (B'.Cminus)ᵀ); let K := Pᵀ * SYc; have hCm_rec : B'.Cminus =
        (-Complex.I * sqrt2C_pg) • K := (by
        have hsc : (-Complex.I * sqrt2C_pg) * (invSqrt2C_pg * Complex.I) = 1 :=
          (by linear_combination hsq2 - (sqrt2C_pg * invSqrt2C_pg) * Complex.I_sq); dsimp [K]; rw
          [show P = (invSqrt2C_pg * Complex.I) • (SYic * (B'.Cminus)ᵀ) from rfl, transpose_smul,
          transpose_mul, transpose_transpose, show SYicᵀ = (SYiᵀ).map Complex.ofReal from rfl, show
          SYiᵀ = SYi from posDefInvSqrt_transpose, Matrix.smul_mul, smul_smul, hsc, one_smul,
          Matrix.mul_assoc, show SYi.map Complex.ofReal * SYc = (SYi * SY).map Complex.ofReal from
          (map_ofReal_mul SYi SY).symm, hSYi_mul]; simp); have hΛ_eq : quadLambda B = kyLambda X Y P
        := (by
        have hΛ_rec : quadLambda B = quadLambda B' * Sinv.map Complex.ofReal :=
          (by rw [hΛ_tr, Matrix.mul_assoc, ← map_ofReal_mul, hSS]; simp); have hΛ' : quadLambda B' =
          fromCols (-Complex.I • K) K := (by
          rw [quadLambda_def, hPass.1, hCm_rec, quadratureUnitary_conjTranspose, Matrix.mul_smul,
            show fromCols ((-Complex.I * sqrt2C_pg) • K) (0 : Matrix κ ι ℂ) = (-Complex.I *
            sqrt2C_pg) • fromCols K 0 by ext k (j | j) <;> simp, Matrix.smul_mul, smul_smul,
            fromCols_mul_fromBlocks_eq, show invSqrt2C_pg * (-Complex.I * sqrt2C_pg) = -Complex.I
            by linear_combination -Complex.I * hsq2]; ext k (j | j) <;> simp [Matrix.mul_smul, ←
            mul_assoc]); have hSinv_c : Sinv.map Complex.ofReal = fromBlocks SYc 0 (-SYic * Xc) SYic
          := (by
          rw [show Sinv = fromBlocks SY 0 (-SYi * X) SYi from realSharpAdjoint_pureGraphSymplectic
            hX]; ext (i | i) (j | j) <;> simp [SY, SYi, SYc, SYic, Xc, Matrix.mul_apply]); have hY2
          : SYc * SYic = 1 := (by
          rw [← map_ofReal_mul, hSY_mul]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,
            h]); have hc1 : (-Complex.I • K) * SYc + K * (-SYic * Xc) = Pᵀ * (-(Xc + Complex.I •
          Yc)) := (by
          have hs : SYc * (SYic * Xc) = Xc := (by rw [← Matrix.mul_assoc, hY2, Matrix.one_mul]);
            dsimp [K]; simp only [Matrix.smul_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
            hs, show SYc * SYc = Yc by rw [← map_ofReal_mul, posDefSqrt_mul_self hY],
            Matrix.mul_add, Matrix.mul_smul]; ext k j; simp); have hc2 : (-Complex.I • K) * (0 :
          Matrix ι ι ℂ) + K * SYic = Pᵀ * (1 : Matrix ι ι ℂ) :=
          (by dsimp [K]; rw [Matrix.mul_zero, zero_add, Matrix.mul_assoc, hY2]); rw [hΛ_rec, hΛ',
          hSinv_c, fromCols_mul_fromBlocks_eq, hc1, hc2, ← mul_fromCols_eq, kyLambda]); have hΩm_eq
        : B'.Ωminus = (SY * R * SY).map Complex.ofReal - Complex.I • (SYi * Γ * SYi).map
        Complex.ofReal :=
        (by rw [← hRt_rec, ← hΓt_rec]; ext i j; apply Complex.ext <;> simp [Rtilde, Γtilde]); rw
        [hΩm_eq, hCm_rec] at hObs
      exact ⟨R, Γ, P, hR_symm, hΓ_skew, hH_eq, hΛ_eq, (isObservable_bosonic_iff_isControllable_kyQ
        hY hR_symm hΓ_skew P).mp hObs⟩,
    fun ⟨R, Γ, P, hR_symm, hΓ_skew, hH_eq, hΛ_eq, hCtrl⟩ ↦ by
      let H₀ := fromBlocks (SY * R * SY) (SYi * Γ * SYi) (SYi * Γ * SYi)ᵀ (SY * R * SY); let K := Pᵀ
        * SYc; have hH'_blocks : B'.toQuadratureSLH.H = H₀ := (by
        have hky : kyHamiltonian X Y R Γ = Sinvᵀ * H₀ * Sinv :=
          (sInvT_fromBlocks_sInv_eq_kyHamiltonian hX hY R Γ).symm; rw [hH_tr, hH_eq, hky, ←
          Matrix.mul_assoc, ← Matrix.mul_assoc, hSt2, Matrix.one_mul, Matrix.mul_assoc, hSinvS,
          Matrix.mul_one]); let Ω₀ := (SY * R * SY).map Complex.ofReal - Complex.I • (SYi * Γ *
        SYi).map Complex.ofReal; have hΩ_dup : omegaMat B' = doubledUp Ω₀ 0 := (by
        have hquad : quadratureUnitary ι * doubledUp Ω₀ 0 * (quadratureUnitary ι)ᴴ =
          quadratureUnitary ι * omegaMat B' * (quadratureUnitary ι)ᴴ := (by
          rw [← quadH_unfold_pg, ← map_ofReal_toQuadratureSLH_H, hH'_blocks,
            quadratureUnitary_doubledUp_conjTranspose]; have hskew : (SYi * Γ * SYi)ᵀ = -(SYi * Γ *
            SYi) :=
            (by simp [transpose_mul, hΓ_skew, SYi, posDefInvSqrt_transpose, Matrix.mul_assoc]);
            ext (i | i) (j | j) <;> simp only [H₀, Ω₀, hskew, fromBlocks_apply₁₁,
            fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.map_apply,
            Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
            Matrix.zero_apply] <;> simp); simpa [Matrix.mul_assoc] using (congrArg
          ((quadratureUnitary ι)ᴴ * · * quadratureUnitary ι) hquad).symm)
      have hCols : fromCols B'.Cminus B'.Cplus = fromCols ((-Complex.I * sqrt2C_pg) • K) 0 := by
        have hS_c : S.map Complex.ofReal = fromBlocks SYic 0 (Xc * SYic) SYc := (by
          ext (i | i) (j | j) <;> simp [S, pureGraphSymplectic, SY, SYi, SYc, SYic, Xc,
            Matrix.mul_apply]); have hY_SYi : Y * SYi = SY := (by
          dsimp only [SY, SYi]; nth_rw 1 [← posDefSqrt_mul_self hY]; rw [Matrix.mul_assoc,
            posDefSqrt_mul_invSqrt hY, Matrix.mul_one]); have hYSYi : Yc * SYic = SYc := (by
          rw [show Yc * SYic = (Y * SYi).map Complex.ofReal from (map_ofReal_mul Y SYi).symm,
            hY_SYi]); have hΛ' : quadLambda B' = fromCols (-Complex.I • K) K := (by
          dsimp [K]; rw [hΛ_tr, hΛ_eq, kyLambda, hS_c, Matrix.mul_assoc, fromCols_mul_fromBlocks_eq,
            show -(Xc + Complex.I • Yc) * SYic + (1 : Matrix ι ι ℂ) * (Xc * SYic) = -Complex.I • SYc
            by
            rw [Matrix.neg_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hYSYi]; ext i j;
              simp, Matrix.mul_zero, zero_add, Matrix.one_mul, mul_fromCols_eq, Matrix.mul_smul])
        have h2 : invSqrt2C_pg * 2 = sqrt2C_pg := by
          have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          dsimp [invSqrt2C_pg, sqrt2C_pg]
          exact_mod_cast (by
            field_simp [hne]; rw [Real.sq_sqrt (by norm_num)] : (1 / Real.sqrt 2 : ℝ) * 2 =
              Real.sqrt 2)
        rw [← quadLambda_mul_quadratureUnitary B', hΛ', quadratureUnitary_def, Matrix.mul_smul,
          fromCols_mul_fromBlocks_eq, show (-Complex.I • K) * (1 : Matrix ι ι ℂ) + K * (-Complex.I •
          (1 : Matrix ι ι ℂ)) = (-2 * Complex.I) • K
          by rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]; ext; simp; ring, show (-Complex.I
          • K) * (1 : Matrix ι ι ℂ) + K * (Complex.I • (1 : Matrix ι ι ℂ)) = 0
          by rw [Matrix.mul_one, Matrix.mul_smul, Matrix.mul_one]; ext; simp, show invSqrt2C_pg •
          fromCols ((-2 * Complex.I) • K) (0 : Matrix κ ι ℂ) = (-Complex.I * sqrt2C_pg) • fromCols K
          0 by
          rw [show invSqrt2C_pg • fromCols ((-2 * Complex.I) • K) (0 : Matrix κ ι ℂ) = (invSqrt2C_pg
            * (-2 * Complex.I)) • fromCols K 0 by ext k (j | j) <;> simp [mul_assoc], show
            invSqrt2C_pg * (-2 * Complex.I) = -Complex.I * sqrt2C_pg
            by linear_combination -Complex.I * h2]]; ext k (j | j) <;> simp
      have hCm : B'.Cminus = (-Complex.I * sqrt2C_pg) • K :=
        (by ext k j; exact congr_fun (congr_fun hCols k) (Sum.inl j)); have hPass : B'.IsPassive :=
        ⟨by ext k j; exact congr_fun (congr_fun hCols k) (Sum.inr j), congrArg toBlocks₁₂ hΩ_dup⟩;
        have hObs : Matrix.IsObservable (-Complex.I • B'.Ωminus) B'.Cminus := (by
        have hΩm : B'.Ωminus = Ω₀ :=
          (by simpa [omegaMat_def, doubledUp_def] using congrArg toBlocks₁₁ hΩ_dup); rw [hΩm, hCm];
          exact (isObservable_bosonic_iff_isControllable_kyQ hY hR_symm hΓ_skew P).mpr hCtrl)
      exact ⟨hPass.isHurwitzStable_iff_isObservable.mpr ((passive_isObservable_iff_bosonic
        hPass).mpr hObs), hPass⟩⟩
/-- Koga–Yamamoto bidirectional characterization of asymptotic pure Gaussian state generation. -/
theorem koga_yamamoto_pure_gaussian_iff (B : BosonicSLH ι κ μ) {X Y : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Y.PosDef) :
    GeneratesGaussianCov B.toQuadratureSLH (pureGraphCov X Y) ↔
      ∃ (R Γ : Matrix ι ι ℝ) (P : Matrix ι κ ℂ),
        R.IsSymm ∧ Γᵀ = -Γ ∧ B.toQuadratureSLH.H = kyHamiltonian X Y R Γ ∧
        quadLambda B = kyLambda X Y P ∧ Matrix.IsControllable (kyQ Y R Γ) P :=
  (generatesGaussianCov_iff_isHurwitzStable_and_lyapunov _ _).trans
    (isHurwitzStable_and_lyapunov_pureGraphCov_iff B hX hY)
omit [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] in
/-- Symmetry of `kyHamiltonian X Y R Γ` whenever $X$ and $R$ are symmetric and $Y \succ 0$. -/
theorem kyHamiltonian_isSymm {X Y R Γ : Matrix ι ι ℝ} (hX : X.IsSymm) (hY : Y.PosDef) (hR :
    R.IsSymm) : (kyHamiltonian X Y R Γ).IsSymm := by
  have hY_symm : Yᵀ = Y := (by rw [← conjTranspose_eq_transpose_of_trivial, hY.isHermitian.eq]);
    have hYinv : (Y⁻¹)ᵀ = Y⁻¹ := (by rw [transpose_nonsing_inv, hY_symm]); change (kyHamiltonian X Y
    R Γ)ᵀ = kyHamiltonian X Y R Γ; rw [kyHamiltonian, fromBlocks_transpose]; simp only
    [transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose,
    Matrix.neg_mul, hX.eq, hR.eq, hY_symm, hYinv, Matrix.mul_assoc]; congr 1; abel
omit [Fintype μ] [DecidableEq μ] in
/-- Explicit `BosonicSLH` realization of Koga–Yamamoto parameters $(X, Y, R, \Gamma, P)$. -/
noncomputable def kyBosonicSLH (μ : Type*) [Fintype μ] [DecidableEq μ] {X Y R : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Y.PosDef) (hR : R.IsSymm) (Γ : Matrix ι ι ℝ)
    (P : Matrix ι κ ℂ) : BosonicSLH ι κ μ :=
  let H := kyHamiltonian X Y R Γ; let Cpair := kyLambda X Y P * quadratureUnitary ι
  let Ω := (quadratureUnitary ι)ᴴ * H.map Complex.ofReal * quadratureUnitary ι
  have hHc : (H.map Complex.ofReal)ᴴ = H.map Complex.ofReal := by
    rw [← map_ofReal_transpose_pg, (kyHamiltonian_isSymm hX hY hR).eq]
  have hherm : Ω.IsHermitian := by
    change Ωᴴ = Ω; simp [Ω, conjTranspose_mul, hHc, Matrix.mul_assoc]
  have hdup : IsDoubledUp Ω := (isDoubledUp_iff_conjMat_quadrature _).mpr (by
    rw [show quadratureUnitary ι * Ω * (quadratureUnitary ι)ᴴ = H.map Complex.ofReal by
      simp [Ω, Matrix.mul_assoc]]; ext i j; simp)
  { Ωminus := Ω.toBlocks₁₁, Ωplus := Ω.toBlocks₁₂, Cminus := Cpair.submatrix id Sum.inl,
    Cplus := Cpair.submatrix id Sum.inr, S := 1, K := 0, hS_mul := by simp, hS_conj_mul := by simp,
    hΩminus := by ext i j; exact congr_fun (congr_fun (congrArg toBlocks₁₁ hherm.eq) i) j,
    hΩplus := by
      have h12 := congrArg toBlocks₁₂ hherm.eq; conv at h12 => lhs; rw [hdup.eq_doubledUp_toBlocks]
      simpa [doubledUp_def, fromBlocks_conjTranspose] using h12 }
/-- `kyBosonicSLH` realizes $(\mathbb{H}, \Lambda)$ and generates `pureGraphCov X Y` iff
controllable. -/
theorem generatesGaussianCov_kyBosonicSLH_iff {X Y R Γ : Matrix ι ι ℝ}
    (hX : X.IsSymm) (hY : Y.PosDef) (hR : R.IsSymm) (hΓ : Γᵀ = -Γ) (P : Matrix ι κ ℂ) :
    let B := kyBosonicSLH μ hX hY hR Γ P; B.toQuadratureSLH.H = kyHamiltonian X Y R Γ ∧
      quadLambda B = kyLambda X Y P ∧ (GeneratesGaussianCov B.toQuadratureSLH (pureGraphCov X Y) ↔
        Matrix.IsControllable (kyQ Y R Γ) P) := by
  intro B; let H := kyHamiltonian X Y R Γ; let Ω := (quadratureUnitary ι)ᴴ * H.map Complex.ofReal *
    quadratureUnitary ι; have hH_eq : B.toQuadratureSLH.H = H := map_ofReal_inj_pg (by
    rw [map_ofReal_toQuadratureSLH_H, quadH_unfold_pg, omegaMat_def]; change quadratureUnitary ι *
      doubledUp Ω.toBlocks₁₁ Ω.toBlocks₁₂ * (quadratureUnitary ι)ᴴ = _; rw [←
      (isDoubledUp_quad_conj_real H).eq_doubledUp_toBlocks]; simp [Matrix.mul_assoc]); have hΛ_eq :
    quadLambda B = kyLambda X Y P := (by
    rw [quadLambda_def, show fromCols B.Cminus B.Cplus = kyLambda X Y P * quadratureUnitary ι
      by ext k (j | j) <;> rfl, Matrix.mul_assoc, quadratureUnitary_mul_conjTranspose,
      Matrix.mul_one]); refine ⟨hH_eq, hΛ_eq, ?_⟩; rw
    [generatesGaussianCov_iff_isHurwitzStable_and_lyapunov]; refine ⟨fun h ↦ ?_, fun hCtrl ↦
    (isHurwitzStable_and_lyapunov_pureGraphCov_iff B hX hY).mpr ⟨R, Γ, P, hR, hΓ, hH_eq, hΛ_eq,
    hCtrl⟩⟩; obtain ⟨R', Γ', P', _, _, hH', hΛ', hCtrl'⟩ :=
    (isHurwitzStable_and_lyapunov_pureGraphCov_iff B hX hY).mp h; have hH_same : kyHamiltonian X Y
    R' Γ' = kyHamiltonian X Y R Γ := hH'.symm.trans hH_eq; have hR_same : R' = R :=
    (by simpa [kyHamiltonian] using congrArg toBlocks₂₂ hH_same); have hΓ_same : Γ' = Γ := (by
    have h12 : -X * R' + Γ' * Y⁻¹ = -X * R + Γ * Y⁻¹ :=
      (by simpa [kyHamiltonian] using congrArg toBlocks₁₂ hH_same); rw [hR_same] at h12; simpa
      [Matrix.mul_assoc, nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hY.det_pos.ne')] using congrArg
      (· * Y) (add_left_cancel h12)); have hP_same : P' = P := (by
    have hPt : P'ᵀ = Pᵀ := (by
      ext k i; simpa [kyLambda, mul_fromCols_eq] using congr_fun (congr_fun (hΛ'.symm.trans hΛ_eq)
        k) (Sum.inr i)); rw [← transpose_transpose P', hPt, transpose_transpose]); rwa [← hR_same, ←
    hΓ_same, ← hP_same]
/-- Single-mode squeezed pure Gaussian state $\mathrm{diag}(2, 1/8)$ generated on `Fin 1`. -/
theorem exists_squeezed_pure_gaussian_generator_fin1 :
    let X : Matrix (Fin 1) (Fin 1) ℝ := 0; let Y : Matrix (Fin 1) (Fin 1) ℝ := (1 / 4 : ℝ) • 1;
    let hX : X.IsSymm := isSymm_zero; let hY : Y.PosDef := PosDef.one.smul (by norm_num);
    let B := kyBosonicSLH (Fin 1) (R := 0) hX hY isSymm_zero 0 (1 : Matrix (Fin 1) (Fin 1) ℂ);
    pureGraphCov X Y = fromBlocks ((2 : ℝ) • 1) 0 0 ((1 / 8 : ℝ) • 1) ∧
      pureGraphCov X Y (Sum.inl 0) (Sum.inl 0) ≠ 1 / 2 ∧
      GeneratesGaussianCov B.toQuadratureSLH (pureGraphCov X Y) := by
  intro X Y hX hY B; have hSY : posDefSqrt Y = (1 / 2 : ℝ) • 1 := (by
    refine CFC.sqrt_unique ?_ (PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)).posSemidef.nonneg;
      dsimp [Y]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num); have
    hSYi : posDefInvSqrt Y = (2 : ℝ) • 1 := (by
    rw [posDefInvSqrt, ← posDefSqrt, hSY]; exact inv_eq_right_inv
      (by rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num)); have hV :
    pureGraphCov X Y = fromBlocks ((2 : ℝ) • 1) 0 0 ((1 / 8 : ℝ) • 1) := (by
    rw [pureGraphCov, pureGraphSymplectic, hSY, hSYi]; ext (i | i) (j | j) <;> fin_cases i <;>
      fin_cases j <;> simp [X, fromBlocks_transpose, fromBlocks_multiply]; norm_num); have hCtrl :
    Matrix.IsControllable (kyQ Y 0 0) (1 : Matrix (Fin 1) (Fin 1) ℂ) := (by
    rw [Matrix.isControllable_iff_pbh]; intro _ v hv _ hPv; rw [transpose_one, one_mulVec] at hPv;
      exact hv hPv); exact ⟨hV, by rw [hV]; norm_num, (generatesGaussianCov_kyBosonicSLH_iff (μ :=
    Fin 1) hX hY isSymm_zero (by simp : (0 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = -0) (1 : Matrix (Fin 1)
    (Fin 1) ℂ)).2.2.mpr hCtrl⟩
end KogaYamamoto
end Papers.arxiv_2205_04080
