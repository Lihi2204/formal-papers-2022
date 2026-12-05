module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Florent Benaych-Georges, "A short proof of Ledoit-Péché's RIE formula for covariance matrices",
arXiv:2201.05690 (submitted 2022-01-14), https://arxiv.org/abs/2201.05690.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2201_05690.OperatorNormAndTrace
public import Papers.arxiv_2201_05690.ResolventBoundAndDerivative

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Papers.arxiv_2201_05690.GaussianConcentration
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Gaussian Poincaré `L²` Concentration of Empirical Resolvent Traces

This module formalizes the `L²` concentration around expectation of the empirical resolvent traces
`L(z)`, `G(z)`, and `H(z)` in the proof of Theorem  in Florent Benaych-Georges,
*A short proof of Ledoit-Péché's RIE formula for covariance matrices*, `arXiv:2201.05690v1`,
under standard Lean axioms:

1. **General symmetric-weight `L²` Poincaré concentration**:
   `integral_norm_trace_empResolvent_mul_sub_mean_sq_le` bounds the centered second moment of
   `empWeightedL T (sampleCovariance (X ω)) W z` by
   `4 * T⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 * ‖S‖ * \mathrm{Tr}(S)` for `0 < T`, `S.PosSemidef`,
   `W.IsHermitian`, `z.im ≠ 0`, and independent `N(0, S)` columns.
2. **Specializations to `L(z)`, `G(z)`, and `H(z)`**:
   `integral_norm_empWeightedL_sub_mean_sq_le`, `integral_norm_empStieltjesG_sub_mean_sq_le`, and
   `integral_norm_empAuxH_sub_mean_sq_le`.
3. **Non-vacuity witness**: `poincare_resolvent_fin_two_witness` on a non-diagonal `2 × 2`
   positive-semidefinite covariance matrix `S = A * Aᵀ` at `z = i`.

## Source correspondence

* `main.tex` (`arXiv:2201.05690v1`, `line 601`):
  Gaussian Poincaré concentration combined with
  `[FloRomain1, Lem. B.2]` on normalized resolvent traces (`L`, `G`, and `H`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_05690

open Filter MeasureTheory ProbabilityTheory Matrix WithLp TauCeti TauCeti.Probability
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

/-! ### 1. Euclidean vectorization and continuous linear maps for Gaussian matrices -/

section Vectorization

private def vecZ {n T : ℕ} (Y : Matrix (Fin n) (Fin T) ℝ) : EuclideanSpace ℝ (Fin (n * T)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
    (WithLp.toLp 2 fun p : Fin n × Fin T ↦ Y p.1 p.2)

private lemma hasLaw_vecZ (n T : ℕ) :
    HasLaw (vecZ (n := n) (T := T))
      (stdGaussian (EuclideanSpace ℝ (Fin (n * T)))) (stdGaussianMatrix n T) := by
  let eFin := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finProdFinEquiv (m := n) (n := T))
  have hmp₁ := measurePreserving_toEuclidean_stdGaussianMatrix n T
  refine ⟨(eFin.continuous.measurable.comp hmp₁.measurable).aemeasurable, ?_⟩
  change ((stdGaussianMatrix n T).map
    (eFin ∘ fun G : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 fun p : Fin n × Fin T ↦ G p.1 p.2)) =
    stdGaussian (EuclideanSpace ℝ (Fin (n * T)))
  rw [← Measure.map_map eFin.continuous.measurable hmp₁.measurable, hmp₁.map_eq]
  exact ProbabilityTheory.stdGaussian_map eFin

private lemma memLp_norm_vecZ (n T : ℕ) :
    MemLp (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ ‖vecZ Y‖) 2 (stdGaussianMatrix n T) := by
  refine (memLp_two_iff_integrable_sq_norm
    (hasLaw_vecZ n T).aemeasurable.norm.aestronglyMeasurable).mpr ?_
  have hentry (p : Fin n × Fin T) :
      Integrable (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ ‖Y p.1 p.2‖ ^ 2) (stdGaussianMatrix n T) :=
    stdGaussianMatrix_def n T ▸ (memLp_apply_matrixNormalMeasure
      (0 : Matrix (Fin n) (Fin T) ℝ) 1 1 p.1 p.2 2).norm.integrable_sq
  refine (integrable_finsetSum Finset.univ fun p _ ↦ hentry p).congr (.of_forall fun Y ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (norm_nonneg _), vecZ, LinearIsometryEquiv.norm_map,
    EuclideanSpace.norm_sq_eq]

private def unvecCLM (n T : ℕ) :
    EuclideanSpace ℝ (Fin (n * T)) →L[ℝ] Matrix (Fin n) (Fin T) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ Matrix.of fun i t ↦ u.ofLp (finProdFinEquiv (i, t))
      map_add' := fun _ _ ↦ by ext _ _; simp
      map_smul' := fun _ _ ↦ by ext _ _; simp }

private lemma unvecCLM_vecZ {n T : ℕ} (Y : Matrix (Fin n) (Fin T) ℝ) :
    unvecCLM n T (vecZ Y) = Y := by
  ext i t
  simp only [unvecCLM, vecZ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.of_apply, LinearIsometryEquiv.piLpCongrLeft_apply,
    Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]

private lemma unvecCLM_single_apply {n T : ℕ} (a : Fin n) (t : Fin T) (i : Fin n) (s : Fin T) :
    unvecCLM n T (EuclideanSpace.single (finProdFinEquiv (a, t)) 1) i s =
      if i = a ∧ s = t then 1 else 0 := by
  simp [unvecCLM, EuclideanSpace.single, PiLp.single_apply, finProdFinEquiv.injective.eq_iff]

private lemma l2_opNorm_mul_rect_real_le {m k r : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin r) ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hcomp : (A * B).toEuclideanLin.toContinuousLinearMap =
      A.toEuclideanLin.toContinuousLinearMap.comp B.toEuclideanLin.toContinuousLinearMap := by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  change ‖(A * B).toEuclideanLin.toContinuousLinearMap‖ ≤
    ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖B.toEuclideanLin.toContinuousLinearMap‖
  exact hcomp ▸ ContinuousLinearMap.opNorm_comp_le _ _

private def mulLeftRectCLM {n : ℕ} (T : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin T) ℝ →L[ℝ] Matrix (Fin n) (Fin T) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ R * M, map_add' := Matrix.mul_add R,
      map_smul' := fun _ _ ↦ by simp [Matrix.mul_smul] }
    ‖R‖ (fun M ↦ l2_opNorm_mul_rect_real_le R M)

private def weightedTraceCLM {n : ℕ} (T : ℕ) (W : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun G ↦ ((T : ℂ)⁻¹) * (G * W.map Complex.ofReal).trace
      map_add' := fun G₁ G₂ ↦ by rw [Matrix.add_mul, Matrix.trace_add, mul_add]
      map_smul' := fun r G ↦ by
        rw [Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, Complex.real_smul,
          Complex.real_smul]; ring }
    ((T : ℝ)⁻¹ * (n : ℝ) * ‖W‖)
    (fun G ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_mul, norm_inv, Complex.norm_natCast]
      have htr : ‖(G * W.map Complex.ofReal).trace‖ ≤ (n : ℝ) * (‖G‖ * ‖W‖) :=
        (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦
          (Matrix.norm_apply_le_l2_opNorm _ i i).trans ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (l2_opNorm_map_ofReal_le W) (norm_nonneg G)))).trans_eq
              (by simp))
      exact (mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr (Nat.cast_nonneg T))).trans_eq (by ring))

end Vectorization

/-! ### 2. Smoothness and coordinate gradient algebra for weighted resolvent traces -/

section GradientAlgebra

private lemma norm_cfcSqrt_sq_eq {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    ‖CFC.sqrt S‖ ^ 2 = ‖S‖ := by
  have hR_psd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hR_psd.isHermitian.eq,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]

private lemma empWeightedL_eq_weightedTraceCLM {n T : ℕ} (E W : Matrix (Fin n) (Fin n) ℝ)
    (z : ℂ) : empWeightedL T E W z = weightedTraceCLM T W (empResolvent E z) :=
  empWeightedL_def T E W z

private lemma empStieltjesG_eq_empWeightedL_one {n T : ℕ} (E : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    empStieltjesG T E z = empWeightedL T E 1 z := by
  rw [empStieltjesG_def, empWeightedL_def,
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]

private lemma contDiff_empWeightedL_sampleCovariance {n T : ℕ} (W : Matrix (Fin n) (Fin n) ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    ContDiff ℝ 1 (fun M : Matrix (Fin n) (Fin T) ℝ ↦
      empWeightedL T (Matrix.sampleCovariance M) W z) := by
  simp_rw [empWeightedL_eq_weightedTraceCLM]
  exact (weightedTraceCLM T W).contDiff.comp (contDiff_empResolvent_sampleCovariance hz)

private lemma norm_empWeightedL_sampleCovariance_le {n T : ℕ} (M : Matrix (Fin n) (Fin T) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖empWeightedL T (Matrix.sampleCovariance M) W z‖ ≤
      (T : ℝ)⁻¹ * (n : ℝ) * |z.im|⁻¹ * ‖W‖ := by
  rw [empWeightedL_eq_weightedTraceCLM]
  have hG := norm_empResolvent_le (Matrix.posSemidef_sampleCovariance M).isHermitian hz
  have hW : ‖weightedTraceCLM T W‖ ≤ (T : ℝ)⁻¹ * (n : ℝ) * ‖W‖ :=
    LinearMap.mkContinuous_norm_le _ (by positivity) _
  exact ((weightedTraceCLM T W).le_opNorm _).trans
    ((mul_le_mul hW hG (norm_nonneg _) (by positivity)).trans_eq (by ring))

private lemma partial_trace_resolvent_entry_eq {n T : ℕ}
    {R W : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (hW : W.IsHermitian)
    (Y : Matrix (Fin n) (Fin T) ℝ) {z : ℂ} (a : Fin n) (t : Fin T) :
    let M := R * Y
    let G := empResolvent (Matrix.sampleCovariance M) z
    let Δ := R * unvecCLM n T (EuclideanSpace.single (finProdFinEquiv (a, t)) 1)
    let WC := W.map Complex.ofReal
    (G * (M * Δᵀ + Δ * Mᵀ).map Complex.ofReal * G * WC).trace =
      2 * ((R.map Complex.ofReal * G * WC * G) * M.map Complex.ofReal) a t := by
  intro M G Δ WC
  let RC := R.map Complex.ofReal
  have hR_tr : Rᵀ = R := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.eq
  have hWC_tr : WCᵀ = WC := by
    have hW_tr : Wᵀ = W := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hW.eq
    rw [← Matrix.transpose_map, hW_tr]
  have hG_tr : Gᵀ = G := empResolvent_transpose (Matrix.posSemidef_sampleCovariance M).isHermitian z
  have hΔ_apply (i : Fin n) (s : Fin T) : Δ i s = if s = t then R i a else 0 := by
    simp only [Δ, Matrix.mul_apply, unvecCLM_single_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hst
    · subst hst; simp
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp [hst]
  let A₁ : Matrix (Fin n) (Fin n) ℂ := (M * Δᵀ).map Complex.ofReal
  let A₂ : Matrix (Fin n) (Fin n) ℂ := (Δ * Mᵀ).map Complex.ofReal
  have hA₂_tr : A₂ᵀ = A₁ := by
    simp only [A₁, A₂, ← Matrix.transpose_map, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hA₁_apply (i j : Fin n) : A₁ i j = (M.map Complex.ofReal) i t * RC a j := by
    have hR_ja : R j a = R a j := congrFun (congrFun hR_tr a) j
    simp only [A₁, RC, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply, hΔ_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hR_ja,
      Complex.ofReal_mul]
  have htr_symm : (G * A₂ * G * WC).trace = (G * A₁ * G * WC).trace := by
    rw [← Matrix.trace_transpose (G * A₂ * G * WC)]
    simp only [Matrix.transpose_mul, hWC_tr, hG_tr, hA₂_tr, Matrix.mul_assoc]
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm WC (G * A₁ * G)
  have htr_entry : (G * A₁ * G * WC).trace = ((RC * G * WC * G) * M.map Complex.ofReal) a t := by
    let K := G * WC * G
    have hcyc : (G * A₁ * G * WC).trace = (A₁ * K).trace := by
      simpa only [K, Matrix.mul_assoc] using (Matrix.trace_mul_comm (G * A₁) (G * WC)).trans
        (by simpa only [K, Matrix.mul_assoc] using Matrix.trace_mul_comm K A₁)
    rw [hcyc, show (RC * G * WC * G) * M.map Complex.ofReal = (RC * K) * M.map Complex.ofReal by
      simp only [K, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hA₁_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsplit : (M * Δᵀ + Δ * Mᵀ).map Complex.ofReal = A₁ + A₂ := by ext i j; simp [A₁, A₂]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, htr_symm,
    htr_entry, two_mul]

private lemma sum_norm_mul_ofReal_sq_le {n T : ℕ} (hT : 0 < T)
    (B : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin T) ℝ) :
    (∑ a : Fin n, ∑ t : Fin T, ‖(B * M.map Complex.ofReal) a t‖ ^ 2) ≤
      (T : ℝ) * ‖B‖ ^ 2 * (Matrix.sampleCovariance M).trace := by
  let MC := M.map Complex.ofReal
  let C := B * MC
  have hMC_mul : MC * MCᴴ = (M * Mᵀ).map Complex.ofReal := by
    ext i j; simp [MC, Matrix.mul_apply, conjTranspose_apply]
  have hsum_cast : ((∑ a : Fin n, ∑ t : Fin T, ‖C a t‖ ^ 2 : ℝ) : ℂ) =
      ((Bᴴ * B) * (M * Mᵀ).map Complex.ofReal).trace := by
    have hentry : ((∑ a : Fin n, ∑ t : Fin T, ‖C a t‖ ^ 2 : ℝ) : ℂ) = (C * Cᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]
    rw [hentry, show (C * Cᴴ).trace = ((B * (MC * MCᴴ)) * Bᴴ).trace by
      simp only [C, conjTranspose_mul, Matrix.mul_assoc],
      Matrix.trace_mul_comm _ Bᴴ, ← Matrix.mul_assoc, hMC_mul]
  have hsum_nn : 0 ≤ ∑ a : Fin n, ∑ t : Fin T, ‖C a t‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hMMt_eq : (M * Mᵀ).map Complex.ofReal =
      (T : ℂ) • (Matrix.sampleCovariance M).map Complex.ofReal := by
    ext i j
    simp only [Matrix.sampleCovariance_def, Fintype.card_fin, one_div,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
    have hT_c : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    field_simp [hT_c]
  have hB_norm : ‖Bᴴ * B‖ = ‖B‖ ^ 2 := by
    rw [← star_eq_conjTranspose, CStarRing.norm_star_mul_self, ← sq]
  calc (∑ a : Fin n, ∑ t : Fin T, ‖C a t‖ ^ 2)
      = ‖((Bᴴ * B) * (M * Mᵀ).map Complex.ofReal).trace‖ := by
          rw [← hsum_cast, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
    _ = (T : ℝ) * ‖((Bᴴ * B) * (Matrix.sampleCovariance M).map Complex.ofReal).trace‖ := by
          rw [hMMt_eq, Matrix.mul_smul, Matrix.trace_smul, norm_smul, Complex.norm_natCast]
    _ ≤ (T : ℝ) * (‖Bᴴ * B‖ * (Matrix.sampleCovariance M).trace) := by
          gcongr; exact norm_trace_mul_posSemidef_le (Bᴴ * B) (Matrix.posSemidef_sampleCovariance M)
    _ = (T : ℝ) * ‖B‖ ^ 2 * (Matrix.sampleCovariance M).trace := by rw [hB_norm]; ring

private lemma integrable_trace_sampleCovariance_sqrt_mul (n T : ℕ)
    (S : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      (Matrix.sampleCovariance (CFC.sqrt S * Y)).trace) (stdGaussianMatrix n T) := by
  let L_mat := (mulLeftRectCLM T (CFC.sqrt S)).comp (unvecCLM n T)
  have hcont : Continuous (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      (Matrix.sampleCovariance (CFC.sqrt S * Y)).trace) := by
    simp only [Matrix.sampleCovariance_def, Matrix.trace, Matrix.diag, Matrix.smul_apply,
      Matrix.mul_apply, conjTranspose_apply]; fun_prop
  refine ((memLp_norm_vecZ n T).integrable_sq.const_mul
    ((n : ℝ) * (T : ℝ)⁻¹ * ‖L_mat‖ ^ 2)).mono' hcont.aestronglyMeasurable (.of_forall fun Y ↦ ?_)
  let M : Matrix (Fin n) (Fin T) ℝ := CFC.sqrt S * Y
  have hM_eq : M = L_mat (vecZ Y) := by simp [M, L_mat, mulLeftRectCLM, unvecCLM_vecZ]
  have hpsd := Matrix.posSemidef_sampleCovariance M
  rw [Real.norm_of_nonneg hpsd.trace_nonneg]
  have hMT : ‖Mᵀ‖ = ‖M‖ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have hop : ‖Matrix.sampleCovariance M‖ ≤ (T : ℝ)⁻¹ * ‖L_mat‖ ^ 2 * ‖vecZ Y‖ ^ 2 := by
    have hsc : Matrix.sampleCovariance M = (T : ℝ)⁻¹ • (M * Mᵀ) := by
      simp [Matrix.sampleCovariance_def, one_div]
    calc ‖Matrix.sampleCovariance M‖
        = (T : ℝ)⁻¹ * ‖M * Mᵀ‖ := by
            rw [hsc, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
      _ ≤ (T : ℝ)⁻¹ * (‖M‖ * ‖Mᵀ‖) := by gcongr; exact l2_opNorm_mul_rect_real_le M Mᵀ
      _ = (T : ℝ)⁻¹ * ‖M‖ ^ 2 := by rw [hMT, sq]
      _ ≤ (T : ℝ)⁻¹ * (‖L_mat‖ * ‖vecZ Y‖) ^ 2 := by
            gcongr; rw [hM_eq]; exact L_mat.le_opNorm (vecZ Y)
      _ = (T : ℝ)⁻¹ * ‖L_mat‖ ^ 2 * ‖vecZ Y‖ ^ 2 := by ring
  exact (trace_le_card_mul_opNorm_of_posSemidef hpsd).trans
    ((mul_le_mul_of_nonneg_left hop (Nat.cast_nonneg n)).trans_eq (by ring))

end GradientAlgebra

/-! ### 3. Main Gaussian Poincaré `L²` concentration bounds -/

section MainBounds

/-- General symmetric-weight `L²` Gaussian Poincaré bound: for `0 < T`, positive-semidefinite
covariance `S`, real symmetric weight `W`, an `n × T` random matrix `X` with independent
`N(0, S)` columns, and `z : ℂ` with `z.im ≠ 0`, the centered second moment of
`empWeightedL T (Matrix.sampleCovariance (X ω)) W z` is at most
`4 * T⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 * ‖S‖ * S.trace`. -/
theorem integral_norm_trace_empResolvent_mul_sub_mean_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} (hT : 0 < T)
    {S W : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (hW : W.IsHermitian)
    {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, ‖empWeightedL T (Matrix.sampleCovariance (X ω)) W z -
        ∫ ω', empWeightedL T (Matrix.sampleCovariance (X ω')) W z ∂P‖ ^ 2 ∂P ≤
      4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 * ‖S‖ * S.trace := by
  let R := CFC.sqrt S
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  let ψ : Matrix (Fin n) (Fin T) ℝ → ℂ := fun M ↦ empWeightedL T (Matrix.sampleCovariance M) W z
  let L_mat := (mulLeftRectCLM T R).comp (unvecCLM n T)
  let f : EuclideanSpace ℝ (Fin (n * T)) → ℂ := fun u ↦ ψ (L_mat u)
  let μY := stdGaussianMatrix n T
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_empWeightedL_sampleCovariance W hz
  have hf : ContDiff ℝ 1 f := hψ_cd.comp L_mat.contDiff
  have hf_apply (Y : Matrix (Fin n) (Fin T) ℝ) : f (vecZ Y) = ψ (R * Y) := by
    simp [f, L_mat, mulLeftRectCLM, unvecCLM_vecZ]
  have hX_meas : AEMeasurable X P := aemeasurable_of_columns hX_law
  have hmulR_meas : Measurable (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ R * Y) :=
    (mulLeftRectCLM T R).continuous.measurable
  have hmap_X : P.map X = μY.map (fun Y ↦ R * Y) :=
    map_sqrt_mul_stdGaussianMatrix_eq hS hX_indep hX_law
  have hmean_eq : (∫ ω', ψ (X ω') ∂P) = ∫ Y, f (vecZ Y) ∂μY := by
    rw [← integral_map hX_meas hψ_cd.continuous.aestronglyMeasurable, hmap_X,
      integral_map hmulR_meas.aemeasurable hψ_cd.continuous.aestronglyMeasurable]
    simp_rw [hf_apply]
  have hlhs_eq : (∫ ω, ‖ψ (X ω) - ∫ ω', ψ (X ω') ∂P‖ ^ 2 ∂P) =
      ∫ Y, ‖f (vecZ Y) - ∫ Y', f (vecZ Y') ∂μY‖ ^ 2 ∂μY := by
    let m : ℂ := ∫ Y', f (vecZ Y') ∂μY
    have hsq_cont : Continuous (fun M : Matrix (Fin n) (Fin T) ℝ ↦ ‖ψ M - m‖ ^ 2) :=
      (hψ_cd.continuous.sub continuous_const).norm.pow 2
    rw [hmean_eq]
    calc ∫ ω, ‖ψ (X ω) - m‖ ^ 2 ∂P
        = ∫ M, ‖ψ M - m‖ ^ 2 ∂(μY.map (fun Y ↦ R * Y)) := by
            rw [← hmap_X, integral_map hX_meas hsq_cont.aestronglyMeasurable]
      _ = ∫ Y, ‖f (vecZ Y) - m‖ ^ 2 ∂μY := by
            rw [integral_map hmulR_meas.aemeasurable hsq_cont.aestronglyMeasurable]
            simp_rw [hf_apply]
  have hfL : MemLp (fun Y ↦ f (vecZ Y)) 2 μY :=
    MemLp.of_bound
      (hf.continuous.aestronglyMeasurable.comp_aemeasurable (hasLaw_vecZ n T).aemeasurable)
      ((T : ℝ)⁻¹ * (n : ℝ) * |z.im|⁻¹ * ‖W‖)
      (.of_forall fun Y ↦ norm_empWeightedL_sampleCovariance_le (L_mat (vecZ Y)) W hz)
  let Φ : Matrix (Fin n) (Fin T) ℝ → Matrix (Fin n) (Fin n) ℂ := fun A ↦
    empResolvent (Matrix.sampleCovariance A) z
  have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_empResolvent_sampleCovariance hz
  have hfderiv_eq (u : EuclideanSpace ℝ (Fin (n * T))) :
      fderiv ℝ f u = (weightedTraceCLM T W).comp ((fderiv ℝ Φ (L_mat u)).comp L_mat) := by
    have h1 := (hΦ_cd.differentiable one_ne_zero (L_mat u)).hasFDerivAt
    have hψ_eq : ψ = ⇑(weightedTraceCLM T W) ∘ Φ :=
      funext fun _ ↦ empWeightedL_eq_weightedTraceCLM _ W z
    exact ((hψ_eq ▸ (weightedTraceCLM T W).hasFDerivAt.comp (L_mat u) h1).comp u
      L_mat.hasFDerivAt).fderiv
  have hdf : MemLp (fun Y ↦ ‖fderiv ℝ f (vecZ Y)‖) 2 μY := by
    let K₀ : ℝ := ‖weightedTraceCLM T W‖ * (2 * (T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2) * ‖L_mat‖
    refine ((memLp_const K₀).add ((memLp_norm_vecZ n T).const_mul (K₀ * ‖L_mat‖))).mono'
      (((hf.continuous_fderiv one_ne_zero).norm).aestronglyMeasurable.comp_aemeasurable
        (hasLaw_vecZ n T).aemeasurable) (.of_forall fun Y ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), hfderiv_eq (vecZ Y)]
    have hΦ_le := norm_fderiv_empResolvent_sampleCovariance_le (L_mat (vecZ Y)) hz
    have hL_le := L_mat.le_opNorm (vecZ Y)
    calc ‖(weightedTraceCLM T W).comp ((fderiv ℝ Φ (L_mat (vecZ Y))).comp L_mat)‖
        ≤ ‖weightedTraceCLM T W‖ * (‖fderiv ℝ Φ (L_mat (vecZ Y))‖ * ‖L_mat‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖weightedTraceCLM T W‖ *
            (((2 * (T : ℝ)⁻¹ * |z.im|⁻¹ ^ 2) * (1 + ‖L_mat‖ * ‖vecZ Y‖)) * ‖L_mat‖) := by
            gcongr; exact hΦ_le.trans (by gcongr)
      _ = K₀ + K₀ * ‖L_mat‖ * ‖vecZ Y‖ := by dsimp [K₀]; ring
  have hpoinc := integral_norm_sub_mean_sq_complex_gaussian (hasLaw_vecZ n T) hf hfL hdf
  have hpart_int (k : Fin (n * T)) :
      Integrable (fun Y ↦ ‖fderiv ℝ f (vecZ Y) (EuclideanSpace.single k 1)‖ ^ 2) μY := by
    have hcont_k : Continuous (fun u : EuclideanSpace ℝ (Fin (n * T)) ↦
        ‖fderiv ℝ f u (EuclideanSpace.single k 1)‖) :=
      ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
    refine (hdf.mono' (hcont_k.aestronglyMeasurable.comp_aemeasurable
      (hasLaw_vecZ n T).aemeasurable) (.of_forall fun Y ↦ ?_)).integrable_sq
    dsimp only [Function.comp_apply]; rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact ((fderiv ℝ f (vecZ Y)).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _)).trans_eq (mul_one _))
  have hsum_pw (Y : Matrix (Fin n) (Fin T) ℝ) :
      (∑ k : Fin (n * T), ‖fderiv ℝ f (vecZ Y) (EuclideanSpace.single k 1)‖ ^ 2) ≤
        4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 * ‖S‖ *
          (Matrix.sampleCovariance (R * Y)).trace := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    let M := R * Y
    let G := empResolvent (Matrix.sampleCovariance M) z
    let RC := R.map Complex.ofReal
    let WC := W.map Complex.ofReal
    let B := RC * G * WC * G
    have hLM : L_mat (vecZ Y) = M := by simp [M, L_mat, mulLeftRectCLM, unvecCLM_vecZ]
    have hterm (a : Fin n) (t : Fin T) :
        ‖fderiv ℝ f (vecZ Y) (EuclideanSpace.single (finProdFinEquiv (a, t)) 1)‖ ^ 2 =
          4 * (T : ℝ)⁻¹ ^ 4 * ‖(B * M.map Complex.ofReal) a t‖ ^ 2 := by
      let Δ := R * unvecCLM n T (EuclideanSpace.single (finProdFinEquiv (a, t)) 1)
      rw [hfderiv_eq (vecZ Y), ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        hLM, show L_mat (EuclideanSpace.single (finProdFinEquiv (a, t)) 1) = Δ from rfl,
        fderiv_empResolvent_sampleCovariance_apply M Δ hz]
      simp only [weightedTraceCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      have htr_eq := partial_trace_resolvent_entry_eq hR_psd.isHermitian hW Y (z := z) a t
      dsimp only at htr_eq
      change ‖(T : ℂ)⁻¹ * ((T : ℂ)⁻¹ * (G * (M * Δᵀ + Δ * Mᵀ).map Complex.ofReal * G * WC).trace)‖
          ^ 2 = 4 * (T : ℝ)⁻¹ ^ 4 * ‖(B * M.map Complex.ofReal) a t‖ ^ 2
      rw [htr_eq]; simp only [norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_ofNat]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hsum_B := sum_norm_mul_ofReal_sq_le hT B M
    have hG_le := norm_empResolvent_le (Matrix.posSemidef_sampleCovariance M).isHermitian hz
    have hRC_le := l2_opNorm_map_ofReal_le R
    have hWC_le := l2_opNorm_map_ofReal_le W
    have hB_le : ‖B‖ ≤ ‖R‖ * |z.im|⁻¹ ^ 2 * ‖W‖ := by
      calc ‖RC * G * WC * G‖
          ≤ ((‖RC‖ * ‖G‖) * ‖WC‖) * ‖G‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_nonneg _))
        _ ≤ ((‖R‖ * |z.im|⁻¹) * ‖W‖) * |z.im|⁻¹ := by gcongr
        _ = ‖R‖ * |z.im|⁻¹ ^ 2 * ‖W‖ := by ring
    have hB_sq_le : ‖B‖ ^ 2 ≤ ‖S‖ * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 := by
      have hsq : ‖B‖ ^ 2 ≤ (‖R‖ * |z.im|⁻¹ ^ 2 * ‖W‖) ^ 2 := by gcongr
      rw [← norm_cfcSqrt_sq_eq hS]; linarith [hsq]
    have htr_nn := (Matrix.posSemidef_sampleCovariance M).trace_nonneg
    have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
    calc 4 * (T : ℝ)⁻¹ ^ 4 * ∑ a : Fin n, ∑ t : Fin T, ‖(B * M.map Complex.ofReal) a t‖ ^ 2
        ≤ 4 * (T : ℝ)⁻¹ ^ 4 * ((T : ℝ) * ‖B‖ ^ 2 * (Matrix.sampleCovariance M).trace) := by gcongr
      _ ≤ 4 * (T : ℝ)⁻¹ ^ 4 *
            ((T : ℝ) * (‖S‖ * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2) * (Matrix.sampleCovariance M).trace) := by
            gcongr
      _ = 4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 * ‖S‖ *
            (Matrix.sampleCovariance M).trace := by field_simp [hT_ne]
  have htr_sc_eq (Y : Matrix (Fin n) (Fin T) ℝ) : (Matrix.sampleCovariance (R * Y)).trace =
      Matrix.trace ((T : ℝ)⁻¹ • (CFC.sqrt S * (Y * Yᵀ) * CFC.sqrt S)) := by
    have hR_tr : Rᵀ = R := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR_psd.isHermitian.eq
    congr 1
    simp only [R, Matrix.sampleCovariance_def, Fintype.card_fin, one_div,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc, hR_tr]
  let C_const : ℝ := 4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖W‖ ^ 2 * ‖S‖
  rw [hlhs_eq]
  refine (hpoinc.trans_eq (integral_finsetSum Finset.univ fun k _ ↦ hpart_int k).symm).trans ?_
  refine (integral_mono (integrable_finsetSum Finset.univ fun k _ ↦ hpart_int k)
    ((integrable_trace_sampleCovariance_sqrt_mul n T S).const_mul C_const) hsum_pw).trans_eq ?_
  rw [integral_const_mul]; congr 1
  exact (integral_congr_ae (.of_forall htr_sc_eq)).trans
    (integral_trace_sampleCovariance_gaussian hT hS)

/-- `L²` Gaussian Poincaré concentration of `L(z) = empWeightedL T (sampleCovariance X) S z`
around its expectation. -/
theorem integral_norm_empWeightedL_sub_mean_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} (hT : 0 < T)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, ‖empWeightedL T (Matrix.sampleCovariance (X ω)) S z -
        ∫ ω', empWeightedL T (Matrix.sampleCovariance (X ω')) S z ∂P‖ ^ 2 ∂P ≤
      4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖S‖ ^ 3 * S.trace :=
  (integral_norm_trace_empResolvent_mul_sub_mean_sq_le hT hS hS.isHermitian
    hX_indep hX_law hz).trans_eq (by ring)

/-- `L²` Gaussian Poincaré concentration of `G(z) = empStieltjesG T (sampleCovariance X) z`
around its expectation. -/
theorem integral_norm_empStieltjesG_sub_mean_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} (hT : 0 < T)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, ‖empStieltjesG T (Matrix.sampleCovariance (X ω)) z -
        ∫ ω', empStieltjesG T (Matrix.sampleCovariance (X ω')) z ∂P‖ ^ 2 ∂P ≤
      4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖S‖ * S.trace := by
  simp_rw [empStieltjesG_eq_empWeightedL_one]
  refine (integral_norm_trace_empResolvent_mul_sub_mean_sq_le hT hS Matrix.isHermitian_one
    hX_indep hX_law hz).trans ?_
  have hone : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 ≤ 1 := by
    nlinarith [Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ),
      norm_nonneg (1 : Matrix (Fin n) (Fin n) ℝ)]
  have htr_nn := hS.trace_nonneg
  calc 4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 * ‖S‖ * S.trace
      ≤ 4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * 1 * ‖S‖ * S.trace := by gcongr
    _ = 4 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖S‖ * S.trace := by ring

/-- `L²` Gaussian Poincaré concentration of `H(z) = empAuxH T (sampleCovariance X) z`
around its expectation. -/
theorem integral_norm_empAuxH_sub_mean_sq_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n T : ℕ} (hT : 0 < T)
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {X : Ω → Matrix (Fin n) (Fin T) ℝ}
    (hX_indep : iIndepFun (fun (t : Fin T) ω i ↦ X ω i t) P)
    (hX_law : ∀ t, HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X ω i t)) (multivariateGaussian 0 S) P)
    {z : ℂ} (hz : z.im ≠ 0) :
    ∫ ω, ‖empAuxH T (Matrix.sampleCovariance (X ω)) z -
        ∫ ω', empAuxH T (Matrix.sampleCovariance (X ω')) z ∂P‖ ^ 2 ∂P ≤
      4 * ‖z‖ ^ 2 * (T : ℝ)⁻¹ ^ 3 * |z.im|⁻¹ ^ 4 * ‖S‖ * S.trace := by
  have hP_prob : IsProbabilityMeasure P := (hX_law ⟨0, hT⟩).isProbabilityMeasure
  let g : Ω → ℂ := fun ω ↦ empStieltjesG T (Matrix.sampleCovariance (X ω)) z
  let qC : ℂ := ((n : ℝ) / (T : ℝ) : ℂ)
  have hH_eq (ω : Ω) : empAuxH T (Matrix.sampleCovariance (X ω)) z = z * g ω - qC :=
    empAuxH_eq_mul_empStieltjesG_sub_div T
      (Matrix.posSemidef_sampleCovariance (X ω)).isHermitian hz
  have hg_cont : Continuous (fun M : Matrix (Fin n) (Fin T) ℝ ↦
      empStieltjesG T (Matrix.sampleCovariance M) z) := by
    simp_rw [empStieltjesG_eq_empWeightedL_one]
    exact (contDiff_empWeightedL_sampleCovariance 1 hz).continuous
  have hg_int : Integrable g P :=
    Integrable.of_bound
      (hg_cont.aestronglyMeasurable.comp_aemeasurable (aemeasurable_of_columns hX_law))
      ((T : ℝ)⁻¹ * (n : ℝ) * |z.im|⁻¹)
      (.of_forall fun ω ↦
        norm_empStieltjesG_le T (Matrix.posSemidef_sampleCovariance (X ω)).isHermitian hz)
  have hmean_H : (∫ ω', empAuxH T (Matrix.sampleCovariance (X ω')) z ∂P) =
      z * (∫ ω', g ω' ∂P) - qC := by
    simp_rw [hH_eq]
    rw [integral_sub (hg_int.const_mul z) (integrable_const qC), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hdiff_sq (ω : Ω) :
      ‖empAuxH T (Matrix.sampleCovariance (X ω)) z -
          ∫ ω', empAuxH T (Matrix.sampleCovariance (X ω')) z ∂P‖ ^ 2 =
        ‖z‖ ^ 2 * ‖g ω - ∫ ω', g ω' ∂P‖ ^ 2 := by
    rw [hH_eq ω, hmean_H, show (z * g ω - qC) - (z * (∫ ω', g ω' ∂P) - qC) =
      z * (g ω - ∫ ω', g ω' ∂P) by ring, norm_mul, mul_pow]
  simp_rw [hdiff_sq]; rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (integral_norm_empStieltjesG_sub_mean_sq_le hT hS hX_indep hX_law hz)
    (sq_nonneg ‖z‖)).trans_eq (by ring)

end MainBounds

/-! ### 4. Concrete `Fin 2` non-vacuity witness -/

section NonVacuity

private lemma cols_mul_cfcSqrt_indep_and_law {n T : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    iIndepFun (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) i ↦ (CFC.sqrt S * Y) i t)
        (stdGaussianMatrix n T) ∧
      ∀ t : Fin T,
        HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t))
          (multivariateGaussian 0 S) (stdGaussianMatrix n T) := by
  let γ₁ := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let unc : (Fin T → Fin n → ℝ) → (Fin n × Fin T → ℝ) := fun g p ↦ g p.2 p.1
  let flp : (Fin n × Fin T → ℝ) → (Fin T → Fin n → ℝ) := fun x t i ↦ x (i, t)
  have hunc_meas : Measurable unc :=
    measurable_pi_iff.mpr fun p ↦ (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  have hflp_meas : Measurable flp :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i, t)
  have hunc_eq : (Measure.pi fun _ : Fin T ↦ γ₁).map unc =
      Measure.pi fun _ : Fin n × Fin T ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hunc_meas (MeasurableSet.univ_pi hs)]
    have hpre : unc ⁻¹' Set.univ.pi s =
        Set.univ.pi fun t : Fin T ↦ Set.univ.pi fun i : Fin n ↦ s (i, t) := by
      ext g; simp only [unc, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
      exact ⟨fun h t i ↦ h (i, t), fun h p ↦ h p.2 p.1⟩
    rw [hpre, Measure.pi_pi]; simp_rw [γ₁, Measure.pi_pi]; rw [Finset.prod_comm]
    exact (Fintype.prod_prod_type' fun i t ↦ gaussianReal 0 1 (s (i, t))).symm
  have hflp_eq : (Measure.pi fun _ : Fin n × Fin T ↦ gaussianReal 0 1).map flp =
      Measure.pi fun _ : Fin T ↦ γ₁ := by
    rw [← hunc_eq, Measure.map_map hflp_meas hunc_meas]; exact Measure.map_id
  have hmp_cols : MeasurePreserving (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ fun t i ↦ Y i t)
      (stdGaussianMatrix n T) (Measure.pi fun _ : Fin T ↦ γ₁) :=
    MeasurePreserving.comp ⟨hflp_meas, hflp_eq⟩ (measurePreserving_entry_stdGaussianMatrix n T)
  have hcol_law (t : Fin T) :
      HasLaw (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ fun i : Fin n ↦ Y i t) γ₁
        (stdGaussianMatrix n T) :=
    ((measurePreserving_eval (fun _ : Fin T ↦ γ₁) t).comp hmp_cols).hasLaw
  have hcol_indep :
      iIndepFun (fun (t : Fin T) (Y : Matrix (Fin n) (Fin T) ℝ) (i : Fin n) ↦ Y i t)
        (stdGaussianMatrix n T) :=
    (iIndepFun_iff_hasLaw_pi_pi hcol_law).mpr hmp_cols.hasLaw
  have hψ_meas : Measurable (fun v : Fin n → ℝ ↦ CFC.sqrt S *ᵥ v) :=
    measurable_pi_iff.mpr fun i ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
  refine ⟨hcol_indep.comp (fun _ v ↦ CFC.sqrt S *ᵥ v) (fun _ ↦ hψ_meas), fun t ↦ ?_⟩
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hL_law : HasLaw L (multivariateGaussian 0 S) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    ⟨L.continuous.measurable.aemeasurable,
      (multivariateGaussian_zero_eq_map_stdGaussian_sqrt S).symm⟩
  have hlp_law : HasLaw (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n))
      (stdGaussian (EuclideanSpace ℝ (Fin n))) γ₁ :=
    ⟨(WithLp.measurable_toLp 2 _).aemeasurable, map_pi_eq_stdGaussian⟩
  have hcomp : (fun Y : Matrix (Fin n) (Fin T) ℝ ↦
      WithLp.toLp 2 (fun i ↦ (CFC.sqrt S * Y) i t)) =
      (L ∘ WithLp.toLp 2) ∘ (fun Y : Matrix (Fin n) (Fin T) ℝ ↦ fun i ↦ Y i t) := by
    funext Y; ext i; simp [L, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  exact hcomp ▸ (hL_law.comp hlp_law).comp (hcol_law t)

/-- Concrete `Fin 2` non-vacuity witness on a non-diagonal positive-semidefinite covariance matrix
`S = A * Aᵀ` (`S 0 1 ≠ 0`, `S.trace = 7`) at `z = Complex.I` under `stdGaussianMatrix 2 2`,
instantiating the `L²` Gaussian Poincaré bounds for `empWeightedL`, `empStieltjesG`, and
`empAuxH`. -/
theorem poincare_resolvent_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 then 1 else if j = 0 then 1 else 2
    let S : Matrix (Fin 2) (Fin 2) ℝ := A * Aᵀ
    let X : Matrix (Fin 2) (Fin 2) ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun Y ↦ CFC.sqrt S * Y
    let P := stdGaussianMatrix 2 2
    S.PosSemidef ∧ S 0 1 ≠ 0 ∧ S.trace = 7 ∧
      (∫ Y, ‖empWeightedL 2 (Matrix.sampleCovariance (X Y)) S Complex.I -
          ∫ Y', empWeightedL 2 (Matrix.sampleCovariance (X Y')) S Complex.I ∂P‖ ^ 2 ∂P ≤
        4 * (2 : ℝ)⁻¹ ^ 3 * |Complex.I.im|⁻¹ ^ 4 * ‖S‖ ^ 3 * S.trace) ∧
      (∫ Y, ‖empStieltjesG 2 (Matrix.sampleCovariance (X Y)) Complex.I -
          ∫ Y', empStieltjesG 2 (Matrix.sampleCovariance (X Y')) Complex.I ∂P‖ ^ 2 ∂P ≤
        4 * (2 : ℝ)⁻¹ ^ 3 * |Complex.I.im|⁻¹ ^ 4 * ‖S‖ * S.trace) ∧
      (∫ Y, ‖empAuxH 2 (Matrix.sampleCovariance (X Y)) Complex.I -
          ∫ Y', empAuxH 2 (Matrix.sampleCovariance (X Y')) Complex.I ∂P‖ ^ 2 ∂P ≤
        4 * ‖Complex.I‖ ^ 2 * (2 : ℝ)⁻¹ ^ 3 * |Complex.I.im|⁻¹ ^ 4 * ‖S‖ * S.trace) := by
  intro A S X P
  have hS_psd : S.PosSemidef := by
    simpa only [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose A
  have hS_01 : S 0 1 ≠ 0 := by
    have hval : S 0 1 = 3 := by simp [S, A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    rw [hval]; norm_num
  have hS_tr : S.trace = 7 := by
    simp [S, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hT : 0 < 2 := by norm_num
  have hz : Complex.I.im ≠ 0 := by simp
  obtain ⟨hindep, hlaw⟩ := cols_mul_cfcSqrt_indep_and_law (T := 2) S
  exact ⟨hS_psd, hS_01, hS_tr,
    integral_norm_empWeightedL_sub_mean_sq_le hT hS_psd hindep hlaw hz,
    integral_norm_empStieltjesG_sub_mean_sq_le hT hS_psd hindep hlaw hz,
    integral_norm_empAuxH_sub_mean_sq_le hT hS_psd hindep hlaw hz⟩

end NonVacuity

end Papers.arxiv_2201_05690

end
