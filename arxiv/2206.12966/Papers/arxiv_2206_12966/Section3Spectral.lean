module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuad Kittaneh, Hamid Reza Moradi, Mohammad
   Sababheh, "Norm and numerical radius inequalities for operator matrices", arXiv:2206.12966,
   https://arxiv.org/abs/2206.12966. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_12966.Section2

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Operator Norm Bounds via Spectral Radius and Mirman's Inequality

Formalization of Hiroshima's inequality, Shebrawi's spectral radius block bound `\eqref{eq_r}`,
the Cartesian spectral norm bound, Mirman's inequality, and its block corollary for
accretive-dissipative operators from Section 3 of Fuad Kittaneh, Hamid Reza Moradi, and Mohammad
Sababheh, *"Norm and numerical radius inequalities for operator matrices"* (`arXiv:2206.12966`),
proved under standard Lean axioms.

## Main declarations

* `norm_blockOp_le_norm_add_of_nonneg_of_isSelfAdjoint`: Hiroshima's inequality
  `‖blockOp A B (B†) C‖ ≤ ‖A + C‖` for positive `2 × 2` block operators with self-adjoint `B`.
* `spectralRadius_toEuclideanCLM_eq`, `spectralRadius_blockOp_le`,
  `spectralRadius_blockOp_le_matrix`, `toReal_spectralRadius_blockOp_le`: Shebrawi's spectral
  radius inequality comparing `blockOp A B C D` with the `2 × 2` matrix of entry norms.
* `norm_blockOp_le_cartesian_spectral_bound`: upper bound on `‖T‖` in terms of the Cartesian
  blocks `‖Aᵢⱼ‖` and `‖Bᵢⱼ‖`.
* `norm_sq_le_norm_realPart_sq_add_norm_imaginaryPart_sq`: Mirman's inequality
  `‖X‖ ^ 2 ≤ ‖ℜ X‖ ^ 2 + ‖ℑ X‖ ^ 2` for accretive-dissipative operators.
* `norm_blockOp_le_sqrt_sum_sq_of_isAccretiveDissipative`: upper bound on `‖T‖` for
  accretive-dissipative `2 × 2` block operators combining Mirman's inequality and Bourin–Lee.

## Source correspondence

Cites `main.tex` (Section 3):
* Prose remark (`\cite{hiro}`, line 385): `norm_blockOp_le_norm_add_of_nonneg_of_isSelfAdjoint`.
* Equation `\eqref{eq_r}` (`\cite[Lemma 2.1]{5}`, lines 389--391): `spectralRadius_blockOp_le`,
  `spectralRadius_blockOp_le_matrix`, `toReal_spectralRadius_blockOp_le`.
* Theorem (lines 393--402): `norm_blockOp_le_cartesian_spectral_bound`.
* Mirman's inequality (`\cite{mir}`, lines 664--665):
  `norm_sq_le_norm_realPart_sq_add_norm_imaginaryPart_sq`.
* Theorem (lines 659--662): `norm_blockOp_le_sqrt_sum_sq_of_isAccretiveDissipative`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Topology
open scoped ComplexConjugate ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2206_12966

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Hiroshima's Norm Inequality for Positive Block Operators -/

private lemma im_inner_eq_zero_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {M : E →L[ℂ] E} (hM : 0 ≤ M) (x : E) :
    (⟪x, M x⟫_ℂ).im = 0 := by
  have hsym := (nonneg_iff_isPositive.mp hM).isSymmetric.apply_clm x x
  have him : (⟪M x, x⟫_ℂ).im = (⟪x, M x⟫_ℂ).im := congrArg Complex.im hsym
  have hconj := congrArg Complex.im (inner_conj_symm (M x) x)
  rw [Complex.conj_im] at hconj
  linarith

private lemma re_inner_nonneg_right_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {M : E →L[ℂ] E} (hM : 0 ≤ M) (x : E) :
    0 ≤ RCLike.re ⟪x, M x⟫_ℂ :=
  (nonneg_iff_isPositive.mp hM).re_inner_nonneg_right x

/-- Hiroshima's inequality: if `0 ≤ blockOp A B (B†) C` and `IsSelfAdjoint B`, then
`‖blockOp A B (B†) C‖ ≤ ‖A + C‖`. -/
theorem norm_blockOp_le_norm_add_of_nonneg_of_isSelfAdjoint {A B C : H →L[ℂ] H}
    (hM : 0 ≤ blockOp A B (B†) C) (hB : IsSelfAdjoint B) :
    ‖blockOp A B (B†) C‖ ≤ ‖A + C‖ := by
  set M := blockOp A B (B†) C
  have hMsa : IsSelfAdjoint M := (nonneg_iff_isPositive.mp hM).isSelfAdjoint
  rw [← hMsa.numericalRadius_eq_opNorm, numericalRadius_le_iff (norm_nonneg (A + C))]
  intro x hx
  let y : WithLp 2 (H × H) := WithLp.toLp 2 (-x.snd, x.fst)
  have hBadj : B† = B := hB.adjoint_eq
  have hxsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
  have hsum : ⟪x, M x⟫_ℂ + ⟪y, M y⟫_ℂ =
      ⟪x.fst, (A + C) x.fst⟫_ℂ + ⟪x.snd, (A + C) x.snd⟫_ℂ := by
    rw [inner_blockOp_apply, inner_blockOp_apply]
    simp only [y, WithLp.toLp_fst, WithLp.toLp_snd, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, hBadj, add_apply, inner_add_right]
    ring
  have hx_nn : 0 ≤ RCLike.re ⟪x, M x⟫_ℂ := re_inner_nonneg_right_of_nonneg hM x
  have hy_nn : 0 ≤ RCLike.re ⟪y, M y⟫_ℂ := re_inner_nonneg_right_of_nonneg hM y
  have hx_real : ⟪x, M x⟫_ℂ = (RCLike.re ⟪x, M x⟫_ℂ : ℂ) :=
    Complex.ext rfl (by simpa using im_inner_eq_zero_of_nonneg hM x)
  have hre_sum : RCLike.re ⟪x, M x⟫_ℂ + RCLike.re ⟪y, M y⟫_ℂ =
      RCLike.re ⟪x.fst, (A + C) x.fst⟫_ℂ + RCLike.re ⟪x.snd, (A + C) x.snd⟫_ℂ := by
    simpa only [RCLike.re_to_complex, Complex.add_re] using congrArg Complex.re hsum
  have h1 : RCLike.re ⟪x.fst, (A + C) x.fst⟫_ℂ ≤ ‖A + C‖ * ‖x.fst‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    calc ‖x.fst‖ * ‖(A + C) x.fst‖
        ≤ ‖x.fst‖ * (‖A + C‖ * ‖x.fst‖) :=
          mul_le_mul_of_nonneg_left ((A + C).le_opNorm _) (norm_nonneg _)
      _ = ‖A + C‖ * ‖x.fst‖ ^ 2 := by ring
  have h2 : RCLike.re ⟪x.snd, (A + C) x.snd⟫_ℂ ≤ ‖A + C‖ * ‖x.snd‖ ^ 2 := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    calc ‖x.snd‖ * ‖(A + C) x.snd‖
        ≤ ‖x.snd‖ * (‖A + C‖ * ‖x.snd‖) :=
          mul_le_mul_of_nonneg_left ((A + C).le_opNorm _) (norm_nonneg _)
      _ = ‖A + C‖ * ‖x.snd‖ ^ 2 := by ring
  rw [hx_real, Complex.norm_real, Real.norm_of_nonneg hx_nn]
  have hrhs : ‖A + C‖ * ‖x.fst‖ ^ 2 + ‖A + C‖ * ‖x.snd‖ ^ 2 = ‖A + C‖ := by
    rw [← mul_add, hxsq, mul_one]
  linarith

/-! ### 2. Shebrawi's Spectral Radius Bound and Cartesian Spectral Norm Inequality -/

private lemma norm_blockEntry_pow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B C D : E →L[ℂ] E) (n : ℕ) :
    let T := blockOp A B C D
    let M := mat2x2 ‖A‖ ‖B‖ ‖C‖ ‖D‖
    ‖(T ^ n).blockEntry11‖ ≤ (M ^ n) 0 0 ∧
      ‖(T ^ n).blockEntry12‖ ≤ (M ^ n) 0 1 ∧
      ‖(T ^ n).blockEntry21‖ ≤ (M ^ n) 1 0 ∧
      ‖(T ^ n).blockEntry22‖ ≤ (M ^ n) 1 1 := by
  intro T M
  induction n with
  | zero =>
    have h1 : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
      opNorm_le_bound _ zero_le_one fun x ↦ by simp
    have hone : (1 : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E)) = blockOp 1 0 0 1 :=
      blockOp_one.symm
    simp only [pow_zero]
    rw [hone, blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
      blockEntry22_blockOp]
    refine ⟨?_, by simp, by simp, ?_⟩
    · simpa using h1
    · simpa using h1
  | succ n ih =>
    obtain ⟨h11, h12, h21, h22⟩ := ih
    have hTsucc : T ^ (n + 1) =
        blockOp A B C D *
          blockOp (T ^ n).blockEntry11 (T ^ n).blockEntry12
            (T ^ n).blockEntry21 (T ^ n).blockEntry22 := by
      rw [pow_succ', blockOp_blockEntries]
    rw [hTsucc, blockOp_mul_blockOp, pow_succ']
    simp only [blockEntry11_blockOp, blockEntry12_blockOp, blockEntry21_blockOp,
      blockEntry22_blockOp, Matrix.mul_apply, Fin.sum_univ_two]
    have hM00 : M 0 0 = ‖A‖ := rfl
    have hM01 : M 0 1 = ‖B‖ := rfl
    have hM10 : M 1 0 = ‖C‖ := rfl
    have hM11 : M 1 1 = ‖D‖ := rfl
    rw [hM00, hM01, hM10, hM11]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc ‖A ∘L (T ^ n).blockEntry11 + B ∘L (T ^ n).blockEntry21‖
          ≤ ‖A ∘L (T ^ n).blockEntry11‖ + ‖B ∘L (T ^ n).blockEntry21‖ := norm_add_le _ _
        _ ≤ ‖A‖ * ‖(T ^ n).blockEntry11‖ + ‖B‖ * ‖(T ^ n).blockEntry21‖ :=
            add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ ‖A‖ * (M ^ n) 0 0 + ‖B‖ * (M ^ n) 1 0 := by gcongr
    · calc ‖A ∘L (T ^ n).blockEntry12 + B ∘L (T ^ n).blockEntry22‖
          ≤ ‖A ∘L (T ^ n).blockEntry12‖ + ‖B ∘L (T ^ n).blockEntry22‖ := norm_add_le _ _
        _ ≤ ‖A‖ * ‖(T ^ n).blockEntry12‖ + ‖B‖ * ‖(T ^ n).blockEntry22‖ :=
            add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ ‖A‖ * (M ^ n) 0 1 + ‖B‖ * (M ^ n) 1 1 := by gcongr
    · calc ‖C ∘L (T ^ n).blockEntry11 + D ∘L (T ^ n).blockEntry21‖
          ≤ ‖C ∘L (T ^ n).blockEntry11‖ + ‖D ∘L (T ^ n).blockEntry21‖ := norm_add_le _ _
        _ ≤ ‖C‖ * ‖(T ^ n).blockEntry11‖ + ‖D‖ * ‖(T ^ n).blockEntry21‖ :=
            add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ ‖C‖ * (M ^ n) 0 0 + ‖D‖ * (M ^ n) 1 0 := by gcongr
    · calc ‖C ∘L (T ^ n).blockEntry12 + D ∘L (T ^ n).blockEntry22‖
          ≤ ‖C ∘L (T ^ n).blockEntry12‖ + ‖D ∘L (T ^ n).blockEntry22‖ := norm_add_le _ _
        _ ≤ ‖C‖ * ‖(T ^ n).blockEntry12‖ + ‖D‖ * ‖(T ^ n).blockEntry22‖ :=
            add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ ‖C‖ * (M ^ n) 0 1 + ‖D‖ * (M ^ n) 1 1 := by gcongr

private lemma mat2x2_complex_pow (a b c d : ℝ) (n : ℕ) :
    (mat2x2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)) ^ n =
      ((mat2x2 a b c d) ^ n).map (Complex.ofRealHom : ℝ →+* ℂ) := by
  have hmap : mat2x2 (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ) =
      (mat2x2 a b c d).map (Complex.ofRealHom : ℝ →+* ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hmap]
  exact ((RingHom.mapMatrix (Complex.ofRealHom : ℝ →+* ℂ)).map_pow (mat2x2 a b c d) n).symm

/-- The spectral radius of `Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M` equals the
algebraic spectral radius of `M : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem spectralRadius_toEuclideanCLM_eq (M : Matrix (Fin 2) (Fin 2) ℂ) :
    spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M) = spectralRadius ℂ M := by
  simp only [spectralRadius, AlgEquiv.quasispectrum_eq]

/-- Shebrawi's spectral radius inequality: the spectral radius of `blockOp A B C D` is bounded
above by the spectral radius of the `2 × 2` matrix of entry norms acting on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem spectralRadius_blockOp_le (A B C D : H →L[ℂ] H) :
    spectralRadius ℂ (blockOp A B C D) ≤
      spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (mat2x2 (‖A‖ : ℂ) (‖B‖ : ℂ) (‖C‖ : ℂ) (‖D‖ : ℂ))) := by
  set T := blockOp A B C D
  set M₀ := mat2x2 ‖A‖ ‖B‖ ‖C‖ ‖D‖
  set M := mat2x2 (‖A‖ : ℂ) (‖B‖ : ℂ) (‖C‖ : ℂ) (‖D‖ : ℂ)
  set S := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have hentry : ∀ (n : ℕ) (i j : Fin 2), (M₀ ^ n) i j ≤ ‖S ^ n‖ := by
    intro n i j
    have hpow : (S ^ n) = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M ^ n) := by
      rw [← map_pow]
    have hej : ‖EuclideanSpace.single j (1 : ℂ)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_single_left]
      simp
    have hcoord : (S ^ n) (EuclideanSpace.single j (1 : ℂ)) i = ((M₀ ^ n) i j : ℂ) := by
      have hMpow : M ^ n = (M₀ ^ n).map (Complex.ofRealHom : ℝ →+* ℂ) :=
        mat2x2_complex_pow ‖A‖ ‖B‖ ‖C‖ ‖D‖ n
      rw [hpow, hMpow]
      change ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((M₀ ^ n).map (Complex.ofRealHom : ℝ →+* ℂ))
        (EuclideanSpace.single j (1 : ℂ))).ofLp) i = _
      rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      fin_cases j <;> simp
    have hnn : 0 ≤ (M₀ ^ n) i j := by
      have hbounds := norm_blockEntry_pow_le A B C D n
      fin_cases i <;> fin_cases j
      · exact (norm_nonneg _).trans hbounds.1
      · exact (norm_nonneg _).trans hbounds.2.1
      · exact (norm_nonneg _).trans hbounds.2.2.1
      · exact (norm_nonneg _).trans hbounds.2.2.2
    calc (M₀ ^ n) i j
        = ‖((M₀ ^ n) i j : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖(S ^ n) (EuclideanSpace.single j (1 : ℂ)) i‖ := by rw [hcoord]
      _ ≤ ‖(S ^ n) (EuclideanSpace.single j (1 : ℂ))‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖S ^ n‖ * ‖EuclideanSpace.single j (1 : ℂ)‖ := (S ^ n).le_opNorm _
      _ = ‖S ^ n‖ := by rw [hej, mul_one]
  have hnorm_le : ∀ n : ℕ, ‖T ^ n‖ ≤ 4 * ‖S ^ n‖ := by
    intro n
    have hbounds := norm_blockEntry_pow_le A B C D n
    calc ‖T ^ n‖
        ≤ ‖(T ^ n).blockEntry11‖ + ‖(T ^ n).blockEntry12‖ +
            ‖(T ^ n).blockEntry21‖ + ‖(T ^ n).blockEntry22‖ :=
          opNorm_le_sum_blockEntries (T ^ n)
      _ ≤ (M₀ ^ n) 0 0 + (M₀ ^ n) 0 1 + (M₀ ^ n) 1 0 + (M₀ ^ n) 1 1 := by
          linarith [hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2]
      _ ≤ ‖S ^ n‖ + ‖S ^ n‖ + ‖S ^ n‖ + ‖S ^ n‖ := by
          linarith [hentry n 0 0, hentry n 0 1, hentry n 1 0, hentry n 1 1]
      _ = 4 * ‖S ^ n‖ := by ring
  have hpow_le : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (‖T ^ n‖ ^ (1 / (n : ℝ))) ≤
        ENNReal.ofReal ((4 : ℝ) ^ (1 / (n : ℝ)) * (‖S ^ n‖ ^ (1 / (n : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply ENNReal.ofReal_le_ofReal
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hnorm_le n) (by positivity)
  have hlim_T : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖T ^ n‖ ^ (1 / (n : ℝ))))
      atTop (𝓝 (spectralRadius ℂ T)) :=
    spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T
  have hlim_4 : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hcont : ContinuousAt (fun x : ℝ ↦ (4 : ℝ) ^ x) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl (by norm_num))
    simpa only [Function.comp_def, Real.rpow_zero] using hcont.tendsto.comp h1
  have hlim_S : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal ((4 : ℝ) ^ (1 / (n : ℝ)) * (‖S ^ n‖ ^ (1 / (n : ℝ)))))
      atTop (𝓝 (spectralRadius ℂ S)) := by
    have hS := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S
    have h4e : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((4 : ℝ) ^ (1 / (n : ℝ))))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, ENNReal.ofReal_one] using
        (ENNReal.continuous_ofReal.tendsto 1).comp hlim_4
    have hmul := ENNReal.Tendsto.mul h4e (Or.inl one_ne_zero) hS (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at hmul
    refine hmul.congr' (Eventually.of_forall fun n ↦ ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
  exact le_of_tendsto_of_tendsto hlim_T hlim_S hpow_le

/-- Matrix version of Shebrawi's spectral radius inequality for `blockOp A B C D`. -/
theorem spectralRadius_blockOp_le_matrix (A B C D : H →L[ℂ] H) :
    spectralRadius ℂ (blockOp A B C D) ≤
      spectralRadius ℂ (mat2x2 (‖A‖ : ℂ) (‖B‖ : ℂ) (‖C‖ : ℂ) (‖D‖ : ℂ)) :=
  (spectralRadius_blockOp_le A B C D).trans_eq (spectralRadius_toEuclideanCLM_eq _)

/-- Real-valued form of Shebrawi's spectral radius inequality for `blockOp A B C D`. -/
theorem toReal_spectralRadius_blockOp_le (A B C D : H →L[ℂ] H) :
    (spectralRadius ℂ (blockOp A B C D)).toReal ≤
      (spectralRadius ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (mat2x2 (‖A‖ : ℂ) (‖B‖ : ℂ) (‖C‖ : ℂ) (‖D‖ : ℂ)))).toReal :=
  ENNReal.toReal_mono (spectralRadius_ne_top _) (spectralRadius_blockOp_le A B C D)

private lemma norm_selfAdjoint_blockOp_le (A₁₁ A₁₂ A₂₂ : H →L[ℂ] H)
    (h11 : IsSelfAdjoint A₁₁) (h22 : IsSelfAdjoint A₂₂) :
    ‖blockOp A₁₁ A₁₂ (A₁₂†) A₂₂‖ ≤
      (‖A₁₁‖ + ‖A₂₂‖ + √((‖A₁₁‖ - ‖A₂₂‖) ^ 2 + 4 * ‖A₁₂‖ ^ 2)) / 2 := by
  set R := blockOp A₁₁ A₁₂ (A₁₂†) A₂₂
  have hRsa : IsSelfAdjoint R :=
    isSelfAdjoint_blockOp_iff.mpr ⟨h11, h22, (adjoint_adjoint A₁₂).symm⟩
  set M := mat2x2 (‖A₁₁‖ : ℂ) (‖A₁₂‖ : ℂ) (‖A₁₂‖ : ℂ) (‖A₂₂‖ : ℂ)
  set S := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M
  have hM_sa : IsSelfAdjoint M := by
    rw [isSelfAdjoint_iff, Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose_apply]
  have hS_sa : IsSelfAdjoint S := by
    change star S = S
    rw [show S = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M from rfl, ← map_star, hM_sa.star_eq]
  have hadj_norm : ‖A₁₂†‖ = ‖A₁₂‖ := LinearIsometryEquiv.norm_map _ _
  have hsr := toReal_spectralRadius_blockOp_le A₁₁ A₁₂ (A₁₂†) A₂₂
  rw [hadj_norm] at hsr
  rw [hRsa.toReal_spectralRadius_complex_eq_norm, hS_sa.toReal_spectralRadius_complex_eq_norm,
    ← hS_sa.numericalRadius_eq_opNorm] at hsr
  have hw := numericalRadius_toEuclideanCLM_finTwo_complex_of_nonneg_mul
    (a := ‖A₁₁‖) (b := ‖A₁₂‖) (c := ‖A₁₂‖) (d := ‖A₂₂‖) (mul_self_nonneg ‖A₁₂‖)
  change S.numericalRadius =
    (|‖A₁₁‖ + ‖A₂₂‖| + √((‖A₁₁‖ - ‖A₂₂‖) ^ 2 + (‖A₁₂‖ + ‖A₁₂‖) ^ 2)) / 2 at hw
  rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    show (‖A₁₂‖ + ‖A₁₂‖) ^ 2 = 4 * ‖A₁₂‖ ^ 2 by ring] at hw
  exact hsr.trans_eq hw

/-- Norm bound for `2 × 2` block operators via Cartesian block norms:
`‖T‖ ≤ (‖(ℜ T)₁₁‖ + ‖(ℜ T)₂₂‖ + √((‖(ℜ T)₁₁‖ - ‖(ℜ T)₂₂‖) ^ 2 + 4 * ‖(ℜ T)₁₂‖ ^ 2)) / 2 +`
`(‖(ℑ T)₁₁‖ + ‖(ℑ T)₂₂‖ + √((‖(ℑ T)₁₁‖ - ‖(ℑ T)₂₂‖) ^ 2 + 4 * ‖(ℑ T)₁₂‖ ^ 2)) / 2`. -/
theorem norm_blockOp_le_cartesian_spectral_bound
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    ‖T‖ ≤
      (‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ +
        ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖ +
        √((‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ -
              ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖) ^ 2 +
            4 * ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12‖ ^ 2)) / 2 +
      (‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ +
        ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖ +
        √((‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ -
              ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖) ^ 2 +
            4 * ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12‖ ^ 2)) / 2 := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set J := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have hR_eq : blockOp R.blockEntry11 R.blockEntry12 (R.blockEntry12†) R.blockEntry22 = R := by
    have h21 : R.blockEntry21 = R.blockEntry12† := by
      rw [blockEntry12_realPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
    conv_rhs => rw [← blockOp_blockEntries R]
    rw [h21]
  have hJ_eq : blockOp J.blockEntry11 J.blockEntry12 (J.blockEntry12†) J.blockEntry22 = J := by
    have h21 : J.blockEntry21 = J.blockEntry12† := by
      rw [blockEntry12_imaginaryPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
    conv_rhs => rw [← blockOp_blockEntries J]
    rw [h21]
  have hR_le := norm_selfAdjoint_blockOp_le R.blockEntry11 R.blockEntry12 R.blockEntry22
    (isSelfAdjoint_blockEntry11_realPart T) (isSelfAdjoint_blockEntry22_realPart T)
  have hJ_le := norm_selfAdjoint_blockOp_le J.blockEntry11 J.blockEntry12 J.blockEntry22
    (isSelfAdjoint_blockEntry11_imaginaryPart T) (isSelfAdjoint_blockEntry22_imaginaryPart T)
  rw [hR_eq] at hR_le
  rw [hJ_eq] at hJ_le
  have htri : ‖T‖ ≤ ‖R‖ + ‖J‖ := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
    calc ‖R + Complex.I • J‖
        ≤ ‖R‖ + ‖Complex.I • J‖ := norm_add_le _ _
      _ = ‖R‖ + ‖J‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  exact htri.trans (add_le_add hR_le hJ_le)

/-! ### 3. Mirman's Inequality and Accretive-Dissipative Block Norm Bound -/

private lemma norm_apply_sq_le_opNorm_mul_re_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : 0 ≤ A) (x : E) :
    ‖A x‖ ^ 2 ≤ ‖A‖ * RCLike.re ⟪x, A x⟫_ℂ := by
  let S : E →L[ℂ] E := CFC.sqrt A
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg A).isSelfAdjoint
  have hSsq : S ∘L S = A := CFC.sqrt_mul_sqrt_self A hA
  have hS_norm_sq : ‖S‖ ^ 2 = ‖A‖ := by
    rw [sq, ← norm_adjoint_comp_self S, hSsa.adjoint_eq, hSsq]
  have hSx_sq : ‖S x‖ ^ 2 = RCLike.re ⟪x, A x⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hSsa.isSymmetric.apply_clm (S x) x,
      ← comp_apply (f := S), hSsq, inner_re_symm]
  calc ‖A x‖ ^ 2
      = ‖S (S x)‖ ^ 2 := by rw [← comp_apply (f := S), hSsq]
    _ ≤ (‖S‖ * ‖S x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
    _ = ‖S‖ ^ 2 * ‖S x‖ ^ 2 := mul_pow _ _ _
    _ = ‖A‖ * RCLike.re ⟪x, A x⟫_ℂ := by rw [hS_norm_sq, hSx_sq]

private lemma norm_sq_add_I_smul_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (P Q : E →L[ℂ] E) (x : E) :
    ‖(P + Complex.I • Q) x‖ ^ 2 =
      ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 - 2 * (⟪P x, Q x⟫_ℂ).im := by
  rw [add_apply, smul_apply, norm_add_sq (𝕜 := ℂ) (P x) (Complex.I • Q x),
    norm_smul, Complex.norm_I, one_mul, inner_smul_right, RCLike.re_to_complex,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

private lemma norm_sq_sub_I_smul_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (P Q : E →L[ℂ] E) (x : E) :
    ‖(P - Complex.I • Q) x‖ ^ 2 =
      ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 + 2 * (⟪P x, Q x⟫_ℂ).im := by
  rw [sub_apply, smul_apply, norm_sub_sq (𝕜 := ℂ) (P x) (Complex.I • Q x),
    norm_smul, Complex.norm_I, one_mul, inner_smul_right, RCLike.re_to_complex,
    Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
  ring

/-- **Mirman's inequality**: if `X` is accretive-dissipative, then
`‖X‖ ^ 2 ≤ ‖ℜ X‖ ^ 2 + ‖ℑ X‖ ^ 2`. -/
theorem norm_sq_le_norm_realPart_sq_add_norm_imaginaryPart_sq
    {X : H →L[ℂ] H} (hX : IsAccretiveDissipative X) :
    ‖X‖ ^ 2 ≤ ‖(ℜ X : H →L[ℂ] H)‖ ^ 2 + ‖(ℑ X : H →L[ℂ] H)‖ ^ 2 := by
  set A := (ℜ X : H →L[ℂ] H)
  set B := (ℑ X : H →L[ℂ] H)
  set α : ℝ := ‖A‖
  set β : ℝ := ‖B‖
  have hApos : 0 ≤ A := hX.realPart_nonneg
  have hBpos : 0 ≤ B := hX.imaginaryPart_nonneg
  have hAsa : IsSelfAdjoint A := (ℜ X).2
  have hBsa : IsSelfAdjoint B := (ℑ X).2
  let P' : H →L[ℂ] H := (α : ℂ) • 1 - A
  let Q' : H →L[ℂ] H := (β : ℂ) • 1 - B
  let W : H →L[ℂ] H := P' - Complex.I • Q'
  have hbound : ∀ x : H, ‖X x‖ ≤ √(α ^ 2 + β ^ 2) * ‖x‖ := by
    intro x
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg α) (sq_nonneg β))]
    have hX_sq : ‖X x‖ ^ 2 = ‖A x‖ ^ 2 + ‖B x‖ ^ 2 - 2 * (⟪A x, B x⟫_ℂ).im := by
      rw [← realPart_add_I_smul_imaginaryPart X]
      exact norm_sq_add_I_smul_of_isSelfAdjoint A B x
    have hW_sq : ‖W x‖ ^ 2 = ‖P' x‖ ^ 2 + ‖Q' x‖ ^ 2 + 2 * (⟪P' x, Q' x⟫_ℂ).im :=
      norm_sq_sub_I_smul_of_isSelfAdjoint P' Q' x
    have him_AB : (⟪P' x, Q' x⟫_ℂ).im = (⟪A x, B x⟫_ℂ).im := by
      have himA : (⟪A x, x⟫_ℂ).im = 0 := by
        have h := hAsa.isSymmetric.apply_clm x x
        have hc := congrArg Complex.im (inner_conj_symm (A x) x)
        rw [Complex.conj_im] at hc
        have hi := congrArg Complex.im h
        linarith
      have himB : (⟪x, B x⟫_ℂ).im = 0 := by
        have h := hBsa.isSymmetric.apply_clm x x
        have hc := congrArg Complex.im (inner_conj_symm x (B x))
        rw [Complex.conj_im] at hc
        have hi := congrArg Complex.im h
        linarith
      have himA_re : (⟪(α : ℂ) • x - A x, x⟫_ℂ).im = 0 := by
        rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, himA, sub_zero]
      have himB_re : (⟪x, (β : ℂ) • x - B x⟫_ℂ).im = 0 := by
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, add_zero, himB, sub_zero]
      have hxB_real : ⟪x, (β : ℂ) • x - B x⟫_ℂ = ((⟪x, (β : ℂ) • x - B x⟫_ℂ).re : ℂ) :=
        Complex.ext rfl himB_re
      have hAx_real : ⟪A x, x⟫_ℂ = ((⟪A x, x⟫_ℂ).re : ℂ) :=
        Complex.ext rfl himA
      change (⟪(α : ℂ) • x - A x, (β : ℂ) • x - B x⟫_ℂ).im = (⟪A x, B x⟫_ℂ).im
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hxB_real,
        inner_sub_right (A x), inner_smul_right (A x) x (β : ℂ), hAx_real]
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, mul_zero, add_zero]
      ring
    have hP'_sq : ‖P' x‖ ^ 2 = α ^ 2 * ‖x‖ ^ 2 - 2 * α * RCLike.re ⟪x, A x⟫_ℂ + ‖A x‖ ^ 2 := by
      rw [show P' x = (α : ℂ) • x - A x by simp [P'], norm_sub_sq (𝕜 := ℂ), norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg A), mul_pow, inner_smul_left,
        Complex.conj_ofReal]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      have hsym : (⟪x, A x⟫_ℂ).re = (⟪A x, x⟫_ℂ).re := by
        simpa only [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) x (A x)
      rw [hsym]
      dsimp only [α]
      ring
    have hQ'_sq : ‖Q' x‖ ^ 2 = β ^ 2 * ‖x‖ ^ 2 - 2 * β * RCLike.re ⟪x, B x⟫_ℂ + ‖B x‖ ^ 2 := by
      rw [show Q' x = (β : ℂ) • x - B x by simp [Q'], norm_sub_sq (𝕜 := ℂ), norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (norm_nonneg B), mul_pow, inner_smul_left,
        Complex.conj_ofReal]
      simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
      have hsym : (⟪x, B x⟫_ℂ).re = (⟪B x, x⟫_ℂ).re := by
        simpa only [RCLike.re_to_complex] using inner_re_symm (𝕜 := ℂ) x (B x)
      rw [hsym]
      dsimp only [β]
      ring
    have hA_le := norm_apply_sq_le_opNorm_mul_re_inner hApos x
    have hB_le := norm_apply_sq_le_opNorm_mul_re_inner hBpos x
    nlinarith [sq_nonneg ‖W x‖, hX_sq, hW_sq, him_AB, hP'_sq, hQ'_sq, hA_le, hB_le]
  have hnorm_le : ‖X‖ ≤ √(α ^ 2 + β ^ 2) :=
    opNorm_le_bound X (Real.sqrt_nonneg _) hbound
  calc ‖X‖ ^ 2
      ≤ (√(α ^ 2 + β ^ 2)) ^ 2 := pow_le_pow_left₀ (norm_nonneg X) hnorm_le 2
    _ = α ^ 2 + β ^ 2 := Real.sq_sqrt (add_nonneg (sq_nonneg α) (sq_nonneg β))

/-- Operator norm bound for accretive-dissipative `2 × 2` block operators:
`‖T‖ ≤ √((‖(ℜ T)₁₁‖ + ‖(ℜ T)₂₂‖) ^ 2 + (‖(ℑ T)₁₁‖ + ‖(ℑ T)₂₂‖) ^ 2)`. -/
theorem norm_blockOp_le_sqrt_sum_sq_of_isAccretiveDissipative
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsAccretiveDissipative T) :
    ‖T‖ ≤
      √((‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ +
            ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖) ^ 2 +
          (‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ +
            ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖) ^ 2) := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set J := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have hR_eq : blockOp R.blockEntry11 R.blockEntry12 (R.blockEntry12†) R.blockEntry22 = R := by
    have h21 : R.blockEntry21 = R.blockEntry12† := by
      rw [blockEntry12_realPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
    conv_rhs => rw [← blockOp_blockEntries R]
    rw [h21]
  have hJ_eq : blockOp J.blockEntry11 J.blockEntry12 (J.blockEntry12†) J.blockEntry22 = J := by
    have h21 : J.blockEntry21 = J.blockEntry12† := by
      rw [blockEntry12_imaginaryPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
    conv_rhs => rw [← blockOp_blockEntries J]
    rw [h21]
  have hR_nonneg : 0 ≤ blockOp R.blockEntry11 R.blockEntry12 (R.blockEntry12†) R.blockEntry22 := by
    rw [hR_eq]
    exact hT.realPart_nonneg
  have hJ_nonneg : 0 ≤ blockOp J.blockEntry11 J.blockEntry12 (J.blockEntry12†) J.blockEntry22 := by
    rw [hJ_eq]
    exact hT.imaginaryPart_nonneg
  have hR_le : ‖R‖ ≤ ‖R.blockEntry11‖ + ‖R.blockEntry22‖ := by
    conv_lhs => rw [← hR_eq]
    exact norm_blockOp_le_norm_add_norm_of_nonneg hR_nonneg
  have hJ_le : ‖J‖ ≤ ‖J.blockEntry11‖ + ‖J.blockEntry22‖ := by
    conv_lhs => rw [← hJ_eq]
    exact norm_blockOp_le_norm_add_norm_of_nonneg hJ_nonneg
  have hmir := norm_sq_le_norm_realPart_sq_add_norm_imaginaryPart_sq hT
  have hsq : ‖T‖ ^ 2 ≤
      (‖R.blockEntry11‖ + ‖R.blockEntry22‖) ^ 2 +
        (‖J.blockEntry11‖ + ‖J.blockEntry22‖) ^ 2 := by
    have hR2 : ‖R‖ ^ 2 ≤ (‖R.blockEntry11‖ + ‖R.blockEntry22‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg R) hR_le 2
    have hJ2 : ‖J‖ ^ 2 ≤ (‖J.blockEntry11‖ + ‖J.blockEntry22‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg J) hJ_le 2
    exact hmir.trans (add_le_add hR2 hJ2)
  exact Real.le_sqrt_of_sq_le hsq

end Papers.arxiv_2206_12966
