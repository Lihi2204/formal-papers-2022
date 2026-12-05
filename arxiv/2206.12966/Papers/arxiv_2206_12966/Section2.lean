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

public import Papers.arxiv_2206_12966.Preliminaries
public import TauCeti.Analysis.InnerProductSpace.Modulus

import PaperLib.Analysis.InnerProductSpace.BlockPositivity

/-!
# Bounds for the Numerical Radius of Operator Matrices

Formalization of Section 2 (Bounds for the numerical radius) of Fuad Kittaneh, Hamid Reza Moradi,
and Mohammad Sababheh, *"Norm and numerical radius inequalities for operator matrices"*
(`arXiv:2206.12966`), proved under standard Lean axioms.

## Main declarations

* `norm_blockEntry12_realPart_le_numericalRadius`,
  `norm_blockEntry12_imaginaryPart_le_numericalRadius`: off-diagonal block real/imaginary part
  bounds `‖(ℜ T)₁₂‖ ≤ w(T)` and `‖(ℑ T)₁₂‖ ≤ w(T)`.
* `half_norm_sq_add_adjoint_sq_le_numericalRadius_sq`: general block numerical radius lower
  bound `(1 / 4) * ‖|T₁₂| ^ 2 + |T₂₁†| ^ 2‖ ≤ w(T) ^ 2` with sharpness witness
  `exists_sharpness_half_norm_sq_add_adjoint_sq`.
* `norm_offDiag_le_half_norm_blockOp_of_nonneg`: Tao's inequality `2 * ‖A₁₂‖ ≤ ‖A‖` for positive
  `2 × 2` block operators.
* `norm_sq_add_adjoint_sq_le_numericalRadius_sq_of_isAccretiveDissipative`: sharpened bound
  `‖|T₁₂| ^ 2 + |T₂₁†| ^ 2‖ ≤ w(T) ^ 2` for accretive-dissipative `T` with sharpness witness
  `exists_sharpness_accretiveDissipative_norm_sq_add_adjoint_sq`.
* `norm_blockOp_le_norm_add_norm_of_nonneg`: Bourin–Lee bound `‖A‖ ≤ ‖A₁₁‖ + ‖A₂₂‖` for
  positive `2 × 2` block operators.
* `numericalRadius_blockEntry12_le_half_norm_sum`,
  `numericalRadius_blockEntry12_le_sqrt_norm_mul`, `exists_sharpness_numericalRadius_blockEntry12`:
  upper bounds on `w(T₁₂)` for accretive-dissipative `T` and sharpness witness.
* `max_block_norm_le_numericalRadius`, `exists_sharpness_max_block_norm_le_numericalRadius`:
  sharp lower bound on `w(T)` in terms of `‖Aᵢⱼ‖` and `‖Bᵢⱼ‖`.
* `two_mul_max_norm_offDiag_le_numericalRadius_of_isAccretiveDissipative`:
  corollary `2 * max ‖A₁₂‖ ‖B₁₂‖ ≤ w(T)` for accretive-dissipative `T`.

## Source correspondence

Cites `main.tex` (Section 2):
* Lemma `\ref{04}`: `norm_blockEntry12_realPart_le_numericalRadius`,
  `norm_blockEntry12_imaginaryPart_le_numericalRadius`.
* Theorem `\ref{06}`: `half_norm_sq_add_adjoint_sq_le_numericalRadius_sq`,
  `exists_sharpness_half_norm_sq_add_adjoint_sq`.
* Equation `\eqref{8}`: `norm_offDiag_le_half_norm_blockOp_of_nonneg`.
* Theorem `\ref{08}`: `norm_sq_add_adjoint_sq_le_numericalRadius_sq_of_isAccretiveDissipative`,
  `exists_sharpness_accretiveDissipative_norm_sq_add_adjoint_sq`.
* Equation `\eqref{09}`: `norm_blockOp_le_norm_add_norm_of_nonneg`.
* Theorem (lines 259--269, `\eqref{6}` & `\eqref{7}`):
  `numericalRadius_blockEntry12_le_half_norm_sum`,
  `numericalRadius_blockEntry12_le_sqrt_norm_mul`,
  `exists_sharpness_numericalRadius_blockEntry12`.
* Theorem (lines 310--318): `max_block_norm_le_numericalRadius`,
  `exists_sharpness_max_block_norm_le_numericalRadius`.
* Corollary (lines 362--365):
  `two_mul_max_norm_offDiag_le_numericalRadius_of_isAccretiveDissipative`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap
open scoped ComplexConjugate ComplexStarModule InnerProduct InnerProductSpace

namespace Papers.arxiv_2206_12966

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### 1. Off-Diagonal Cartesian Bounds and General Block Numerical Radius Inequality -/

/-- For any bounded block operator `T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)`,
`‖(ℜ T).blockEntry12‖ ≤ T.numericalRadius`. -/
theorem norm_blockEntry12_realPart_le_numericalRadius
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12‖ ≤ T.numericalRadius := by
  let R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  let A₁₁ := R.blockEntry11
  let A₁₂ := R.blockEntry12
  let A₂₂ := R.blockEntry22
  have hRsa : IsSelfAdjoint R := (ℜ T).2
  have hR_eq : R = blockOp A₁₁ A₁₂ (A₁₂†) A₂₂ := by
    have h21 : R.blockEntry21 = A₁₂† := by
      dsimp only [A₁₂]
      rw [blockEntry12_realPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
    conv_lhs => rw [← blockOp_blockEntries R]
    rw [h21]
  have hoff_eq : ‖A₁₂‖ = (blockOp 0 A₁₂ (A₁₂†) 0).numericalRadius := by
    have hoff_sa : IsSelfAdjoint (blockOp 0 A₁₂ (A₁₂†) 0) :=
      isSelfAdjoint_blockOp_iff.mpr
        ⟨IsSelfAdjoint.zero _, IsSelfAdjoint.zero _, (adjoint_adjoint A₁₂).symm⟩
    rw [hoff_sa.numericalRadius_eq_opNorm]
    refine le_antisymm ?_ ?_
    · exact (congrArg norm (blockEntry12_blockOp 0 A₁₂ (A₁₂†) 0)).symm.trans_le
        (ContinuousLinearMap.opNorm_blockEntry12_le (blockOp 0 A₁₂ (A₁₂†) 0))
    · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have hbl : blockOp 0 A₁₂ (A₁₂†) 0 x = WithLp.toLp 2 (A₁₂ x.snd, (A₁₂†) x.fst) := by
        refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;> simp [blockOp_apply]
      rw [hbl, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
      change ‖A₁₂ x.snd‖ ^ 2 + ‖(A₁₂†) x.fst‖ ^ 2 ≤ ‖A₁₂‖ ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
      have h1 : ‖A₁₂ x.snd‖ ^ 2 ≤ ‖A₁₂‖ ^ 2 * ‖x.snd‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (A₁₂.le_opNorm x.snd) 2).trans_eq (mul_pow _ _ _)
      have h2 : ‖(A₁₂†) x.fst‖ ^ 2 ≤ ‖A₁₂‖ ^ 2 * ‖x.fst‖ ^ 2 := by
        have hadj := (A₁₂†).le_opNorm x.fst
        rw [LinearIsometryEquiv.norm_map] at hadj
        exact (pow_le_pow_left₀ (norm_nonneg _) hadj 2).trans_eq (mul_pow _ _ _)
      nlinarith [h1, h2]
  calc ‖A₁₂‖
      = (blockOp 0 A₁₂ (A₁₂†) 0).numericalRadius := hoff_eq
    _ ≤ (blockOp A₁₁ A₁₂ (A₁₂†) A₂₂).numericalRadius :=
        numericalRadius_blockOp_offDiag_le A₁₁ A₁₂ (A₁₂†) A₂₂
    _ = R.numericalRadius := by rw [← hR_eq]
    _ = ‖R‖ := hRsa.numericalRadius_eq_opNorm
    _ ≤ T.numericalRadius := norm_realPart_le_numericalRadius T

/-- For any bounded block operator `T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)`,
`‖(ℑ T).blockEntry12‖ ≤ T.numericalRadius`. -/
theorem norm_blockEntry12_imaginaryPart_le_numericalRadius
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12‖ ≤ T.numericalRadius := by
  have him : (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) =
      (ℜ ((-Complex.I) • T) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
    rw [show ((-Complex.I) • T) = -(Complex.I • T) by rw [neg_smul], map_neg, realPart_I_smul,
      neg_neg]
  have h1 := norm_blockEntry12_realPart_le_numericalRadius ((-Complex.I) • T)
  rw [← him, numericalRadius_smul, norm_neg, Complex.norm_I, one_mul] at h1
  exact h1

private lemma abs_sq_eq_adjoint_comp (X : H →L[ℂ] H) :
    X.modulus ^ 2 = X† ∘L X := by
  rw [sq, ContinuousLinearMap.mul_def, modulus_comp_modulus]

private lemma norm_blockEntry12_realPart_sq_add_imaginaryPart_sq
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ =
      2 * ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12.modulus ^ 2 +
        (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12.modulus ^ 2‖ := by
  set A₁₂ :=
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
  set B₁₂ :=
    (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
  have h12 : T.blockEntry12 = A₁₂ + Complex.I • B₁₂ :=
    blockEntry12_eq_realPart_add_I_imaginaryPart T
  have h21 : (T.blockEntry21)† = A₁₂ - Complex.I • B₁₂ :=
    adjoint_blockEntry21_eq_realPart_sub_I_imaginaryPart T
  have h12_adj : (A₁₂ + Complex.I • B₁₂)† = A₁₂† - Complex.I • B₁₂† := by
    rw [map_add, map_smulₛₗ, Complex.conj_I, neg_smul, ← sub_eq_add_neg]
  have h21_adj : (A₁₂ - Complex.I • B₁₂)† = A₁₂† + Complex.I • B₁₂† := by
    rw [sub_eq_add_neg, map_add, map_neg, map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
  have hsum : T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2 =
      (2 : ℝ) • (A₁₂.modulus ^ 2 + B₁₂.modulus ^ 2) := by
    rw [abs_sq_eq_adjoint_comp, abs_sq_eq_adjoint_comp, abs_sq_eq_adjoint_comp,
      abs_sq_eq_adjoint_comp, h12, h21, h12_adj, h21_adj]
    ext x
    simp only [comp_apply, add_apply, sub_apply, smul_apply, map_add, map_sub, map_smul]
    change (A₁₂†) (A₁₂ x) - Complex.I • (B₁₂†) (A₁₂ x) +
        Complex.I • ((A₁₂†) (B₁₂ x) - Complex.I • (B₁₂†) (B₁₂ x)) +
      ((A₁₂†) (A₁₂ x) + Complex.I • (B₁₂†) (A₁₂ x) -
        Complex.I • ((A₁₂†) (B₁₂ x) + Complex.I • (B₁₂†) (B₁₂ x))) =
      ((2 : ℝ) : ℂ) • ((A₁₂†) (A₁₂ x) + (B₁₂†) (B₁₂ x))
    rw [smul_sub, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add,
      show ((2 : ℝ) : ℂ) = 2 by norm_num, two_smul]
    abel
  rw [hsum, norm_smul, Real.norm_ofNat]

/-- General `2 × 2` block numerical radius lower bound:
`(1 / 4) * ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ ≤
T.numericalRadius ^ 2`. -/
theorem half_norm_sq_add_adjoint_sq_le_numericalRadius_sq
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    (1 / 4 : ℝ) * ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ ≤
      T.numericalRadius ^ 2 := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set I := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set A₁₂ := R.blockEntry12
  set B₁₂ := I.blockEntry12
  have hR_norm : ‖A₁₂‖ ≤ R.numericalRadius := by
    have h := norm_blockEntry12_realPart_le_numericalRadius R
    simpa [R, A₁₂, selfAdjoint.realPart_coe] using h
  have hI_norm : ‖B₁₂‖ ≤ I.numericalRadius := by
    have h := norm_blockEntry12_realPart_le_numericalRadius I
    simpa [I, B₁₂, selfAdjoint.realPart_coe] using h
  have hR_le_w : R.numericalRadius ≤ T.numericalRadius := by
    rw [(ℜ T).2.numericalRadius_eq_opNorm]
    exact norm_realPart_le_numericalRadius T
  have hI_le_w : I.numericalRadius ≤ T.numericalRadius := by
    rw [(ℑ T).2.numericalRadius_eq_opNorm]
    exact norm_imaginaryPart_le_numericalRadius T
  have hA_sq : ‖A₁₂.modulus ^ 2‖ ≤ T.numericalRadius ^ 2 := by
    rw [abs_sq_eq_adjoint_comp, norm_adjoint_comp_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR_norm.trans hR_le_w) 2
  have hB_sq : ‖B₁₂.modulus ^ 2‖ ≤ T.numericalRadius ^ 2 := by
    rw [abs_sq_eq_adjoint_comp, norm_adjoint_comp_self, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (hI_norm.trans hI_le_w) 2
  rw [norm_blockEntry12_realPart_sq_add_imaginaryPart_sq T]
  calc (1 / 4 : ℝ) * (2 * ‖A₁₂.modulus ^ 2 + B₁₂.modulus ^ 2‖)
      = (1 / 2 : ℝ) * ‖A₁₂.modulus ^ 2 + B₁₂.modulus ^ 2‖ := by ring
    _ ≤ (1 / 2 : ℝ) * (‖A₁₂.modulus ^ 2‖ + ‖B₁₂.modulus ^ 2‖) := by
        gcongr; exact norm_add_le _ _
    _ ≤ (1 / 2 : ℝ) * (T.numericalRadius ^ 2 + T.numericalRadius ^ 2) := by
        gcongr
    _ = T.numericalRadius ^ 2 := by ring

/-- Sharpness witness for `half_norm_sq_add_adjoint_sq_le_numericalRadius_sq`:
the `2 × 2` nilpotent block operator `blockOp 0 1 0 0` on `WithLp 2 (ℂ × ℂ)` attains equality
`(1 / 4) * ‖1 ^ 2 + 0‖ = (1 / 2) ^ 2`. -/
theorem exists_sharpness_half_norm_sq_add_adjoint_sq :
    ∃ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      T ≠ 0 ∧
      (1 / 4 : ℝ) * ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ =
        T.numericalRadius ^ 2 := by
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    blockOp (0 : ℂ →L[ℂ] ℂ) 1 0 0
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 (0, 1)))
    simp [T, blockOp_apply] at h1
  have h12 : T.blockEntry12 = 1 := by ext; simp [T]
  have h21 : T.blockEntry21 = 0 := by ext; simp [T]
  have hnorm_lhs : ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ = 1 := by
    rw [h12, h21, map_zero, abs_sq_eq_adjoint_comp, abs_sq_eq_adjoint_comp, adjoint_one,
      map_zero, comp_zero, add_zero, one_def, id_comp, ContinuousLinearMap.norm_id]
  have hw_le : T.numericalRadius ≤ (1 / 2 : ℝ) := by
    rw [numericalRadius_le_iff (by norm_num)]
    intro x hx
    have hxsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
    have hinner : ⟪x, T x⟫_ℂ = starRingEnd ℂ x.fst * x.snd := by
      rw [inner_blockOp_apply]
      simp [RCLike.inner_apply, mul_comm]
    rw [hinner, norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖x.fst‖ - ‖x.snd‖), hxsq]
  have hge : (1 / 2 : ℝ) ≤ T.numericalRadius := by
    let c : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
    let x : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (c, c)
    have hc_norm : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
        inv_pow, Real.sq_sqrt zero_le_two]
      norm_num
    have hx_norm : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [x, hc_norm]
      norm_num
    have hinner : ⟪x, T x⟫_ℂ = (1 / 2 : ℝ) := by
      rw [inner_blockOp_apply]
      simp only [x, WithLp.toLp_fst, WithLp.toLp_snd, zero_apply, one_apply_eq_self,
        RCLike.inner_apply]
      rw [zero_mul, zero_add, add_zero, add_zero, Complex.mul_conj', ← Complex.ofReal_pow,
        hc_norm]
    have hq := T.norm_inner_apply_self_le_numericalRadius x
    rw [hinner, hx_norm, one_pow, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)] at hq
    exact hq
  have hw : T.numericalRadius = 1 / 2 := le_antisymm hw_le hge
  refine ⟨T, hT_ne, ?_⟩
  rw [hnorm_lhs, hw]
  norm_num

/-! ### 2. Accretive-Dissipative Block Bounds and Positive Block Norm Inequalities -/

/-- Tao's inequality for positive `2 × 2` block operators: if `0 ≤ blockOp A₁₁ A₁₂ (A₁₂†) A₂₂`,
then `2 * ‖A₁₂‖ ≤ ‖blockOp A₁₁ A₁₂ (A₁₂†) A₂₂‖`. -/
theorem norm_offDiag_le_half_norm_blockOp_of_nonneg {A₁₁ A₁₂ A₂₂ : H →L[ℂ] H}
    (h : 0 ≤ blockOp A₁₁ A₁₂ (A₁₂†) A₂₂) :
    2 * ‖A₁₂‖ ≤ ‖blockOp A₁₁ A₁₂ (A₁₂†) A₂₂‖ := by
  set M := blockOp A₁₁ A₁₂ (A₁₂†) A₂₂
  have hpos := nonneg_iff_isPositive.mp h
  have hbound : ‖A₁₂‖ ≤ (1 / 2 : ℝ) * ‖M‖ := by
    refine opNorm_le_bound A₁₂ (by positivity) fun y ↦ ?_
    by_cases hy0 : y = 0
    · simp [hy0]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    let u : H := ((‖y‖⁻¹ : ℝ) : ℂ) • y
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),
        inv_mul_cancel₀ hy_pos.ne']
    by_cases hAu0 : A₁₂ u = 0
    · have hAy0 : A₁₂ y = 0 := by
        rw [show y = (‖y‖ : ℂ) • u by
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_pos.ne',
            Complex.ofReal_one, one_smul], map_smul, hAu0, smul_zero]
      rw [hAy0, norm_zero]
      positivity
    have hAu_pos : 0 < ‖A₁₂ u‖ := norm_pos_iff.mpr hAu0
    let x : H := ((‖A₁₂ u‖⁻¹ : ℝ) : ℂ) • (A₁₂ u)
    have hx_norm : ‖x‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ hAu_pos.ne']
    have hinner_xu : ⟪x, A₁₂ u⟫_ℂ = (‖A₁₂ u‖ : ℂ) := by
      rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, sq,
        RCLike.ofReal_eq_complex_ofReal]
      push_cast
      rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hAu_pos.ne'), one_mul]
    have hneg_nn : 0 ≤ RCLike.re ⟪WithLp.toLp 2 (x, -u), M (WithLp.toLp 2 (x, -u))⟫_ℂ :=
      hpos.re_inner_nonneg_right (WithLp.toLp 2 (x, -u))
    have hpos_le : RCLike.re ⟪WithLp.toLp 2 (x, u), M (WithLp.toLp 2 (x, u))⟫_ℂ ≤ 2 * ‖M‖ := by
      have hn : ‖WithLp.toLp 2 (x, u)‖ ^ 2 = 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, hx_norm, hu_norm]
        norm_num
      have hre := (RCLike.re_le_norm (K := ℂ) _).trans
        (norm_inner_le_norm (WithLp.toLp 2 (x, u)) (M (WithLp.toLp 2 (x, u))))
      calc RCLike.re ⟪WithLp.toLp 2 (x, u), M (WithLp.toLp 2 (x, u))⟫_ℂ
          ≤ ‖WithLp.toLp 2 (x, u)‖ * ‖M (WithLp.toLp 2 (x, u))‖ := hre
        _ ≤ ‖WithLp.toLp 2 (x, u)‖ * (‖M‖ * ‖WithLp.toLp 2 (x, u)‖) :=
            mul_le_mul_of_nonneg_left (M.le_opNorm (WithLp.toLp 2 (x, u)))
              (norm_nonneg (WithLp.toLp 2 (x, u)))
        _ = ‖M‖ * ‖WithLp.toLp 2 (x, u)‖ ^ 2 := by ring
        _ = 2 * ‖M‖ := by rw [hn]; ring
    have hdiff : RCLike.re ⟪WithLp.toLp 2 (x, u), M (WithLp.toLp 2 (x, u))⟫_ℂ -
        RCLike.re ⟪WithLp.toLp 2 (x, -u), M (WithLp.toLp 2 (x, -u))⟫_ℂ = 4 * ‖A₁₂ u‖ := by
      rw [inner_blockOp_apply, inner_blockOp_apply]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_neg_left, inner_neg_right, map_neg,
        neg_neg, map_add, adjoint_inner_right]
      have h21 : RCLike.re ⟪x, A₁₂ u⟫_ℂ = ‖A₁₂ u‖ := by
        rw [hinner_xu, RCLike.re_to_complex, Complex.ofReal_re]
      have h12 : RCLike.re ⟪A₁₂ u, x⟫_ℂ = ‖A₁₂ u‖ := by
        rw [inner_re_symm, h21]
      rw [h12, h21]
      ring
    have hAu_le : ‖A₁₂ u‖ ≤ (1 / 2 : ℝ) * ‖M‖ := by linarith
    calc ‖A₁₂ y‖
        = ‖y‖ * ‖A₁₂ u‖ := by
          have hy_eq : y = (‖y‖ : ℂ) • u := by
            rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hy_pos.ne',
              Complex.ofReal_one, one_smul]
          conv_lhs => rw [hy_eq]
          rw [map_smul, norm_smul, Complex.norm_real, norm_norm]
      _ ≤ ‖y‖ * ((1 / 2 : ℝ) * ‖M‖) := mul_le_mul_of_nonneg_left hAu_le (norm_nonneg y)
      _ = (1 / 2 : ℝ) * ‖M‖ * ‖y‖ := by ring
  linarith

private lemma blockOp_realPart_eq (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    blockOp (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
      ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 =
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
  let R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have h21 : R.blockEntry21 = R.blockEntry12† := by
    rw [blockEntry12_realPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
  change blockOp R.blockEntry11 R.blockEntry12 (R.blockEntry12†) R.blockEntry22 = R
  conv_rhs => rw [← blockOp_blockEntries R]
  rw [h21]

private lemma blockOp_imaginaryPart_eq (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    blockOp (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
      ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 =
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
  let I := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have h21 : I.blockEntry21 = I.blockEntry12† := by
    rw [blockEntry12_imaginaryPart_eq_adjoint_blockEntry21 T, adjoint_adjoint]
  change blockOp I.blockEntry11 I.blockEntry12 (I.blockEntry12†) I.blockEntry22 = I
  conv_rhs => rw [← blockOp_blockEntries I]
  rw [h21]

private lemma nonneg_blockOp_realPart {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsAccretiveDissipative T) :
    0 ≤ blockOp (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
      ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 := by
  rw [blockOp_realPart_eq T]
  exact hT.1

private lemma nonneg_blockOp_imaginaryPart {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hT : IsAccretiveDissipative T) :
    0 ≤ blockOp (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12
      ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 := by
  rw [blockOp_imaginaryPart_eq T]
  exact hT.2

/-- Sharpened `2 × 2` block numerical radius bound for accretive-dissipative operators:
if `IsAccretiveDissipative T`, then
`‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ ≤ T.numericalRadius ^ 2`. -/
theorem norm_sq_add_adjoint_sq_le_numericalRadius_sq_of_isAccretiveDissipative
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsAccretiveDissipative T) :
    ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ ≤
      T.numericalRadius ^ 2 := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set I := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set A₁₂ := R.blockEntry12
  set B₁₂ := I.blockEntry12
  have hA12 : 2 * ‖A₁₂‖ ≤ T.numericalRadius := by
    calc 2 * ‖A₁₂‖
        ≤ ‖blockOp R.blockEntry11 R.blockEntry12 (R.blockEntry12†) R.blockEntry22‖ :=
          norm_offDiag_le_half_norm_blockOp_of_nonneg (nonneg_blockOp_realPart hT)
      _ = ‖R‖ := by rw [blockOp_realPart_eq T]
      _ ≤ T.numericalRadius := norm_realPart_le_numericalRadius T
  have hB12 : 2 * ‖B₁₂‖ ≤ T.numericalRadius := by
    calc 2 * ‖B₁₂‖
        ≤ ‖blockOp I.blockEntry11 I.blockEntry12 (I.blockEntry12†) I.blockEntry22‖ :=
          norm_offDiag_le_half_norm_blockOp_of_nonneg (nonneg_blockOp_imaginaryPart hT)
      _ = ‖I‖ := by rw [blockOp_imaginaryPart_eq T]
      _ ≤ T.numericalRadius := norm_imaginaryPart_le_numericalRadius T
  have hA_sq : 4 * ‖A₁₂.modulus ^ 2‖ ≤ T.numericalRadius ^ 2 := by
    rw [abs_sq_eq_adjoint_comp, norm_adjoint_comp_self, ← sq]
    nlinarith [norm_nonneg A₁₂, T.numericalRadius_nonneg]
  have hB_sq : 4 * ‖B₁₂.modulus ^ 2‖ ≤ T.numericalRadius ^ 2 := by
    rw [abs_sq_eq_adjoint_comp, norm_adjoint_comp_self, ← sq]
    nlinarith [norm_nonneg B₁₂, T.numericalRadius_nonneg]
  rw [norm_blockEntry12_realPart_sq_add_imaginaryPart_sq T]
  have htri : ‖A₁₂.modulus ^ 2 + B₁₂.modulus ^ 2‖ ≤ ‖A₁₂.modulus ^ 2‖ + ‖B₁₂.modulus ^ 2‖ :=
    norm_add_le _ _
  linarith

/-- Sharpness witness for `norm_sq_add_adjoint_sq_le_numericalRadius_sq_of_isAccretiveDissipative`:
the `2 × 2` accretive-dissipative block operator `blockOp a b b a` with `a = 1 + I` and `b = 1 - I`
on `WithLp 2 (ℂ × ℂ)` attains equality `‖|b| ^ 2 + |b†| ^ 2‖ = 4 = w(T) ^ 2`. -/
theorem exists_sharpness_accretiveDissipative_norm_sq_add_adjoint_sq :
    ∃ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      T ≠ 0 ∧ IsAccretiveDissipative T ∧
      ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ =
        T.numericalRadius ^ 2 := by
  let a : ℂ →L[ℂ] ℂ := (1 + Complex.I) • (1 : ℂ →L[ℂ] ℂ)
  let b : ℂ →L[ℂ] ℂ := (1 - Complex.I) • (1 : ℂ →L[ℂ] ℂ)
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := blockOp a b b a
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 (1, 0)))
    simp only [T, a, b, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply,
      one_apply_eq_self, smul_eq_mul, mul_one, mul_zero, add_zero, zero_apply] at h1
    have hre := congrArg Complex.re h1
    norm_num at hre
  have hquad_eq : ∀ x : WithLp 2 (ℂ × ℂ), ⟪x, T x⟫_ℂ =
      ((‖x.fst + x.snd‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖x.fst - x.snd‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [inner_blockOp_apply]
    simp only [a, b, smul_apply, one_apply_eq_self, RCLike.inner_apply, smul_eq_mul]
    have hnormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
      rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [hnormSq (x.fst + x.snd), hnormSq (x.fst - x.snd)]
    simp only [map_add, map_sub]
    ring
  have hT_ad : IsAccretiveDissipative T := by
    rw [isAccretiveDissipative_iff_re_im_inner_nonneg]
    intro x
    rw [hquad_eq x]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul, zero_add]
    exact ⟨sq_nonneg _, sq_nonneg _⟩
  have h12 : T.blockEntry12 = b := by ext; simp [T]
  have h21 : T.blockEntry21 = b := by ext; simp [T]
  have hbb : b† ∘L b = (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
    ext
    simp only [b, map_smulₛₗ, adjoint_one, comp_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul, map_sub, map_one, Complex.conj_I, ← Complex.coe_smul]
    norm_num [mul_one, Complex.I_sq]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hbadj_b : (b†)† ∘L (b†) = (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
    rw [adjoint_adjoint]
    ext
    simp only [b, map_smulₛₗ, adjoint_one, comp_apply, smul_apply, one_apply_eq_self,
      smul_eq_mul, map_sub, map_one, Complex.conj_I, ← Complex.coe_smul]
    norm_num [mul_one, Complex.I_sq]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  have hnorm_lhs : ‖T.blockEntry12.modulus ^ 2 + ((T.blockEntry21)†).modulus ^ 2‖ = 4 := by
    rw [h12, h21, abs_sq_eq_adjoint_comp, abs_sq_eq_adjoint_comp, hbb, hbadj_b,
      ← add_smul, show (2 : ℝ) + 2 = 4 by norm_num, norm_smul, Real.norm_ofNat,
      one_def, ContinuousLinearMap.norm_id, mul_one]
  have hw_ge : 2 ≤ T.numericalRadius := by
    have hlo := norm_sq_add_adjoint_sq_le_numericalRadius_sq_of_isAccretiveDissipative hT_ad
    rw [hnorm_lhs] at hlo
    nlinarith [T.numericalRadius_nonneg]
  have hw_le : T.numericalRadius ≤ 2 := by
    rw [numericalRadius_le_iff (by norm_num)]
    intro x hx
    have hxsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
      rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    rw [hquad_eq x, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
      one_mul]
    have hpara : ‖x.fst + x.snd‖ ^ 2 + ‖x.fst - x.snd‖ ^ 2 = 2 := by
      rw [parallelogram_law_with_norm ℂ x.fst x.snd, hxsq]
      ring
    nlinarith [sq_nonneg (‖x.fst + x.snd‖ ^ 2 - ‖x.fst - x.snd‖ ^ 2), hpara]
  have hw : T.numericalRadius = 2 := le_antisymm hw_le hw_ge
  refine ⟨T, hT_ne, hT_ad, ?_⟩
  rw [hnorm_lhs, hw]
  norm_num

private lemma re_inner_nonneg_of_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : E →L[ℂ] E} (hA : 0 ≤ A) (x : E) :
    0 ≤ RCLike.re ⟪x, A x⟫_ℂ :=
  (nonneg_iff_isPositive.mp hA).re_inner_nonneg_right x

private lemma im_inner_eq_zero_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {A : E →L[ℂ] E} (hA : A.IsPositive) (x : E) :
    (⟪x, A x⟫_ℂ).im = 0 := by
  have hsym := hA.isSymmetric.apply_clm x x
  have him : (⟪A x, x⟫_ℂ).im = (⟪x, A x⟫_ℂ).im := congrArg Complex.im hsym
  have hconj := congrArg Complex.im (inner_conj_symm (A x) x)
  rw [Complex.conj_im] at hconj
  linarith

private lemma re_inner_le_opNorm_mul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, A x⟫_ℂ ≤ ‖A‖ * ‖x‖ ^ 2 := by
  refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
  calc ‖x‖ * ‖A x‖
      ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
    _ = ‖A‖ * ‖x‖ ^ 2 := by ring

private lemma two_mul_sqrt_mul_le (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * √(a * b) * (u * v) ≤ a * v ^ 2 + b * u ^ 2 := by
  have hsq : 0 ≤ (√a * v - √b * u) ^ 2 := sq_nonneg _
  have hm : √(a * b) = √a * √b := Real.sqrt_mul ha b
  have hs1 : √a ^ 2 = a := Real.sq_sqrt ha
  have hs2 : √b ^ 2 = b := Real.sq_sqrt hb
  have hexp : (√a * v - √b * u) ^ 2 = a * v ^ 2 + b * u ^ 2 - 2 * (√a * √b) * (u * v) := by
    calc (√a * v - √b * u) ^ 2
        = √a ^ 2 * v ^ 2 + √b ^ 2 * u ^ 2 - 2 * (√a * √b) * (u * v) := by ring
      _ = a * v ^ 2 + b * u ^ 2 - 2 * (√a * √b) * (u * v) := by rw [hs1, hs2]
  rw [hm]
  exact sub_nonneg.mp (hexp ▸ hsq)

private lemma norm_inner_blockOp_nonneg_le_add {A₁₁ A₁₂ A₂₂ : H →L[ℂ] H}
    (h : 0 ≤ blockOp A₁₁ A₁₂ (A₁₂†) A₂₂) (x : WithLp 2 (H × H)) (hx : ‖x‖ = 1) :
    ‖⟪x, (blockOp A₁₁ A₁₂ (A₁₂†) A₂₂) x⟫_ℂ‖ ≤ ‖A₁₁‖ + ‖A₂₂‖ := by
  set M := blockOp A₁₁ A₁₂ (A₁₂†) A₂₂
  have hpos := nonneg_iff_isPositive.mp h
  have h_adj : 0 ≤ blockOp A₁₁ ((A₁₂†)†) (A₁₂†) A₂₂ := by rwa [adjoint_adjoint]
  have hdiag1 : 0 ≤ A₁₁ := nonneg_left_of_blockOp_nonneg h_adj
  have hdiag2 : 0 ≤ A₂₂ := nonneg_right_of_blockOp_nonneg h_adj
  have hxsq : ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 = 1 := by
    rw [← WithLp.prod_norm_sq_eq_of_L2, hx, one_pow]
  have hquad_nn : 0 ≤ RCLike.re ⟪x, M x⟫_ℂ := hpos.re_inner_nonneg_right x
  have hquad_real : ⟪x, M x⟫_ℂ = (RCLike.re ⟪x, M x⟫_ℂ : ℂ) :=
    Complex.ext rfl (by simpa using im_inner_eq_zero_of_isPositive hpos x)
  have hM_adj : M = blockOp A₁₁ ((A₁₂†)†) (A₁₂†) A₂₂ := by
    dsimp only [M]; rw [adjoint_adjoint]
  rw [hquad_real, Complex.norm_real, Real.norm_of_nonneg hquad_nn, hM_adj,
    re_inner_blockOp_adjoint_self]
  have hcs := (blockOp_nonneg_iff_norm_inner_sq_le_right hdiag1 hdiag2 A₁₂).mp h x.fst x.snd
  have h2_nn : 0 ≤ RCLike.re ⟪x.snd, A₂₂ x.snd⟫_ℂ := re_inner_nonneg_of_nonneg hdiag2 x.snd
  have h1_le : RCLike.re ⟪x.fst, A₁₁ x.fst⟫_ℂ ≤ ‖A₁₁‖ * ‖x.fst‖ ^ 2 :=
    re_inner_le_opNorm_mul_sq A₁₁ x.fst
  have h2_le : RCLike.re ⟪x.snd, A₂₂ x.snd⟫_ℂ ≤ ‖A₂₂‖ * ‖x.snd‖ ^ 2 :=
    re_inner_le_opNorm_mul_sq A₂₂ x.snd
  let r₁ := RCLike.re ⟪x.fst, A₁₁ x.fst⟫_ℂ
  let r₂ := RCLike.re ⟪x.snd, A₂₂ x.snd⟫_ℂ
  have hcross_le : RCLike.re ⟪(A₁₂†) x.fst, x.snd⟫_ℂ ≤ √(r₁ * r₂) := by
    rw [adjoint_inner_left]
    exact (RCLike.re_le_norm ⟪x.fst, A₁₂ x.snd⟫_ℂ).trans (Real.le_sqrt_of_sq_le hcs)
  have hsqrt_le : 2 * √(r₁ * r₂) ≤ ‖A₁₁‖ * ‖x.snd‖ ^ 2 + ‖A₂₂‖ * ‖x.fst‖ ^ 2 := by
    have hprod : r₁ * r₂ ≤ (‖A₁₁‖ * ‖x.fst‖ ^ 2) * (‖A₂₂‖ * ‖x.snd‖ ^ 2) :=
      mul_le_mul h1_le h2_le h2_nn (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    have hsqrt : √(r₁ * r₂) ≤ √(‖A₁₁‖ * ‖A₂₂‖) * (‖x.fst‖ * ‖x.snd‖) := by
      refine (Real.sqrt_le_sqrt hprod).trans_eq ?_
      rw [show (‖A₁₁‖ * ‖x.fst‖ ^ 2) * (‖A₂₂‖ * ‖x.snd‖ ^ 2) =
        (‖A₁₁‖ * ‖A₂₂‖) * (‖x.fst‖ * ‖x.snd‖) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg (norm_nonneg A₁₁) (norm_nonneg A₂₂)),
        Real.sqrt_sq (mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd))]
    have hcs_r := two_mul_sqrt_mul_le ‖A₁₁‖ ‖A₂₂‖ ‖x.fst‖ ‖x.snd‖
      (norm_nonneg A₁₁) (norm_nonneg A₂₂)
    calc 2 * √(r₁ * r₂) ≤ 2 * (√(‖A₁₁‖ * ‖A₂₂‖) * (‖x.fst‖ * ‖x.snd‖)) :=
          mul_le_mul_of_nonneg_left hsqrt zero_le_two
      _ = 2 * √(‖A₁₁‖ * ‖A₂₂‖) * (‖x.fst‖ * ‖x.snd‖) := by ring
      _ ≤ ‖A₁₁‖ * ‖x.snd‖ ^ 2 + ‖A₂₂‖ * ‖x.fst‖ ^ 2 := hcs_r
  have hx1 : ‖A₁₁‖ * ‖x.fst‖ ^ 2 + ‖A₁₁‖ * ‖x.snd‖ ^ 2 = ‖A₁₁‖ := by
    rw [← mul_add, hxsq, mul_one]
  have hx2 : ‖A₂₂‖ * ‖x.fst‖ ^ 2 + ‖A₂₂‖ * ‖x.snd‖ ^ 2 = ‖A₂₂‖ := by
    rw [← mul_add, hxsq, mul_one]
  linarith [h1_le, h2_le, hcross_le, hsqrt_le, hx1, hx2]

/-- Bourin–Lee norm inequality for positive `2 × 2` block operators:
if `0 ≤ blockOp A₁₁ A₁₂ (A₁₂†) A₂₂`, then `‖blockOp A₁₁ A₁₂ (A₁₂†) A₂₂‖ ≤ ‖A₁₁‖ + ‖A₂₂‖`. -/
theorem norm_blockOp_le_norm_add_norm_of_nonneg {A₁₁ A₁₂ A₂₂ : H →L[ℂ] H}
    (h : 0 ≤ blockOp A₁₁ A₁₂ (A₁₂†) A₂₂) :
    ‖blockOp A₁₁ A₁₂ (A₁₂†) A₂₂‖ ≤ ‖A₁₁‖ + ‖A₂₂‖ := by
  have hsa : IsSelfAdjoint (blockOp A₁₁ A₁₂ (A₁₂†) A₂₂) :=
    (nonneg_iff_isPositive.mp h).isSelfAdjoint
  rw [← hsa.numericalRadius_eq_opNorm, numericalRadius_le_iff (by positivity)]
  exact fun x hx ↦ norm_inner_blockOp_nonneg_le_add h x hx

/-! ### 3. Upper Bounds on `w(T₁₂)` for Accretive-Dissipative Operators -/

private lemma sq_norm_le_am_sq_of_le_mul {r u v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : r ^ 2 ≤ u * v) : r ≤ (1 / 2 : ℝ) * (u + v) := by
  have huv : 0 ≤ (u + v) / 2 := div_nonneg (add_nonneg hu hv) zero_le_two
  have hdiff : 0 ≤ ((u + v) / 2) ^ 2 - u * v := by
    rw [show ((u + v) / 2) ^ 2 - u * v = ((u - v) / 2) ^ 2 by ring]
    exact sq_nonneg _
  have hsq : r ^ 2 ≤ ((u + v) / 2) ^ 2 := h.trans (sub_nonneg.mp hdiff)
  exact ((sq_le_sq₀ hr huv).mp hsq).trans_eq (by ring)

private lemma blockEntry12_norm_inner_le_of_nonneg_blockOp
    {A₁₁ A₁₂ A₂₂ : H →L[ℂ] H} (hM : 0 ≤ blockOp A₁₁ A₁₂ (A₁₂†) A₂₂) (x : H) :
    ‖⟪x, A₁₂ x⟫_ℂ‖ ≤ (1 / 2 : ℝ) * (RCLike.re ⟪x, A₁₁ x⟫_ℂ + RCLike.re ⟪x, A₂₂ x⟫_ℂ) := by
  have hM_adj : 0 ≤ blockOp A₁₁ ((A₁₂†)†) (A₁₂†) A₂₂ := by rwa [adjoint_adjoint]
  have hA11_pos : 0 ≤ A₁₁ := nonneg_left_of_blockOp_nonneg hM_adj
  have hA22_pos : 0 ≤ A₂₂ := nonneg_right_of_blockOp_nonneg hM_adj
  have hA_cs := (blockOp_nonneg_iff_norm_inner_sq_le_right hA11_pos hA22_pos A₁₂).mp hM x x
  exact sq_norm_le_am_sq_of_le_mul (norm_nonneg _) (re_inner_nonneg_of_nonneg hA11_pos x)
    (re_inner_nonneg_of_nonneg hA22_pos x) hA_cs

private lemma blockEntry12_norm_inner_le_of_isAccretiveDissipative
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsAccretiveDissipative T) (x : H) :
    ‖⟪x, T.blockEntry12 x⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * RCLike.re ⟪x,
        ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
          (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 +
          (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
          (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22) x⟫_ℂ := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set I := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set A₁₁ := R.blockEntry11
  set A₁₂ := R.blockEntry12
  set A₂₂ := R.blockEntry22
  set B₁₁ := I.blockEntry11
  set B₁₂ := I.blockEntry12
  set B₂₂ := I.blockEntry22
  have hA_am : ‖⟪x, A₁₂ x⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * (RCLike.re ⟪x, A₁₁ x⟫_ℂ + RCLike.re ⟪x, A₂₂ x⟫_ℂ) :=
    blockEntry12_norm_inner_le_of_nonneg_blockOp (nonneg_blockOp_realPart hT) x
  have hB_am : ‖⟪x, B₁₂ x⟫_ℂ‖ ≤
      (1 / 2 : ℝ) * (RCLike.re ⟪x, B₁₁ x⟫_ℂ + RCLike.re ⟪x, B₂₂ x⟫_ℂ) :=
    blockEntry12_norm_inner_le_of_nonneg_blockOp (nonneg_blockOp_imaginaryPart hT) x
  have hsplit : ⟪x, T.blockEntry12 x⟫_ℂ = ⟪x, A₁₂ x⟫_ℂ + Complex.I * ⟪x, B₁₂ x⟫_ℂ := by
    rw [blockEntry12_eq_realPart_add_I_imaginaryPart T, add_apply, smul_apply, inner_add_right,
      inner_smul_right]
  have htri : ‖⟪x, T.blockEntry12 x⟫_ℂ‖ ≤ ‖⟪x, A₁₂ x⟫_ℂ‖ + ‖⟪x, B₁₂ x⟫_ℂ‖ := by
    rw [hsplit]
    calc ‖⟪x, A₁₂ x⟫_ℂ + Complex.I * ⟪x, B₁₂ x⟫_ℂ‖
        ≤ ‖⟪x, A₁₂ x⟫_ℂ‖ + ‖Complex.I * ⟪x, B₁₂ x⟫_ℂ‖ := norm_add_le _ _
      _ = ‖⟪x, A₁₂ x⟫_ℂ‖ + ‖⟪x, B₁₂ x⟫_ℂ‖ := by rw [norm_mul, Complex.norm_I, one_mul]
  have hrhs : RCLike.re ⟪x, (A₁₁ + A₂₂ + B₁₁ + B₂₂) x⟫_ℂ =
      RCLike.re ⟪x, A₁₁ x⟫_ℂ + RCLike.re ⟪x, A₂₂ x⟫_ℂ +
        (RCLike.re ⟪x, B₁₁ x⟫_ℂ + RCLike.re ⟪x, B₂₂ x⟫_ℂ) := by
    simp only [add_apply, inner_add_right, map_add]
    ring
  rw [hrhs]
  calc ‖⟪x, T.blockEntry12 x⟫_ℂ‖
      ≤ ‖⟪x, A₁₂ x⟫_ℂ‖ + ‖⟪x, B₁₂ x⟫_ℂ‖ := htri
    _ ≤ (1 / 2 : ℝ) * (RCLike.re ⟪x, A₁₁ x⟫_ℂ + RCLike.re ⟪x, A₂₂ x⟫_ℂ) +
          (1 / 2 : ℝ) * (RCLike.re ⟪x, B₁₁ x⟫_ℂ + RCLike.re ⟪x, B₂₂ x⟫_ℂ) :=
        add_le_add hA_am hB_am
    _ = (1 / 2 : ℝ) * (RCLike.re ⟪x, A₁₁ x⟫_ℂ + RCLike.re ⟪x, A₂₂ x⟫_ℂ +
          (RCLike.re ⟪x, B₁₁ x⟫_ℂ + RCLike.re ⟪x, B₂₂ x⟫_ℂ)) := by ring

/-- First upper bound for `w(T₁₂)` when `T` is accretive-dissipative:
`T.blockEntry12.numericalRadius ≤ (1 / 2) * ‖(ℜ T)₁₁ + (ℜ T)₂₂ + (ℑ T)₁₁ + (ℑ T)₂₂‖`. -/
theorem numericalRadius_blockEntry12_le_half_norm_sum
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsAccretiveDissipative T) :
    T.blockEntry12.numericalRadius ≤
      (1 / 2 : ℝ) * ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
        (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 +
        (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
        (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖ := by
  set S : H →L[ℂ] H :=
    (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
      (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 +
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
      (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22
  rw [numericalRadius_le_iff (by positivity)]
  intro x hx
  have h1 := blockEntry12_norm_inner_le_of_isAccretiveDissipative hT x
  have h2 : RCLike.re ⟪x, S x⟫_ℂ ≤ ‖S‖ := by
    refine (RCLike.re_le_norm _).trans <| (norm_inner_le_norm _ _).trans ?_
    simpa [hx] using mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg x)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

/-- Second upper bound for `w(T₁₂)` when `T` is accretive-dissipative:
`T.blockEntry12.numericalRadius ≤ √(‖(ℜ T)₁₁ + (ℑ T)₁₁‖ * ‖(ℜ T)₂₂ + (ℑ T)₂₂‖)`. -/
theorem numericalRadius_blockEntry12_le_sqrt_norm_mul
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsAccretiveDissipative T) :
    T.blockEntry12.numericalRadius ≤
      √(‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 +
            (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖ *
          ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 +
            (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖) := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set I := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set A₁₁ := R.blockEntry11
  set A₁₂ := R.blockEntry12
  set A₂₂ := R.blockEntry22
  set B₁₁ := I.blockEntry11
  set B₁₂ := I.blockEntry12
  set B₂₂ := I.blockEntry22
  have hstep : ∀ {t : ℝ}, 0 < t →
      T.blockEntry12.numericalRadius ≤
        (1 / 2 : ℝ) * (t * ‖A₁₁ + B₁₁‖ + t⁻¹ * ‖A₂₂ + B₂₂‖) := by
    intro t ht
    let SR := blockOp ((t : ℂ) • A₁₁) A₁₂ (A₁₂†) ((t⁻¹ : ℂ) • A₂₂)
    let SI := blockOp ((t : ℂ) • B₁₁) B₁₂ (B₁₂†) ((t⁻¹ : ℂ) • B₂₂)
    let S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := SR + Complex.I • SI
    have hSR_nonneg : 0 ≤ SR := nonneg_blockOp_scale (nonneg_blockOp_realPart hT) ht
    have hSI_nonneg : 0 ≤ SI := nonneg_blockOp_scale (nonneg_blockOp_imaginaryPart hT) ht
    have hS12 : S.blockEntry12 = T.blockEntry12 := by
      have h12 : T.blockEntry12 = A₁₂ + Complex.I • B₁₂ :=
        blockEntry12_eq_realPart_add_I_imaginaryPart T
      rw [h12]
      ext x
      simp [S, SR, SI]
    have hS_ad : IsAccretiveDissipative S := by
      rw [isAccretiveDissipative_iff_re_im_inner_nonneg]
      intro x
      have hS_re : 0 ≤ RCLike.re ⟪x, SR x⟫_ℂ := re_inner_nonneg_of_nonneg hSR_nonneg x
      have hS_im : 0 ≤ RCLike.re ⟪x, SI x⟫_ℂ := re_inner_nonneg_of_nonneg hSI_nonneg x
      have hR_real : (⟪x, SR x⟫_ℂ).im = 0 :=
        im_inner_eq_zero_of_isPositive (nonneg_iff_isPositive.mp hSR_nonneg) x
      have hI_real : (⟪x, SI x⟫_ℂ).im = 0 :=
        im_inner_eq_zero_of_isPositive (nonneg_iff_isPositive.mp hSI_nonneg) x
      rw [show S x = SR x + Complex.I • SI x from rfl, inner_add_right, inner_smul_right]
      simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, hI_real,
        mul_zero, sub_zero, add_zero, Complex.add_im, hR_real, Complex.mul_im, one_mul, zero_add]
      exact ⟨hS_re, hS_im⟩
    have hsaR : IsSelfAdjoint SR := (nonneg_iff_isPositive.mp hSR_nonneg).isSelfAdjoint
    have hsaI : IsSelfAdjoint SI := (nonneg_iff_isPositive.mp hSI_nonneg).isSelfAdjoint
    have hS_adj : S† = SR - Complex.I • SI := by
      dsimp only [S]
      rw [map_add, hsaR.adjoint_eq, map_smulₛₗ, Complex.conj_I, hsaI.adjoint_eq, neg_smul,
        ← sub_eq_add_neg]
    have hS_re_part : (ℜ S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) = SR := by
      ext x
      rw [realPart_apply_coe, star_eq_adjoint, hS_adj, smul_apply, add_apply,
        show S x = SR x + Complex.I • SI x from rfl,
        show (SR - Complex.I • SI) x = SR x - Complex.I • SI x from rfl,
        add_add_sub_cancel, ← Complex.coe_smul, ← two_smul ℂ (SR x), smul_smul]
      norm_num
    have hS_im_part : (ℑ S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) = SI := by
      ext x
      rw [imaginaryPart_apply_coe, star_eq_adjoint, hS_adj, smul_apply, smul_apply, sub_apply,
        show S x = SR x + Complex.I • SI x from rfl,
        show (SR - Complex.I • SI) x = SR x - Complex.I • SI x from rfl,
        show (SR x + Complex.I • SI x) - (SR x - Complex.I • SI x) =
          (2 : ℂ) • (Complex.I • SI x) by rw [two_smul]; abel,
        ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      have hc : (-Complex.I) * (↑(2 : ℝ)⁻¹ : ℂ) * (2 : ℂ) * Complex.I = 1 := by
        push_cast
        rw [show (-Complex.I) * (2⁻¹ : ℂ) * 2 * Complex.I = -(Complex.I * Complex.I) by ring,
          Complex.I_mul_I, neg_neg]
      rw [hc, one_smul]
    have hbound := numericalRadius_blockEntry12_le_half_norm_sum hS_ad
    have hre11 : (ℜ S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 = (t : ℂ) • A₁₁ := by
      rw [hS_re_part]; simp [SR]
    have hre22 : (ℜ S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 =
        (t⁻¹ : ℂ) • A₂₂ := by
      rw [hS_re_part]; simp [SR]
    have him11 : (ℑ S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11 = (t : ℂ) • B₁₁ := by
      rw [hS_im_part]; simp [SI]
    have him22 : (ℑ S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22 =
        (t⁻¹ : ℂ) • B₂₂ := by
      rw [hS_im_part]; simp [SI]
    rw [hS12, hre11, hre22, him11, him22] at hbound
    have htri_sum : ‖(t : ℂ) • A₁₁ + (t⁻¹ : ℂ) • A₂₂ + (t : ℂ) • B₁₁ + (t⁻¹ : ℂ) • B₂₂‖ ≤
        t * ‖A₁₁ + B₁₁‖ + t⁻¹ * ‖A₂₂ + B₂₂‖ := by
      have hrearr : (t : ℂ) • A₁₁ + (t⁻¹ : ℂ) • A₂₂ + (t : ℂ) • B₁₁ + (t⁻¹ : ℂ) • B₂₂ =
          (t : ℂ) • (A₁₁ + B₁₁) + (t⁻¹ : ℂ) • (A₂₂ + B₂₂) := by
        rw [smul_add, smul_add]; abel
      rw [hrearr]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, ← Complex.ofReal_inv, Complex.norm_real,
        Real.norm_of_nonneg ht.le, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact hbound.trans (by gcongr)
  set α : ℝ := ‖A₁₁ + B₁₁‖
  set β : ℝ := ‖A₂₂ + B₂₂‖
  by_cases hα : α = 0
  · rw [hα, zero_mul, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht_pos : 0 < (β + 1) / (2 * ε) := by positivity
    have h1 := hstep ht_pos
    rw [hα, mul_zero, zero_add] at h1
    have h2 : (1 / 2 : ℝ) * (((β + 1) / (2 * ε))⁻¹ * β) ≤ ε := by
      rw [inv_div]
      have hβ1 : β ≤ β + 1 := by linarith
      calc (1 / 2 : ℝ) * (2 * ε / (β + 1) * β)
          = ε * (β / (β + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hβ1) hε.le
        _ = ε := mul_one _
    linarith
  · by_cases hβ : β = 0
    · rw [hβ, mul_zero, Real.sqrt_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have ht_pos : 0 < ε / α := div_pos hε (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα))
      have h1 := hstep ht_pos
      rw [hβ, mul_zero, add_zero, div_mul_cancel₀ _ hα] at h1
      linarith
    · have hα_pos : 0 < α := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hα)
      have hβ_pos : 0 < β := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hβ)
      have ht_pos : 0 < √(β / α) := Real.sqrt_pos.mpr (div_pos hβ_pos hα_pos)
      have h1 := hstep ht_pos
      have hval : (1 / 2 : ℝ) * (√(β / α) * α + (√(β / α))⁻¹ * β) = √(α * β) := by
        have hsqrt_ba : √(β / α) * α = √(α * β) := by
          rw [Real.sqrt_div hβ_pos.le, div_mul_eq_mul_div,
            show √β * α / √α = (√β * √α) * √α / √α by
              rw [mul_assoc, Real.mul_self_sqrt hα_pos.le],
            mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hα_pos).ne',
            ← Real.sqrt_mul hβ_pos.le, mul_comm β α]
        have hsqrt_ab : (√(β / α))⁻¹ * β = √(α * β) := by
          rw [Real.sqrt_div hβ_pos.le, inv_div, div_mul_eq_mul_div,
            show √α * β / √β = (√α * √β) * √β / √β by
              rw [mul_assoc, Real.mul_self_sqrt hβ_pos.le],
            mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hβ_pos).ne',
            ← Real.sqrt_mul hα_pos.le]
        rw [hsqrt_ba, hsqrt_ab]
        ring
      rwa [hval] at h1

/-- Sharpness witness for `numericalRadius_blockEntry12_le_half_norm_sum` and
`numericalRadius_blockEntry12_le_sqrt_norm_mul`: `blockOp 1 1 1 1` on `WithLp 2 (ℂ × ℂ)` attains
equality in both bounds (`w(1) = 1`). -/
theorem exists_sharpness_numericalRadius_blockEntry12 :
    ∃ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      T ≠ 0 ∧ IsAccretiveDissipative T ∧
      T.blockEntry12.numericalRadius =
        (1 / 2 : ℝ) * ‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11 +
          (ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22 +
          (ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11 +
          (ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22‖ ∧
      T.blockEntry12.numericalRadius =
        √(‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11 +
              (ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11‖ *
            ‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22 +
              (ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22‖) := by
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
    blockOp (1 : ℂ →L[ℂ] ℂ) 1 1 1
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 (1, 0)))
    simp [T, blockOp_apply] at h1
  have hT_sa : IsSelfAdjoint T :=
    isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.one _, IsSelfAdjoint.one _, adjoint_one.symm⟩
  have hT_ad : IsAccretiveDissipative T := by
    rw [isAccretiveDissipative_iff_re_im_inner_nonneg]
    intro x
    have hquad : ⟪x, T x⟫_ℂ = ((‖x.fst + x.snd‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_blockOp_apply]
      simp only [one_apply_eq_self, RCLike.inner_apply]
      have hnormSq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := by
        rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hnormSq (x.fst + x.snd)]
      simp only [map_add]
      ring
    rw [hquad]
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, le_rfl⟩
  have h12 : T.blockEntry12 = 1 := by ext; simp [T]
  have hre_T : (ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) = T := by
    ext x
    rw [realPart_apply_coe, star_eq_adjoint, hT_sa.adjoint_eq, smul_apply, add_apply,
      ← Complex.coe_smul, ← two_smul ℂ (T x), smul_smul]
    norm_num
  have him_T : (ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) = 0 := by
    ext x
    rw [imaginaryPart_apply_coe, star_eq_adjoint, hT_sa.adjoint_eq, sub_self, smul_zero,
      smul_zero, zero_apply]
  have h011 : (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11 = 0 := by
    ext; simp [blockEntry11_apply]
  have h022 : (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22 = 0 := by
    ext; simp [blockEntry22_apply]
  refine ⟨T, hT_ne, hT_ad, ?_, ?_⟩
  · rw [h12, numericalRadius_one, hre_T, him_T, h011, h022]
    have h2 : (1 : ℂ →L[ℂ] ℂ) + 1 = (2 : ℝ) • (1 : ℂ →L[ℂ] ℂ) := by
      ext; simp [two_smul]
    simp only [T, blockEntry11_blockOp, blockEntry22_blockOp, add_zero]
    rw [h2, norm_smul, Real.norm_ofNat, one_def, ContinuousLinearMap.norm_id, mul_one]
    norm_num
  · rw [h12, numericalRadius_one, hre_T, him_T, h011, h022]
    simp [T]

/-! ### 4. Lower Bounds in Terms of Cartesian Block Norms -/

/-- Sharp lower bound for `w(T)` in terms of the norms of the Cartesian blocks `Aᵢⱼ` and `Bᵢⱼ`. -/
theorem max_block_norm_le_numericalRadius
    (T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :
    max
      (max ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖
        (max ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖
          (max (‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 +
              ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)‖ / 2)
            (‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 -
              ((ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)‖ / 2))))
      (max ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖
        (max ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖
          (max (‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 +
              ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)‖ / 2)
            (‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 -
              ((ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)‖ / 2)))) ≤
      T.numericalRadius := by
  have hpart (S : selfAdjoint (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))) :
      max ‖(S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry11‖
        (max ‖(S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry22‖
          (max (‖(S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 +
              ((S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)‖ / 2)
            (‖(S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12 -
              ((S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12†)‖ / 2))) ≤
        ‖(S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))‖ := by
    let M := (S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
    have hMsa : IsSelfAdjoint M := S.2
    have hM_eq : M = blockOp M.blockEntry11 M.blockEntry12 (M.blockEntry12†) M.blockEntry22 := by
      have hblk := isSelfAdjoint_blockOp_iff.mp (by rwa [blockOp_blockEntries M])
      conv_lhs => rw [← blockOp_blockEntries M]
      rw [show M.blockEntry21 = M.blockEntry12† by rw [hblk.2.2, adjoint_adjoint]]
    have hsa11 : IsSelfAdjoint M.blockEntry11 := (isSelfAdjoint_blockOp_iff.mp
      (by rwa [← hM_eq])).1
    have hsa22 : IsSelfAdjoint M.blockEntry22 := (isSelfAdjoint_blockOp_iff.mp
      (by rwa [← hM_eq])).2.1
    have hsa_add : IsSelfAdjoint (M.blockEntry12 + (M.blockEntry12†)) := by
      rw [isSelfAdjoint_iff', map_add, adjoint_adjoint, add_comm]
    have hskew_sub : IsSelfAdjoint (Complex.I • (M.blockEntry12 - (M.blockEntry12†))) := by
      rw [isSelfAdjoint_iff', map_smulₛₗ, Complex.conj_I, map_sub,
        adjoint_adjoint, neg_smul, ← smul_neg, neg_sub]
    have hw_sub : (M.blockEntry12 - (M.blockEntry12†)).numericalRadius =
        ‖M.blockEntry12 - (M.blockEntry12†)‖ := by
      have h1 := hskew_sub.numericalRadius_eq_opNorm
      rw [numericalRadius_smul, Complex.norm_I, one_mul, norm_smul, Complex.norm_I, one_mul] at h1
      exact h1
    have hshebr := max_le_numericalRadius_blockOp
      M.blockEntry11 M.blockEntry12 (M.blockEntry12†) M.blockEntry22
    rw [← hM_eq, hMsa.numericalRadius_eq_opNorm, hsa11.numericalRadius_eq_opNorm,
      hsa22.numericalRadius_eq_opNorm, hsa_add.numericalRadius_eq_opNorm, hw_sub] at hshebr
    exact max_le (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hshebr))
      (max_le (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hshebr))
        (max_le (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hshebr))
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hshebr))))
  exact max_le ((hpart (ℜ T)).trans (norm_realPart_le_numericalRadius T))
    ((hpart (ℑ T)).trans (norm_imaginaryPart_le_numericalRadius T))

/-- Sharpness witness for `max_block_norm_le_numericalRadius`:
`blockOp 1 0 0 0` on `WithLp 2 (ℂ × ℂ)` attains equality `1 = w(T)`. -/
theorem exists_sharpness_max_block_norm_le_numericalRadius :
    ∃ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ),
      T ≠ 0 ∧
      max
        (max ‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11‖
          (max ‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22‖
            (max (‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12 +
                ((ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12†)‖ / 2)
              (‖(ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12 -
                ((ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12†)‖ / 2))))
        (max ‖(ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11‖
          (max ‖(ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22‖
            (max (‖(ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12 +
                ((ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12†)‖ / 2)
              (‖(ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12 -
                ((ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12†)‖ / 2)))) =
        T.numericalRadius := by
  let T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) := blockOp (1 : ℂ →L[ℂ] ℂ) 0 0 0
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : WithLp 2 (ℂ × ℂ) ↦ z.fst)
      (DFunLike.congr_fun h0 (WithLp.toLp 2 (1, 0)))
    simp [T, blockOp_apply] at h1
  have hT_sa : IsSelfAdjoint T :=
    isSelfAdjoint_blockOp_iff.mpr ⟨IsSelfAdjoint.one _, IsSelfAdjoint.zero _, by simp⟩
  have hre_T : (ℜ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) = T := by
    ext x
    rw [realPart_apply_coe, star_eq_adjoint, hT_sa.adjoint_eq, smul_apply, add_apply,
      ← Complex.coe_smul, ← two_smul ℂ (T x), smul_smul]
    norm_num
  have him_T : (ℑ T : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) = 0 := by
    ext x
    rw [imaginaryPart_apply_coe, star_eq_adjoint, hT_sa.adjoint_eq, sub_self, smul_zero,
      smul_zero, zero_apply]
  have hw : T.numericalRadius = 1 := by
    dsimp only [T]
    rw [numericalRadius_blockOp_diag_eq_max, numericalRadius_one, numericalRadius_zero]
    norm_num
  have h011 : (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry11 = 0 := by
    ext; simp [blockEntry11_apply]
  have h012 : (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry12 = 0 := by
    ext; simp [blockEntry12_apply]
  have h022 : (0 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)).blockEntry22 = 0 := by
    ext; simp [blockEntry22_apply]
  refine ⟨T, hT_ne, ?_⟩
  rw [hre_T, him_T, hw, h011, h012, h022]
  simp [T]

/-- Corollary for accretive-dissipative operators:
`2 * max ‖(ℜ T).blockEntry12‖ ‖(ℑ T).blockEntry12‖ ≤ T.numericalRadius`. -/
theorem two_mul_max_norm_offDiag_le_numericalRadius_of_isAccretiveDissipative
    {T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)} (hT : IsAccretiveDissipative T) :
    2 * max ‖(ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12‖
      ‖(ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).blockEntry12‖ ≤ T.numericalRadius := by
  set R := (ℜ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  set I := (ℑ T : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H))
  have hA : 2 * ‖R.blockEntry12‖ ≤ T.numericalRadius := by
    calc 2 * ‖R.blockEntry12‖
        ≤ ‖blockOp R.blockEntry11 R.blockEntry12 (R.blockEntry12†) R.blockEntry22‖ :=
          norm_offDiag_le_half_norm_blockOp_of_nonneg (nonneg_blockOp_realPart hT)
      _ = ‖R‖ := by rw [blockOp_realPart_eq T]
      _ ≤ T.numericalRadius := norm_realPart_le_numericalRadius T
  have hB : 2 * ‖I.blockEntry12‖ ≤ T.numericalRadius := by
    calc 2 * ‖I.blockEntry12‖
        ≤ ‖blockOp I.blockEntry11 I.blockEntry12 (I.blockEntry12†) I.blockEntry22‖ :=
          norm_offDiag_le_half_norm_blockOp_of_nonneg (nonneg_blockOp_imaginaryPart hT)
      _ = ‖I‖ := by rw [blockOp_imaginaryPart_eq T]
      _ ≤ T.numericalRadius := norm_imaginaryPart_le_numericalRadius T
  rw [mul_max_of_nonneg _ _ zero_le_two]
  exact max_le hA hB

end Papers.arxiv_2206_12966
