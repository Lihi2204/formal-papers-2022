module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Sababheh, Cristian Conde, Hamid
   Reza Moradi, "Further numerical radius inequalities", arXiv:2204.12045,
   https://arxiv.org/abs/2204.12045. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12045.BlockSumBounds
public import Papers.arxiv_2204_12045.SixOperatorBounds

/-!
# Product Scaling and Generalized Aluthge Transform Bounds (`arXiv:2204.12045`)

Formalization of Theorem 2.7, eq. `\eqref{15}`, identity `\eqref{4}`, Theorem 2.8, and Remarks
2.4–2.6 from Section 2 of Sababheh, Conde, and Moradi
(`arXiv:2204.12045`), together with non-vacuity and errata counterexample witnesses.

## Main declarations

- `Papers.arxiv_2204_12045.generalizedAluthgeTransform`: the generalized Aluthge transform
  `T̃_t = |T|^t ∘L U ∘L |T|^{1-t}` where `T = U |T|` is the polar decomposition of `T`.
- `Papers.arxiv_2204_12045.numericalRadius_mul_le_sqrt_quarter_opNorm_sq_add`: unscaled product
  bound (`\eqref{15}`).
- `Papers.arxiv_2204_12045.numericalRadius_mul_le_scaled_sqrt`: Theorem 2.7,
  norm-scaled two-operator product numerical radius inequality.
- `Papers.arxiv_2204_12045.opNorm_rpow_opNorm_smul_rpow_modulus_add_eq_two_mul`: norm identity
  `‖‖T‖^{2t-1} |T|^{2(1-t)} + ‖T‖^{1-2t} |T|^{2t}‖ = 2 ‖T‖` (`\eqref{4}`).
- `numericalRadius_le_generalizedAluthgeTransform_bound`: Theorem 2.8, generalized Aluthge
  transform numerical radius inequality.
- `Papers.arxiv_2204_12045.numericalRadius_generalizedAluthgeTransform_bound_le_half_add`,
  `Papers.arxiv_2204_12045.numericalRadius_le_half_opNorm_add_generalizedAluthgeTransform`:
  Remark 2.4 refinement of Abu-Omar–Kittaneh and Yamazaki (`\eqref{eq_yam_1}`).
- `Papers.arxiv_2204_12045.numericalRadius_le_generalizedAluthgeTransform_unscaled_bound`,
  `Papers.arxiv_2204_12045.numericalRadius_generalizedAluthgeTransform_unscaled_le_quarter_add`:
  Remark 2.5 refinement of Sattari–Moslehian–Yamazaki.
- `Papers.arxiv_2204_12045.half_opNorm_eq_numericalRadius_of_generalizedAluthgeTransform_eq_zero`:
  Remark 2.6 equality `(1 / 2) ‖T‖ = w(T)` when `T̃_t = 0`.
- `Papers.arxiv_2204_12045.exists_nondegenerate_numericalRadius_bounds`,
  `Papers.arxiv_2204_12045.cor_wAB_counterexample`,
  `Papers.arxiv_2204_12045.thm8_proof_step_counterexample`,
  `Papers.arxiv_2204_12045.thm1_adjoint_order_counterexample`: non-vacuity and errata witnesses.

## Source correspondence

- `main.tex` (`arXiv:2204.12045`, Sections 1–2):
  - Generalized Aluthge transform (lines 75, 167, 598): `generalizedAluthgeTransform`.
  - `\eqref{eq_yam_1}`: `numericalRadius_le_half_opNorm_add_generalizedAluthgeTransform`.
  - `\eqref{15}`: `numericalRadius_mul_le_sqrt_quarter_opNorm_sq_add`.
  - `\label{18}`: `numericalRadius_mul_le_scaled_sqrt`.
  - `\eqref{4}`: `opNorm_rpow_opNorm_smul_rpow_modulus_add_eq_two_mul`.
  - `\label{9}`: `numericalRadius_le_generalizedAluthgeTransform_bound`.
  - Remark 2.4: `numericalRadius_generalizedAluthgeTransform_bound_le_half_add`,
    `numericalRadius_le_half_opNorm_add_generalizedAluthgeTransform`.
  - Remark 2.5: `numericalRadius_le_generalizedAluthgeTransform_unscaled_bound`,
    `numericalRadius_generalizedAluthgeTransform_unscaled_le_quarter_add`.
  - Remark 2.6: `half_opNorm_eq_numericalRadius_of_generalizedAluthgeTransform_eq_zero`.

## Formalization Notes

1. In Corollary 2.6 (`\label{wAB}`, line 444), `w(T) ≤ (1 / 2) min {α_1, β_1} = β_1` is false
   (`cor_wAB_counterexample`).
2. In the proof of Theorem 2.1 (`\label{8}`, line 248), bounding
   `‖(e^{iθ} A B + e^{-iθ} D^* C^*)^2‖` by
   `w((A B)^2) + w((D^* C^*)^2) + ‖A B D^* C^* + D^* C^* A B‖` fails for the `3 × 3` Jordan shift
   (`thm8_proof_step_counterexample`).
3. In Theorem 2.4 (`\label{1}`, line 314) and Remark 2.2 (lines 412–418), the first numerical
   radius writes `A^* |B^*|^{2(1-t)} A + D^* |E^*|^{2(1-t)} D` instead of
   `A |B^*|^{2(1-t)} A^* + D |E^*|^{2(1-t)} D^*` (`thm1_adjoint_order_counterexample`).
4. In the proof of Theorem 2.8 (`\label{9}`, line 607), `|T|^{1-t} U^* U |T|^{1-t} = |T|^{2(1-t)}`
   holds for `0 ≤ t < 1` (where `1 - t > 0` puts the range of `|T|^{1-t}` inside `(ker T)ᗮ`),
   while at `t = 1` (`1 - t = 0`, `|T|^0 = 1`) one has `U^* U = P_{(ker T)ᗮ}`, for which Theorem 2.8
   still holds unconditionally because `(U^* U) T̃_1 = T̃_1 = T̃_1 (U^* U)`.
-/

@[expose] public section

open scoped InnerProduct InnerProductSpace ComplexConjugate ComplexStarModule

namespace Papers.arxiv_2204_12045

open ContinuousLinearMap
open PaperLib.ContinuousLinearMap

section GeneralizedAluthge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The **generalized Aluthge transform** of `T : E →L[ℂ] E` at parameter `t : ℝ`, defined by
`T̃_t = |T|^t ∘L U ∘L |T|^{1-t}` where `T = U |T|` is the canonical polar decomposition of `T`
(matching Theorem 2.8). -/
noncomputable def generalizedAluthgeTransform (T : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  (T.modulus ^ t) ∘L T.polarFactor ∘L (T.modulus ^ (1 - t))

/-- Definitional unfolding of `generalizedAluthgeTransform`. -/
lemma generalizedAluthgeTransform_def (T : E →L[ℂ] E) (t : ℝ) :
    generalizedAluthgeTransform T t =
      (T.modulus ^ t) ∘L T.polarFactor ∘L (T.modulus ^ (1 - t)) := rfl

/-- The generalized Aluthge transform of the zero operator is zero. -/
@[simp] lemma generalizedAluthgeTransform_zero (t : ℝ) :
    generalizedAluthgeTransform (0 : E →L[ℂ] E) t = 0 := by
  simp [generalizedAluthgeTransform_def]

/-- For `0 ≤ t ≤ 1`, the generalized Aluthge transform does not increase operator norm:
`‖T̃_t‖ ≤ ‖T‖`. -/
theorem opNorm_generalizedAluthgeTransform_le (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖generalizedAluthgeTransform T t‖ ≤ ‖T‖ := by
  by_cases hT : T = 0
  · subst hT; simp
  · have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc ‖generalizedAluthgeTransform T t‖
        ≤ ‖T.modulus ^ t‖ * ‖T.polarFactor ∘L (T.modulus ^ (1 - t))‖ :=
          opNorm_comp_le _ _
      _ ≤ ‖T.modulus ^ t‖ * (‖T.polarFactor‖ * ‖T.modulus ^ (1 - t)‖) :=
          mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ (‖T.modulus‖ ^ t) * (1 * (‖T.modulus‖ ^ (1 - t))) := by
          gcongr
          · exact norm_rpow_le T.modulus_nonneg ht.1
          · exact norm_polarFactor_le_one T
          · exact norm_rpow_le T.modulus_nonneg h1t
      _ = ‖T‖ ^ t * ‖T‖ ^ (1 - t) := by rw [norm_modulus, one_mul]
      _ ≤ ‖T‖ := by
          rw [← Real.rpow_add hpos, add_sub_cancel, Real.rpow_one]

/-- For `0 ≤ t ≤ 1`, `w(T̃_t) ≤ ‖T‖`. -/
theorem numericalRadius_generalizedAluthgeTransform_le (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (generalizedAluthgeTransform T t).numericalRadius ≤ ‖T‖ :=
  (generalizedAluthgeTransform T t).numericalRadius_le_opNorm.trans
    (opNorm_generalizedAluthgeTransform_le T ht)

end GeneralizedAluthge

section ScaledProductBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private lemma norm_realPart_exp_mul_le_sqrt_quarter (A B : E →L[ℂ] E) (θ : ℝ) :
    ‖(ℜ (Complex.exp (θ * Complex.I) • (A ∘L B)) : E →L[ℂ] E)‖ ≤
      (1 / 2) * √((1 / 4) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ ^ 2 +
        (B ∘L A).numericalRadius ^ 2 +
        (1 / 2) * ((A.modulus ^ 2 + (B†).modulus ^ 2) ∘L (B ∘L A) +
          (B ∘L A) ∘L (A.modulus ^ 2 + (B†).modulus ^ 2)).numericalRadius) := by
  set P : E →L[ℂ] E := A.modulus ^ 2 + (B†).modulus ^ 2
  set C : E →L[ℂ] E := B ∘L A
  set R : ℝ := (1 / 4) * ‖P‖ ^ 2 + C.numericalRadius ^ 2 +
    (1 / 2) * (P ∘L C + C ∘L P).numericalRadius
  have hR_nn : 0 ≤ R := by
    have h1 := (P ∘L C + C ∘L P).numericalRadius_nonneg
    dsimp [R]; positivity
  have hP_sa : IsSelfAdjoint P :=
    (A.isSelfAdjoint_modulus.pow 2).add ((B†).isSelfAdjoint_modulus.pow 2)
  have hS_norm_sq : ∀ φ : ℝ, ‖(1 / 2 : ℝ) • P + (ℜ (Complex.exp (φ * Complex.I) • C) :
      E →L[ℂ] E)‖ ^ 2 ≤ R := by
    intro φ
    set e' : ℂ := Complex.exp (φ * Complex.I)
    set S' : E →L[ℂ] E := (1 / 2 : ℝ) • P + (ℜ (e' • C) : E →L[ℂ] E)
    have hS'_sa : IsSelfAdjoint S' :=
      (IsSelfAdjoint.smul (star_trivial (1 / 2 : ℝ)) hP_sa).add (ℜ (e' • C)).2
    set He' : E →L[ℂ] E := (ℜ (e' • C) : E →L[ℂ] E)
    have hHe'_sa : IsSelfAdjoint He' := (ℜ (e' • C)).2
    have hHe'_norm : ‖He'‖ ≤ C.numericalRadius := by
      have hslice : He' = cartesianSlice C (-φ) := by
        dsimp [He', e']
        rw [← realPart_exp_neg_mul_I_smul C (-φ)]
        congr 2; simp [neg_mul]
      rw [hslice]; exact norm_cartesianSlice_le_numericalRadius C (-φ)
    have hanti_eq' : P ∘L He' + He' ∘L P = (ℜ (e' • (P ∘L C + C ∘L P)) : E →L[ℂ] E) := by
      ext x
      simp [He', realPart_apply_coe, star_eq_adjoint, adjoint_comp, hP_sa.adjoint_eq]
      module
    have hanti_norm' : ‖P ∘L He' + He' ∘L P‖ ≤ (P ∘L C + C ∘L P).numericalRadius := by
      rw [hanti_eq']
      have hslice : (ℜ (e' • (P ∘L C + C ∘L P)) : E →L[ℂ] E) =
          cartesianSlice (P ∘L C + C ∘L P) (-φ) := by
        dsimp [e']
        rw [← realPart_exp_neg_mul_I_smul (P ∘L C + C ∘L P) (-φ)]
        congr 2; simp [neg_mul]
      rw [hslice]; exact norm_cartesianSlice_le_numericalRadius (P ∘L C + C ∘L P) (-φ)
    have hS'2 : S' ^ 2 =
        ((1 / 4 : ℝ) • (P ^ 2) + He' ^ 2) + (1 / 2 : ℝ) • (P ∘L He' + He' ∘L P) := by
      have hmul : S' ^ 2 = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) • (P ^ 2) + He' ^ 2 +
          (1 / 2 : ℝ) • (P * He' + He' * P) := by
        dsimp [S']
        rw [sq, add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_assoc, mul_smul_comm,
          smul_add, ← sq, ← sq, ← sq]
        change (1 / 2 : ℝ) ^ 2 • P ^ 2 + (1 / 2 : ℝ) • (P * He') +
          ((1 / 2 : ℝ) • (He' * P) + He' ^ 2) = _
        rw [add_assoc, add_comm ((1 / 2 : ℝ) • (He' * P)) (He' ^ 2),
          add_left_comm ((1 / 2 : ℝ) • (P * He')) (He' ^ 2), ← add_assoc]
      norm_num at hmul ⊢
      exact hmul
    calc ‖S'‖ ^ 2
        = ‖S' ^ 2‖ := by rw [sq S', hS'_sa.norm_mul_self]
      _ ≤ ‖(1 / 4 : ℝ) • (P ^ 2) + He' ^ 2‖ + ‖(1 / 2 : ℝ) • (P ∘L He' + He' ∘L P)‖ := by
          rw [hS'2]; exact norm_add_le _ _
      _ ≤ (‖(1 / 4 : ℝ) • (P ^ 2)‖ + ‖He' ^ 2‖) + ‖(1 / 2 : ℝ) • (P ∘L He' + He' ∘L P)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = (1 / 4) * ‖P‖ ^ 2 + ‖He'‖ ^ 2 + (1 / 2) * ‖P ∘L He' + He' ∘L P‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), sq P, hP_sa.norm_mul_self,
            sq He', hHe'_sa.norm_mul_self]
      _ ≤ R := by
          dsimp [R]
          have hHe2 : ‖He'‖ ^ 2 ≤ C.numericalRadius ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hHe'_norm 2
          linarith
  have hsingle : ∀ (φ : ℝ) (x : E), ‖x‖ = 1 →
      RCLike.re ⟪x, (ℜ (Complex.exp (φ * Complex.I) • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ ≤
        (1 / 2) * √R := by
    intro φ x hx
    set e' : ℂ := Complex.exp (φ * Complex.I)
    have hre_inner : RCLike.re ⟪x, (ℜ (e' • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ =
        RCLike.re ⟪(A†) x, (e' • B) x⟫_ℂ := by
      rw [realPart_apply_coe, star_eq_adjoint, smul_apply, add_apply, smul_apply,
        map_smulₛₗ, adjoint_comp, smul_apply, smul_apply,
        comp_apply, comp_apply, ← Complex.coe_smul, inner_smul_right,
        inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right, ← adjoint_inner_left A (B x) x,
        adjoint_inner_right B x ((A†) x), ← inner_conj_symm (B x) ((A†) x),
        RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_ofReal_mul, Complex.add_re,
        Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_re,
        Complex.conj_im, Complex.conj_im]
      ring
    have hpol : 4 * RCLike.re ⟪(A†) x, (e' • B) x⟫_ℂ =
        ‖(e' • B + A†) x‖ ^ 2 - ‖(e' • B - A†) x‖ ^ 2 := by
      rw [add_apply, sub_apply, add_comm ((e' • B) x) ((A†) x),
        norm_add_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, RCLike.re_to_complex,
        ← inner_conj_symm ((e' • B) x) ((A†) x), Complex.conj_re]
      ring
    have hop_id' : (e' • B + A†) ∘L ((e' • B + A†)†) =
        (2 : ℝ) • ((1 / 2 : ℝ) • P + (ℜ (e' • C) : E →L[ℂ] E)) := by
      have he'_norm : ‖e'‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
      have he'_mul : e' * star e' = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, he'_norm, one_pow,
          Complex.ofReal_one]
      ext x
      simp only [P, C, sq, mul_def, modulus_comp_modulus, adjoint_adjoint, adjoint_comp,
        realPart_apply_coe, star_eq_adjoint, map_add, map_smulₛₗ, RingHom.id_apply,
        comp_apply, add_apply, smul_apply, smul_add, smul_smul]
      rw [mul_comm (starRingEnd ℂ e') e', ← Complex.star_def, he'_mul]
      module
    have hnorm_sum_sq : ‖e' • B + A†‖ ^ 2 ≤ 2 * √R := by
      have h1 : ‖(1 / 2 : ℝ) • P + (ℜ (e' • C) : E →L[ℂ] E)‖ ≤ √R :=
        Real.le_sqrt_of_sq_le (hS_norm_sq φ)
      have hadj_sq : ‖(e' • B + A†) ∘L ((e' • B + A†)†)‖ = ‖e' • B + A†‖ ^ 2 := by
        have h := norm_adjoint_comp_self ((e' • B + A†)†)
        rw [adjoint_adjoint] at h
        rw [h, LinearIsometryEquiv.norm_map, sq]
      rw [← hadj_sq, hop_id', norm_smul, Real.norm_of_nonneg (by positivity)]
      linarith
    have hx_le : ‖(e' • B + A†) x‖ ^ 2 ≤ ‖e' • B + A†‖ ^ 2 := by
      simpa [hx] using pow_le_pow_left₀ (norm_nonneg _) ((e' • B + A†).le_opNorm x) 2
    linarith [sq_nonneg ‖(e' • B - A†) x‖]
  set e : ℂ := Complex.exp (θ * Complex.I)
  have hsa : IsSelfAdjoint (ℜ (e • (A ∘L B)) : E →L[ℂ] E) := (ℜ (e • (A ∘L B))).2
  rw [← hsa.numericalRadius_eq_opNorm, numericalRadius_le_iff (by positivity)]
  intro x hx
  have hsym : starRingEnd ℂ ⟪x, (ℜ (e • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ =
      ⟪x, (ℜ (e • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ :=
    (inner_conj_symm _ _).trans (hsa.isSymmetric.apply_clm x x)
  have him : (⟪x, (ℜ (e • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp hsym
  have hnorm_re : ‖⟪x, (ℜ (e • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ‖ =
      |RCLike.re ⟪x, (ℜ (e • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ| := by
    rw [RCLike.re_to_complex, Complex.norm_def, Complex.normSq_apply, him, mul_zero, add_zero,
      ← sq, Real.sqrt_sq_eq_abs]
  rw [hnorm_re, abs_le]
  refine ⟨?_, hsingle θ x hx⟩
  have hneg_eq : -RCLike.re ⟪x, (ℜ (e • (A ∘L B)) : E →L[ℂ] E) x⟫_ℂ =
      RCLike.re ⟪x, (ℜ (Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) • (A ∘L B)) :
        E →L[ℂ] E) x⟫_ℂ := by
    have hexp_pi : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -e := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      dsimp [e]; ring
    rw [hexp_pi, neg_smul, map_neg, NegMemClass.coe_neg, neg_apply, inner_neg_right, map_neg]
  have hlow := hsingle (θ + Real.pi) x hx
  rw [← hneg_eq] at hlow
  linarith

/-- Unscaled two-operator product numerical radius inequality (`\eqref{15}`, line 569):
`w(A B) ≤ (1 / 2) √((1 / 4) ‖|A|^2 + |B†|^2‖^2 + w(B A)^2 +`
`(1 / 2) w((|A|^2 + |B†|^2) B A + B A (|A|^2 + |B†|^2)))`. -/
theorem numericalRadius_mul_le_sqrt_quarter_opNorm_sq_add (A B : E →L[ℂ] E) :
    (A ∘L B).numericalRadius ≤
      (1 / 2) * √((1 / 4) * ‖A.modulus ^ 2 + (B†).modulus ^ 2‖ ^ 2 +
        (B ∘L A).numericalRadius ^ 2 +
        (1 / 2) * ((A.modulus ^ 2 + (B†).modulus ^ 2) ∘L (B ∘L A) +
          (B ∘L A) ∘L (A.modulus ^ 2 + (B†).modulus ^ 2)).numericalRadius) := by
  rw [numericalRadius_eq_sSup_norm_cartesianSlice (A ∘L B)]
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨θ, rfl⟩
  dsimp only
  have hslice : cartesianSlice (A ∘L B) θ =
      (ℜ (Complex.exp ((-θ : ℝ) * Complex.I) • (A ∘L B)) : E →L[ℂ] E) := by
    rw [← realPart_exp_neg_mul_I_smul (A ∘L B) θ]
    congr 2; simp only [Complex.ofReal_neg, neg_mul]
  rw [hslice]
  exact norm_realPart_exp_mul_le_sqrt_quarter A B (-θ)

/-- Theorem 2.7 (`\label{18}`, line 544): norm-scaled two-operator product numerical radius
inequality. -/
theorem numericalRadius_mul_le_scaled_sqrt (A B : E →L[ℂ] E) :
    (A ∘L B).numericalRadius ≤
      (1 / 2) * √((1 / 4) *
          ‖((‖B‖ / ‖A‖ : ℝ) : ℂ) • (A.modulus ^ 2) +
            ((‖A‖ / ‖B‖ : ℝ) : ℂ) • ((B†).modulus ^ 2)‖ ^ 2 +
        (B ∘L A).numericalRadius ^ 2 +
        (1 / 2) *
          ((((‖B‖ / ‖A‖ : ℝ) : ℂ) • (A.modulus ^ 2) +
              ((‖A‖ / ‖B‖ : ℝ) : ℂ) • ((B†).modulus ^ 2)) ∘L (B ∘L A) +
            (B ∘L A) ∘L
              (((‖B‖ / ‖A‖ : ℝ) : ℂ) • (A.modulus ^ 2) +
                ((‖A‖ / ‖B‖ : ℝ) : ℂ) • ((B†).modulus ^ 2))).numericalRadius) := by
  by_cases hA : A = 0
  · simp [hA]
  by_cases hB : B = 0
  · simp [hB]
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  set r₁ : ℝ := Real.sqrt (‖B‖ / ‖A‖)
  set r₂ : ℝ := Real.sqrt (‖A‖ / ‖B‖)
  have hr₁_sq : r₁ ^ 2 = ‖B‖ / ‖A‖ := Real.sq_sqrt (div_nonneg hB_pos.le hA_pos.le)
  have hr₂_sq : r₂ ^ 2 = ‖A‖ / ‖B‖ := Real.sq_sqrt (div_nonneg hA_pos.le hB_pos.le)
  have hr₁₂ : r₁ * r₂ = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hB_pos.le hA_pos.le),
      div_mul_div_cancel₀ hA_pos.ne', div_self hB_pos.ne', Real.sqrt_one]
  set A' : E →L[ℂ] E := (r₁ : ℂ) • A
  set B' : E →L[ℂ] E := (r₂ : ℂ) • B
  have hAB : A' ∘L B' = A ∘L B := by
    simp only [A', B', smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul]
    rw [mul_comm r₂ r₁, hr₁₂, Complex.ofReal_one, one_smul]
  have hBA : B' ∘L A' = B ∘L A := by
    simp only [A', B', smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul]
    rw [hr₁₂, Complex.ofReal_one, one_smul]
  have hmodA' : A'.modulus ^ 2 = ((‖B‖ / ‖A‖ : ℝ) : ℂ) • (A.modulus ^ 2) := by
    rw [sq, mul_def, modulus_comp_modulus, sq, mul_def, modulus_comp_modulus]
    change ((r₁ : ℂ) • A)† ∘L ((r₁ : ℂ) • A) = _
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul, ← sq, hr₁_sq]
  have hmodB' : (B'†).modulus ^ 2 = ((‖A‖ / ‖B‖ : ℝ) : ℂ) • ((B†).modulus ^ 2) := by
    rw [sq, mul_def, modulus_comp_modulus, adjoint_adjoint, sq, mul_def, modulus_comp_modulus,
      adjoint_adjoint]
    change ((r₂ : ℂ) • B) ∘L (((r₂ : ℂ) • B)†) = _
    rw [ContinuousLinearMap.adjoint.map_smulₛₗ, starRingEnd_apply, Complex.star_def,
      Complex.conj_ofReal, smul_comp, comp_smul, smul_smul, ← Complex.ofReal_mul, ← sq, hr₂_sq]
  have h := numericalRadius_mul_le_sqrt_quarter_opNorm_sq_add A' B'
  rwa [hAB, hBA, hmodA', hmodB'] at h

end ScaledProductBounds

section AluthgeBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Norm identity (`\eqref{4}`, line 610): for every `T : E →L[ℂ] E` and `0 ≤ t ≤ 1`,
`‖‖T‖^{2t-1} |T|^{2(1-t)} + ‖T‖^{1-2t} |T|^{2t}‖ = 2 ‖T‖`. -/
theorem opNorm_rpow_opNorm_smul_rpow_modulus_add_eq_two_mul (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
        ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))‖ = 2 * ‖T‖ := by
  by_cases hT : T = 0
  · subst hT
    simp only [norm_zero, modulus_zero, mul_zero]
    have h1 : (((0 : ℝ) ^ (2 * t - 1) : ℝ) : ℂ) • ((0 : E →L[ℂ] E) ^ (2 * (1 - t))) = 0 := by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · have hpow0 : (0 : E →L[ℂ] E) ^ (2 * (1 - (1 : ℝ))) = 1 := by
          rw [sub_self, mul_zero, CFC.rpow_zero _ le_rfl]
        rw [hpow0, show (2 * (1 : ℝ) - 1) = 1 by norm_num, Real.rpow_one, Complex.ofReal_zero,
          zero_smul]
      · have hpow : (0 : E →L[ℂ] E) ^ (2 * (1 - t)) = 0 := by
          rw [← norm_le_zero_iff]
          calc ‖(0 : E →L[ℂ] E) ^ (2 * (1 - t))‖
              ≤ ‖(0 : E →L[ℂ] E)‖ ^ (2 * (1 - t)) := norm_rpow_le le_rfl (by linarith)
            _ = 0 := by rw [norm_zero, Real.zero_rpow (by linarith)]
        rw [hpow, smul_zero]
    have h2 : (((0 : ℝ) ^ (1 - 2 * t) : ℝ) : ℂ) • ((0 : E →L[ℂ] E) ^ (2 * t)) = 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · have hpow0 : (0 : E →L[ℂ] E) ^ (2 * (0 : ℝ)) = 1 := by
          rw [mul_zero, CFC.rpow_zero _ le_rfl]
        rw [hpow0, show (1 - 2 * (0 : ℝ)) = 1 by norm_num, Real.rpow_one, Complex.ofReal_zero,
          zero_smul]
      · have hpow : (0 : E →L[ℂ] E) ^ (2 * t) = 0 := by
          rw [← norm_le_zero_iff]
          calc ‖(0 : E →L[ℂ] E) ^ (2 * t)‖
              ≤ ‖(0 : E →L[ℂ] E)‖ ^ (2 * t) := norm_rpow_le le_rfl (by linarith)
            _ = 0 := by rw [norm_zero, Real.zero_rpow (by linarith)]
        rw [hpow, smul_zero]
    rw [h1, h2, add_zero, norm_zero]
  · have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    set P : E →L[ℂ] E :=
      ((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
        ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))
    refine le_antisymm ?_ ?_
    · calc ‖P‖
          ≤ ‖((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t)))‖ +
              ‖((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))‖ := norm_add_le _ _
        _ ≤ ‖T‖ ^ (2 * t - 1) * (‖T.modulus‖ ^ (2 * (1 - t))) +
              ‖T‖ ^ (1 - 2 * t) * (‖T.modulus‖ ^ (2 * t)) := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
              Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
            exact add_le_add
              (mul_le_mul_of_nonneg_left
                (norm_rpow_le T.modulus_nonneg (mul_nonneg zero_le_two h1t))
                (Real.rpow_nonneg hpos.le _))
              (mul_le_mul_of_nonneg_left
                (norm_rpow_le T.modulus_nonneg (mul_nonneg zero_le_two ht.1))
                (Real.rpow_nonneg hpos.le _))
        _ = ‖T‖ ^ ((2 * t - 1) + 2 * (1 - t)) + ‖T‖ ^ ((1 - 2 * t) + 2 * t) := by
            rw [norm_modulus, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
        _ = 2 * ‖T‖ := by
            ring_nf; rw [Real.rpow_one]
    · have hP_sa : IsSelfAdjoint P := by
        have h1 : IsSelfAdjoint (T.modulus ^ (2 * (1 - t))) :=
          (CFC.rpow_nonneg (a := T.modulus) (y := 2 * (1 - t))).isSelfAdjoint
        have h2 : IsSelfAdjoint (T.modulus ^ (2 * t)) :=
          (CFC.rpow_nonneg (a := T.modulus) (y := 2 * t)).isSelfAdjoint
        exact (IsSelfAdjoint.smul (star_trivial (‖T‖ ^ (2 * t - 1))) h1).add
          (IsSelfAdjoint.smul (star_trivial (‖T‖ ^ (1 - 2 * t))) h2)
      have hmod_le : 2 * ‖T.modulus‖ ≤ ‖P‖ := by
        rw [← T.isSelfAdjoint_modulus.numericalRadius_eq_opNorm, ← hP_sa.numericalRadius_eq_opNorm]
        have h2mod : ((2 : ℂ) • T.modulus).numericalRadius ≤ P.numericalRadius := by
          rw [numericalRadius_le_iff P.numericalRadius_nonneg]
          intro x hx
          have hmod_quad : ⟪x, ((2 : ℂ) • T.modulus) x⟫_ℂ =
              ((2 * RCLike.re ⟪(T.modulus ^ (1 - t)) x, (T.modulus ^ t) x⟫_ℂ : ℝ) : ℂ) := by
            have h1 : (T.modulus ^ (1 - t)) ∘L (T.modulus ^ t) = T.modulus := by
              rw [← rpow_add_of_nonneg T.modulus_nonneg h1t ht.1, sub_add_cancel,
                CFC.rpow_one T.modulus T.modulus_nonneg]
            have hsa1 : IsSelfAdjoint (T.modulus ^ (1 - t)) :=
              (CFC.rpow_nonneg (a := T.modulus) (y := 1 - t)).isSelfAdjoint
            have hre : ⟪(T.modulus ^ (1 - t)) x, (T.modulus ^ t) x⟫_ℂ =
                ⟪T.modulus x, x⟫_ℂ := by
              rw [hsa1.isSymmetric.apply_clm, ← comp_apply, h1,
                T.isSelfAdjoint_modulus.isSymmetric.apply_clm x x]
            have hsym' : starRingEnd ℂ ⟪x, T.modulus x⟫_ℂ = ⟪x, T.modulus x⟫_ℂ :=
              (inner_conj_symm _ _).trans (T.isSelfAdjoint_modulus.isSymmetric.apply_clm x x)
            have hreal : ⟪x, T.modulus x⟫_ℂ = ((⟪x, T.modulus x⟫_ℂ).re : ℂ) :=
              (Complex.conj_eq_iff_re.mp hsym').symm
            rw [smul_apply, inner_smul_right, hre, ← inner_conj_symm (T.modulus x) x, hsym',
              RCLike.re_to_complex, Complex.ofReal_mul, Complex.ofReal_ofNat]
            congr 1
          have hP_quad : RCLike.re ⟪P x, x⟫_ℂ =
              ‖T‖ ^ (2 * t - 1) * ‖(T.modulus ^ (1 - t)) x‖ ^ 2 +
                ‖T‖ ^ (1 - 2 * t) * ‖(T.modulus ^ t) x‖ ^ 2 := by
            simp only [P, add_apply, smul_apply, inner_add_left, inner_smul_left,
              Complex.add_re, RCLike.re_to_complex, Complex.conj_ofReal, Complex.re_ofReal_mul]
            rw [← RCLike.re_to_complex, ← RCLike.re_to_complex,
              T.modulus.norm_rpow_apply_sq T.modulus_nonneg h1t x,
              T.modulus.norm_rpow_apply_sq T.modulus_nonneg ht.1 x]
          have ham : 2 * RCLike.re ⟪(T.modulus ^ (1 - t)) x, (T.modulus ^ t) x⟫_ℂ ≤
              RCLike.re ⟪P x, x⟫_ℂ := by
            have hcs : RCLike.re ⟪(T.modulus ^ (1 - t)) x, (T.modulus ^ t) x⟫_ℂ ≤
                ‖(T.modulus ^ (1 - t)) x‖ * ‖(T.modulus ^ t) x‖ :=
              (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
            have hpow_prod : ‖T‖ ^ (t - 1 / 2) * ‖T‖ ^ (1 / 2 - t) = 1 := by
              rw [← Real.rpow_add hpos]; ring_nf; exact Real.rpow_zero _
            have hsq1 : (‖T‖ ^ (t - 1 / 2)) ^ 2 = ‖T‖ ^ (2 * t - 1) := by
              rw [← Real.rpow_ofNat, ← Real.rpow_mul hpos.le]; congr 1; ring
            have hsq2 : (‖T‖ ^ (1 / 2 - t)) ^ 2 = ‖T‖ ^ (1 - 2 * t) := by
              rw [← Real.rpow_ofNat, ← Real.rpow_mul hpos.le]; congr 1; ring
            have hprod_eq :
                (‖T‖ ^ (t - 1 / 2) * ‖(T.modulus ^ (1 - t)) x‖) *
                    (‖T‖ ^ (1 / 2 - t) * ‖(T.modulus ^ t) x‖) =
                  ‖(T.modulus ^ (1 - t)) x‖ * ‖(T.modulus ^ t) x‖ := by
              calc _ = (‖T‖ ^ (t - 1 / 2) * ‖T‖ ^ (1 / 2 - t)) *
                      (‖(T.modulus ^ (1 - t)) x‖ * ‖(T.modulus ^ t) x‖) := by ring
                _ = ‖(T.modulus ^ (1 - t)) x‖ * ‖(T.modulus ^ t) x‖ := by
                      rw [hpow_prod, one_mul]
            have hsq_nonneg : 0 ≤ (‖T‖ ^ (t - 1 / 2) * ‖(T.modulus ^ (1 - t)) x‖ -
                ‖T‖ ^ (1 / 2 - t) * ‖(T.modulus ^ t) x‖) ^ 2 := sq_nonneg _
            rw [hP_quad, ← hsq1, ← hsq2]
            linarith [hprod_eq]
          have hP_re_le : RCLike.re ⟪P x, x⟫_ℂ ≤ P.numericalRadius := by
            rw [← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re]
            refine (Complex.re_le_norm _).trans ?_
            simpa [hx] using P.norm_inner_apply_self_le_numericalRadius x
          have hre_nn : 0 ≤ RCLike.re ⟪(T.modulus ^ (1 - t)) x, (T.modulus ^ t) x⟫_ℂ := by
            have h1 : (T.modulus ^ (1 - t)) ∘L (T.modulus ^ t) = T.modulus := by
              rw [← rpow_add_of_nonneg T.modulus_nonneg h1t ht.1, sub_add_cancel,
                CFC.rpow_one T.modulus T.modulus_nonneg]
            have hsa1 : IsSelfAdjoint (T.modulus ^ (1 - t)) :=
              (CFC.rpow_nonneg (a := T.modulus) (y := 1 - t)).isSelfAdjoint
            rw [hsa1.isSymmetric.apply_clm, ← comp_apply, h1, ← inner_conj_symm,
              RCLike.re_to_complex, Complex.conj_re]
            simpa [reApplyInnerSelf_apply] using T.isPositive_modulus.2 x
          rw [hmod_quad, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        rw [numericalRadius_smul, Complex.norm_ofNat] at h2mod
        exact h2mod
      rwa [norm_modulus] at hmod_le

private lemma polarFactor_comp_rpow_modulus_sq_anticomm_generalizedAluthgeTransform
    (T : E →L[ℂ] E) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let A : E →L[ℂ] E := T.polarFactor ∘L (T.modulus ^ (1 - t))
    (A.modulus ^ 2) ∘L generalizedAluthgeTransform T t +
        generalizedAluthgeTransform T t ∘L (A.modulus ^ 2) =
      (T.modulus ^ (2 * (1 - t))) ∘L generalizedAluthgeTransform T t +
        generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * (1 - t))) := by
  intro A
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsa : IsSelfAdjoint (T.modulus ^ (1 - t)) :=
    (CFC.rpow_nonneg (a := T.modulus) (y := 1 - t)).isSelfAdjoint
  have hA_mod_sq : A.modulus ^ 2 =
      (T.modulus ^ (1 - t)) ∘L (T.polarFactor† ∘L T.polarFactor) ∘L (T.modulus ^ (1 - t)) := by
    rw [sq, mul_def, modulus_comp_modulus]
    dsimp [A]
    rw [adjoint_comp, hsa.adjoint_eq, comp_assoc, comp_assoc]
  rcases eq_or_lt_of_le h1t with h0 | hgt
  · have ht1 : t = 1 := by linarith
    subst ht1
    have hA2_t1 : A.modulus ^ 2 = T.polarFactor† ∘L T.polarFactor := by
      rw [hA_mod_sq, sub_self, CFC.rpow_zero _ T.modulus_nonneg, one_def, comp_id, id_comp]
    have hproj_L : (T.polarFactor† ∘L T.polarFactor) ∘L generalizedAluthgeTransform T 1 =
        generalizedAluthgeTransform T 1 := by
      have h1 := polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos (T†) zero_lt_one
      simp only [polarFactor_adjoint, adjoint_adjoint, CFC.rpow_one _ T.modulus_nonneg,
        CFC.rpow_one _ (T†).modulus_nonneg] at h1
      have hpf1 : T.polarFactor ∘L T.modulus = (T†).modulus ∘L T.polarFactor := by simp
      dsimp [generalizedAluthgeTransform]
      rw [sub_self, CFC.rpow_zero _ T.modulus_nonneg, CFC.rpow_one _ T.modulus_nonneg,
        one_def, comp_id]
      calc (T.polarFactor† ∘L T.polarFactor) ∘L (T.modulus ∘L T.polarFactor)
          = (T.polarFactor† ∘L (T.polarFactor ∘L T.modulus)) ∘L T.polarFactor := by
            simp only [comp_assoc]
        _ = (T.polarFactor† ∘L ((T†).modulus ∘L T.polarFactor)) ∘L T.polarFactor := by
            rw [hpf1]
        _ = (T.polarFactor† ∘L (T†).modulus ∘L T.polarFactor) ∘L T.polarFactor := by
            simp only [comp_assoc]
        _ = T.modulus ∘L T.polarFactor := by rw [h1]
    have hproj_R : generalizedAluthgeTransform T 1 ∘L (T.polarFactor† ∘L T.polarFactor) =
        generalizedAluthgeTransform T 1 := by
      dsimp [generalizedAluthgeTransform]
      rw [sub_self, CFC.rpow_zero _ T.modulus_nonneg, CFC.rpow_one _ T.modulus_nonneg,
        one_def, comp_id]
      calc (T.modulus ∘L T.polarFactor) ∘L (T.polarFactor† ∘L T.polarFactor)
          = T.modulus ∘L (T.polarFactor ∘L T.polarFactor† ∘L T.polarFactor) := by
            simp only [comp_assoc]
        _ = T.modulus ∘L T.polarFactor := by
            rw [T.isPartialIsometry_polarFactor.comp_adjoint_comp]
    rw [hA2_t1, sub_self, mul_zero, CFC.rpow_zero _ T.modulus_nonneg, hproj_L, hproj_R]
    simp only [one_def, id_comp, comp_id]
  · have hA2_eq : A.modulus ^ 2 = T.modulus ^ (2 * (1 - t)) := by
      have hint : (T.polarFactor† ∘L T.polarFactor) ∘L (T.modulus ^ (1 - t)) =
          T.modulus ^ (1 - t) := by
        have h1 := polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos (T†) hgt
        simp only [polarFactor_adjoint, adjoint_adjoint] at h1
        calc (T.polarFactor† ∘L T.polarFactor) ∘L (T.modulus ^ (1 - t))
            = T.polarFactor† ∘L (T.polarFactor ∘L (T.modulus ^ (1 - t))) := by
              simp only [comp_assoc]
          _ = T.polarFactor† ∘L ((T†).modulus ^ (1 - t)) ∘L T.polarFactor := by
              rw [polarFactor_comp_rpow_modulus T h1t]
          _ = T.modulus ^ (1 - t) := h1
      calc A.modulus ^ 2
          = (T.modulus ^ (1 - t)) ∘L
              ((T.polarFactor† ∘L T.polarFactor) ∘L (T.modulus ^ (1 - t))) := by
            rw [hA_mod_sq]
        _ = (T.modulus ^ (1 - t)) ∘L (T.modulus ^ (1 - t)) := by rw [hint]
        _ = T.modulus ^ (2 * (1 - t)) := by
            rw [← rpow_add_of_nonneg T.modulus_nonneg h1t h1t, ← two_mul]
    rw [hA2_eq]

/-- Theorem 2.8 (`\label{9}`, line 602): generalized Aluthge transform numerical radius bound. -/
theorem numericalRadius_le_generalizedAluthgeTransform_bound (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤
      (1 / 2) * √(‖T‖ ^ 2 + (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
        (1 / 2) *
          ((((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
              ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))) ∘L
            generalizedAluthgeTransform T t +
            generalizedAluthgeTransform T t ∘L
              (((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
                ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t)))).numericalRadius) := by
  by_cases hT : T = 0
  · simp [hT]
  · have hpos : 0 < ‖T‖ := norm_pos_iff.mpr hT
    obtain ⟨y₀, hy₀⟩ : ∃ y : E, T y ≠ 0 := by
      by_contra hall; push Not at hall; exact hT (ext hall)
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    set A : E →L[ℂ] E := T.polarFactor ∘L (T.modulus ^ (1 - t))
    set B : E →L[ℂ] E := T.modulus ^ t
    have hAB : A ∘L B = T := by
      dsimp [A, B]
      rw [comp_assoc, ← rpow_add_of_nonneg T.modulus_nonneg h1t ht.1, sub_add_cancel,
        CFC.rpow_one T.modulus T.modulus_nonneg, polarFactor_comp_modulus]
    have hBA : B ∘L A = generalizedAluthgeTransform T t := by
      dsimp [A, B, generalizedAluthgeTransform]
    have hB_norm : ‖B‖ = ‖T‖ ^ t := by
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · dsimp [B]; rw [CFC.rpow_zero _ T.modulus_nonneg, Real.rpow_zero]
        refine le_antisymm ContinuousLinearMap.norm_id_le ?_
        have hy₀_ne : y₀ ≠ 0 := fun h ↦ hy₀ (by simp [h])
        have h1y : ‖y₀‖ ≤ ‖(1 : E →L[ℂ] E)‖ * ‖y₀‖ := by
          simpa using (1 : E →L[ℂ] E).le_opNorm y₀
        exact le_of_mul_le_mul_right (by simpa using h1y) (norm_pos_iff.mpr hy₀_ne)
      · dsimp [B]; rw [norm_rpow_of_pos T.modulus_nonneg hgt, norm_modulus]
    have hA_norm : ‖A‖ = ‖T‖ ^ (1 - t) := by
      have hsq : ‖A‖ ^ 2 = ‖T‖ ^ (2 * (1 - t)) := by
        rcases eq_or_lt_of_le h1t with h0 | hgt
        · have ht1 : t = 1 := by linarith
          subst ht1
          have hA_eq : A = T.polarFactor := by
            dsimp [A]; rw [sub_self, CFC.rpow_zero _ T.modulus_nonneg, one_def, comp_id]
          have hpf_norm : ‖T.polarFactor‖ = 1 := by
            refine le_antisymm (norm_polarFactor_le_one T) ?_
            have hTy : ‖T y₀‖ ≤ ‖T.polarFactor‖ * ‖T y₀‖ := by
              calc ‖T y₀‖ = ‖T.polarFactor (T.modulus y₀)‖ := by
                    rw [← comp_apply, polarFactor_comp_modulus]
                _ ≤ ‖T.polarFactor‖ * ‖T.modulus y₀‖ := T.polarFactor.le_opNorm _
                _ = ‖T.polarFactor‖ * ‖T y₀‖ := by rw [T.norm_modulus_apply]
            exact le_of_mul_le_mul_right (by simpa using hTy) (norm_pos_iff.mpr hy₀)
          rw [hA_eq, hpf_norm, show 2 * (1 - (1 : ℝ)) = 0 by norm_num, Real.rpow_zero]
          norm_num
        · rw [sq, ← norm_adjoint_comp_self]
          dsimp [A]
          rw [adjoint_comp,
            (CFC.rpow_nonneg (a := T.modulus) (y := 1 - t)).isSelfAdjoint.adjoint_eq]
          have hint : T.polarFactor† ∘L T.polarFactor ∘L (T.modulus ^ (1 - t)) =
              T.modulus ^ (1 - t) := by
            have h1 := polarFactor_comp_rpow_modulus_comp_adjoint_polarFactor_of_pos (T†) hgt
            simp only [polarFactor_adjoint, adjoint_adjoint] at h1
            rw [polarFactor_comp_rpow_modulus T h1t, h1]
          rw [comp_assoc, hint, ← rpow_add_of_nonneg T.modulus_nonneg h1t h1t, ← two_mul,
            norm_rpow_of_pos T.modulus_nonneg (mul_pos zero_lt_two hgt), norm_modulus]
      have hpow : (‖T‖ ^ (1 - t)) ^ 2 = ‖T‖ ^ (2 * (1 - t)) := by
        rw [← Real.rpow_ofNat, ← Real.rpow_mul hpos.le]; congr 1; ring
      exact (sq_eq_sq₀ (norm_nonneg _) (Real.rpow_nonneg hpos.le _)).mp (hsq.trans hpow.symm)
    have hratio1 : ‖B‖ / ‖A‖ = ‖T‖ ^ (2 * t - 1) := by
      rw [hB_norm, hA_norm, ← Real.rpow_sub hpos]; congr 1; ring
    have hratio2 : ‖A‖ / ‖B‖ = ‖T‖ ^ (1 - 2 * t) := by
      rw [hA_norm, hB_norm, ← Real.rpow_sub hpos]; congr 1; ring
    have hB_mod_sq : (B†).modulus ^ 2 = T.modulus ^ (2 * t) := by
      have hsa : IsSelfAdjoint B := (CFC.rpow_nonneg (a := T.modulus) (y := t)).isSelfAdjoint
      rw [hsa.adjoint_eq, sq, mul_def, modulus_comp_modulus, hsa.adjoint_eq]
      dsimp [B]
      rw [← rpow_add_of_nonneg T.modulus_nonneg ht.1 ht.1, ← two_mul]
    have hmain := numericalRadius_mul_le_scaled_sqrt A B
    rw [hAB, hBA, hratio1, hratio2, hB_mod_sq] at hmain
    set c₁ : ℂ := ((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ)
    set c₂ : ℂ := ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ)
    set H_ideal : E →L[ℂ] E :=
      c₁ • (T.modulus ^ (2 * (1 - t))) + c₂ • (T.modulus ^ (2 * t))
    set H_act : E →L[ℂ] E :=
      c₁ • (A.modulus ^ 2) + c₂ • (T.modulus ^ (2 * t))
    have hcomm_eq : H_act ∘L generalizedAluthgeTransform T t +
        generalizedAluthgeTransform T t ∘L H_act =
        H_ideal ∘L generalizedAluthgeTransform T t +
          generalizedAluthgeTransform T t ∘L H_ideal := by
      have hanti := polarFactor_comp_rpow_modulus_sq_anticomm_generalizedAluthgeTransform T ht
      dsimp only at hanti
      simp only [H_act, H_ideal, add_comp, comp_add, smul_comp, comp_smul]
      calc (c₁ • ((A.modulus ^ 2) ∘L generalizedAluthgeTransform T t) +
              c₂ • ((T.modulus ^ (2 * t)) ∘L generalizedAluthgeTransform T t)) +
            (c₁ • (generalizedAluthgeTransform T t ∘L (A.modulus ^ 2)) +
              c₂ • (generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * t))))
          = c₁ • ((A.modulus ^ 2) ∘L generalizedAluthgeTransform T t +
              generalizedAluthgeTransform T t ∘L (A.modulus ^ 2)) +
            (c₂ • ((T.modulus ^ (2 * t)) ∘L generalizedAluthgeTransform T t) +
              c₂ • (generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * t)))) := by module
        _ = c₁ • ((T.modulus ^ (2 * (1 - t))) ∘L generalizedAluthgeTransform T t +
              generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * (1 - t)))) +
            (c₂ • ((T.modulus ^ (2 * t)) ∘L generalizedAluthgeTransform T t) +
              c₂ • (generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * t)))) := by rw [hanti]
        _ = _ := by module
    have hnorm_H_act : ‖H_act‖ ≤ 2 * ‖T‖ := by
      have hA2_le : ‖A.modulus ^ 2‖ ≤ ‖T‖ ^ (2 * (1 - t)) := by
        rw [sq, A.isSelfAdjoint_modulus.norm_mul_self, norm_modulus, hA_norm,
          ← Real.rpow_ofNat, ← Real.rpow_mul hpos.le]
        exact le_of_eq (by congr 1; ring)
      calc ‖H_act‖
          ≤ ‖((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (A.modulus ^ 2)‖ +
              ‖((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))‖ := norm_add_le _ _
        _ ≤ ‖T‖ ^ (2 * t - 1) * (‖T‖ ^ (2 * (1 - t))) +
              ‖T‖ ^ (1 - 2 * t) * (‖T‖ ^ (2 * t)) := by
            rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _),
              Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
            refine add_le_add
              (mul_le_mul_of_nonneg_left hA2_le (Real.rpow_nonneg hpos.le _))
              (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hpos.le _))
            simpa [norm_modulus] using norm_rpow_le T.modulus_nonneg (mul_nonneg zero_le_two ht.1)
        _ = ‖T‖ ^ ((2 * t - 1) + 2 * (1 - t)) + ‖T‖ ^ ((1 - 2 * t) + 2 * t) := by
            rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        _ = 2 * ‖T‖ := by
            ring_nf; rw [Real.rpow_one]
    have h4_eq : (1 / 4 : ℝ) * ‖H_act‖ ^ 2 ≤ ‖T‖ ^ 2 := by
      have hsq : ‖H_act‖ ^ 2 ≤ (2 * ‖T‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_H_act 2
      linarith
    have hR_le : (1 / 4) * ‖H_act‖ ^ 2 + (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
        (1 / 2) * (H_act ∘L generalizedAluthgeTransform T t +
          generalizedAluthgeTransform T t ∘L H_act).numericalRadius ≤
        ‖T‖ ^ 2 + (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
        (1 / 2) * (H_ideal ∘L generalizedAluthgeTransform T t +
          generalizedAluthgeTransform T t ∘L H_ideal).numericalRadius := by
      rw [hcomm_eq]
      linarith
    exact hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR_le) (by positivity))

/-- Remark 2.4 (first inequality, lines 643–645): the upper bound of Theorem 2.8 is
bounded above by `(1 / 2) * (‖T‖ + w(T̃_t))`. -/
theorem numericalRadius_generalizedAluthgeTransform_bound_le_half_add (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2) * √(‖T‖ ^ 2 + (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
        (1 / 2) *
          ((((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
              ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))) ∘L
            generalizedAluthgeTransform T t +
            generalizedAluthgeTransform T t ∘L
              (((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
                ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t)))).numericalRadius) ≤
      (1 / 2) * (‖T‖ + (generalizedAluthgeTransform T t).numericalRadius) := by
  set H : E →L[ℂ] E :=
    ((‖T‖ ^ (2 * t - 1) : ℝ) : ℂ) • (T.modulus ^ (2 * (1 - t))) +
      ((‖T‖ ^ (1 - 2 * t) : ℝ) : ℂ) • (T.modulus ^ (2 * t))
  set Tt : E →L[ℂ] E := generalizedAluthgeTransform T t
  have hH_sa : IsSelfAdjoint H := by
    have h1 : IsSelfAdjoint (T.modulus ^ (2 * (1 - t))) :=
      (CFC.rpow_nonneg (a := T.modulus) (y := 2 * (1 - t))).isSelfAdjoint
    have h2 : IsSelfAdjoint (T.modulus ^ (2 * t)) :=
      (CFC.rpow_nonneg (a := T.modulus) (y := 2 * t)).isSelfAdjoint
    exact (IsSelfAdjoint.smul (star_trivial (‖T‖ ^ (2 * t - 1))) h1).add
      (IsSelfAdjoint.smul (star_trivial (‖T‖ ^ (1 - 2 * t))) h2)
  have hanti : (H ∘L Tt + Tt ∘L H).numericalRadius ≤ 2 * Tt.numericalRadius * ‖H‖ := by
    have h := numericalRadius_add_adjoint_mul_le Tt H
    rwa [hH_sa.adjoint_eq, add_comm] at h
  have hH_norm : ‖H‖ = 2 * ‖T‖ := opNorm_rpow_opNorm_smul_rpow_modulus_add_eq_two_mul T ht
  have hinside : ‖T‖ ^ 2 + Tt.numericalRadius ^ 2 + (1 / 2) * (H ∘L Tt + Tt ∘L H).numericalRadius ≤
      (‖T‖ + Tt.numericalRadius) ^ 2 := by
    rw [hH_norm] at hanti
    nlinarith [norm_nonneg T, Tt.numericalRadius_nonneg]
  have hsqrt : √(‖T‖ ^ 2 + Tt.numericalRadius ^ 2 + (1 / 2) * (H ∘L Tt + Tt ∘L H).numericalRadius) ≤
      ‖T‖ + Tt.numericalRadius := by
    rw [← Real.sqrt_sq (add_nonneg (norm_nonneg T) Tt.numericalRadius_nonneg)]
    exact Real.sqrt_le_sqrt hinside
  exact mul_le_mul_of_nonneg_left hsqrt (by positivity)

/-- Remark 2.4 (second inequality, Abu-Omar–Kittaneh / Yamazaki `\eqref{eq_yam_1}`, line 649):
`w(T) ≤ (1 / 2) * (‖T‖ + w(T̃_t))`. -/
theorem numericalRadius_le_half_opNorm_add_generalizedAluthgeTransform (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤
      (1 / 2) * (‖T‖ + (generalizedAluthgeTransform T t).numericalRadius) :=
  (numericalRadius_le_generalizedAluthgeTransform_bound T ht).trans
    (numericalRadius_generalizedAluthgeTransform_bound_le_half_add T ht)

/-- Remark 2.5 (first inequality, line 660): unscaled generalized Aluthge transform bound
obtained from `\eqref{15}`. -/
theorem numericalRadius_le_generalizedAluthgeTransform_unscaled_bound (T : E →L[ℂ] E) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    T.numericalRadius ≤
      (1 / 2) * √((1 / 4) * ‖T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ ^ 2 +
        (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
        (1 / 2) *
          (((T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)) ∘L
              generalizedAluthgeTransform T t) +
            (generalizedAluthgeTransform T t ∘L
              (T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)))).numericalRadius) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  set A : E →L[ℂ] E := T.polarFactor ∘L (T.modulus ^ (1 - t))
  set B : E →L[ℂ] E := T.modulus ^ t
  have hAB : A ∘L B = T := by
    dsimp [A, B]
    rw [comp_assoc, ← rpow_add_of_nonneg T.modulus_nonneg h1t ht.1, sub_add_cancel,
      CFC.rpow_one T.modulus T.modulus_nonneg, polarFactor_comp_modulus]
  have hBA : B ∘L A = generalizedAluthgeTransform T t := by
    dsimp [A, B, generalizedAluthgeTransform]
  have hB_mod_sq : (B†).modulus ^ 2 = T.modulus ^ (2 * t) := by
    have hsa : IsSelfAdjoint B := (CFC.rpow_nonneg (a := T.modulus) (y := t)).isSelfAdjoint
    rw [hsa.adjoint_eq, sq, mul_def, modulus_comp_modulus, hsa.adjoint_eq]
    dsimp [B]
    rw [← rpow_add_of_nonneg T.modulus_nonneg ht.1 ht.1, ← two_mul]
  have hmain := numericalRadius_mul_le_sqrt_quarter_opNorm_sq_add A B
  rw [hAB, hBA, hB_mod_sq] at hmain
  set H_ideal : E →L[ℂ] E := T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)
  set H_act : E →L[ℂ] E := A.modulus ^ 2 + T.modulus ^ (2 * t)
  have hcomm_eq : H_act ∘L generalizedAluthgeTransform T t +
      generalizedAluthgeTransform T t ∘L H_act =
      H_ideal ∘L generalizedAluthgeTransform T t +
        generalizedAluthgeTransform T t ∘L H_ideal := by
    have hanti := polarFactor_comp_rpow_modulus_sq_anticomm_generalizedAluthgeTransform T ht
    dsimp only at hanti
    dsimp [H_act, H_ideal]
    rw [add_comp, comp_add, add_comp, comp_add]
    calc ((A.modulus ^ 2) ∘L generalizedAluthgeTransform T t +
            (T.modulus ^ (2 * t)) ∘L generalizedAluthgeTransform T t) +
          (generalizedAluthgeTransform T t ∘L (A.modulus ^ 2) +
            generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * t)))
        = ((A.modulus ^ 2) ∘L generalizedAluthgeTransform T t +
            generalizedAluthgeTransform T t ∘L (A.modulus ^ 2)) +
          ((T.modulus ^ (2 * t)) ∘L generalizedAluthgeTransform T t +
            generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * t))) := by abel
      _ = ((T.modulus ^ (2 * (1 - t))) ∘L generalizedAluthgeTransform T t +
            generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * (1 - t)))) +
          ((T.modulus ^ (2 * t)) ∘L generalizedAluthgeTransform T t +
            generalizedAluthgeTransform T t ∘L (T.modulus ^ (2 * t))) := by rw [hanti]
      _ = _ := by abel
  have hH_le : ‖H_act‖ ≤ ‖H_ideal‖ := by
    have hH_act_sa : IsSelfAdjoint H_act :=
      (A.isSelfAdjoint_modulus.pow 2).add
        ((CFC.rpow_nonneg (a := T.modulus) (y := 2 * t)).isSelfAdjoint)
    have hH_ideal_sa : IsSelfAdjoint H_ideal :=
      ((CFC.rpow_nonneg (a := T.modulus) (y := 2 * (1 - t))).isSelfAdjoint).add
        ((CFC.rpow_nonneg (a := T.modulus) (y := 2 * t)).isSelfAdjoint)
    rw [← hH_act_sa.numericalRadius_eq_opNorm, ← hH_ideal_sa.numericalRadius_eq_opNorm,
      numericalRadius_le_iff H_ideal.numericalRadius_nonneg]
    intro x hx
    have hA2_quad : RCLike.re ⟪(A.modulus ^ 2) x, x⟫_ℂ ≤
        RCLike.re ⟪(T.modulus ^ (2 * (1 - t))) x, x⟫_ℂ := by
      have hA_sq : RCLike.re ⟪(A.modulus ^ 2) x, x⟫_ℂ = ‖A x‖ ^ 2 := by
        rw [sq, mul_def, modulus_comp_modulus, comp_apply, adjoint_inner_left,
          norm_sq_eq_re_inner (𝕜 := ℂ)]
      have hAx_le : ‖A x‖ ≤ ‖(T.modulus ^ (1 - t)) x‖ := by
        dsimp [A]
        exact (T.polarFactor.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_polarFactor_le_one T))
      rw [hA_sq, ← T.modulus.norm_rpow_apply_sq T.modulus_nonneg h1t x]
      exact pow_le_pow_left₀ (norm_nonneg _) hAx_le 2
    have hact_nn : 0 ≤ RCLike.re ⟪H_act x, x⟫_ℂ := by
      have hpos1 : (A.modulus ^ 2).IsPositive := by
        rw [sq, mul_def, modulus_comp_modulus]; exact isPositive_adjoint_comp_self A
      have hpos2 : (T.modulus ^ (2 * t)).IsPositive :=
        nonneg_iff_isPositive.mp (CFC.rpow_nonneg (a := T.modulus) (y := 2 * t))
      simp only [H_act, add_apply, inner_add_left, Complex.add_re, RCLike.re_to_complex]
      exact add_nonneg (by simpa [reApplyInnerSelf_apply] using hpos1.2 x)
        (by simpa [reApplyInnerSelf_apply] using hpos2.2 x)
    have hsym : starRingEnd ℂ ⟪x, H_act x⟫_ℂ = ⟪x, H_act x⟫_ℂ :=
      (inner_conj_symm _ _).trans (hH_act_sa.isSymmetric.apply_clm x x)
    have hsym2 : ⟪H_act x, x⟫_ℂ = ⟪x, H_act x⟫_ℂ := (inner_conj_symm _ _).symm.trans hsym
    have him : (⟪x, H_act x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp hsym
    have hnorm_act : ‖⟪x, H_act x⟫_ℂ‖ = RCLike.re ⟪H_act x, x⟫_ℂ := by
      rw [hsym2, RCLike.re_to_complex, Complex.norm_def, Complex.normSq_apply, him,
        mul_zero, add_zero, ← sq,
        Real.sqrt_sq (by simpa [hsym2, RCLike.re_to_complex] using hact_nn)]
    have hre_le : RCLike.re ⟪H_act x, x⟫_ℂ ≤ RCLike.re ⟪H_ideal x, x⟫_ℂ := by
      simp only [H_act, H_ideal, add_apply, inner_add_left, Complex.add_re, RCLike.re_to_complex]
        at hA2_quad ⊢
      linarith
    have hid_le : RCLike.re ⟪H_ideal x, x⟫_ℂ ≤ H_ideal.numericalRadius := by
      rw [← inner_conj_symm, RCLike.re_to_complex, Complex.conj_re]
      refine (Complex.re_le_norm _).trans ?_
      simpa [hx] using H_ideal.norm_inner_apply_self_le_numericalRadius x
    rw [hnorm_act]
    linarith
  have hR_le : (1 / 4) * ‖H_act‖ ^ 2 + (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
      (1 / 2) * (H_act ∘L generalizedAluthgeTransform T t +
        generalizedAluthgeTransform T t ∘L H_act).numericalRadius ≤
      (1 / 4) * ‖H_ideal‖ ^ 2 + (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
      (1 / 2) * (H_ideal ∘L generalizedAluthgeTransform T t +
        generalizedAluthgeTransform T t ∘L H_ideal).numericalRadius := by
    have hsq : ‖H_act‖ ^ 2 ≤ ‖H_ideal‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hH_le 2
    rw [hcomm_eq]
    linarith
  exact hmain.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR_le) (by positivity))

/-- Remark 2.5 (second inequality, line 662, refining Sattari–Moslehian–Yamazaki):
`(1 / 2) √((1 / 4) ‖|T|^{2(1-t)} + |T|^{2t}‖^2 + w(T̃_t)^2 +`
`(1 / 2) w((|T|^{2(1-t)} + |T|^{2t}) T̃_t + T̃_t (|T|^{2(1-t)} + |T|^{2t}))) ≤`
`(1 / 4) ‖|T|^{2(1-t)} + |T|^{2t}‖ + (1 / 2) w(T̃_t)`. -/
theorem numericalRadius_generalizedAluthgeTransform_unscaled_le_quarter_add (T : E →L[ℂ] E) {t : ℝ}
    (_ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2) * √((1 / 4) * ‖T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ ^ 2 +
        (generalizedAluthgeTransform T t).numericalRadius ^ 2 +
        (1 / 2) *
          (((T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)) ∘L
              generalizedAluthgeTransform T t) +
            (generalizedAluthgeTransform T t ∘L
              (T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)))).numericalRadius) ≤
      (1 / 4) * ‖T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ +
        (1 / 2) * (generalizedAluthgeTransform T t).numericalRadius := by
  set H : E →L[ℂ] E := T.modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)
  set Tt : E →L[ℂ] E := generalizedAluthgeTransform T t
  have hH_sa : IsSelfAdjoint H :=
    ((CFC.rpow_nonneg (a := T.modulus) (y := 2 * (1 - t))).isSelfAdjoint).add
      ((CFC.rpow_nonneg (a := T.modulus) (y := 2 * t)).isSelfAdjoint)
  have hanti : (H ∘L Tt + Tt ∘L H).numericalRadius ≤ 2 * Tt.numericalRadius * ‖H‖ := by
    have h := numericalRadius_add_adjoint_mul_le Tt H
    rwa [hH_sa.adjoint_eq, add_comm] at h
  have hinside : (1 / 4) * ‖H‖ ^ 2 + Tt.numericalRadius ^ 2 +
      (1 / 2) * (H ∘L Tt + Tt ∘L H).numericalRadius ≤
      ((1 / 2) * ‖H‖ + Tt.numericalRadius) ^ 2 := by
    nlinarith [norm_nonneg H, Tt.numericalRadius_nonneg, hanti]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖H‖ + Tt.numericalRadius := by
    have := norm_nonneg H; have := Tt.numericalRadius_nonneg; linarith
  have hsqrt : √((1 / 4) * ‖H‖ ^ 2 + Tt.numericalRadius ^ 2 +
      (1 / 2) * (H ∘L Tt + Tt ∘L H).numericalRadius) ≤
      (1 / 2) * ‖H‖ + Tt.numericalRadius := by
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hinside
  linarith

/-- Remark 2.6 (line 669): if the generalized Aluthge transform vanishes (`T̃_t = 0`) for some
`0 ≤ t ≤ 1`, then `(1 / 2) ‖T‖ = w(T)`. -/
theorem half_opNorm_eq_numericalRadius_of_generalizedAluthgeTransform_eq_zero {T : E →L[ℂ] E}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hTt : generalizedAluthgeTransform T t = 0) :
    (1 / 2) * ‖T‖ = T.numericalRadius := by
  have hlo : (1 / 2) * ‖T‖ ≤ T.numericalRadius := by
    simpa [div_eq_inv_mul] using T.half_opNorm_le_numericalRadius
  have hhi := numericalRadius_le_half_opNorm_add_generalizedAluthgeTransform T ht
  rw [hTt, numericalRadius_zero, add_zero] at hhi
  exact le_antisymm hlo hhi

end AluthgeBounds

/-! ### Non-Vacuity and Errata Counterexample Witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℂ (Fin 2)`: the `2 × 2` Jordan shift `jordanShiftFinTwo`
is nonzero, non-self-adjoint, and satisfies `0 < w(J) < ‖J‖` alongside the main bounds. -/
theorem exists_nondegenerate_numericalRadius_bounds :
    ∃ T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      T ≠ 0 ∧ ¬ IsSelfAdjoint T ∧ 0 < T.numericalRadius ∧ T.numericalRadius < ‖T‖ := by
  refine ⟨jordanShiftFinTwo, jordanShiftFinTwo_ne_zero, ?_, ?_,
    numericalRadius_jordanShiftFinTwo_lt_norm⟩
  · intro hsa
    have h := hsa.numericalRadius_eq_opNorm
    rw [numericalRadius_jordanShiftFinTwo, norm_jordanShiftFinTwo] at h
    norm_num at h
  · rw [numericalRadius_jordanShiftFinTwo]
    norm_num

/-- **Erratum 1 counterexample** (`\label{wAB}`, line 444 of
`main.tex`): for `T = 1` on `EuclideanSpace ℂ (Fin 2)` and
`t = 1 / 2`,
`(1 / 2) min (√2 √‖|T|^2 + |T†|^2‖) ‖|T†|^{2(1-t)} + |T|^{2t}‖ = 1 ≠`
`2 = ‖|T†|^{2(1-t)} + |T|^{2t}‖`,
disproving the appended `= \beta_1` equality in Corollary 2.6. -/
theorem cor_wAB_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (t : ℝ),
      t ∈ Set.Icc (0 : ℝ) 1 ∧
      (1 / 2) * min (Real.sqrt 2 * √‖T.modulus ^ 2 + (T†).modulus ^ 2‖)
        ‖(T†).modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ ≠
      ‖(T†).modulus ^ (2 * (1 - t)) + T.modulus ^ (2 * t)‖ := by
  refine ⟨1, 1 / 2, by norm_num, ?_⟩
  have h1 : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).modulus = 1 :=
    modulus_one
  have h1adj : ((1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))†).modulus = 1 := by
    rw [adjoint_one, modulus_one]
  have hnorm2 : ‖(1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) + 1‖ = 2 := by
    rw [← two_smul ℝ (1 : _ →L[ℂ] _), norm_smul, Real.norm_ofNat, norm_one]
    norm_num
  have hpow : (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ^ (1 : ℝ) = 1 :=
    CFC.rpow_one _ zero_le_one
  have heq : (2 : ℝ) * (1 - (1 / 2 : ℝ)) = 1 := by norm_num
  have heq' : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  rw [h1, h1adj, one_pow, heq, heq', hpow, hnorm2]
  norm_num

/-- **Erratum 2 counterexample** (proof of Theorem 2.1, line 248 of
`main.tex`): for `B = D = 1`, `C = 0`, and the `3 × 3` nilpotent
Jordan shift `A` on `EuclideanSpace ℂ (Fin 3)`, at `θ = 0` the left-hand side of line 248 is
`‖A^2‖ = 1` whereas the right-hand side is `w(A^2) = 1 / 2`, so `‖·‖ ≤ w(·)` fails. -/
theorem thm8_proof_step_counterexample :
    ∃ A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3),
      (A ^ 2).numericalRadius < ‖A ^ 2‖ := by
  let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  let A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    InnerProductSpace.rankOne ℂ e₀ e₁ + InnerProductSpace.rankOne ℂ e₁ e₂
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 3)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h20 : ⟪e₂, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h21 : ⟪e₂, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have hA2_eq : A ^ 2 = InnerProductSpace.rankOne ℂ e₀ e₂ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [sq]
    change A (A x) = _
    dsimp [A]
    simp only [add_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
      h10, h11, h20, h21, mul_zero, mul_one, zero_add, add_zero, zero_smul]
  refine ⟨A, ?_⟩
  rw [hA2_eq, numericalRadius_rankOne, InnerProductSpace.norm_rankOne, horth.1 0, horth.1 2,
    horth.2 (by decide : (2 : Fin 3) ≠ 0), norm_zero]
  norm_num

/-- **Erratum 3 counterexample** (Theorem 2.4 `\label{1}`, line 314, and Remark 2.2, lines
412–418 of `main.tex`): on `EuclideanSpace ℂ (Fin 2)`, taking
`A = rankOne ℂ e₀ e₁`, `C = rankOne ℂ e₁ e₀`, `B = E₀ = 1`, `D = F = 0`, and `t = 1 / 2`, the
left-hand side is `w(A ∘L B ∘L C + D ∘L E₀ ∘L F)^2 = 1`, whereas replacing
`A |B†|^{2(1-t)} A† + D |E₀†|^{2(1-t)} D†` by `A† |B†|^{2(1-t)} A + D† |E₀†|^{2(1-t)} D` inside
the first numerical radius yields `(1 / 2) * 0 + (1 / 2) * 1 * 1 = 1 / 2 < 1`. -/
theorem thm1_adjoint_order_counterexample :
    ∃ (A C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (1 / 2 : ℝ) * ((A† ∘L A) ∘L (C† ∘L C)).numericalRadius +
        (1 / 2) * ‖C† ∘L C‖ * ‖A ∘L A†‖ <
      (A ∘L C).numericalRadius ^ 2 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₁
  let C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₁ e₀
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth.2 (by decide)
  have h10 : ⟪e₁, e₀⟫_ℂ = 0 := horth.2 (by decide)
  have h00 : ⟪e₀, e₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 0]; norm_num
  have h11 : ⟪e₁, e₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 1]; norm_num
  have hAC : A ∘L C = InnerProductSpace.rankOne ℂ e₀ e₀ := by
    ext x
    simp only [comp_apply, A, C, InnerProductSpace.rankOne_apply, inner_smul_right, h11, mul_one]
  have hAtA : A† ∘L A = InnerProductSpace.rankOne ℂ e₁ e₁ := by
    ext x
    simp only [comp_apply, A, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
      inner_smul_right, h00, mul_one]
  have hCtC : C† ∘L C = InnerProductSpace.rankOne ℂ e₀ e₀ := by
    ext x
    simp only [comp_apply, C, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
      inner_smul_right, h11, mul_one]
  have hAAt : A ∘L A† = InnerProductSpace.rankOne ℂ e₀ e₀ := by
    ext x
    simp only [comp_apply, A, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
      inner_smul_right, h11, mul_one]
  have hprod0 : (A† ∘L A) ∘L (C† ∘L C) = 0 := by
    rw [hAtA, hCtC]
    ext x
    simp only [comp_apply, InnerProductSpace.rankOne_apply, inner_smul_right, h10, mul_zero,
      zero_smul, zero_apply]
  refine ⟨A, C, ?_⟩
  rw [hAC, hprod0, hCtC, hAAt, numericalRadius_zero, numericalRadius_rankOne,
    InnerProductSpace.norm_rankOne, horth.1 0, h00, norm_one]
  norm_num

end Witnesses

end Papers.arxiv_2204_12045
