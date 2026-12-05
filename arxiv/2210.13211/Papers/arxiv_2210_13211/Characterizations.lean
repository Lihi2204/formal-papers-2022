module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Fakhr-dine Nhari, P. Sam
   Johnson, "Controlled continuous $g$-frames and their duals in Hilbert spaces",
   arXiv:2210.13211, https://arxiv.org/abs/2210.13211. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13211.ControlledOperators

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Controlled Continuous $g$-Frames: Characterizations and Induced Vector Families

This module formalizes Section 2 of Mohamed Rossafi, Fakhr-dine Nhari, and P. Sam Johnson,
*"Controlled continuous $g$-frames and their duals in Hilbert spaces"* (`arXiv:2210.13211`).

## Main declarations

- `IsControlledContinuousGFrame.isContinuousGFrame_of_isUnit`: unconditional forward implication
  from $(P, Q)$-controlled continuous $g$-frames to continuous $g$-frames.
- `isControlledContinuousGFrameWithBounds_imp_bounds_of_commute`, `theorem_2_1_iff`,
  `theorem_2_2_iff`, `theorem_2_3_iff`, `theorem_2_3_qp_iff`: commuting equivalences and explicit
  square-root frame bounds.
- `IsContinuousOrthonormalBasis`, `isContinuousOrthonormalBasis_lp_count`: continuous orthonormal
  bases and an infinite-dimensional $\ell^2(\mathbb{N})$ witness.
- `inducedSubSet`, `inducedSubMeasure`, `inducedControlledSeq`, `theorem_2_5_iff`,
  `theorem_2_6_vector_iff`, `theorem_2_6_iff`, `theorem_2_7_tfae`, `theorem_2_7_bounds`: induced
  vector-family characterizations on $\Omega \times \Omega$ and the combined six-way equivalence.

## Source correspondence

- `main.tex` L205–236 (Theorem 2.1): `IsControlledContinuousGFrame.isContinuousGFrame_of_isUnit`,
  `isControlledContinuousGFrameWithBounds_imp_bounds_of_commute`,
  `isControlledContinuousGFrameWithBounds_of_loewner_bounds`, `theorem_2_1_iff`.
- `main.tex` L237–258 (Theorems 2.2 and 2.3): `theorem_2_2_bounds_iff`,
  `theorem_2_2_iff`, `theorem_2_3_bounds_iff`, `theorem_2_3_iff`, `theorem_2_3_qp_iff`.
- `main.tex` L261–267 (Definition 2.4): `IsContinuousOrthonormalBasis`,
  `isContinuousOrthonormalBasis_lp_count`.
- `main.tex` L268–326 (Theorems 2.5, 2.6, and 2.7): `theorem_2_5_iff`,
  `theorem_2_6_vector_iff`, `theorem_2_6_iff`, `theorem_2_7_tfae`, `theorem_2_7_bounds`.

## Formalization notes

- Operator commutativity hypotheses in Theorems 2.1 (converse and square-root bounds), 2.2, 2.3,
  2.6 (`scalarGFamily` $g$-frame reading), and 2.7 are documented in
  `README.md#formalization-notes` with counterexamples in `Papers/arxiv_2210_13211/Errata.lean`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate lp

namespace Papers.arxiv_2210_13211

/-! ### Unconditional Forward Implication and Commuting Equivalence -/

section UnconditionalForward
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)]

/-- Every `(P, Q)`-controlled continuous $g$-frame with invertible `P` (`IsUnit P`) is an ordinary
continuous $g$-frame, unconditionally without commutativity or weak-measurability assumptions. -/
theorem IsControlledContinuousGFrame.isContinuousGFrame_of_isUnit {μ : Measure Ω}
    {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w} (hP : IsUnit P)
    (hΛ : IsControlledContinuousGFrame μ P Q Λ) : IsContinuousGFrame μ Λ := by
  obtain ⟨A, B, hAB⟩ := hΛ; obtain ⟨B₀, hB₀⟩ := hAB.isContinuousGBessel; obtain ⟨u, rfl⟩ := hP
  let Pinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have hA_pos : 0 < A := hAB.lower_pos; have hB₀_nn : 0 ≤ B₀ := hB₀.nonneg
  let M₁ : ℝ := ‖(u : H →L[𝕜] H)‖ + 1; let C : ℝ := (B₀ + 1) * (‖Q.comp Pinv‖ + 1) ^ 2
  have hM₁_pos : 0 < M₁ := by positivity
  have hC_pos : 0 < C := by positivity
  let δ : ℝ := A / (M₁ ^ 2 * C); have hδ_pos : 0 < δ := by positivity
  let A' : ℝ := δ ^ 2 * C; refine ⟨A', max A' B₀, by positivity, le_max_left _ _, fun g ↦ ?_⟩
  have hPinv : (u : H →L[𝕜] H) (Pinv g) = g := DFunLike.congr_fun u.mul_inv g
  refine ⟨hB₀.integrable g, ?_,
    (hB₀.integral_le g).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ‖g‖))⟩
  have hlo_g : A / M₁ ^ 2 * ‖g‖ ^ 2 ≤ A * ‖Pinv g‖ ^ 2 := by
    have h1 : ‖g‖ ≤ M₁ * ‖Pinv g‖ := (hPinv ▸ (u : H →L[𝕜] H).le_opNorm (Pinv g)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
    have hsq : ‖g‖ ^ 2 ≤ M₁ ^ 2 * ‖Pinv g‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg g) h1 2
    rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hM₁_pos)]
    nlinarith [mul_le_mul_of_nonneg_left hsq hA_pos.le]
  have hre_le : A * ‖Pinv g‖ ^ 2 ≤ ∫ w, ‖⟪Λ w (Q (Pinv g)), Λ w g⟫_𝕜‖ ∂μ :=
    (hPinv ▸ hAB.lower_le (Pinv g)).trans
      ((RCLike.re_le_norm _).trans (norm_integral_le_integral_norm _))
  have hyoung : ∀ w : Ω, 2 * δ * ‖⟪Λ w (Q (Pinv g)), Λ w g⟫_𝕜‖ ≤
      δ ^ 2 * ‖Λ w (Q (Pinv g))‖ ^ 2 + ‖Λ w g‖ ^ 2 := fun w ↦ by
    have hcs := norm_inner_le_norm (𝕜 := 𝕜) (Λ w (Q (Pinv g))) (Λ w g)
    nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * δ),
      sq_nonneg (δ * ‖Λ w (Q (Pinv g))‖ - ‖Λ w g‖)]
  have hint_pair : Integrable (fun w ↦ ⟪Λ w (Q (Pinv g)), Λ w g⟫_𝕜) μ := by
    simpa only [hPinv] using hAB.integrable (Pinv g)
  have hint1 := (hB₀.integrable (Q (Pinv g))).const_mul (δ ^ 2)
  have hint_le : 2 * δ * (∫ w, ‖⟪Λ w (Q (Pinv g)), Λ w g⟫_𝕜‖ ∂μ) ≤
      δ ^ 2 * (∫ w, ‖Λ w (Q (Pinv g))‖ ^ 2 ∂μ) + ∫ w, ‖Λ w g‖ ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine (integral_mono (hint_pair.norm.const_mul _) (hint1.add (hB₀.integrable g))
      hyoung).trans_eq ?_
    exact (integral_add hint1 (hB₀.integrable g)).trans (by rw [integral_const_mul])
  have hB_le : ∫ w, ‖Λ w (Q (Pinv g))‖ ^ 2 ∂μ ≤ C * ‖g‖ ^ 2 := by
    have hQ1 : ‖Q (Pinv g)‖ ≤ (‖Q.comp Pinv‖ + 1) * ‖g‖ := ((Q.comp Pinv).le_opNorm g).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg g))
    have hQ_norm : ‖Q (Pinv g)‖ ^ 2 ≤ (‖Q.comp Pinv‖ + 1) ^ 2 * ‖g‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hQ1 2
    exact (hB₀.integral_le (Q (Pinv g))).trans <|
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)).trans <|
        by simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hQ_norm (by positivity)
  have hδC : 2 * δ * (A / M₁ ^ 2) = 2 * A' := by
    dsimp only [δ, A']; field_simp [hM₁_pos.ne', hC_pos.ne']
  have h2δ_lo : 2 * A' * ‖g‖ ^ 2 ≤ 2 * δ * (∫ w, ‖⟪Λ w (Q (Pinv g)), Λ w g⟫_𝕜‖ ∂μ) := by
    rw [← hδC, mul_assoc]; exact mul_le_mul_of_nonneg_left (hlo_g.trans hre_le) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hB_le (sq_nonneg δ)]
end UnconditionalForward

section CommutingCharacterizations
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
  [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] [∀ w, CompleteSpace (K w)]
  {e : ℕ → ∀ w : Ω, K w} {μ : Measure Ω} {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w}

/-- Commuting integral identities equating `∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ` with the square-root
norm integral, symmetric `CFC.sqrt (P ∘L Q)` integral, and `(P ∘L Q, 1)` / `(Q ∘L P, 1)` forms. -/
theorem integral_controlled_eq_cfcSqrt_of_commute (he : IsMeasurableFiberSeq 𝕜 e)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hbess : IsContinuousGBessel μ Λ) (hPS : Commute P (contGFrameCLM he μ Λ))
    (hQS : Commute Q (contGFrameCLM he μ Λ)) (f : H) :
    (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = ((∫ w, ‖Λ w (CFC.sqrt (P ∘L Q) f)‖ ^ 2 ∂μ : ℝ) : 𝕜) ∧
      (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) =
        ∫ w, ⟪Λ w (CFC.sqrt (P ∘L Q) f), Λ w (CFC.sqrt (P ∘L Q) f)⟫_𝕜 ∂μ ∧
      (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = ∫ w, ⟪Λ w f, Λ w ((P ∘L Q) f)⟫_𝕜 ∂μ ∧
      (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = ∫ w, ⟪Λ w f, Λ w ((Q ∘L P) f)⟫_𝕜 ∂μ := by
  have hmain : ∀ {R₁ R₂ : H →L[𝕜] H}, 0 ≤ R₁ → 0 ≤ R₂ → Commute R₁ R₂ →
      Commute R₁ (contGFrameCLM he μ Λ) → Commute R₂ (contGFrameCLM he μ Λ) →
      (∫ w, ⟪Λ w (R₂ f), Λ w (R₁ f)⟫_𝕜 ∂μ) =
        ((∫ w, ‖Λ w (CFC.sqrt (R₁ ∘L R₂) f)‖ ^ 2 ∂μ : ℝ) : 𝕜) := by
    intro R₁ R₂ hR₁ hR₂ hR₁₂ hR₁S hR₂S
    rw [← inner_self_controlledGFrameCLM he (nonneg_iff_isPositive.mp hR₂).isSelfAdjoint
        hmeas hbess f,
      controlledGFrameCLM_eq_synthesis_comp_analysis he hR₁ hR₂ hR₁₂ hmeas hbess hR₁S hR₂S,
      comp_apply, ← adjoint_controlledGAnalysisCLM he μ R₁ R₂ Λ,
      ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, norm_controlledGAnalysisCLM_apply_sq he hmeas hbess f]
  have h1 := hmain hP hQ hPQ hPS hQS
  have h2 : (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) =
      ∫ w, ⟪Λ w (CFC.sqrt (P ∘L Q) f), Λ w (CFC.sqrt (P ∘L Q) f)⟫_𝕜 ∂μ := by
    have hcomm : (∫ w, ((‖Λ w (CFC.sqrt (P ∘L Q) f)‖ ^ 2 : ℝ) : 𝕜) ∂μ) =
        ((∫ w, ‖Λ w (CFC.sqrt (P ∘L Q) f)‖ ^ 2 ∂μ : ℝ) : 𝕜) :=
      (RCLike.ofRealCLM : ℝ →L[ℝ] 𝕜).integral_comp_comm (hbess.integrable (CFC.sqrt (P ∘L Q) f))
    rw [h1, ← hcomm]; congr 1 with w; rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  have h3 : (∫ w, ⟪Λ w (Q f), Λ w (P f)⟫_𝕜 ∂μ) = ∫ w, ⟪Λ w f, Λ w ((P ∘L Q) f)⟫_𝕜 ∂μ := by
    have hPQ0 : 0 ≤ P ∘L Q := _root_.Commute.mul_nonneg hP hQ hPQ
    have hrhs := hmain hPQ0 zero_le_one (Commute.one_right (P ∘L Q)) (hPS.mul_left hQS)
      (Commute.one_left _)
    rw [h1]; simpa only [one_def, comp_id, id_apply] using hrhs.symm
  exact ⟨h1, h2, h3, by rw [h3, show P ∘L Q = Q ∘L P from hPQ.eq]⟩

/-- Explicit continuous $g$-frame bounds `A / ‖CFC.sqrt (P ∘L Q)‖ ^ 2` and
`B * ‖invSqrt (P ∘L Q)‖ ^ 2` on a nontrivial Hilbert space. -/
theorem isControlledContinuousGFrameWithBounds_imp_bounds_of_commute [Nontrivial H]
    (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) : IsContinuousGFrameWithBounds μ Λ
      (A / ‖CFC.sqrt (P ∘L Q)‖ ^ 2) (B * ‖invSqrt (P ∘L Q)‖ ^ 2) := by
  have hPQsp : _root_.IsStrictlyPositive (P ∘L Q) := isStrictlyPositive_comp hP hQ hPQ
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hsqrt_pos : 0 < ‖CFC.sqrt (P ∘L Q)‖ := norm_pos_iff.mpr fun hzero ↦ hx₀ <| by
    rw [← cfcSqrt_apply_invSqrt hPQsp x₀, hzero, zero_apply]
  have hbounds : ∀ f : H, Integrable (fun w ↦ ‖Λ w f‖ ^ 2) μ ∧
      (A / ‖CFC.sqrt (P ∘L Q)‖ ^ 2) * ‖f‖ ^ 2 ≤ (∫ w, ‖Λ w f‖ ^ 2 ∂μ) ∧
      (∫ w, ‖Λ w f‖ ^ 2 ∂μ) ≤ (B * ‖invSqrt (P ∘L Q)‖ ^ 2) * ‖f‖ ^ 2 := fun f ↦ by
    let g : H := invSqrt (P ∘L Q) f
    have hfg : CFC.sqrt (P ∘L Q) g = f := cfcSqrt_apply_invSqrt hPQsp f
    have hre : RCLike.re (∫ w, ⟪Λ w (Q g), Λ w (P g)⟫_𝕜 ∂μ) = ∫ w, ‖Λ w f‖ ^ 2 ∂μ := by
      rw [(integral_controlled_eq_cfcSqrt_of_commute he hP.nonneg hQ.nonneg hPQ hmeas
        hΛ.isContinuousGBessel hPS hQS g).1, hfg, RCLike.ofReal_re]
    have h1 : ‖f‖ ≤ ‖CFC.sqrt (P ∘L Q)‖ * ‖g‖ := hfg ▸ (CFC.sqrt (P ∘L Q)).le_opNorm g
    have hf_le : ‖f‖ ^ 2 ≤ ‖CFC.sqrt (P ∘L Q)‖ ^ 2 * ‖g‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg f) h1 2
    have hg_le : ‖g‖ ^ 2 ≤ ‖invSqrt (P ∘L Q)‖ ^ 2 * ‖f‖ ^ 2 := by
      simpa only [mul_pow] using
        pow_le_pow_left₀ (norm_nonneg g) ((invSqrt (P ∘L Q)).le_opNorm f) 2
    refine ⟨hΛ.isContinuousGBessel.integrable f, ?_, (hre ▸ hΛ.le_upper g).trans ?_⟩
    · refine (?_ : (A / ‖CFC.sqrt (P ∘L Q)‖ ^ 2) * ‖f‖ ^ 2 ≤ A * ‖g‖ ^ 2).trans
        (hre ▸ hΛ.lower_le g)
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hsqrt_pos)]
      nlinarith [mul_le_mul_of_nonneg_left hf_le hΛ.lower_pos.le]
    · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hg_le hΛ.upper_pos.le
  exact ⟨div_pos hΛ.lower_pos (sq_pos_of_pos hsqrt_pos),
    le_of_mul_le_mul_right ((hbounds x₀).2.1.trans (hbounds x₀).2.2)
      (sq_pos_of_pos (norm_pos_iff.mpr hx₀)), hbounds⟩

private lemma norm_cfcSqrt_sq_bounds_of_loewner {T : H →L[𝕜] H} {α β : ℝ} (hα : 0 < α)
    (hlo : α • (1 : H →L[𝕜] H) ≤ T) (hhi : T ≤ β • (1 : H →L[𝕜] H)) :
    0 ≤ T ∧ ∀ x : H, α * ‖x‖ ^ 2 ≤ ‖CFC.sqrt T x‖ ^ 2 ∧ ‖CFC.sqrt T x‖ ^ 2 ≤ β * ‖x‖ ^ 2 := by
  have hT0 : 0 ≤ T := ((zero_smul ℝ (1 : H →L[𝕜] H)) ▸
    real_smul_one_le_real_smul_one (𝕜 := 𝕜) (H := H) hα.le).trans hlo
  have hfb := (smul_one_le_and_le_smul_one_iff_formBounds
    (nonneg_iff_isPositive.mp hT0).isSelfAdjoint α β).mp ⟨hlo, hhi⟩; refine ⟨hT0, fun x ↦ ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (CFC.sqrt T x), ← inner_apply_eq_inner_cfcSqrt hT0 x x,
    inner_re_symm]
  exact ⟨(ContinuousLinearMap.lowerFormBoundOn_iff T ⊤ α).mp hfb.1 x Submodule.mem_top,
    (ContinuousLinearMap.upperFormBoundOn_iff T ⊤ β).mp hfb.2 x Submodule.mem_top⟩

/-- Converse continuous $g$-frame bound estimate under Loewner bounds `α₁ • 1 ≤ P ≤ β₁ • 1` and
`α₂ • 1 ≤ Q ≤ β₂ • 1` (`0 < α₁ ≤ β₁`, `0 < α₂ ≤ β₂`). -/
theorem isControlledContinuousGFrameWithBounds_of_loewner_bounds (he : IsMeasurableFiberSeq 𝕜 e)
    (hmeas : IsMeasurableGFamily e μ Λ) {A B : ℝ} (hΛ : IsContinuousGFrameWithBounds μ Λ A B)
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hαβ₁ : α₁ ≤ β₁)
    (hP_lo : α₁ • (1 : H →L[𝕜] H) ≤ P) (hP_hi : P ≤ β₁ • (1 : H →L[𝕜] H)) (hα₂ : 0 < α₂)
    (hαβ₂ : α₂ ≤ β₂) (hQ_lo : α₂ • (1 : H →L[𝕜] H) ≤ Q) (hQ_hi : Q ≤ β₂ • (1 : H →L[𝕜] H))
    (hPQ : Commute P Q) (hPS : Commute P (contGFrameCLM he μ Λ))
    (hQS : Commute Q (contGFrameCLM he μ Λ)) :
    IsControlledContinuousGFrameWithBounds μ P Q Λ (α₁ * α₂ * A) (β₁ * β₂ * B) := by
  obtain ⟨hP0, hP_sq⟩ := norm_cfcSqrt_sq_bounds_of_loewner hα₁ hP_lo hP_hi
  obtain ⟨hQ0, hQ_sq⟩ := norm_cfcSqrt_sq_bounds_of_loewner hα₂ hQ_lo hQ_hi
  have hbess := hΛ.isContinuousGBesselWithBound.isContinuousGBessel
  refine ⟨hbess, mul_pos (mul_pos hα₁ hα₂) hΛ.lower_pos,
    mul_le_mul (mul_le_mul hαβ₁ hαβ₂ hα₂.le (hα₁.le.trans hαβ₁)) hΛ.le hΛ.lower_pos.le
      (mul_nonneg (hα₁.le.trans hαβ₁) (hα₂.le.trans hαβ₂)), fun f ↦ ?_⟩
  have heq := (integral_controlled_eq_cfcSqrt_of_commute he hP0 hQ0 hPQ hmeas hbess hPS hQS f).1
  have hcomp : CFC.sqrt (P ∘L Q) f = CFC.sqrt P (CFC.sqrt Q f) :=
    DFunLike.congr_fun (cfcSqrt_comp_eq_of_commute hP0 hQ0 hPQ) f
  have hsq_lo : α₁ * α₂ * ‖f‖ ^ 2 ≤ ‖CFC.sqrt (P ∘L Q) f‖ ^ 2 := by
    rw [hcomp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hQ_sq f).1 hα₁.le).trans (hP_sq (CFC.sqrt Q f)).1
  have hsq_hi : ‖CFC.sqrt (P ∘L Q) f‖ ^ 2 ≤ β₁ * β₂ * ‖f‖ ^ 2 := by
    rw [hcomp, mul_assoc]
    exact (hP_sq (CFC.sqrt Q f)).2.trans
      (mul_le_mul_of_nonneg_left (hQ_sq f).2 (hα₁.le.trans hαβ₁))
  refine ⟨he.integrable_inner (hmeas.isSquareIntegrableFiberSection_apply hbess (Q f))
      (hmeas.isSquareIntegrableFiberSection_apply hbess (P f)),
    by rw [heq, RCLike.ofReal_im], ?_, ?_⟩ <;> rw [heq, RCLike.ofReal_re]
  · nlinarith [mul_le_mul_of_nonneg_left hsq_lo hΛ.lower_pos.le,
      hΛ.lower_le (CFC.sqrt (P ∘L Q) f)]
  · nlinarith [mul_le_mul_of_nonneg_left hsq_hi hΛ.upper_pos.le,
      hΛ.le_upper (CFC.sqrt (P ∘L Q) f)]

/-- Equivalence between `(P, Q)`-controlled continuous $g$-frames and ordinary continuous
$g$-frames for commuting `P, Q ∈ GL⁺(H)` commuting with `S_Λ`. -/
theorem theorem_2_1_iff (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) :
    IsControlledContinuousGFrame μ P Q Λ ↔ IsContinuousGFrame μ Λ := by
  refine ⟨fun hΛ ↦ hΛ.isContinuousGFrame_of_isUnit hP.isUnit, fun ⟨A, B, hAB⟩ ↦ ?_⟩
  obtain ⟨α₁, β₁, hα₁, hαβ₁, hP_lo, hP_hi⟩ := (exists_loewner_bounds_iff_isPositive_and_isUnit
    P).mpr ⟨nonneg_iff_isPositive.mp hP.nonneg, hP.isUnit⟩
  obtain ⟨α₂, β₂, hα₂, hαβ₂, hQ_lo, hQ_hi⟩ := (exists_loewner_bounds_iff_isPositive_and_isUnit
    Q).mpr ⟨nonneg_iff_isPositive.mp hQ.nonneg, hQ.isUnit⟩
  exact ⟨_, _, isControlledContinuousGFrameWithBounds_of_loewner_bounds he hmeas hAB hα₁ hαβ₁
    hP_lo hP_hi hα₂ hαβ₂ hQ_lo hQ_hi hPQ hPS hQS⟩

/-! ### Square-Root and Product-Controlled Equivalences -/

omit [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
  [∀ w, CompleteSpace (K w)] in
private lemma isControlledContinuousGFrameWithBounds_congr_of_integral_eq
    (he : IsMeasurableFiberSeq 𝕜 e) {P₁ Q₁ P₂ Q₂ : H →L[𝕜] H} (hmeas : IsMeasurableGFamily e μ Λ)
    (heq : IsContinuousGBessel μ Λ → ∀ f : H,
      (∫ w, ⟪Λ w (Q₁ f), Λ w (P₁ f)⟫_𝕜 ∂μ) = ∫ w, ⟪Λ w (Q₂ f), Λ w (P₂ f)⟫_𝕜 ∂μ) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P₁ Q₁ Λ A B ↔
      IsControlledContinuousGFrameWithBounds μ P₂ Q₂ Λ A B := by
  have himp : ∀ {R₁ S₁ R₂ S₂ : H →L[𝕜] H}, (IsContinuousGBessel μ Λ → ∀ f : H,
        (∫ w, ⟪Λ w (S₁ f), Λ w (R₁ f)⟫_𝕜 ∂μ) = ∫ w, ⟪Λ w (S₂ f), Λ w (R₂ f)⟫_𝕜 ∂μ) →
      IsControlledContinuousGFrameWithBounds μ R₁ S₁ Λ A B →
      IsControlledContinuousGFrameWithBounds μ R₂ S₂ Λ A B := by
    rintro R₁ S₁ R₂ S₂ h ⟨hbess, hA, hAB, hf⟩; refine ⟨hbess, hA, hAB, fun f ↦ ?_⟩
    obtain ⟨_, him, hlo, hhi⟩ := hf f; rw [h hbess f] at him hlo hhi
    exact ⟨he.integrable_inner (hmeas.isSquareIntegrableFiberSection_apply hbess (S₂ f))
      (hmeas.isSquareIntegrableFiberSection_apply hbess (R₂ f)), him, hlo, hhi⟩
  exact ⟨himp heq, himp fun hbess f ↦ (heq hbess f).symm⟩

/-- Bounds-preserving equivalence between `(P, Q)`- and `((PQ)^{1/2}, (PQ)^{1/2})`-control. -/
theorem theorem_2_2_bounds_iff (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsControlledContinuousGFrameWithBounds μ (CFC.sqrt (P ∘L Q)) (CFC.sqrt (P ∘L Q)) Λ A B :=
  isControlledContinuousGFrameWithBounds_congr_of_integral_eq he hmeas fun hbess f ↦
    (integral_controlled_eq_cfcSqrt_of_commute he hP.nonneg hQ.nonneg hPQ hmeas hbess hPS
      hQS f).2.1

/-- Existential equivalence between `(P, Q)`- and `((PQ)^{1/2}, (PQ)^{1/2})`-control. -/
theorem theorem_2_2_iff (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) :
    IsControlledContinuousGFrame μ P Q Λ ↔
      IsControlledContinuousGFrame μ (CFC.sqrt (P ∘L Q)) (CFC.sqrt (P ∘L Q)) Λ := by
  simp only [isControlledContinuousGFrame_iff, theorem_2_2_bounds_iff he hP hQ hPQ hmeas hPS hQS]

/-- Bounds-preserving equivalence between `(P, Q)`- and `(P ∘L Q, 1)`-control. -/
theorem theorem_2_3_bounds_iff (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsControlledContinuousGFrameWithBounds μ (P ∘L Q) 1 Λ A B :=
  isControlledContinuousGFrameWithBounds_congr_of_integral_eq he hmeas fun hbess f ↦ by
    simpa only [one_apply_eq_self] using (integral_controlled_eq_cfcSqrt_of_commute he hP.nonneg
      hQ.nonneg hPQ hmeas hbess hPS hQS f).2.2.1

/-- Existential equivalence between `(P, Q)`- and `(P ∘L Q, 1)`-control. -/
theorem theorem_2_3_iff (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) :
    IsControlledContinuousGFrame μ P Q Λ ↔ IsControlledContinuousGFrame μ (P ∘L Q) 1 Λ := by
  simp only [isControlledContinuousGFrame_iff, theorem_2_3_bounds_iff he hP hQ hPQ hmeas hPS hQS]

/-- Bounds-preserving equivalence between `(P, Q)`- and `(Q ∘L P, 1)`-control. -/
theorem theorem_2_3_qp_bounds_iff (he : IsMeasurableFiberSeq 𝕜 e)
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q)
    (hmeas : IsMeasurableGFamily e μ Λ) (hPS : Commute P (contGFrameCLM he μ Λ))
    (hQS : Commute Q (contGFrameCLM he μ Λ)) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsControlledContinuousGFrameWithBounds μ (Q ∘L P) 1 Λ A B := by
  rw [theorem_2_3_bounds_iff he hP hQ hPQ hmeas hPS hQS, show P ∘L Q = Q ∘L P from hPQ.eq]

/-- Existential equivalence between `(P, Q)`- and `(Q ∘L P, 1)`-control. -/
theorem theorem_2_3_qp_iff (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ)) :
    IsControlledContinuousGFrame μ P Q Λ ↔ IsControlledContinuousGFrame μ (Q ∘L P) 1 Λ := by
  simp only [isControlledContinuousGFrame_iff,
    theorem_2_3_qp_bounds_iff he hP hQ hPQ hmeas hPS hQS]
end CommutingCharacterizations

/-! ### Continuous Orthonormal Bases and Infinite-Dimensional Discrete Witness -/

section ContinuousOrthonormalBasis
variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {K : Ω → Type*}
  [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace 𝕜 (K w)]
  {μ : Measure Ω} {Ω_sub : Ω → Set Ω} {basis : ∀ w : Ω, Ω → K w}

/-- A fiberwise family `basis : ∀ w : Ω, Ω → K w` indexed by measurable subsets `Ω_sub w ⊆ Ω` is
a **continuous orthonormal basis** for `{K w}_w` over `(Ω, μ)` if each `Ω_sub w` is measurable,
weak vector reconstruction holds with `μ.restrict (Ω_sub w)`-integrability, and `{basis w v}` is
pointwise orthonormal on `Ω_sub w`. -/
def IsContinuousOrthonormalBasis (μ : Measure Ω) (Ω_sub : Ω → Set Ω)
    (basis : ∀ w : Ω, Ω → K w) : Prop := (∀ w, MeasurableSet (Ω_sub w)) ∧ (∀ w (x y : K w),
    Integrable (fun v ↦ ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜) (μ.restrict (Ω_sub w)) ∧
      (∫ v in Ω_sub w, ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜 ∂μ) = ⟪y, x⟫_𝕜) ∧
  (∀ w, ∀ v ∈ Ω_sub w, ⟪basis w v, basis w v⟫_𝕜 = 1) ∧
  (∀ w, ∀ v₁ ∈ Ω_sub w, ∀ v₂ ∈ Ω_sub w, v₁ ≠ v₂ → ⟪basis w v₁, basis w v₂⟫_𝕜 = 0)

/-- Definitional equation for `IsContinuousOrthonormalBasis`. -/
theorem isContinuousOrthonormalBasis_def (μ : Measure Ω) (Ω_sub : Ω → Set Ω)
    (basis : ∀ w : Ω, Ω → K w) : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis =
      ((∀ w, MeasurableSet (Ω_sub w)) ∧ (∀ w (x y : K w),
        Integrable (fun v ↦ ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜) (μ.restrict (Ω_sub w)) ∧
          (∫ v in Ω_sub w, ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜 ∂μ) = ⟪y, x⟫_𝕜) ∧
      (∀ w, ∀ v ∈ Ω_sub w, ⟪basis w v, basis w v⟫_𝕜 = 1) ∧
      (∀ w, ∀ v₁ ∈ Ω_sub w, ∀ v₂ ∈ Ω_sub w, v₁ ≠ v₂ → ⟪basis w v₁, basis w v₂⟫_𝕜 = 0)) := rfl

/-- Characterization of `IsContinuousOrthonormalBasis`. -/
@[simp, grind =]
theorem isContinuousOrthonormalBasis_iff : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis ↔
    (∀ w, MeasurableSet (Ω_sub w)) ∧ (∀ w (x y : K w),
      Integrable (fun v ↦ ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜) (μ.restrict (Ω_sub w)) ∧
        (∫ v in Ω_sub w, ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜 ∂μ) = ⟪y, x⟫_𝕜) ∧
    (∀ w, ∀ v ∈ Ω_sub w, ⟪basis w v, basis w v⟫_𝕜 = 1) ∧
    (∀ w, ∀ v₁ ∈ Ω_sub w, ∀ v₂ ∈ Ω_sub w, v₁ ≠ v₂ → ⟪basis w v₁, basis w v₂⟫_𝕜 = 0) := Iff.rfl

/-- Measurability of each fiber index domain `Ω_sub w`. -/
theorem IsContinuousOrthonormalBasis.measurableSet
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) :
    MeasurableSet (Ω_sub w) := hb.1 w
/-- Integrability of the weak reconstruction integrand on `Ω_sub w`. -/
theorem IsContinuousOrthonormalBasis.integrable_inner_mul
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) (x y : K w) :
    Integrable (fun v ↦ ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜) (μ.restrict (Ω_sub w)) :=
  (hb.2.1 w x y).1
/-- Weak vector reconstruction formula on `Ω_sub w`. -/
theorem IsContinuousOrthonormalBasis.integral_inner_mul
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) (x y : K w) :
    (∫ v in Ω_sub w, ⟪basis w v, x⟫_𝕜 * ⟪y, basis w v⟫_𝕜 ∂μ) = ⟪y, x⟫_𝕜 := (hb.2.1 w x y).2
/-- Unit-norm condition `⟪basis w v, basis w v⟫_𝕜 = 1` for `v ∈ Ω_sub w`. -/
theorem IsContinuousOrthonormalBasis.inner_self
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) {v : Ω}
    (hv : v ∈ Ω_sub w) : ⟪basis w v, basis w v⟫_𝕜 = 1 := hb.2.2.1 w v hv
/-- Pairwise orthogonality `⟪basis w v₁, basis w v₂⟫_𝕜 = 0` for distinct `v₁, v₂ ∈ Ω_sub w`. -/
theorem IsContinuousOrthonormalBasis.inner_eq_zero_of_ne
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) {v₁ v₂ : Ω}
    (hv₁ : v₁ ∈ Ω_sub w) (hv₂ : v₂ ∈ Ω_sub w) (hne : v₁ ≠ v₂) :
    ⟪basis w v₁, basis w v₂⟫_𝕜 = 0 := hb.2.2.2 w v₁ hv₁ v₂ hv₂ hne

/-- Weak vector reconstruction in reversed factor order. -/
theorem IsContinuousOrthonormalBasis.integral_inner_mul_symm
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) (x y : K w) :
    Integrable (fun v ↦ ⟪x, basis w v⟫_𝕜 * ⟪basis w v, y⟫_𝕜) (μ.restrict (Ω_sub w)) ∧
      (∫ v in Ω_sub w, ⟪x, basis w v⟫_𝕜 * ⟪basis w v, y⟫_𝕜 ∂μ) = ⟪x, y⟫_𝕜 := by
  simpa only [mul_comm (⟪x, basis w _⟫_𝕜)] using hb.2.1 w y x

/-- Diagonal Parseval norm-squared identity on `Ω_sub w`. -/
theorem IsContinuousOrthonormalBasis.integral_norm_inner_sq
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis) (w : Ω) (x : K w) :
    Integrable (fun v ↦ ‖⟪basis w v, x⟫_𝕜‖ ^ 2) (μ.restrict (Ω_sub w)) ∧
      (∫ v in Ω_sub w, ‖⟪basis w v, x⟫_𝕜‖ ^ 2 ∂μ) = ‖x‖ ^ 2 := by
  obtain ⟨hint, heq⟩ := hb.2.1 w x x; have hpt : (fun v ↦ ‖⟪basis w v, x⟫_𝕜‖ ^ 2) =
      fun v ↦ RCLike.re (⟪basis w v, x⟫_𝕜 * ⟪x, basis w v⟫_𝕜) := funext fun v ↦ by
    rw [← inner_conj_symm x, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have hcomm : (∫ v in Ω_sub w, RCLike.re (⟪basis w v, x⟫_𝕜 * ⟪x, basis w v⟫_𝕜) ∂μ) =
      RCLike.re (∫ v in Ω_sub w, ⟪basis w v, x⟫_𝕜 * ⟪x, basis w v⟫_𝕜 ∂μ) :=
    (RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integral_comp_comm hint
  rw [hpt, hcomm, heq, inner_self_eq_norm_sq]
  exact ⟨(RCLike.reCLM : 𝕜 →L[ℝ] ℝ).integrable_comp hint, rfl⟩

/-- Infinite-dimensional non-vacuity witness on `lp (fun _ : ℕ ↦ 𝕜) 2` over `Measure.count`. -/
theorem isContinuousOrthonormalBasis_lp_count :
    IsContinuousOrthonormalBasis (𝕜 := 𝕜) Measure.count (fun _ : ℕ ↦ (Set.univ : Set ℕ))
      (fun _ n ↦ (lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)) := by
  refine ⟨fun _ ↦ MeasurableSet.univ, fun _ x y ↦ ?_, fun _ v _ ↦ ?_, fun _ v₁ _ v₂ _ hne ↦ ?_⟩
  · rw [Measure.restrict_univ]
    have hsum : HasSum (fun n : ℕ ↦ ⟪y n, x n⟫_𝕜) ⟪y, x⟫_𝕜 := lp.hasSum_inner (𝕜 := 𝕜) y x
    have hpt : (fun n : ℕ ↦ ⟪(lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2), x⟫_𝕜 *
        ⟪y, (lp.single 2 n (1 : 𝕜) : lp (fun _ : ℕ ↦ 𝕜) 2)⟫_𝕜) =
        fun n : ℕ ↦ ⟪y n, x n⟫_𝕜 := funext fun n ↦ by
      rw [← inner_conj_symm y, lp.inner_single_left, lp.inner_single_left,
        RCLike.inner_apply, RCLike.inner_apply, map_one, mul_one, mul_one, RCLike.inner_apply]
    have hint : Integrable (fun n : ℕ ↦ ⟪y n, x n⟫_𝕜) Measure.count :=
      integrable_count_iff.mpr hsum.summable.norm
    rw [hpt, Measure.count]; exact ⟨hint, (integral_sum_measure hint).trans <| by
      simp only [integral_dirac]; exact hsum.tsum_eq⟩
  · rw [lp.inner_single_left, lp.single_apply_self, RCLike.inner_apply, map_one, mul_one]
  · rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hne, inner_zero_right]
end ContinuousOrthonormalBasis

/-! ### Induced Vector-Family Characterizations -/

section InducedDefs
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)] [∀ w, InnerProductSpace 𝕜 (K w)]

/-- Total index subset `{(w, v) : Ω × Ω | v ∈ Ω_sub w}` associated to `Ω_sub : Ω → Set Ω`. -/
def inducedSubSet (Ω_sub : Ω → Set Ω) : Set (Ω × Ω) := {p : Ω × Ω | p.2 ∈ Ω_sub p.1}
/-- Definitional equation for `inducedSubSet`. -/
theorem inducedSubSet_def (Ω_sub : Ω → Set Ω) :
    inducedSubSet Ω_sub = {p : Ω × Ω | p.2 ∈ Ω_sub p.1} := rfl
/-- Membership characterization for `inducedSubSet`. -/
@[simp, grind =]
theorem mem_inducedSubSet_iff {Ω_sub : Ω → Set Ω} {p : Ω × Ω} :
    p ∈ inducedSubSet Ω_sub ↔ p.2 ∈ Ω_sub p.1 := Iff.rfl

private lemma indicator_inducedSubSet_slice {α : Type*} [Zero α] (Ω_sub : Ω → Set Ω)
    (f : Ω × Ω → α) (w : Ω) : (fun v : Ω ↦ (inducedSubSet Ω_sub).indicator f (w, v)) =
      (Ω_sub w).indicator (fun v ↦ f (w, v)) := by
  ext v; by_cases hv : v ∈ Ω_sub w
  · have hv' : (w, v) ∈ inducedSubSet Ω_sub := hv
    rw [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
  · have hv' : (w, v) ∉ inducedSubSet Ω_sub := hv
    rw [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]

/-- Restricted product measure `(μ.prod μ).restrict (inducedSubSet Ω_sub)` on `Ω × Ω`. -/
def inducedSubMeasure [MeasurableSpace Ω] (μ : Measure Ω) (Ω_sub : Ω → Set Ω) : Measure (Ω × Ω) :=
  (μ.prod μ).restrict (inducedSubSet Ω_sub)
/-- Definitional equation for `inducedSubMeasure`. -/
theorem inducedSubMeasure_def [MeasurableSpace Ω] (μ : Measure Ω) (Ω_sub : Ω → Set Ω) :
    inducedSubMeasure μ Ω_sub = (μ.prod μ).restrict (inducedSubSet Ω_sub) := rfl
/-- Evaluation of `inducedSubMeasure` on a measurable set `s ⊆ Ω × Ω`. -/
@[simp, grind =]
theorem inducedSubMeasure_apply [MeasurableSpace Ω] {μ : Measure Ω} {Ω_sub : Ω → Set Ω}
    {s : Set (Ω × Ω)} (hs : MeasurableSet s) :
    inducedSubMeasure μ Ω_sub s = (μ.prod μ) (s ∩ inducedSubSet Ω_sub) :=
  Measure.restrict_apply hs

private lemma isBiControlledContinuousFrameWithBounds_one_right_iff {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {R : H →L[𝕜] H} {F : α → H} {A B : ℝ} :
    IsBiControlledContinuousFrameWithBounds 𝕜 ν R 1 F A B ↔
      IsControlledContinuousFrameWithBounds 𝕜 ν R F A B := by
  rw [isBiControlledContinuousFrameWithBounds_iff, isControlledContinuousFrameWithBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  let conjL : 𝕜 →L[ℝ] 𝕜 := RCLike.conjCLE.toContinuousLinearMap
  have haux : ∀ (ψ₁ ψ₂ : α → 𝕜), (ψ₂ = fun p ↦ conjL (ψ₁ p)) →
      (Integrable ψ₁ ν ∧ RCLike.im (∫ p, ψ₁ p ∂ν) = 0 ∧
        A * ‖f‖ ^ 2 ≤ RCLike.re (∫ p, ψ₁ p ∂ν) ∧ RCLike.re (∫ p, ψ₁ p ∂ν) ≤ B * ‖f‖ ^ 2) →
      (Integrable ψ₂ ν ∧ RCLike.im (∫ p, ψ₂ p ∂ν) = 0 ∧
        A * ‖f‖ ^ 2 ≤ RCLike.re (∫ p, ψ₂ p ∂ν) ∧ RCLike.re (∫ p, ψ₂ p ∂ν) ≤ B * ‖f‖ ^ 2) := by
    rintro ψ₁ ψ₂ rfl ⟨hint, him, hlo, hhi⟩
    have hcomm : (∫ p, conjL (ψ₁ p) ∂ν) = starRingEnd 𝕜 (∫ p, ψ₁ p ∂ν) :=
      conjL.integral_comp_comm hint
    exact ⟨conjL.integrable_comp hint, by rw [hcomm, RCLike.conj_im, him, neg_zero],
      by rwa [hcomm, RCLike.conj_re], by rwa [hcomm, RCLike.conj_re]⟩
  refine ⟨haux _ _ ?_, haux _ _ ?_⟩ <;> (ext p; simp only [conjL, ContinuousLinearEquiv.coe_coe,
    RCLike.conjCLE_apply, one_apply_eq_self, map_mul, inner_conj_symm, mul_comm])

variable [CompleteSpace H] [∀ w, CompleteSpace (K w)]

/-- Induced vector family `u_{(w, v)} = (Λ w).adjoint (basis w v)` in `H`. -/
def inducedControlledSeq (Λ : ∀ w : Ω, H →L[𝕜] K w) (basis : ∀ w : Ω, Ω → K w) (p : Ω × Ω) : H :=
  (Λ p.1).adjoint (basis p.1 p.2)
/-- Definitional equation for `inducedControlledSeq`. -/
theorem inducedControlledSeq_def (Λ : ∀ w : Ω, H →L[𝕜] K w) (basis : ∀ w : Ω, Ω → K w) :
    inducedControlledSeq Λ basis = fun p : Ω × Ω ↦ (Λ p.1).adjoint (basis p.1 p.2) := rfl
/-- Pointwise evaluation of `inducedControlledSeq`. -/
@[simp, grind =]
theorem inducedControlledSeq_apply (Λ : ∀ w : Ω, H →L[𝕜] K w) (basis : ∀ w : Ω, Ω → K w)
    (p : Ω × Ω) : inducedControlledSeq Λ basis p = (Λ p.1).adjoint (basis p.1 p.2) := rfl

private lemma isSelfAdjoint_comp_ringInverse_of_commute {P Q : H →L[𝕜] H}
    (hPsa : IsSelfAdjoint P) (hPu : IsUnit P) (hQsa : IsSelfAdjoint Q) (hPQ : Commute P Q) :
    IsSelfAdjoint (Q.comp (Ring.inverse P)) := by
  have hmul_inv : P * Ring.inverse P = 1 := Ring.mul_inverse_cancel P hPu
  have hinv_mul : Ring.inverse P * P = 1 := Ring.inverse_mul_cancel P hPu
  have hPinv_sa : IsSelfAdjoint (Ring.inverse P) := by
    rw [IsSelfAdjoint]; calc star (Ring.inverse P)
        = (star (Ring.inverse P) * P) * Ring.inverse P := by rw [mul_assoc, hmul_inv, mul_one]
      _ = star (P * Ring.inverse P) * Ring.inverse P := by rw [star_mul, hPsa.star_eq]
      _ = Ring.inverse P := by rw [hmul_inv, star_one, one_mul]
  have hcomm_inv : Ring.inverse P * Q = Q * Ring.inverse P := by
    calc Ring.inverse P * Q = Ring.inverse P * (Q * P) * Ring.inverse P := by
          rw [← mul_one (Ring.inverse P * Q), ← hmul_inv]; simp only [mul_assoc]
      _ = Q * Ring.inverse P := by rw [hPQ.symm.eq, ← mul_assoc, hinv_mul, one_mul]
  change IsSelfAdjoint (Q * Ring.inverse P)
  rw [IsSelfAdjoint, star_mul, hPinv_sa.star_eq, hQsa.star_eq, hcomm_inv]
end InducedDefs

section FubiniHelpers
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] [∀ w, CompleteSpace (K w)]
  {μ : Measure Ω} [SigmaFinite μ] {Ω_sub : Ω → Set Ω} {basis : ∀ w : Ω, Ω → K w}
  {Λ : ∀ w : Ω, H →L[𝕜] K w} {P Q : H →L[𝕜] H}

/-- Norm-squared Tonelli equivalence on `inducedSubMeasure μ Ω_sub`. -/
theorem integrable_norm_inner_inducedControlledSeq_sq_iff
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) (h : H) :
    (Integrable (fun p : Ω × Ω ↦ ‖⟪inducedControlledSeq Λ basis p, h⟫_𝕜‖ ^ 2)
        (inducedSubMeasure μ Ω_sub) ↔ Integrable (fun w : Ω ↦ ‖Λ w h‖ ^ 2) μ) ∧
    (Integrable (fun w : Ω ↦ ‖Λ w h‖ ^ 2) μ →
      (∫ p, ‖⟪inducedControlledSeq Λ basis p, h⟫_𝕜‖ ^ 2 ∂inducedSubMeasure μ Ω_sub) =
        ∫ w, ‖Λ w h‖ ^ 2 ∂μ) := by
  let g : Ω × Ω → ℝ := fun p ↦ ‖⟪inducedControlledSeq Λ basis p, h⟫_𝕜‖ ^ 2
  let G : Ω × Ω → ℝ := (inducedSubSet Ω_sub).indicator g
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) :=
    (aestronglyMeasurable_indicator_iff hset).mpr ((hjoint h).norm.pow 2)
  have hslice_eq : ∀ w : Ω, (fun v : Ω ↦ G (w, v)) =
      (Ω_sub w).indicator (fun v ↦ ‖⟪basis w v, Λ w h⟫_𝕜‖ ^ 2) := fun w ↦ by
    simpa only [G, g, inducedControlledSeq_apply, ContinuousLinearMap.adjoint_inner_left] using
      indicator_inducedSubSet_slice Ω_sub g w
  have hslice_int : ∀ w : Ω, Integrable (fun v : Ω ↦ G (w, v)) μ := fun w ↦ by
    rw [hslice_eq w, integrable_indicator_iff (hb.1 w)]; exact (hb.integral_norm_inner_sq w _).1
  have hslice_val : ∀ w : Ω, (∫ v, G (w, v) ∂μ) = ‖Λ w h‖ ^ 2 := fun w ↦ by
    rw [hslice_eq w, integral_indicator (hb.1 w), (hb.integral_norm_inner_sq w (Λ w h)).2]
  have hslice_norm : ∀ w : Ω, (∫ v, ‖G (w, v)‖ ∂μ) = ‖Λ w h‖ ^ 2 := fun w ↦ by
    rw [funext fun _ ↦ Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _),
      hslice_val w]
  have hiff : Integrable g (inducedSubMeasure μ Ω_sub) ↔
      Integrable (fun w : Ω ↦ ‖Λ w h‖ ^ 2) μ := by
    rw [inducedSubMeasure_def, ← IntegrableOn, ← integrable_indicator_iff hset,
      integrable_prod_iff hG_meas]; simp only [hslice_norm]
    exact ⟨fun hprod ↦ hprod.2, fun hint ↦ ⟨Eventually.of_forall hslice_int, hint⟩⟩
  refine ⟨hiff, fun hint ↦ ?_⟩
  have hG_int : Integrable G (μ.prod μ) := (integrable_indicator_iff hset).mpr (hiff.mpr hint)
  rw [inducedSubMeasure_def, ← integral_indicator hset, integral_prod G hG_int]
  simp only [hslice_val]

/-- Continuous $g$-Bessel equivalence between `Λ` and `inducedControlledSeq Λ basis`. -/
theorem isContinuousGBessel_induced_iff
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) :
    IsContinuousGBessel μ Λ ↔ IsContinuousGBessel (inducedSubMeasure μ Ω_sub)
      (scalarGFamily 𝕜 (inducedControlledSeq Λ basis)) := by
  rw [isContinuousGBessel_iff, isContinuousGBessel_iff]; refine exists_congr fun B₀ ↦ ?_
  rw [isContinuousGBesselWithBound_scalarGFamily_iff, isContinuousGBesselWithBound_iff,
    isContinuousBesselWithBound_iff]; refine and_congr_right fun _ ↦ forall_congr' fun f ↦ ?_
  obtain ⟨hiff, heq⟩ := integrable_norm_inner_inducedControlledSeq_sq_iff hb hset hjoint f
  exact ⟨fun ⟨hint, hle⟩ ↦ ⟨hiff.mpr hint, (heq hint).trans_le hle⟩,
    fun ⟨hint', hle⟩ ↦ ⟨hiff.mp hint', (heq (hiff.mp hint')) ▸ hle⟩⟩

/-- Fubini inner-product identity on `inducedSubMeasure μ Ω_sub` for continuous $g$-Bessel `Λ`. -/
theorem integral_inducedSubMeasure_inner_pair
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) (hbess : IsContinuousGBessel μ Λ) (h₁ h₂ : H) :
    Integrable (fun p ↦
        ⟪inducedControlledSeq Λ basis p, h₁⟫_𝕜 * ⟪h₂, inducedControlledSeq Λ basis p⟫_𝕜)
        (inducedSubMeasure μ Ω_sub) ∧ Integrable (fun w ↦ ⟪Λ w h₂, Λ w h₁⟫_𝕜) μ ∧
      (∫ p, ⟪inducedControlledSeq Λ basis p, h₁⟫_𝕜 * ⟪h₂, inducedControlledSeq Λ basis p⟫_𝕜
          ∂inducedSubMeasure μ Ω_sub) = ∫ w, ⟪Λ w h₂, Λ w h₁⟫_𝕜 ∂μ := by
  let ν := inducedSubMeasure μ Ω_sub; let u := inducedControlledSeq Λ basis
  let ψ : Ω × Ω → 𝕜 := fun p ↦ ⟪u p, h₁⟫_𝕜 * ⟪h₂, u p⟫_𝕜
  have hmeas₂ : AEStronglyMeasurable (fun p ↦ ⟪h₂, u p⟫_𝕜) ν := by
    rw [show (fun p ↦ ⟪h₂, u p⟫_𝕜) = fun p ↦ starRingEnd 𝕜 ⟪u p, h₂⟫_𝕜 from
      funext fun _ ↦ (inner_conj_symm _ _).symm]
    exact RCLike.continuous_conj.comp_aestronglyMeasurable (hjoint h₂)
  have hint_sq₁ := (integrable_norm_inner_inducedControlledSeq_sq_iff hb hset hjoint h₁).1.mpr
    (hbess.integrable h₁)
  have hint_sq₂ := (integrable_norm_inner_inducedControlledSeq_sq_iff hb hset hjoint h₂).1.mpr
    (hbess.integrable h₂)
  have hψ_int : Integrable ψ ν :=
    ((hint_sq₁.add hint_sq₂).const_mul (1 / 2 : ℝ)).mono' ((hjoint h₁).mul hmeas₂)
      (Eventually.of_forall fun p ↦ by
        dsimp only [ψ, Pi.add_apply]; rw [norm_mul, norm_inner_symm h₂ (u p)]
        linarith [sq_nonneg (‖⟪u p, h₁⟫_𝕜‖ - ‖⟪u p, h₂⟫_𝕜‖)])
  let Ψ : Ω × Ω → 𝕜 := (inducedSubSet Ω_sub).indicator ψ
  have hΨ_int : Integrable Ψ (μ.prod μ) := (integrable_indicator_iff hset).mpr hψ_int
  have hslice_val : ∀ w : Ω, (∫ v, Ψ (w, v) ∂μ) = ⟪Λ w h₂, Λ w h₁⟫_𝕜 := fun w ↦ by
    have hslice_eq : (fun v : Ω ↦ Ψ (w, v)) =
        (Ω_sub w).indicator (fun v ↦ ⟪basis w v, Λ w h₁⟫_𝕜 * ⟪Λ w h₂, basis w v⟫_𝕜) := by
      simpa only [Ψ, ψ, u, inducedControlledSeq_apply, ContinuousLinearMap.adjoint_inner_left,
        ContinuousLinearMap.adjoint_inner_right] using indicator_inducedSubSet_slice Ω_sub ψ w
    rw [hslice_eq, integral_indicator (hb.1 w), (hb.2.1 w (Λ w h₁) (Λ w h₂)).2]
  refine ⟨hψ_int, by simpa only [hslice_val] using hΨ_int.integral_prod_left, ?_⟩
  change (∫ p, ψ p ∂inducedSubMeasure μ Ω_sub) = ∫ w, ⟪Λ w h₂, Λ w h₁⟫_𝕜 ∂μ
  rw [inducedSubMeasure_def, ← integral_indicator hset, integral_prod Ψ hΨ_int]
  simp only [hslice_val]

private lemma isContinuousBessel_apply_op_induced_iff (hPsa : IsSelfAdjoint P) (hPu : IsUnit P)
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) : IsContinuousBessel 𝕜 (inducedSubMeasure μ Ω_sub)
        (fun p ↦ P (inducedControlledSeq Λ basis p)) ↔ IsContinuousGBessel μ Λ := by
  have hseq : (fun p : Ω × Ω ↦ P (inducedControlledSeq Λ basis p)) =
      inducedControlledSeq (fun w ↦ (Λ w).comp P) basis := funext fun p ↦ by
    simp only [inducedControlledSeq_apply, ContinuousLinearMap.adjoint_comp, hPsa.adjoint_eq,
      comp_apply]
  have hjoint' : ∀ h : H, AEStronglyMeasurable
      (fun p ↦ ⟪inducedControlledSeq (fun w ↦ (Λ w).comp P) basis p, h⟫_𝕜)
      (inducedSubMeasure μ Ω_sub) := fun h ↦ by
    rw [show (fun p ↦ ⟪inducedControlledSeq (fun w ↦ (Λ w).comp P) basis p, h⟫_𝕜) =
      fun p ↦ ⟪inducedControlledSeq Λ basis p, P h⟫_𝕜 from funext fun p ↦ by
        rw [← hseq, ← P.adjoint_inner_right, hPsa.adjoint_eq]]; exact hjoint (P h)
  rw [hseq, isContinuousBessel_iff]
  simp only [← isContinuousGBesselWithBound_scalarGFamily_iff, ← isContinuousGBessel_iff,
    ← isContinuousGBessel_induced_iff hb hset hjoint']
  refine ⟨fun ⟨B₁, hB₁⟩ ↦ ?_, fun ⟨B₀, hB₀⟩ ↦ ⟨_, hB₀.comp_right P⟩⟩
  have hmul : P.comp (Ring.inverse P) = 1 := Ring.mul_inverse_cancel P hPu
  have heq : Λ = fun w ↦ ((Λ w).comp P).comp (Ring.inverse P) := funext fun w ↦
    ContinuousLinearMap.ext fun g ↦ (congrArg (Λ w) (DFunLike.congr_fun hmul g)).symm
  rw [heq]; exact ⟨_, hB₁.comp_right (Ring.inverse P)⟩

private lemma controlledGFrameWithBounds_iff_biControlled_of_pt {P' Q' : H →L[𝕜] H}
    {F : Ω × Ω → H} (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub))
    (hbess_iff : IsContinuousGBessel μ Λ ↔ IsContinuousBessel 𝕜 (inducedSubMeasure μ Ω_sub) F)
    (hpt : ∀ f : H, (fun p : Ω × Ω ↦ ⟪P' (F p), f⟫_𝕜 * ⟪f, Q' (F p)⟫_𝕜) =
      fun p ↦ ⟪inducedControlledSeq Λ basis p, P f⟫_𝕜 *
        ⟪Q f, inducedControlledSeq Λ basis p⟫_𝕜) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsContinuousBessel 𝕜 (inducedSubMeasure μ Ω_sub) F ∧
        IsBiControlledContinuousFrameWithBounds 𝕜 (inducedSubMeasure μ Ω_sub) P' Q' F A B := by
  refine ⟨fun ⟨hbess, hA, hAB, hf⟩ ↦ ⟨hbess_iff.mp hbess, hA, hAB, fun f ↦ ?_⟩,
    fun ⟨hbess', hA, hAB, hf⟩ ↦ ?_⟩
  · obtain ⟨hint_p, _, heq⟩ :=
      integral_inducedSubMeasure_inner_pair hb hset hjoint hbess (P f) (Q f)
    obtain ⟨_, him, hlo, hhi⟩ := hf f; rw [hpt f]; rw [← heq] at him hlo hhi
    exact ⟨hint_p, him, hlo, hhi⟩
  · have hbess := hbess_iff.mpr hbess'; refine ⟨hbess, hA, hAB, fun f ↦ ?_⟩
    obtain ⟨_, hint_w, heq⟩ :=
      integral_inducedSubMeasure_inner_pair hb hset hjoint hbess (P f) (Q f)
    obtain ⟨_, him, hlo, hhi⟩ := hf f; rw [hpt f, heq] at him hlo hhi
    exact ⟨hint_w, him, hlo, hhi⟩

/-- Bounds-preserving equivalence with `scalarGFamily 𝕜 (inducedControlledSeq Λ basis)`. -/
theorem theorem_2_5_bounds_iff (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsControlledContinuousGFrameWithBounds (inducedSubMeasure μ Ω_sub) P Q
        (scalarGFamily 𝕜 (inducedControlledSeq Λ basis)) A B := by
  have hPsa := ((isStrictlyPositive_iff_isPositive_and_isUnit P).mp hP).1.isSelfAdjoint
  have hQsa := ((isStrictlyPositive_iff_isPositive_and_isUnit Q).mp hQ).1.isSelfAdjoint
  rw [isControlledContinuousGFrameWithBounds_scalarGFamily_iff hPsa hQsa]
  refine controlledGFrameWithBounds_iff_biControlled_of_pt hb hset hjoint ?_ fun f ↦ funext
    fun p ↦ by rw [← P.adjoint_inner_right, hPsa.adjoint_eq,
      ← Q.adjoint_inner_left, hQsa.adjoint_eq]
  rw [isContinuousGBessel_induced_iff hb hset hjoint, isContinuousGBessel_iff,
    isContinuousBessel_iff]; simp only [isContinuousGBesselWithBound_scalarGFamily_iff]

/-- Existential equivalence with `scalarGFamily 𝕜 (inducedControlledSeq Λ basis)`. -/
theorem theorem_2_5_iff (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) : IsControlledContinuousGFrame μ P Q Λ ↔
    IsControlledContinuousGFrame (inducedSubMeasure μ Ω_sub) P Q
      (scalarGFamily 𝕜 (inducedControlledSeq Λ basis)) := by
  simp only [isControlledContinuousGFrame_iff, theorem_2_5_bounds_iff hP hQ hb hset hjoint]

/-- Vector-frame induced-sequence characterization via `IsBiControlledContinuousFrame`. -/
theorem theorem_2_5_biControlled_iff (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) : IsControlledContinuousGFrame μ P Q Λ ↔
    IsContinuousBessel 𝕜 (inducedSubMeasure μ Ω_sub) (inducedControlledSeq Λ basis) ∧
      IsBiControlledContinuousFrame 𝕜 (inducedSubMeasure μ Ω_sub) P Q
        (inducedControlledSeq Λ basis) := by
  obtain ⟨hPpos, hPu⟩ := (isStrictlyPositive_iff_isPositive_and_isUnit P).mp hP
  obtain ⟨hQpos, hQu⟩ := (isStrictlyPositive_iff_isPositive_and_isUnit Q).mp hQ
  rw [theorem_2_5_iff hP hQ hb hset hjoint, isControlledContinuousGFrame_iff,
    isBiControlledContinuousFrame_iff]
  simp only [isControlledContinuousGFrameWithBounds_scalarGFamily_iff hPpos.isSelfAdjoint
    hQpos.isSelfAdjoint]; exact ⟨fun ⟨A, B, hbess, hbounds⟩ ↦ ⟨hbess, hPu, hQu, A, B, hbounds⟩,
    fun ⟨hbess, _, _, A, B, hbounds⟩ ↦ ⟨A, B, hbess, hbounds⟩⟩

/-- Bounds-preserving `(Q ∘L Ring.inverse P)`-controlled vector-frame characterization. -/
theorem theorem_2_6_vector_bounds_iff (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsContinuousBessel 𝕜 (inducedSubMeasure μ Ω_sub)
          (fun p ↦ P (inducedControlledSeq Λ basis p)) ∧
        IsControlledContinuousFrameWithBounds 𝕜 (inducedSubMeasure μ Ω_sub)
          (Q.comp (Ring.inverse P)) (fun p ↦ P (inducedControlledSeq Λ basis p)) A B := by
  obtain ⟨hPpos, hPu⟩ := (isStrictlyPositive_iff_isPositive_and_isUnit P).mp hP
  obtain ⟨hQpos, _⟩ := (isStrictlyPositive_iff_isPositive_and_isUnit Q).mp hQ
  have hinv_mul : (Ring.inverse P).comp P = 1 := Ring.inverse_mul_cancel P hPu
  rw [← isBiControlledContinuousFrameWithBounds_one_left_iff]
  refine controlledGFrameWithBounds_iff_biControlled_of_pt hb hset hjoint
    (isContinuousBessel_apply_op_induced_iff hPpos.isSelfAdjoint hPu hb hset hjoint).symm
    fun f ↦ funext fun p ↦ ?_
  have hcancel : (Ring.inverse P) (P (inducedControlledSeq Λ basis p)) =
      inducedControlledSeq Λ basis p := DFunLike.congr_fun hinv_mul _
  rw [one_apply_eq_self, comp_apply, hcancel, ← P.adjoint_inner_right,
    hPpos.isSelfAdjoint.adjoint_eq, ← Q.adjoint_inner_left, hQpos.isSelfAdjoint.adjoint_eq]

/-- Unconditional `(Q ∘L Ring.inverse P)`-controlled vector-frame equivalence. -/
theorem theorem_2_6_vector_iff (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) : IsControlledContinuousGFrame μ P Q Λ ↔
    IsContinuousBessel 𝕜 (inducedSubMeasure μ Ω_sub)
        (fun p ↦ P (inducedControlledSeq Λ basis p)) ∧
      IsControlledContinuousFrame 𝕜 (inducedSubMeasure μ Ω_sub)
        (Q.comp (Ring.inverse P)) (fun p ↦ P (inducedControlledSeq Λ basis p)) := by
  have hPu : IsUnit P := ((isStrictlyPositive_iff_isPositive_and_isUnit P).mp hP).2
  have hQu : IsUnit Q := ((isStrictlyPositive_iff_isPositive_and_isUnit Q).mp hQ).2
  have hu_comp : IsUnit (Q.comp (Ring.inverse P)) := hQu.mul <|
    isUnit_iff_exists.mpr ⟨P, Ring.inverse_mul_cancel P hPu, Ring.mul_inverse_cancel P hPu⟩
  rw [isControlledContinuousGFrame_iff, isControlledContinuousFrame_iff]
  simp only [theorem_2_6_vector_bounds_iff hP hQ hb hset hjoint]
  exact ⟨fun ⟨A, B, hbess, hbounds⟩ ↦ ⟨hbess, hu_comp, A, B, hbounds⟩,
    fun ⟨hbess, _, A, B, hbounds⟩ ↦ ⟨A, B, hbess, hbounds⟩⟩

/-- Bounds-preserving `(Q ∘L Ring.inverse P, 1)` scalar $g$-family equivalence (`Commute P Q`). -/
theorem theorem_2_6_bounds_iff (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q)
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) {A B : ℝ} :
    IsControlledContinuousGFrameWithBounds μ P Q Λ A B ↔
      IsControlledContinuousGFrameWithBounds (inducedSubMeasure μ Ω_sub)
        (Q.comp (Ring.inverse P)) 1
        (scalarGFamily 𝕜 (fun p ↦ P (inducedControlledSeq Λ basis p))) A B := by
  obtain ⟨hPpos, hPu⟩ := (isStrictlyPositive_iff_isPositive_and_isUnit P).mp hP
  obtain ⟨hQpos, _⟩ := (isStrictlyPositive_iff_isPositive_and_isUnit Q).mp hQ
  have hRsa := isSelfAdjoint_comp_ringInverse_of_commute hPpos.isSelfAdjoint hPu
    hQpos.isSelfAdjoint hPQ; rw [theorem_2_6_vector_bounds_iff hP hQ hb hset hjoint,
    isControlledContinuousGFrameWithBounds_scalarGFamily_iff hRsa (IsSelfAdjoint.one _),
    isBiControlledContinuousFrameWithBounds_one_right_iff]

/-- Existential `(Q ∘L Ring.inverse P, 1)` scalar $g$-family equivalence (`Commute P Q`). -/
theorem theorem_2_6_iff (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q)
    (hPQ : Commute P Q) (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) : IsControlledContinuousGFrame μ P Q Λ ↔
    IsControlledContinuousGFrame (inducedSubMeasure μ Ω_sub) (Q.comp (Ring.inverse P)) 1
      (scalarGFamily 𝕜 (fun p ↦ P (inducedControlledSeq Λ basis p))) := by
  simp only [isControlledContinuousGFrame_iff, theorem_2_6_bounds_iff hP hQ hPQ hb hset hjoint]
end FubiniHelpers

section CombinedEquivalence
variable {𝕜 H Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H] [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
  [MeasurableSpace Ω] {K : Ω → Type*} [∀ w, NormedAddCommGroup (K w)]
  [∀ w, InnerProductSpace 𝕜 (K w)] [∀ w, CompleteSpace (K w)]
  {e : ℕ → ∀ w : Ω, K w} {μ : Measure Ω} {P Q : H →L[𝕜] H} {Λ : ∀ w : Ω, H →L[𝕜] K w}

/-- Six-way equivalence characterizing `(P, Q)`-controlled continuous $g$-frames. -/
theorem theorem_2_7_tfae [SigmaFinite μ] {Ω_sub : Ω → Set Ω} {basis : ∀ w : Ω, Ω → K w}
    (he : IsMeasurableFiberSeq 𝕜 e) (hP : _root_.IsStrictlyPositive P)
    (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q) (hmeas : IsMeasurableGFamily e μ Λ)
    (hPS : Commute P (contGFrameCLM he μ Λ)) (hQS : Commute Q (contGFrameCLM he μ Λ))
    (hb : IsContinuousOrthonormalBasis (𝕜 := 𝕜) μ Ω_sub basis)
    (hset : MeasurableSet (inducedSubSet Ω_sub)) (hjoint : ∀ h : H,
      AEStronglyMeasurable (fun p ↦ ⟪inducedControlledSeq Λ basis p, h⟫_𝕜)
        (inducedSubMeasure μ Ω_sub)) : [IsControlledContinuousGFrame μ P Q Λ,
      IsControlledContinuousGFrame μ (CFC.sqrt (P ∘L Q)) (CFC.sqrt (P ∘L Q)) Λ,
      IsControlledContinuousGFrame μ (Q ∘L P) 1 Λ,
      IsControlledContinuousGFrame (inducedSubMeasure μ Ω_sub) P Q
        (scalarGFamily 𝕜 (inducedControlledSeq Λ basis)),
      IsControlledContinuousGFrame (inducedSubMeasure μ Ω_sub) (Q.comp (Ring.inverse P)) 1
        (scalarGFamily 𝕜 (fun p ↦ P (inducedControlledSeq Λ basis p))),
      IsContinuousGFrame μ Λ].TFAE := by
  tfae_have 1 ↔ 2 := theorem_2_2_iff he hP hQ hPQ hmeas hPS hQS
  tfae_have 1 ↔ 3 := theorem_2_3_qp_iff he hP hQ hPQ hmeas hPS hQS
  tfae_have 1 ↔ 4 := theorem_2_5_iff hP hQ hb hset hjoint
  tfae_have 1 ↔ 5 := theorem_2_6_iff hP hQ hPQ hb hset hjoint
  tfae_have 1 ↔ 6 := theorem_2_1_iff he hP hQ hPQ hmeas hPS hQS; tfae_finish

/-- Explicit continuous $g$-frame bounds accompanying the six-way characterization. -/
theorem theorem_2_7_bounds [Nontrivial H] (he : IsMeasurableFiberSeq 𝕜 e)
    (hP : _root_.IsStrictlyPositive P) (hQ : _root_.IsStrictlyPositive Q) (hPQ : Commute P Q)
    (hmeas : IsMeasurableGFamily e μ Λ) (hPS : Commute P (contGFrameCLM he μ Λ))
    (hQS : Commute Q (contGFrameCLM he μ Λ)) {A B : ℝ}
    (hΛ : IsControlledContinuousGFrameWithBounds μ P Q Λ A B) : IsContinuousGFrameWithBounds μ Λ
      (A / ‖CFC.sqrt (P ∘L Q)‖ ^ 2) (B * ‖invSqrt (P ∘L Q)‖ ^ 2) :=
  isControlledContinuousGFrameWithBounds_imp_bounds_of_commute he hP hQ hPQ hmeas hPS hQS hΛ
end CombinedEquivalence

end Papers.arxiv_2210_13211
