module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.CostFunctionalGrad

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Carleman Convexification of the Semi-Discrete RTE Least-Squares Functional (Theorem 4.2)

This module formalizes **Theorem 4.2** (`(4.80)`--`(4.10)`), Sections 5.2 (`(5.6)`--`(5.15)`),
and the unique constrained minimizer properties of `arXiv:2206.11675v1`, proved under standard
Lean axioms on top of `CostFunctionalGrad`:

1. **Carleman strong convexity (`(4.9)`--`(4.90)`)**: `rteStrongConvexityConst`,
   `rteConvexityThreshold`, and strong convexity on `semiDiscreteClosedBall hm hab h R P` for
   `lam ≥ lam₁` with `λ`-independent factor `C₃ * Real.exp (2 * lam * a)`.
2. **Unique minimizer and variational inequality (`(4.10)`)**: `rteCostMinimizer`, existence and
   uniqueness on nonempty `semiDiscreteClosedBall hm hab h R P`, `(4.10)`, quadratic growth, and
   bundled statements `theorem4_2_part1`, `theorem4_2_part2`, `theorem4_2_part3`, `theorem4_2`.

## Source correspondence & notes

* `arXiv:2206.11675v1`, Section 4 (`(4.80)`--`(4.10)`) and Section 5.2 (`(5.6)`--`(5.15)`).
* In `(5.12)` (`TRv4.tex:1714`), `W_{1y}^h` lies in `L²(a, b)` rather than `L^∞`; integrating
  against `e^{2 λ y}` and applying `sum_integral_norm_mul_sq_rep_exp_le` gives `(5.15)`--`(4.9)`.
* Existence in Part 3 requires `(semiDiscreteClosedBall hm hab h R P).Nonempty`
  (`exists_empty_semiDiscreteClosedBall`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval InnerProductSpace ENNReal

namespace Papers.arxiv_2206_11675

open TauCeti

local instance instIsFiniteMeasureIooConv2 (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by simp⟩

/-! ### Section 4: Theorem 4.2, Part 2 — Carleman Strong Convexity `(4.9)`--`(4.90)` -/

section StrongConvexity

private lemma norm_sq_add_ge_half_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : (1 / 2 : ℝ) * ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
  have h1 : 0 ≤ ‖x + (2 : ℝ) • y‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
  rw [norm_add_sq_real]; linarith

private lemma norm_sq_add_le_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : 0 ≤ ‖x - y‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at h1; rw [norm_add_sq_real]; linarith

/-- Explicit `λ`-independent strong-convexity constant
`C₃ = (rtePrincipalInvBound A d N)⁻¹ ^ 2 / 32` for Theorem 4.2, Part 2 (`(4.9)`). -/
def rteStrongConvexityConst (A d : ℝ) (N : ℕ) : ℝ :=
  (rtePrincipalInvBound A d N)⁻¹ ^ 2 / 32

theorem rteStrongConvexityConst_def (A d : ℝ) (N : ℕ) :
    rteStrongConvexityConst A d N = (rtePrincipalInvBound A d N)⁻¹ ^ 2 / 32 := by rfl

theorem rteStrongConvexityConst_pos (A d : ℝ) (N : ℕ) :
    0 < rteStrongConvexityConst A d N := by
  rw [rteStrongConvexityConst_def]; have := rtePrincipalInvBound_pos A d N; positivity

private lemma abs_two_inner_carlemanWeightL2_le_of_sq_rep_bound {N n m : ℕ} {a b h : ℝ}
    (hm : 2 ≤ m) (hab : a < b) (lam : ℝ) (Res₁ F₂ : SemiDiscreteL2 N n m a b)
    (v : SemiDiscreteH10 N n m a b h) {CF Rres eps : ℝ} (hCF : 0 ≤ CF) (hRes : ‖Res₁‖ ≤ Rres)
    (heps : 0 < eps)
    (hF2_pt : ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
      Real.sqrt (∑ k : Fin N, (F₂ j k y) ^ 2) ≤
        CF * ∑ s : Fin N, (semiDiscreteRep hab (v.toH1 hm) (interiorToFullGrid hm j) s
          (projIcc a b hab.le y)) ^ 2) :
    |2 * ⟪carlemanWeightL2 a b lam Res₁, carlemanWeightL2 a b lam F₂⟫_ℝ| ≤
      (2 * CF * eps) * (‖carlemanWeightL2 a b lam v.derivY‖ ^ 2 +
          lam ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2) +
        (2 * CF * (2 * (N : ℝ) * (b - a) * Rres ^ 2 / eps)) *
          ‖carlemanWeightL2 a b lam v.value‖ ^ 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hpt_sum :
      (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
        Real.sqrt (∑ k : Fin N, (Res₁ j k y) ^ 2) *
          Real.sqrt (∑ k : Fin N, (F₂ j k y) ^ 2) * Real.exp (2 * lam * y)) ≤
      CF * (∑ j : InteriorGridIndex n m, ∫ y in Ioo a b,
        Real.sqrt (∑ k : Fin N, (Res₁ j k y) ^ 2) *
          (∑ s : Fin N, (semiDiscreteRep hab (v.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2) * Real.exp (2 * lam * y)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← integral_const_mul]
    have hmem_rhs := memLp_of_continuousOn_Icc (a := a) (b := b)
      (f := fun y ↦ CF * ((∑ s : Fin N, (semiDiscreteRep hab (v.toH1 hm)
        (interiorToFullGrid hm j) s (projIcc a b hab.le y)) ^ 2) * Real.exp (2 * lam * y)))
      (by fun_prop)
    have hint_rhs : Integrable (fun y ↦ CF * (Real.sqrt (∑ k : Fin N, (Res₁ j k y) ^ 2) *
        (∑ s : Fin N, (semiDiscreteRep hab (v.toH1 hm) (interiorToFullGrid hm j) s
          (projIcc a b hab.le y)) ^ 2) * Real.exp (2 * lam * y)))
        (volume.restrict (Ioo a b)) :=
      ((memLp_sqrt_sum_sq Res₁ j).integrable_mul hmem_rhs).congr
        (Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)
    refine integral_mono_ae (integrable_sqrt_sum_sq_mul_exp lam Res₁ F₂ j) hint_rhs ?_
    filter_upwards [hF2_pt j] with y hy
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg _))
      (Real.exp_pos _).le).trans_eq (by ring)
  have hay := sum_integral_norm_mul_sq_rep_exp_le hm hab lam Res₁ v heps
  have hcb_le : 2 * (N : ℝ) * (b - a) * ‖Res₁‖ ^ 2 / eps ≤
      2 * (N : ℝ) * (b - a) * Rres ^ 2 / eps :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hRes 2)
      (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (sub_nonneg.mpr hab.le)))
      heps.le
  have h2 := ((abs_inner_carlemanWeightL2_le lam Res₁ F₂).trans hpt_sum).trans
    (mul_le_mul_of_nonneg_left hay hCF)
  nlinarith [mul_le_mul_of_nonneg_right hcb_le (sq_nonneg ‖carlemanWeightL2 a b lam v.value‖)]

private lemma cw_dinv_norm_sq_le {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a) (lam : ℝ)
    (Q : SemiDiscreteL2 N n m a b) :
    ‖carlemanWeightL2 a b lam (rteMatrixMulL2 hm hA.le (fun x ↦ (rtePrincipalMatrix n d N x)⁻¹)
        (continuousOn_rtePrincipalMatrix_inv (b := b) hn hd ha) Q)‖ ^ 2 ≤
      ((N : ℝ) * rtePrincipalInvBound A d N) ^ 2 * ‖carlemanWeightL2 a b lam Q‖ ^ 2 := by
  have hDinv_norm := norm_rteMatrixMulL2_le_of_entry_bound hm hA.le
    (continuousOn_rtePrincipalMatrix_inv (b := b) hn hd ha) (rtePrincipalInvBound_pos A d N).le
    (fun _ hx k s ↦ abs_rtePrincipalMatrix_inv_le (b := b) hn hd ha hx k s)
  rw [carlemanWeightL2_rteMatrixMulL2 hm hA.le lam]
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    ((ContinuousLinearMap.le_opNorm _ (carlemanWeightL2 a b lam Q)).trans
      (mul_le_mul_of_nonneg_right hDinv_norm (norm_nonneg _))) 2
  rwa [mul_pow] at h1

private lemma convexity_termA_abstract {cD termN x1 x2 y1 y2 der val c1 c2 CA0 : ℝ}
    (hcD : 0 < cD) (hDN : cD * ((1 / 2 : ℝ) * termN - (2 * x1 + 2 * x2)) ≤ y1)
    (hcarl : (1 / 4 : ℝ) * (der + y2) ≤ termN) (hx1 : x1 ≤ c1 * val) (hx2 : x2 ≤ c2 * val)
    (hCA0 : CA0 = 2 * cD * (c1 + c2)) : (cD / 8) * (der + y2) - CA0 * val ≤ y1 := by
  have h1 : (cD / 8) * (der + y2) ≤ (cD / 2) * termN := by
    nlinarith [mul_le_mul_of_nonneg_left hcarl hcD.le]
  have h3 : cD * (2 * x1 + 2 * x2) ≤ CA0 * val := by
    rw [hCA0]; nlinarith [mul_le_mul_of_nonneg_left (show 2 * x1 + 2 * x2 ≤ 2 * (c1 + c2) * val by
      linarith) hcD.le]
  linarith

private lemma convexity_combine_abstract {cD der val lam_sq CA0 CB0 tA tB lhs : ℝ}
    (hcD : 0 < cD) (hder : 0 ≤ der) (hval : 0 ≤ val)
    (hA : (cD / 8) * (der + lam_sq * val) - CA0 * val ≤ tA)
    (hB : |tB| ≤ (cD / 16) * (der + lam_sq * val) + CB0 * val)
    (hlam_abs : CA0 + CB0 ≤ (cD / 32) * lam_sq) (hlhs : lhs = tA + tB) :
    (cD / 32) * (der + lam_sq * val) ≤ lhs := by
  have hneg : -|tB| ≤ tB := neg_abs_le _
  have hval_ge : (CA0 + CB0) * val ≤ (cD / 32) * (lam_sq * val) :=
    (mul_le_mul_of_nonneg_right hlam_abs hval).trans_eq (by ring)
  nlinarith

private lemma exp_h1Norm_sq_le_cw {N n m : ℕ} {a b h0 h lam : ℝ} (hm : 2 ≤ m) (hab : a < b)
    (hh0 : 0 < h0) (hh : h0 ≤ h) (hlam_nn : 0 ≤ lam)
    (hlam_h0 : 1 + (n : ℝ) * h0⁻¹ ^ 2 ≤ lam ^ 2) {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    Real.exp (2 * lam * a) * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
      ‖carlemanWeightL2 a b lam (semiDiscreteDiffToH10 hm hab h hP).derivY‖ ^ 2 +
        lam ^ 2 * ‖carlemanWeightL2 a b lam (semiDiscreteDiffToH10 hm hab h hP).value‖ ^ 2 := by
  let v := semiDiscreteDiffToH10 hm hab h hP
  have hh_inv : h⁻¹ ^ 2 ≤ h0⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr (hh0.trans_le hh).le)
    ((inv_le_inv₀ (hh0.trans_le hh) hh0).mpr hh) 2
  have hdiffX_sum : ∑ k : Fin n, ‖carlemanWeightL2 a b lam (v.diffX k)‖ ^ 2 ≤
      (n : ℝ) * h0⁻¹ ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 :=
    (Finset.sum_le_sum fun k _ ↦ (norm_sq_carlemanWeightL2_diffX_le_same_weight v lam k).trans
      (mul_le_mul_of_nonneg_right hh_inv (sq_nonneg _))).trans_eq (by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
  rw [← norm_semiDiscreteDiffToH10 hm hab h hP, SemiDiscreteH10.norm_sq_eq, mul_add, mul_add,
    Finset.mul_sum]
  have hge_val := norm_sq_carlemanWeightL2_ge_exp_mul hlam_nn v.value
  have hge_der := norm_sq_carlemanWeightL2_ge_exp_mul hlam_nn v.derivY
  have hge_dx : ∑ k : Fin n, Real.exp (2 * lam * a) * ‖v.diffX k‖ ^ 2 ≤
      ∑ k : Fin n, ‖carlemanWeightL2 a b lam (v.diffX k)‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦ norm_sq_carlemanWeightL2_ge_exp_mul hlam_nn (v.diffX k)
  have hlam_val :=
    mul_le_mul_of_nonneg_right hlam_h0 (sq_nonneg ‖carlemanWeightL2 a b lam v.value‖)
  linarith

/-- Existence of a Carleman convexity threshold `λ₁ ≥ rteCarlemanThreshold A d N n h0` above
which `rteCostFunctional` is strongly convex with explicit constant
`rteStrongConvexityConst A d N * Real.exp (2 * lam * a)` across all pairs of fields with norm at
most `R` and matching boundary trace. -/
theorem exists_rteConvexityThreshold (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) :
    ∃ lam₁ ≥ rteCarlemanThreshold A d N n h0, ∀ lam ≥ lam₁,
      ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
        semiDiscreteH1Norm hm h W₁ ≤ R → semiDiscreteH1Norm hm h W₂ ≤ R →
        ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
          rteStrongConvexityConst A d N * Real.exp (2 * lam * a) *
              semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
            rteCostFunctional n m A a b d N hm hn hA
                ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₂ -
              rteCostFunctional n m A a b d N hm hn hA
                ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁ -
              ⟪rteCostGrad n m A a b d N hm hn hA
                  ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁,
                semiDiscreteDiffToH10 hm hab h hP⟫_ℝ := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  let Sconst : ℝ := Real.sqrt N * TauCeti.sobolevIntervalConst (b - a)
  have hSconst_nn : 0 ≤ Sconst :=
    mul_nonneg (Real.sqrt_nonneg _) (TauCeti.sobolevIntervalConst_nonneg _)
  let Mrep : ℝ := Sconst * R
  obtain ⟨CF, hCF_pos, hCF1, _, hCF3⟩ :=
    exists_rteNonlin_pt_bounds N hm hn hA ha_pos hab hd hμ hK h hR
  obtain ⟨Cres_lip, hCres_lip_pos, hCres_lip⟩ :=
    exists_lipschitz_rteSemiDiscreteResidual hm hn hA ha_pos hab hd hμ hK h hR
  let Res := rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h
  let Flin := rteSemiDiscreteFullLinDerivOp n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h
  let Rres : ℝ := ‖Res 0‖ + Cres_lip * R
  let cD : ℝ := (rtePrincipalInvBound A d N)⁻¹ ^ 2
  have hcD_pos : 0 < cD := sq_pos_of_pos (inv_pos.mpr (rtePrincipalInvBound_pos A d N))
  let BDinv : ℝ := (N : ℝ) * rtePrincipalInvBound A d N
  let CA0 : ℝ := 2 * cD * (BDinv ^ 2 * CF ^ 2 + BDinv ^ 2 * (CF * (2 * Mrep)) ^ 2)
  let eps : ℝ := cD / (32 * CF)
  have heps_pos : 0 < eps := by positivity
  let CB0 : ℝ := 2 * CF * (2 * (N : ℝ) * (b - a) * Rres ^ 2 / eps)
  let lam₁ : ℝ := max (rteCarlemanThreshold A d N n h0)
    (Real.sqrt (max (1 + (n : ℝ) * h0⁻¹ ^ 2) (32 * (CA0 + CB0) / cD)))
  refine ⟨lam₁, le_max_left _ _, fun lam hlam W₁ W₂ hW₁ hW₂ hP ↦ ?_⟩
  have hlam_carl : rteCarlemanThreshold A d N n h0 ≤ lam := (le_max_left _ _).trans hlam
  have hlam_nn : 0 ≤ lam := (rteCarlemanThreshold_pos A d N n h0).le.trans hlam_carl
  have hlam_sq : max (1 + (n : ℝ) * h0⁻¹ ^ 2) (32 * (CA0 + CB0) / cD) ≤ lam ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans hlam) 2
    rwa [Real.sq_sqrt (le_max_of_le_left (by positivity))] at h1
  let v := semiDiscreteDiffToH10 hm hab h hP
  have hv_eq : W₁ + v.toH1 hm = W₂ := add_semiDiscreteDiffToH10_toH1 hm hab h hP
  have hv_sub_eq : W₂ - W₁ = v.toH1 hm := by rw [← hv_eq, add_sub_cancel_left]
  have hv_le_2R : semiDiscreteH1Norm hm h (W₂ - W₁) ≤ 2 * R := by
    rw [sub_eq_add_neg]
    exact (semiDiscreteH1Norm_add_le hm h W₂ (-W₁)).trans
      (by rw [semiDiscreteH1Norm_neg]; linarith)
  let DN : SemiDiscreteL2 N n m a b →L[ℝ] SemiDiscreteL2 N n m a b :=
    rteMatrixMulL2 hm hA.le (rtePrincipalMatrix n d N)
      (continuousOn_rtePrincipalMatrix d N hn ha_pos)
  let Dinv : SemiDiscreteL2 N n m a b →L[ℝ] SemiDiscreteL2 N n m a b :=
    rteMatrixMulL2 hm hA.le (fun x ↦ (rtePrincipalMatrix n d N x)⁻¹)
      (continuousOn_rtePrincipalMatrix_inv (b := b) hn hd ha)
  let Res₁ := Res W₁
  let Nlin := rteSemiDiscreteNormLinOpH10 n m A a b d N hm hn hA.le hd ha h v
  let F₁ := rteSemiDiscreteNonlinDerivOp n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h W₁ v
  let F₂ := rteSemiDiscreteNonlinRem n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK W₁ W₂
  let Φ₁ := Dinv F₁; let Φ₂ := Dinv F₂
  have hRes₁_le : ‖Res₁‖ ≤ Rres := by
    have hl := hCres_lip 0 W₁ (by simpa [semiDiscreteH1Norm_zero] using hR) hW₁
    rw [sub_zero] at hl
    rw [show Res₁ = Res 0 + (Res₁ - Res 0) from by abel]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (hl.trans (mul_le_mul_of_nonneg_left hW₁ hCres_lip_pos.le)))
  have hfact : Flin W₁ v + F₂ = DN (Nlin + Φ₁ + Φ₂) := by
    have hDN_N : DN Nlin = rteSemiDiscreteLinOpH10 n m A a b d N hm hn hA.le ha_pos h v := by
      dsimp only [DN, Nlin]
      rw [rteSemiDiscreteNormLinOpH10_apply, rteMatrixMulL2_principal_normLinOp_eq,
        rteSemiDiscreteLinOpH10_apply]
    have hcan : ∀ Q, DN (Dinv Q) = Q := fun Q ↦ rteMatrixMulL2_mul_inv_cancel hm hA.le
      (continuousOn_rtePrincipalMatrix d N hn ha_pos)
      (continuousOn_rtePrincipalMatrix_inv (b := b) hn hd ha)
      (fun _ hx ↦ isUnit_rtePrincipalMatrix hn hd ha hx) Q
    dsimp only [Flin, Φ₁, Φ₂, F₁]
    rw [map_add, map_add, hDN_N, hcan, hcan, rteSemiDiscreteFullLinDerivOp_apply]
  have hF₁_cw : ‖carlemanWeightL2 a b lam F₁‖ ^ 2 ≤
      CF ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 := by
    rw [v.value_eq_semiDiscreteValue hm]
    exact norm_sq_carlemanWeightL2_le_of_repVec_bound hm hab lam F₁ (v.toH1 hm)
      (fun j y ↦ rteNonlinearReactionDeriv n d μs K (semiDiscreteRepVec hm hab W₁ j y)
        (rteGridPoint A (interiorToFullGrid hm j) y) (semiDiscreteRepVec hm hab (v.toH1 hm) j y))
      (fun j k ↦ rteSemiDiscreteNonlinDerivOp_apply_ae hm hn hA ha_pos hab hd hμ hK h W₁ v j k)
      (fun j ↦ hCF1 W₁ (v.toH1 hm) hW₁ j)
  have hF₂_cw : ‖carlemanWeightL2 a b lam F₂‖ ^ 2 ≤
      (CF * (2 * Mrep)) ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 := by
    rw [v.value_eq_semiDiscreteValue hm]
    refine norm_sq_carlemanWeightL2_le_of_repVec_bound hm hab lam F₂ (v.toH1 hm)
      (fun j y ↦ rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
        (semiDiscreteRepVec hm hab W₂ j y) (rteGridPoint A (interiorToFullGrid hm j) y))
      (fun j k ↦ rteSemiDiscreteNonlinRem_apply_ae hm hn hA ha_pos hab hd hμ hK W₁ W₂ j k)
      fun j ↦ ?_
    filter_upwards [hCF3 W₁ W₂ hW₁ hW₂ j] with y hy
    rw [hv_sub_eq] at hy
    have hdiff_pt : ‖semiDiscreteRepVec hm hab (v.toH1 hm) j y‖ ≤ 2 * Mrep :=
      (norm_semiDiscreteRepVec_le hm hab h (v.toH1 hm) j y).trans (by
        rw [SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm, norm_semiDiscreteDiffToH10 hm hab h hP]
        exact (mul_le_mul_of_nonneg_left hv_le_2R hSconst_nn).trans_eq (by dsimp [Mrep]; ring))
    exact hy.trans (by
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff_pt hCF_pos.le) (norm_nonneg _))
  have hΦ₁_cw : ‖carlemanWeightL2 a b lam Φ₁‖ ^ 2 ≤
      (BDinv ^ 2 * CF ^ 2) * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 := by
    rw [mul_assoc]
    exact (cw_dinv_norm_sq_le hm hn hA hd ha lam F₁).trans (mul_le_mul_of_nonneg_left hF₁_cw
      (sq_nonneg _))
  have hΦ₂_cw : ‖carlemanWeightL2 a b lam Φ₂‖ ^ 2 ≤
      (BDinv ^ 2 * (CF * (2 * Mrep)) ^ 2) * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 := by
    rw [mul_assoc]
    exact (cw_dinv_norm_sq_le hm hn hA hd ha lam F₂).trans (mul_le_mul_of_nonneg_left hF₂_cw
      (sq_nonneg _))
  have hTermA :
      (cD / 8) * (‖carlemanWeightL2 a b lam v.derivY‖ ^ 2 +
          lam ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2) -
        CA0 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 ≤
      ‖carlemanWeightL2 a b lam (Flin W₁ v + F₂)‖ ^ 2 := by
    rw [hfact, carlemanWeightL2_rteMatrixMulL2 hm hA.le lam]
    have hDN_ge := norm_sq_rteMatrixMulL2_ge_of_pointwise hm hA.le
      (continuousOn_rtePrincipalMatrix d N hn ha_pos) (sq_nonneg _)
      (fun _ hx w ↦ norm_sq_toEuclideanLin_rtePrincipalMatrix_ge hn hd ha hx w)
      (carlemanWeightL2 a b lam (Nlin + Φ₁ + Φ₂))
    have hsplit1 : (1 / 2 : ℝ) * ‖carlemanWeightL2 a b lam Nlin‖ ^ 2 -
        ‖carlemanWeightL2 a b lam (Φ₁ + Φ₂)‖ ^ 2 ≤
        ‖carlemanWeightL2 a b lam (Nlin + Φ₁ + Φ₂)‖ ^ 2 := by
      rw [show Nlin + Φ₁ + Φ₂ = Nlin + (Φ₁ + Φ₂) from by abel,
        map_add (carlemanWeightL2 a b lam) Nlin (Φ₁ + Φ₂)]
      exact norm_sq_add_ge_half_sub _ _
    have hsplit2 : ‖carlemanWeightL2 a b lam (Φ₁ + Φ₂)‖ ^ 2 ≤
        2 * ‖carlemanWeightL2 a b lam Φ₁‖ ^ 2 + 2 * ‖carlemanWeightL2 a b lam Φ₂‖ ^ 2 := by
      rw [map_add]; exact norm_sq_add_le_two _ _
    have hDN_comb : cD * ((1 / 2 : ℝ) * ‖carlemanWeightL2 a b lam Nlin‖ ^ 2 -
        (2 * ‖carlemanWeightL2 a b lam Φ₁‖ ^ 2 + 2 * ‖carlemanWeightL2 a b lam Φ₂‖ ^ 2)) ≤
        ‖DN (carlemanWeightL2 a b lam (Nlin + Φ₁ + Φ₂))‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left (by linarith) hcD_pos.le).trans hDN_ge
    exact convexity_termA_abstract hcD_pos hDN_comb
      (carleman_normLinOp_ge hm hn hA.le hab hd ha hh0 hh hlam_carl v) hΦ₁_cw hΦ₂_cw rfl
  have hTermB :
      |2 * ⟪carlemanWeightL2 a b lam Res₁, carlemanWeightL2 a b lam F₂⟫_ℝ| ≤
        (cD / 16) * (‖carlemanWeightL2 a b lam v.derivY‖ ^ 2 +
            lam ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2) +
          CB0 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2 := by
    have hrem_pt : ∀ j, ∀ᵐ y ∂volume.restrict (Ioo a b),
        Real.sqrt (∑ k : Fin N, (F₂ j k y) ^ 2) ≤
          CF * ∑ s : Fin N, (semiDiscreteRep hab (v.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2 := fun j ↦ by
      filter_upwards [hCF3 W₁ W₂ hW₁ hW₂ j, eventually_all.mpr fun k ↦
          rteSemiDiscreteNonlinRem_apply_ae hm hn hA ha_pos hab hd hμ hK W₁ W₂ j k]
        with y hy hy_ae
      have hnorm_eq : Real.sqrt (∑ k : Fin N, (F₂ j k y) ^ 2) =
          ‖rteNonlinearReactionRem n d μs K (semiDiscreteRepVec hm hab W₁ j y)
            (semiDiscreteRepVec hm hab W₂ j y)
            (rteGridPoint A (interiorToFullGrid hm j) y)‖ := by
        rw [PiLp.norm_eq_of_L2]; congr 1
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hy_ae k, Real.norm_eq_abs, sq_abs]
      have hv_sq : ‖semiDiscreteRepVec hm hab (v.toH1 hm) j y‖ ^ 2 =
          ∑ s : Fin N, (semiDiscreteRep hab (v.toH1 hm) (interiorToFullGrid hm j) s
            (projIcc a b hab.le y)) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs, semiDiscreteRepVec_apply]
      rw [hv_sub_eq, hv_sq] at hy; exact hnorm_eq ▸ hy
    have hbnd := abs_two_inner_carlemanWeightL2_le_of_sq_rep_bound hm hab lam Res₁ F₂ v
      hCF_pos.le hRes₁_le heps_pos hrem_pt
    rwa [show 2 * CF * eps = cD / 16 by dsimp [eps]; field_simp [hCF_pos.ne']; ring] at hbnd
  have hdiff_eq :
      rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam W₂ -
          rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam W₁ -
          ⟪rteCostGrad n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam W₁, v⟫_ℝ =
        ‖carlemanWeightL2 a b lam (Flin W₁ v + F₂)‖ ^ 2 +
          2 * ⟪carlemanWeightL2 a b lam Res₁, carlemanWeightL2 a b lam F₂⟫_ℝ := by
    simpa only [hv_eq] using
      rteCostFunctional_add_toH1_sub hm hn hA ha_pos hab hd hμ hK h lam W₁ v
  have habs_mul : CA0 + CB0 ≤ (cD / 32) * lam ^ 2 := by
    have : 32 * (CA0 + CB0) ≤ cD * lam ^ 2 :=
      (calc 32 * (CA0 + CB0) = cD * (32 * (CA0 + CB0) / cD) := by field_simp [hcD_pos.ne']
        _ ≤ cD * lam ^ 2 :=
          mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlam_sq) hcD_pos.le)
    linarith
  have hdiff_ge := convexity_combine_abstract hcD_pos (sq_nonneg _) (sq_nonneg _) hTermA hTermB
    habs_mul hdiff_eq
  have hexp_h1 := exp_h1Norm_sq_le_cw hm hab hh0 hh hlam_nn ((le_max_left _ _).trans hlam_sq) hP
  have hfinal : rteStrongConvexityConst A d N * Real.exp (2 * lam * a) *
      semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
      (cD / 32) * (‖carlemanWeightL2 a b lam v.derivY‖ ^ 2 +
        lam ^ 2 * ‖carlemanWeightL2 a b lam v.value‖ ^ 2) := by
    rw [rteStrongConvexityConst_def, mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp_h1 (div_nonneg hcD_pos.le (by norm_num))
  exact hfinal.trans hdiff_ge

/-- Canonical Carleman strong-convexity threshold `λ₁` (`(4.81)`) chosen in Theorem 4.2, Part 2.
-/
def rteConvexityThreshold (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) : ℝ :=
  (exists_rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
    hR).choose

section WithConvexityVars

variable {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
  (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
  {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
  (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
    (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))

theorem rteCarlemanThreshold_le_rteConvexityThreshold (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h)
    (hR : 0 ≤ R) :
    rteCarlemanThreshold A d N n h0 ≤
      rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR :=
  (exists_rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
    hR).choose_spec.1

theorem one_le_rteConvexityThreshold (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) :
    1 ≤ rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR :=
  (one_le_rteCarlemanThreshold A d N n h0).trans
    (rteCarlemanThreshold_le_rteConvexityThreshold hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR)

theorem rteConvexityThreshold_pos (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) :
    0 < rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR :=
  zero_lt_one.trans_le
    (one_le_rteConvexityThreshold hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR)

/-- **Theorem 4.2, Part 2 (`(4.9)`--`(4.90)`, norm-ball form)**: strong convexity of
`rteCostFunctional` for all `lam ≥ rteConvexityThreshold ...` and all `W₁, W₂` of norm `≤ R`
with matching boundary trace. -/
theorem rteCostFunctional_stronglyConvex_of_norm_le {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h)
    (hR : 0 ≤ R) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hW₁ : semiDiscreteH1Norm hm h W₁ ≤ R) (hW₂ : semiDiscreteH1Norm hm h W₂ ≤ R)
    (hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂) :
    rteStrongConvexityConst A d N * Real.exp (2 * lam * a) *
        semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
      rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₂ -
        rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁ -
        ⟪rteCostGrad n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁,
          semiDiscreteDiffToH10 hm hab h hP⟫_ℝ :=
  (exists_rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
    hR).choose_spec.2 lam hlam W₁ W₂ hW₁ hW₂ hP

/-- **Theorem 4.2, Part 2 (`(4.9)`--`(4.90)`)**: strong convexity of `rteCostFunctional` on
`semiDiscreteClosedBall hm hab h R P` for all `lam ≥ rteConvexityThreshold ...`. -/
theorem rteCostFunctional_stronglyConvexOn {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam)
    {W₁ W₂ : SemiDiscreteH1 N n m a b}
    (hW₁ : W₁ ∈ semiDiscreteClosedBall hm hab h R P)
    (hW₂ : W₂ ∈ semiDiscreteClosedBall hm hab h R P) :
    rteStrongConvexityConst A d N * Real.exp (2 * lam * a) *
        semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
      rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₂ -
        rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁ -
        ⟪rteCostGrad n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁,
          semiDiscreteDiffToH10 hm hab h (hW₁.1.trans hW₂.1.symm)⟫_ℝ :=
  rteCostFunctional_stronglyConvex_of_norm_le hm hn hA hab hd ha hμ hK hh0 hh hR hlam hW₁.2 hW₂.2
    (hW₁.1.trans hW₂.1.symm)

end WithConvexityVars

end StrongConvexity

/-! ### Section 5: Theorem 4.2, Part 3 — Unique Minimizer, Variational `(4.10)`, and Theorem 4.2
-/

section MinimizerAndTheorem42

section WithMinimizerVars

variable {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
  (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
  {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
  (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
    (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))

/-- **Theorem 4.2, Part 3**: for every `lam ≥ rteConvexityThreshold ...` and every nonempty
`semiDiscreteClosedBall hm hab h R P`, `rteCostFunctional` admits a unique minimizer
`W_min ∈ semiDiscreteClosedBall hm hab h R P` satisfying the variational inequality `(4.10)` and
quadratic growth. -/
theorem existsUnique_minimizer_rteCostFunctional {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h)
    (hR : 0 ≤ R) {P : SemiDiscreteBoundaryTrace N n m a b}
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam) :
    (∃! W_min : SemiDiscreteH1 N n m a b, W_min ∈ semiDiscreteClosedBall hm hab h R P ∧
        ∀ W ∈ semiDiscreteClosedBall hm hab h R P,
          rteCostFunctional n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min ≤
          rteCostFunctional n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W) ∧
    ∀ W_min : SemiDiscreteH1 N n m a b, W_min ∈ semiDiscreteClosedBall hm hab h R P →
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min ≤
        rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W) →
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        ∀ hP : semiDiscreteTrace hm hab W_min = semiDiscreteTrace hm hab W,
          0 ≤ ⟪rteCostGrad n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min,
            semiDiscreteDiffToH10 hm hab h hP⟫_ℝ) ∧
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        rteStrongConvexityConst A d N * Real.exp (2 * lam * a) *
            semiDiscreteH1Norm hm h (W - W_min) ^ 2 ≤
          rteCostFunctional n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W -
          rteCostFunctional n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min) :=
  existsUnique_minimizer_semiDiscreteClosedBall hm hab hne
    (mul_pos (rteStrongConvexityConst_pos A d N) (Real.exp_pos _))
    (fun W _ u _ ↦ tendsto_lineDeriv_rteCostFunctional hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd hμ hK h lam W u)
    (fun _ hW₁ _ hW₂ hP ↦ rteCostFunctional_stronglyConvex_of_norm_le hm hn hA hab hd ha hμ hK hh0
      hh hR hlam hW₁.2 hW₂.2 hP)

end WithMinimizerVars

/-- Unique global minimizer `W_{min, λ}^h` of `rteCostFunctional` on a nonempty
`semiDiscreteClosedBall hm hab h R P` for `lam ≥ rteConvexityThreshold ...`. -/
def rteCostMinimizer (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) (lam : ℝ)
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam) :
    SemiDiscreteH1 N n m a b :=
  (existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne
    hlam).1.choose

section WithTheorem42Vars

variable {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
  (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
  {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
  {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
  (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
    (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))

theorem rteCostMinimizer_mem {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam) :
    rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
        hlam ∈ semiDiscreteClosedBall hm hab h R P :=
  (existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne
    hlam).1.choose_spec.1.1

theorem rteCostMinimizer_isMin {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam)
    {W : SemiDiscreteH1 N n m a b} (hW : W ∈ semiDiscreteClosedBall hm hab h R P) :
    rteCostFunctional n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam
        (rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
          hlam) ≤
      rteCostFunctional n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W :=
  (existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne
    hlam).1.choose_spec.1.2 W hW

theorem rteCostMinimizer_unique {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam)
    {W : SemiDiscreteH1 N n m a b} (hW_mem : W ∈ semiDiscreteClosedBall hm hab h R P)
    (hW_min : ∀ W' ∈ semiDiscreteClosedBall hm hab h R P,
      rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W ≤
        rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W') :
    W = rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
      hlam :=
  (existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne
    hlam).1.choose_spec.2 W ⟨hW_mem, hW_min⟩

/-- Variational inequality `(4.10)` for `rteCostMinimizer` on
`semiDiscreteClosedBall hm hab h R P`. -/
theorem rteCostMinimizer_variational_ineq {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam)
    {W : SemiDiscreteH1 N n m a b} (hW : W ∈ semiDiscreteClosedBall hm hab h R P)
    (hP : semiDiscreteTrace hm hab
        (rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
          hlam) =
      semiDiscreteTrace hm hab W) :
    0 ≤ ⟪rteCostGrad n m A a b d N hm hn hA
        ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam
        (rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
          hlam),
      semiDiscreteDiffToH10 hm hab h hP⟫_ℝ :=
  ((existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne
    hlam).2 _ (rteCostMinimizer_mem hm hn hA hab hd ha hμ hK hh0 hh hR P hne hlam)
    (fun _ hW' ↦ rteCostMinimizer_isMin hm hn hA hab hd ha hμ hK hh0 hh hR P hne hlam hW')).1
    W hW hP

/-- Quadratic growth of `rteCostFunctional` around `rteCostMinimizer`. -/
theorem rteCostMinimizer_quadratic_growth {h0 h R : ℝ} (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam)
    {W : SemiDiscreteH1 N n m a b} (hW : W ∈ semiDiscreteClosedBall hm hab h R P) :
    rteStrongConvexityConst A d N * Real.exp (2 * lam * a) *
        semiDiscreteH1Norm hm h (W -
          rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
            hlam) ^ 2 ≤
      rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W -
        rteCostFunctional n m A a b d N hm hn hA
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam
          (rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR P hne lam
            hlam) :=
  ((existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne
    hlam).2 _ (rteCostMinimizer_mem hm hn hA hab hd ha hμ hK hh0 hh hR P hne hlam)
    (fun _ hW' ↦ rteCostMinimizer_isMin hm hn hA hab hd ha hμ hK hh0 hh hR P hne hlam hW')).2
    W hW

/-- **Theorem 4.2, Part 1** (`TRv4.tex:1321-1336`, `(4.80)`). -/
theorem theorem4_2_part1 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h lam R : ℝ) (hR : 0 ≤ R) (P : SemiDiscreteBoundaryTrace N n m a b) :
    (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
      HasFDerivAt
        (fun v : SemiDiscreteH10 N n m a b h ↦
          rteCostFunctional n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam (W + v.toH1 hm))
        (innerSL ℝ (rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W)) 0) ∧
    (∃ C₄ > 0, ∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
      ‖rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₁ -
          rteCostGrad n m A a b d N hm hn hA ha hab hd μs hμ K hK h lam W₂‖ ≤
        C₄ * semiDiscreteH1Norm hm h (W₁ - W₂)) :=
  ⟨fun W _ ↦ hasFDerivAt_rteCostFunctional_at hm hn hA ha hab hd hμ hK h lam W,
   exists_lipschitz_rteCostGrad hm hn hA ha hab hd hμ hK h lam R hR P⟩

/-- **Theorem 4.2, Part 2** (`TRv4.tex:1341-1360`, `(4.9)`--`(4.90)`). -/
theorem theorem4_2_part2 (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b) :
    ∃ C₃ > 0, ∃ lam₁ ≥ rteCarlemanThreshold A d N n h0, ∀ lam ≥ lam₁,
      ∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P, ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
      ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
        C₃ * Real.exp (2 * lam * a) * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
          rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₂ -
            rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁ -
            ⟪rteCostGrad n m A a b d N hm hn hA
                ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁,
              semiDiscreteDiffToH10 hm hab h hP⟫_ℝ :=
  ⟨rteStrongConvexityConst A d N, rteStrongConvexityConst_pos A d N,
    rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR,
    rteCarlemanThreshold_le_rteConvexityThreshold hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR,
    fun _ hlam _ hW₁ _ hW₂ hP ↦
      rteCostFunctional_stronglyConvex_of_norm_le hm hn hA hab hd ha hμ hK hh0 hh hR hlam hW₁.2
        hW₂.2 hP⟩

/-- **Theorem 4.2, Part 3** (`TRv4.tex:1362-1371`, `(4.10)`). -/
theorem theorem4_2_part3 (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) {lam : ℝ}
    (hlam : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      lam) :
    (∃! W_min : SemiDiscreteH1 N n m a b,
      W_min ∈ semiDiscreteClosedBall hm hab h R P ∧
        ∀ W ∈ semiDiscreteClosedBall hm hab h R P,
          rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min ≤
            rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W) ∧
    ∀ W_min : SemiDiscreteH1 N n m a b,
      W_min ∈ semiDiscreteClosedBall hm hab h R P →
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        rteCostFunctional n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min ≤
          rteCostFunctional n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W) →
      ∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        ∀ hP : semiDiscreteTrace hm hab W_min = semiDiscreteTrace hm hab W,
          0 ≤ ⟪rteCostGrad n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min,
            semiDiscreteDiffToH10 hm hab h hP⟫_ℝ := by
  obtain ⟨hex, hprop⟩ :=
    existsUnique_minimizer_rteCostFunctional hm hn hA hab hd ha hμ hK hh0 hh hR hne hlam
  exact ⟨hex, fun W_min hW_mem hW_min ↦ (hprop W_min hW_mem hW_min).1⟩

/-- **Theorem 4.2** (`TRv4.tex:1318-1371`, `(4.80)`--`(4.10)`): full bundled Carleman
convexification theorem combining Fréchet differentiability and gradient Lipschitz continuity
`(4.80)` (Part 1), global Carleman strong convexity `(4.9)`--`(4.90)` with `λ`-independent leading
constant `C₃ > 0` (Part 2), and unique constrained minimization with variational inequality
`(4.10)` (Part 3) on any nonempty `semiDiscreteClosedBall hm hab h R P`. -/
theorem theorem4_2 (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R)
    (P : SemiDiscreteBoundaryTrace N n m a b)
    (hne : (semiDiscreteClosedBall hm hab h R P).Nonempty) :
    (∀ lam : ℝ, 0 ≤ lam →
      (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
        HasFDerivAt
          (fun v : SemiDiscreteH10 N n m a b h ↦
            rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam
              (W + v.toH1 hm))
          (innerSL ℝ (rteCostGrad n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W)) 0) ∧
      (∃ C₄ > 0, ∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P,
        ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
        ‖rteCostGrad n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁ -
            rteCostGrad n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₂‖ ≤
          C₄ * semiDiscreteH1Norm hm h (W₁ - W₂))) ∧
    (∃ C₃ > 0, ∃ lam₁ ≥ rteCarlemanThreshold A d N n h0, ∀ lam ≥ lam₁,
      (∀ W₁ ∈ semiDiscreteClosedBall hm hab h R P, ∀ W₂ ∈ semiDiscreteClosedBall hm hab h R P,
        ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
          C₃ * Real.exp (2 * lam * a) * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
            rteCostFunctional n m A a b d N hm hn hA
                ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₂ -
              rteCostFunctional n m A a b d N hm hn hA
                ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁ -
              ⟪rteCostGrad n m A a b d N hm hn hA
                  ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W₁,
                semiDiscreteDiffToH10 hm hab h hP⟫_ℝ) ∧
      (∃! W_min : SemiDiscreteH1 N n m a b, W_min ∈ semiDiscreteClosedBall hm hab h R P ∧
        ∀ W ∈ semiDiscreteClosedBall hm hab h R P,
          rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min ≤
            rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W) ∧
      ∀ W_min : SemiDiscreteH1 N n m a b, W_min ∈ semiDiscreteClosedBall hm hab h R P →
        (∀ W ∈ semiDiscreteClosedBall hm hab h R P,
          rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min ≤
            rteCostFunctional n m A a b d N hm hn hA
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W) →
        ∀ W ∈ semiDiscreteClosedBall hm hab h R P,
          ∀ hP : semiDiscreteTrace hm hab W_min = semiDiscreteTrace hm hab W,
            0 ≤ ⟪rteCostGrad n m A a b d N hm hn hA
                ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam W_min,
              semiDiscreteDiffToH10 hm hab h hP⟫_ℝ) :=
  ⟨fun lam _ ↦ theorem4_2_part1 hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd hμ hK h lam R hR P,
    rteStrongConvexityConst A d N, rteStrongConvexityConst_pos A d N,
    rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR,
    rteCarlemanThreshold_le_rteConvexityThreshold hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR,
    fun _ hlam ↦ ⟨fun _ hW₁ _ hW₂ hP ↦
        rteCostFunctional_stronglyConvex_of_norm_le hm hn hA hab hd ha hμ hK hh0 hh hR hlam hW₁.2
          hW₂.2 hP,
      theorem4_2_part3 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR P hne hlam⟩⟩

end WithTheorem42Vars

end MinimizerAndTheorem42

end Papers.arxiv_2206_11675
