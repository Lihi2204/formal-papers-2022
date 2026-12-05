module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilong Chen, Haocheng Hua, Jie Xu, Derrick
   Wing Kwan Ng, "ISAC Meets SWIPT: Multi-functional Wireless Systems Integrating Sensing,
   Communication, and Powering", arXiv:2211.10605 (v1), https://arxiv.org/abs/2211.10605v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10605.PointTargetSolution

/-!
# Point-Target Co-located C-R and C-E Special Cases and Rank-One Errata

This module formalizes Section IV-D and the rank-one C-E edge claim in Footnote 9 of Yilong Chen,
Haocheng Hua, Jie Xu, and Derrick Wing Kwan Ng, *"ISAC Meets SWIPT: Multi-functional Wireless
Systems Integrating Sensing, Communication, and Powering"* (`arXiv:2211.10605v1`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section IV-D (Co-located C-R/C-E reductions eqs. (25)–(26) & rank-1 errata)**:
  `Papers.arxiv_2211_10605.crb1Denom_ula_ge_of_posSemidef`, `crb1_le_of_ula_quad_ge`,
  `crb1_rank1_le_iff`, `achievableRate_colocated_CR`, `IsFeasibleColocatedCR25`,
  `colocated_CR_cmin_rmax_coincide`, `colocated_CR_rank_le_one_of_posDef_dualD`,
  `harvestedEnergy_colocated_CE`, `achievableRate_single_id`, `IsFeasibleColocatedCE26`,
  `colocated_CE_cmin_emax_coincide`, `colocated_CE_rank_le_one_of_posDef_dualD`,
  `erratum_colocated_CR_rank1_infeasible_rank2_feasible`,
  `erratum_colocated_CE_eq26_strictly_suboptimal`,
  `erratum_footnote9_ce_edge_rank1_strictly_suboptimal`.

## Formalization Notes

* Section IV-D1, IV-D2, & Section III-B Footnote 9 (lines 175, 354–370, eqs. (25)–(26)): when
  $\boldsymbol{D}^*$ is singular along $\boldsymbol{\dot{a}}_t^\dag$, $(\mathrm{P}1)$ and the
  point-target C-E edge admit rank-two feasible and optimal solutions where every rank-one matrix
  is infeasible (co-located C-R) or strictly suboptimal (co-located C-E and C-E edge).
-/

public section

namespace Papers.arxiv_2211_10605

open Matrix
open scoped ComplexOrder

/-! ### Private Matrix and ULA Helpers -/

private lemma eq_zero_of_posSemidef_of_re_trace_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℂ}
    (hS : S.PosSemidef) (htr : RCLike.re S.trace = 0) : S = 0 := by
  have h1 := ((Matrix.PosDef.one (R := ℂ) (n := Fin n)).posSemidef
    |>.hermTraceInner_eq_zero_iff_mul_eq_zero hS).mp
  have htr' : Matrix.hermTraceInner (1 : Matrix (Fin n) (Fin n) ℂ) S = 0 := by
    rw [Matrix.hermTraceInner_def, Matrix.one_mul]; exact htr
  simpa only [Matrix.one_mul] using h1 htr'


private lemma re_ofReal_mul {c : ℝ} (z : ℂ) : RCLike.re ((c : ℂ) * z) = c * RCLike.re z := by
  rw [RCLike.re_to_complex, Complex.re_ofReal_mul]; rfl


private lemma conjTranspose_mul_mul_apply {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℂ)
    (S : Matrix (Fin m) (Fin m) ℂ) (i j : Fin n) :
    (Wᴴ * S * W) i j = star (W.col i) ⬝ᵥ (S *ᵥ W.col j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, mulVec,
    Matrix.col_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma re_quad_vecMulVec {M : ℕ} (v s : Fin M → ℂ) :
    RCLike.re (v ⬝ᵥ (Matrix.vecMulVec s (star s) *ᵥ star v)) = ‖v ⬝ᵥ s‖ ^ 2 := by
  have h : v ⬝ᵥ (Matrix.vecMulVec s (star s) *ᵥ star v) = (v ⬝ᵥ s) * star (v ⬝ᵥ s) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Pi.star_apply, star_sum, star_mul,
      Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h, RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.ofReal_re]


private lemma ulaSteeringVec_two_zero : ulaSteeringVec 2 0 = ![1, 1] := by
  ext k; fin_cases k <;> simp [ulaSteeringVec_apply]

private lemma ulaSteeringDerivVec_two_zero :
    ulaSteeringDerivVec 2 0 =
      ![((-Real.pi / 2 : ℝ) : ℂ) * Complex.I, ((Real.pi / 2 : ℝ) : ℂ) * Complex.I] := by
  ext k; fin_cases k <;> simp [ulaSteeringDerivVec_apply, ulaPhaseOffset_apply, mul_comm] <;> ring


/-! ### Section IV-D: Co-located C-R and C-E Special Cases and Rank-One Errata -/

/-- General Cauchy–Schwarz lower bound on the ULA point-target CRB denominator:
for any $\boldsymbol{S} \succeq \boldsymbol{0}$,
$N_{\mathrm{S}} \|\boldsymbol{\dot{a}}_r(\theta)\|^2
(\mathrm{Re}(\boldsymbol{a}_t^T \boldsymbol{S} \boldsymbol{a}_t^\dag))^2 \le
\mathrm{crb1Denom}(\boldsymbol{A}, \boldsymbol{\dot{A}}, \boldsymbol{S})$. -/
theorem crb1Denom_ula_ge_of_posSemidef {M N_S : ℕ} (θ : ℝ)
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosSemidef) :
    (N_S : ℝ) * (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
        (RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))) ^ 2 ≤
      crb1Denom (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ) S := by
  set A := pointTargetSteeringMatrix M N_S θ; set Adot := pointTargetDerivMatrix M N_S θ
  set a := ulaSteeringVec M θ; set adot := ulaSteeringDerivVec M θ
  set x := RCLike.re (a ⬝ᵥ (S *ᵥ star a)); set y := RCLike.re (adot ⬝ᵥ (S *ᵥ star adot))
  set cr := ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2
  have hAA : crb1TraceAA A S = (N_S : ℝ) * x := by
    rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix, Matrix.smul_mul,
      Matrix.trace_smul, trace_vecMulVec_star_mul, smul_eq_mul, ← Complex.ofReal_natCast,
      re_ofReal_mul]
  have hAdotAdot : crb1TraceAdotAdot Adot S = (N_S : ℝ) * y + cr * x := by
    rw [crb1TraceAdotAdot_def, conjTranspose_mul_pointTargetDerivMatrix, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      dotProduct_star_ulaSteeringDerivVec_self, trace_vecMulVec_star_mul, trace_vecMulVec_star_mul,
      smul_eq_mul, smul_eq_mul, map_add, ← Complex.ofReal_natCast, re_ofReal_mul, re_ofReal_mul]
  have hAdotA : crb1TraceAdotA A Adot S = (N_S : ℂ) * (a ⬝ᵥ (S *ᵥ star adot)) := by
    rw [crb1TraceAdotA_def, conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix,
      Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_star_mul, smul_eq_mul]
  let W : Matrix (Fin M) (Fin 2) ℂ := fun i j ↦ if j = 0 then star (adot i) else star (a i)
  have hW_psd : (Wᴴ * S * W).PosSemidef := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hS.mul_mul_conjTranspose_same Wᴴ
  have hc0 : W.col 0 = star adot := rfl
  have hc1 : W.col 1 = star a := rfl
  have h00 : (Wᴴ * S * W) 0 0 = (y : ℂ) := by
    rw [conjTranspose_mul_mul_apply, hc0, star_star]
    refine Complex.ext rfl ?_
    simp only [Complex.ofReal_im]
    simpa only [star_star, RCLike.im_to_complex] using
      hS.isHermitian.im_star_dotProduct_mulVec_self (star adot)
  have h11 : (Wᴴ * S * W) 1 1 = (x : ℂ) := by
    rw [conjTranspose_mul_mul_apply, hc1, star_star]
    refine Complex.ext rfl ?_
    simp only [Complex.ofReal_im]
    simpa only [star_star, RCLike.im_to_complex] using
      hS.isHermitian.im_star_dotProduct_mulVec_self (star a)
  have h10 : (Wᴴ * S * W) 1 0 = a ⬝ᵥ (S *ᵥ star adot) := by
    rw [conjTranspose_mul_mul_apply, hc1, hc0, star_star]
  have h01 : (Wᴴ * S * W) 0 1 = star ((Wᴴ * S * W) 1 0) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hW_psd.isHermitian.eq 0) 1).symm
  have hW_eq : Wᴴ * S * W = hermitianTwoByTwo y x ((Wᴴ * S * W) 0 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hermitianTwoByTwo_apply, h00, h11, h01]
  have hcs : ‖a ⬝ᵥ (S *ᵥ star adot)‖ ^ 2 ≤ y * x := by
    have hdet := ((posSemidef_hermitianTwoByTwo_iff y x _).mp (hW_eq ▸ hW_psd)).2.2
    rwa [h01, norm_star, h10] at hdet
  rw [crb1Denom_def, hAA, hAdotAdot, hAdotA, norm_mul, Complex.norm_natCast, mul_pow]
  nlinarith

/-- Sufficient quadratic-gain bound guaranteeing `0 < crb1Denom` and `pointTargetCRB ≤ Γ_S`
for any PSD matrix `S`. -/
theorem crb1_le_of_ula_quad_ge {M N_S : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ} {θ Γ_S : ℝ}
    {S : Matrix (Fin M) (Fin M) ℂ} (hNS : 1 < N_S) (hσ : 0 < σ_S_sq) (hα : α ≠ 0)
    (hL : 0 < L) (hΓ : 0 < Γ_S) (hcos : Real.cos θ ≠ 0) (hS : S.PosSemidef)
    (hx : ((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹ ≤
      RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))) :
    0 < crb1Denom (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ) S ∧
      pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) S ≤ Γ_S := by
  set cr := ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2
  set Γ1 := Γ_S1 σ_S_sq α L Γ_S
  set x := RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))
  have hcr_pos : 0 < cr := sum_ulaPhaseOffset_mul_cos_sq_pos hNS hcos
  have hΓ1_pos : 0 < Γ1 := Γ_S1_pos hσ hα hL hΓ
  have hx_pos : 0 < x := lt_of_lt_of_le (inv_pos.mpr (mul_pos hcr_pos hΓ1_pos)) hx
  have hNS_pos : (0 : ℝ) < (N_S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_ge := crb1Denom_ula_ge_of_posSemidef (N_S := N_S) θ hS
  have hden_pos : 0 < crb1Denom (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) S := lt_of_lt_of_le (by positivity) hden_ge
  refine ⟨hden_pos, ?_⟩
  have hAA_eq : crb1TraceAA (pointTargetSteeringMatrix M N_S θ) S = (N_S : ℝ) * x := by
    rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix, Matrix.smul_mul,
      Matrix.trace_smul, trace_vecMulVec_star_mul, smul_eq_mul, ← Complex.ofReal_natCast,
      re_ofReal_mul]
  have h1le : 1 ≤ cr * Γ1 * x := by
    have := mul_le_mul_of_nonneg_left hx (mul_pos hcr_pos hΓ1_pos).le
    rwa [mul_inv_cancel₀ (mul_pos hcr_pos hΓ1_pos).ne'] at this
  have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hcoeff : σ_S_sq / (2 * ‖α‖ ^ 2 * (L : ℝ)) = Γ_S / Γ1 := by
    dsimp [Γ1]; rw [Γ_S1_def]; field_simp [hα_pos.ne', hL_pos.ne', hσ.ne', hΓ.ne']
  rw [pointTargetCRB_def, hAA_eq, hcoeff]
  calc (Γ_S / Γ1 * ((N_S : ℝ) * x)) / crb1Denom (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) S
      ≤ (Γ_S / Γ1 * ((N_S : ℝ) * x)) / ((N_S : ℝ) * cr * x ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    _ = Γ_S / (cr * Γ1 * x) := by field_simp [hΓ1_pos.ne', hNS_pos.ne', hx_pos.ne', hcr_pos.ne']
    _ ≤ Γ_S / 1 := div_le_div_of_nonneg_left hΓ.le zero_lt_one h1le
    _ = Γ_S := div_one Γ_S

/-- Exact rank-one CRB equivalence: for $\boldsymbol{S} = \boldsymbol{s}\boldsymbol{s}^H$,
$0 < \mathrm{crb1Denom}$ and $\mathrm{CRB}_1(\boldsymbol{S}) \le \Gamma_{\mathrm{S}}$ holds iff
$(c_r \Gamma_{\mathrm{S},1})^{-1} \le |\boldsymbol{a}_t^T(\theta)\boldsymbol{s}|^2$. -/
theorem crb1_rank1_le_iff {M N_S : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ} {θ Γ_S : ℝ}
    (hNS : 1 < N_S) (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hcos : Real.cos θ ≠ 0) (s : Fin M → ℂ) :
    (0 < crb1Denom (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
        (Matrix.vecMulVec s (star s)) ∧
      pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) (Matrix.vecMulVec s (star s)) ≤ Γ_S) ↔
      ((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹ ≤
        ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 := by
  constructor
  · rintro ⟨hden, hcrb⟩
    rw [crb1Denom_pointTarget_vecMulVec] at hden
    have hcr := sum_ulaPhaseOffset_mul_cos_sq_pos hNS hcos
    have hz_pos : 0 < ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 := by
      by_contra! hle; have hz0 : ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
      rw [hz0, zero_pow two_ne_zero, mul_zero] at hden; exact lt_irrefl 0 hden
    have hs_ne : ulaSteeringVec M θ ⬝ᵥ s ≠ 0 := by
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hz_pos; exact lt_irrefl 0 hz_pos
    rw [pointTargetCRB_vecMulVec σ_S_sq α L θ s (by omega) hs_ne] at hcrb
    have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hΓ1_pos := Γ_S1_pos hσ hα hL hΓ
    have hden_pos : 0 < 2 * ‖α‖ ^ 2 * (L : ℝ) *
        (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
        ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 := by positivity
    rw [div_le_iff₀ hden_pos] at hcrb
    rw [inv_le_iff_one_le_mul₀' (mul_pos hcr hΓ1_pos), Γ_S1_def]
    have hmul := div_le_div_of_nonneg_right hcrb hσ.le
    calc 1 = σ_S_sq / σ_S_sq := (div_self hσ.ne').symm
      _ ≤ (Γ_S * (2 * ‖α‖ ^ 2 * (L : ℝ) *
          (∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
          ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2)) / σ_S_sq := hmul
      _ = ((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) *
          (2 * ‖α‖ ^ 2 * (L : ℝ) / σ_S_sq * Γ_S)) * ‖ulaSteeringVec M θ ⬝ᵥ s‖ ^ 2 := by ring
  · intro hx
    exact crb1_le_of_ula_quad_ge hNS hσ hα hL hΓ hcos (posSemidef_vecMulVec_self_star s)
      (by simpa only [re_quad_vecMulVec] using hx)

/-- Closed-form rate for the co-located C-R LoS channel
$\boldsymbol{H}_{\mathrm{ID}} = \alpha_{\mathrm{ID}}\boldsymbol{a}_{\mathrm{ID}}
\boldsymbol{a}_t^T(\theta)$ with $\|\boldsymbol{a}_{\mathrm{ID}}\|^2 = N_{\mathrm{ID}}$. -/
theorem achievableRate_colocated_CR {M N_ID : ℕ} {σ_ID_sq θ : ℝ} {α_ID : ℂ}
    {a_ID : Fin N_ID → ℂ} (ha_ID : star a_ID ⬝ᵥ a_ID = (N_ID : ℂ))
    (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate σ_ID_sq (α_ID • Matrix.vecMulVec a_ID (ulaSteeringVec M θ)) S =
      Real.logb 2 (1 + (‖α_ID‖ ^ 2 * (N_ID : ℝ) / σ_ID_sq) *
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))) := by
  let a_t := ulaSteeringVec M θ
  let q := a_t ⬝ᵥ (S *ᵥ star a_t)
  let c : ℂ := ((‖α_ID‖ ^ 2 / σ_ID_sq : ℝ) : ℂ) * q
  have hmat : ((1 / σ_ID_sq : ℝ) : ℂ) • ((α_ID • Matrix.vecMulVec a_ID a_t) * S *
      (α_ID • Matrix.vecMulVec a_ID a_t)ᴴ) =
      Matrix.replicateCol Unit (c • a_ID) * Matrix.replicateRow Unit (star a_ID) := by
    ext i j
    have hα : α_ID * star α_ID = ((‖α_ID‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    have hquad : (Matrix.vecMulVec a_ID a_t * S * (Matrix.vecMulVec a_ID a_t)ᴴ) i j =
        a_ID i * star (a_ID j) * q := by
      simp only [q, Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply, dotProduct,
        mulVec, Pi.star_apply, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    simp only [Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul,
      smul_eq_mul, hquad, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton,
      Matrix.replicateCol_apply, Matrix.replicateRow_apply, Pi.smul_apply, Pi.star_apply, c]
    calc ((1 / σ_ID_sq : ℝ) : ℂ) * (star α_ID * (α_ID * (a_ID i * star (a_ID j) * q)))
        = (((1 / σ_ID_sq : ℝ) : ℂ) * (α_ID * star α_ID)) * q * a_ID i * star (a_ID j) := by ring
      _ = ((‖α_ID‖ ^ 2 / σ_ID_sq : ℝ) : ℂ) * q * a_ID i * star (a_ID j) := by
          rw [hα, ← Complex.ofReal_mul]; congr 3; push_cast; ring
  rw [achievableRate_def, hmat, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul,
    smul_eq_mul, ha_ID]
  have hc : (1 + c * (N_ID : ℂ)) = 1 + ((‖α_ID‖ ^ 2 * (N_ID : ℝ) / σ_ID_sq : ℝ) : ℂ) * q := by
    dsimp [c]; push_cast; ring
  rw [hc, map_add, RCLike.one_re, re_ofReal_mul]

/-- Reduced convex feasibility predicate for the co-located C-R problem (eq. (25) /
`\label{31}`). -/
def IsFeasibleColocatedCR25 {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ)
    (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P ∧
    ((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹ ≤
      RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))
theorem isFeasibleColocatedCR25_def {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P S =
      (S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P ∧
        ((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹ ≤
          RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ)))) := by rfl
@[simp, grind =]
theorem isFeasibleColocatedCR25_iff {M N_EH : ℕ} (N_S : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (H_EH : Matrix (Fin N_EH) (Fin M) ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P S ↔
      S.PosSemidef ∧ Γ_EH ≤ harvestedEnergy H_EH S ∧ RCLike.re S.trace ≤ P ∧
        ((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹ ≤
          RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) := by exact Iff.rfl

/-- Any matrix satisfying the reduced co-located C-R problem `IsFeasibleColocatedCR25` is feasible
for $(\mathrm{P}1)$. -/
theorem isFeasibleP1_of_isFeasibleColocatedCR25 {M N_S N_EH : ℕ} {σ_S_sq : ℝ} {α : ℂ} {L : ℕ}
    {θ Γ_EH Γ_S P : ℝ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hNS : 1 < N_S) (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S)
    (hcos : Real.cos θ ≠ 0) (hCR : IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P S) :
    IsFeasibleP1 σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) H_EH Γ_EH Γ_S P S := by
  obtain ⟨hDen, hCRB⟩ := crb1_le_of_ula_quad_ge hNS hσ hα hL hΓ hcos hCR.1 hCR.2.2.2
  exact ⟨hCR.1, hCR.2.1, hDen, hCRB, hCR.2.2.1⟩

/-- **Co-located C-R vertex and edge coincidence**: `pointCMinCovariance M P θ` simultaneously
achieves the C-min and R-max vertices, rate comparison on PSD matrices reduces to comparing the
ULA transmit quadratic gain, and for rank-one matrices `IsFeasibleP1` coincides with
`IsFeasibleColocatedCR25` and the C-E and R-E tradeoff orderings coincide. -/
theorem colocated_CR_cmin_rmax_coincide {M N_S N_ID N_EH : ℕ} {σ_S_sq σ_ID_sq P θ Γ_EH Γ_S : ℝ}
    {α α_ID : ℂ} {L : ℕ} {a_ID : Fin N_ID → ℂ} (H_EH : Matrix (Fin N_EH) (Fin M) ℂ)
    (hM : 0 < M) (hNS : 1 < N_S) (hNID : 0 < N_ID) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hα : α ≠ 0) (hα_ID : α_ID ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) (hP : 0 < P)
    (hcos : Real.cos θ ≠ 0) (ha_ID : star a_ID ⬝ᵥ a_ID = (N_ID : ℂ)) :
    let H_ID := α_ID • Matrix.vecMulVec a_ID (ulaSteeringVec M θ)
    let S_cmin := pointCMinCovariance M P θ
    (S_cmin.PosSemidef ∧ RCLike.re S_cmin.trace ≤ P ∧
      pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) S_cmin = pointCMinValue M N_S σ_S_sq α L P θ ∧
      ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        achievableRate σ_ID_sq H_ID S ≤ achievableRate σ_ID_sq H_ID S_cmin) ∧
    (∀ S₁ S₂ : Matrix (Fin M) (Fin M) ℂ, S₁.PosSemidef → S₂.PosSemidef →
      (achievableRate σ_ID_sq H_ID S₁ ≤ achievableRate σ_ID_sq H_ID S₂ ↔
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S₁ *ᵥ star (ulaSteeringVec M θ))) ≤
          RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S₂ *ᵥ star (ulaSteeringVec M θ))))) ∧
    (∀ s : Fin M → ℂ,
      IsFeasibleP1 σ_S_sq α L (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
        H_EH Γ_EH Γ_S P (Matrix.vecMulVec s (star s)) ↔
        IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P (Matrix.vecMulVec s (star s))) ∧
    (∀ s₁ s₂ : Fin M → ℂ,
      ulaSteeringVec M θ ⬝ᵥ s₁ ≠ 0 → ulaSteeringVec M θ ⬝ᵥ s₂ ≠ 0 →
      (pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) (Matrix.vecMulVec s₁ (star s₁)) ≤
        pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
          (pointTargetDerivMatrix M N_S θ) (Matrix.vecMulVec s₂ (star s₂)) ↔
        achievableRate σ_ID_sq H_ID (Matrix.vecMulVec s₂ (star s₂)) ≤
          achievableRate σ_ID_sq H_ID (Matrix.vecMulVec s₁ (star s₁)))) := by
  intro H_ID S_cmin
  have hgain_pos : 0 < ‖α_ID‖ ^ 2 * (N_ID : ℝ) / σ_ID_sq := by
    have h1 : 0 < ‖α_ID‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα_ID)
    have h2 : (0 : ℝ) < (N_ID : ℝ) := Nat.cast_pos.mpr hNID
    positivity
  have hquad_nonneg : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      0 ≤ RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) := fun S hS ↦ by
    simpa only [RCLike.re_to_complex, star_star] using
      (Complex.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg (star (ulaSteeringVec M θ)))).1
  have hmono : ∀ S₁ S₂ : Matrix (Fin M) (Fin M) ℂ, S₁.PosSemidef → S₂.PosSemidef →
      (achievableRate σ_ID_sq H_ID S₁ ≤ achievableRate σ_ID_sq H_ID S₂ ↔
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S₁ *ᵥ star (ulaSteeringVec M θ))) ≤
          RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S₂ *ᵥ star (ulaSteeringVec M θ)))) := by
    intro S₁ S₂ hS₁ hS₂
    rw [achievableRate_colocated_CR ha_ID S₁, achievableRate_colocated_CR ha_ID S₂]
    set x₁ := RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S₁ *ᵥ star (ulaSteeringVec M θ)))
    set x₂ := RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S₂ *ᵥ star (ulaSteeringVec M θ)))
    have hx₁ : 0 < 1 + (‖α_ID‖ ^ 2 * (N_ID : ℝ) / σ_ID_sq) * x₁ :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hgain_pos.le (hquad_nonneg S₁ hS₁))
    have hx₂ : 0 < 1 + (‖α_ID‖ ^ 2 * (N_ID : ℝ) / σ_ID_sq) * x₂ :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hgain_pos.le (hquad_nonneg S₂ hS₂))
    rw [(Real.strictMonoOn_logb one_lt_two).le_iff_le hx₁ hx₂]
    constructor <;> intro h <;> nlinarith
  have hS_cmin_psd := posSemidef_pointCMinCovariance M hP.le θ
  have hS_cmin_tr : RCLike.re S_cmin.trace ≤ P := (trace_pointCMinCovariance hM P θ).le
  refine ⟨⟨hS_cmin_psd, hS_cmin_tr,
    pointTargetCRB_pointCMinCovariance σ_S_sq α L P θ hM (by omega) hP, fun S hS hTr ↦ ?_⟩,
    hmono, fun s ↦ ?_, fun s₁ s₂ hs₁ hs₂ ↦ ?_⟩
  · rw [hmono S S_cmin hS hS_cmin_psd, quadratic_pointCMinCovariance hM P θ]
    exact quadratic_le_of_posSemidef_trace_le θ hS hTr
  · have hr := crb1_rank1_le_iff (M := M) (N_S := N_S) hNS hσ_S hα hL hΓ hcos s
    constructor
    · rintro ⟨hPSD, hEH, hDen, hCRB, hTr⟩
      exact ⟨hPSD, hEH, hTr, by simpa only [re_quad_vecMulVec] using hr.mp ⟨hDen, hCRB⟩⟩
    · rintro ⟨hPSD, hEH, hTr, hQ⟩
      obtain ⟨hDen, hCRB⟩ := hr.mpr (by simpa only [re_quad_vecMulVec] using hQ)
      exact ⟨hPSD, hEH, hDen, hCRB, hTr⟩
  · rw [hmono _ _ (posSemidef_vecMulVec_self_star s₂) (posSemidef_vecMulVec_self_star s₁),
      re_quad_vecMulVec, re_quad_vecMulVec,
      pointTargetCRB_vecMulVec σ_S_sq α L θ s₁ (by omega) hs₁,
      pointTargetCRB_vecMulVec σ_S_sq α L θ s₂ (by omega) hs₂]
    set c_crb := 2 * ‖α‖ ^ 2 * (L : ℝ) * ∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2
    have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hcr := sum_ulaPhaseOffset_mul_cos_sq_pos hNS hcos
    have hc_pos : 0 < c_crb := by positivity
    have hz₁ : 0 < ‖ulaSteeringVec M θ ⬝ᵥ s₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs₁)
    have hz₂ : 0 < ‖ulaSteeringVec M θ ⬝ᵥ s₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs₂)
    rw [div_le_div_iff₀ (mul_pos hc_pos hz₁) (mul_pos hc_pos hz₂)]
    constructor <;> intro h <;> nlinarith [mul_pos hσ_S hc_pos]

private lemma rank_one_prop1S11_of_vecMulVec {N r_p r_tilde : ℕ} {σ_ID_sq : ℝ}
    {σ_p : Fin r_p → ℝ} {U_p : Matrix (Fin N) (Fin r_tilde) ℂ}
    {V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ} {lam_p : Fin r_tilde → ℝ}
    {u : Fin N → ℂ} {w : Fin r_p → ℂ}
    (hlam_pos : ∀ k, 0 < lam_p k) (hUU : U_pᴴ * U_p = 1) (hVV : V_pᴴ * V_p = 1)
    (hB_eq : Matrix.vecMulVec u w =
      U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) :
    ∃ v : Fin r_p → ℂ, prop1S11 σ_ID_sq σ_p V_p lam_p = Matrix.vecMulVec v (star v) := by
  have hsub : Subsingleton (Fin r_tilde) := by
    refine ⟨fun k₁ k₂ ↦ ?_⟩
    by_contra hne
    have hdiag : Matrix.diagonal (fun k : Fin r_tilde ↦ (lam_p k : ℂ)) =
        U_pᴴ * Matrix.vecMulVec u w * V_p := by
      rw [hB_eq]
      calc Matrix.diagonal (fun k ↦ (lam_p k : ℂ))
          = (U_pᴴ * U_p) * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * (V_pᴴ * V_p) := by
            rw [hUU, hVV, Matrix.one_mul, Matrix.mul_one]
        _ = U_pᴴ * (U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ) * V_p := by
            simp only [Matrix.mul_assoc]
    let x : Fin r_tilde → ℂ := fun i ↦ ∑ p : Fin N, U_pᴴ i p * u p
    let y : Fin r_tilde → ℂ := fun j ↦ ∑ q : Fin r_p, w q * V_p q j
    have hentry : ∀ i j : Fin r_tilde, (U_pᴴ * Matrix.vecMulVec u w * V_p) i j = x i * y j :=
      fun i j ↦ by
        simp only [x, y, Matrix.mul_apply, vecMulVec_apply, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    have h11 : x k₁ * y k₁ = (lam_p k₁ : ℂ) := by
      have := congrFun (congrFun hdiag k₁) k₁; simpa [hentry] using this.symm
    have h22 : x k₂ * y k₂ = (lam_p k₂ : ℂ) := by
      have := congrFun (congrFun hdiag k₂) k₂; simpa [hentry] using this.symm
    have h12 : x k₁ * y k₂ = 0 := by
      have := congrFun (congrFun hdiag k₁) k₂; simpa [hentry, hne] using this.symm
    have hx₁ : x k₁ ≠ 0 := fun h0 ↦
      Complex.ofReal_ne_zero.mpr (hlam_pos k₁).ne' (by simpa [h0] using h11.symm)
    have hy₂ : y k₂ ≠ 0 := fun h0 ↦
      Complex.ofReal_ne_zero.mpr (hlam_pos k₂).ne' (by simpa [h0] using h22.symm)
    exact (mul_ne_zero hx₁ hy₂) h12
  rcases isEmpty_or_nonempty (Fin r_tilde) with hem | ⟨⟨k₀⟩⟩
  · refine ⟨0, ?_⟩
    ext i j; simp [prop1S11_apply]
  · let p₀ : ℝ := max 0 ((Real.log 2)⁻¹ - σ_ID_sq / (lam_p k₀) ^ 2)
    let v : Fin r_p → ℂ := fun i ↦
      ((Real.sqrt p₀ : ℝ) : ℂ) * (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ) * V_p i k₀
    refine ⟨v, ?_⟩
    ext i j
    rw [prop1S11_apply, Finset.sum_eq_single k₀ (fun k _ hk ↦ absurd (Subsingleton.elim k k₀) hk)
      (fun h ↦ absurd (Finset.mem_univ k₀) h), vecMulVec_apply]
    have hsq : ((Real.sqrt p₀ : ℝ) : ℂ) ^ 2 = (p₀ : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (le_max_left _ _)]
    change (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ) * (V_p i k₀ * (p₀ : ℂ) * star (V_p j k₀)) *
        (((Real.sqrt (σ_p j))⁻¹ : ℝ) : ℂ) = v i * star (v j)
    rw [← hsq]
    simp only [v, star_mul, Complex.star_def, Complex.conj_ofReal]; ring

/-- **Co-located C-R rank-one collapse under $\boldsymbol{D}^* \succ \boldsymbol{0}$**: when
$\boldsymbol{H}_{\mathrm{ID}}$ has the co-located LoS rank-one structure and
$\boldsymbol{D}^* \succ \boldsymbol{0}$, any optimal solution $\boldsymbol{S}_{\mathrm{opt}}$
has rank at most one (`S_opt = s * sᴴ`), satisfies `IsFeasibleColocatedCR25`, and solves (25). -/
theorem colocated_CR_rank_le_one_of_posDef_dualD
    {M N_S N_ID N_EH r_p d_p r_tilde : ℕ} {σ_S_sq σ_ID_sq θ Γ_EH Γ_S P : ℝ}
    {α α_ID : ℂ} {L : ℕ} {a_ID : Fin N_ID → ℂ} {H_EH : Matrix (Fin N_EH) (Fin M) ℂ}
    {D S_opt : Matrix (Fin M) (Fin M) ℂ} {Q₁ : Matrix (Fin M) (Fin r_p) ℂ}
    {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} {σ_p : Fin r_p → ℝ}
    {U_p : Matrix (Fin N_ID) (Fin r_tilde) ℂ} {V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ}
    {lam_p : Fin r_tilde → ℝ}
    (hNS : 1 < N_S) (hNID : 0 < N_ID) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hα : α ≠ 0) (hα_ID : α_ID ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) (hcos : Real.cos θ ≠ 0)
    (ha_ID : star a_ID ⬝ᵥ a_ID = (N_ID : ℂ))
    (hD_pd : D.PosDef) (hDQ₀ : D * Q₀ = 0) (hQsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hlam_pos : ∀ k, 0 < lam_p k) (hUU : U_pᴴ * U_p = 1) (hVV : V_pᴴ * V_p = 1)
    (hB_eq : (α_ID • Matrix.vecMulVec a_ID (ulaSteeringVec M θ)) * Q₁ *
      Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) =
      U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ)
    (hproj : Q₁ᴴ * S_opt * Q₁ = prop1S11 σ_ID_sq σ_p V_p lam_p)
    (hOpt : IsOptimalP1 σ_S_sq σ_ID_sq α L (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ)
      (α_ID • Matrix.vecMulVec a_ID (ulaSteeringVec M θ)) H_EH Γ_EH Γ_S P S_opt) :
    (∃ s : Fin M → ℂ, S_opt = Matrix.vecMulVec s (star s)) ∧
    IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P S_opt ∧
    ∀ S : Matrix (Fin M) (Fin M) ℂ,
      IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P S →
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) ≤
          RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S_opt *ᵥ star (ulaSteeringVec M θ))) := by
  have hS_eq := (remark1_posDef_dualD_collapse hD_pd hDQ₀ hQsum hproj).2.2
  let S_inv := Matrix.diagonal (fun i : Fin r_p ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ))
  let w : Fin r_p → ℂ := fun j ↦ ∑ l : Fin M, ulaSteeringVec M θ l * (Q₁ * S_inv) l j
  have hB_vmv : (α_ID • Matrix.vecMulVec a_ID (ulaSteeringVec M θ)) * Q₁ * S_inv =
      Matrix.vecMulVec (α_ID • a_ID) w := by
    rw [Matrix.mul_assoc, Matrix.smul_mul]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, w,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  obtain ⟨v, hv⟩ := rank_one_prop1S11_of_vecMulVec hlam_pos hUU hVV (hB_vmv.symm.trans hB_eq)
  let s : Fin M → ℂ := Q₁ *ᵥ v
  have hs : S_opt = Matrix.vecMulVec s (star s) := by
    rw [hS_eq, hv]; ext i j
    simp only [s, Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply, mulVec,
      dotProduct, Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hM : 0 < M := by
    by_contra hM0; have h0 : M = 0 := by omega
    subst h0; have hden := hOpt.1.2.2.1
    rw [Subsingleton.elim S_opt 0, crb1Denom_def, crb1TraceAA_def, crb1TraceAdotAdot_def,
      crb1TraceAdotA_def] at hden
    simp at hden
  have hP_pos : 0 < P := lt_of_lt_of_le (by
      have hden := hOpt.1.2.2.1
      by_contra htr0; push Not at htr0
      have h0 : RCLike.re S_opt.trace = 0 :=
        le_antisymm htr0 (RCLike.nonneg_iff.mp hOpt.1.1.trace_nonneg).1
      rw [eq_zero_of_posSemidef_of_re_trace_zero hOpt.1.1 h0, crb1Denom_def, crb1TraceAA_def,
        crb1TraceAdotAdot_def, crb1TraceAdotA_def] at hden
      simp at hden) hOpt.1.2.2.2.2
  have hco := colocated_CR_cmin_rmax_coincide (Γ_EH := Γ_EH) H_EH hM hNS hNID hσ_S hσ_ID
    hα hα_ID hL hΓ hP_pos hcos ha_ID
  have hcr : IsFeasibleColocatedCR25 N_S σ_S_sq α L θ H_EH Γ_EH Γ_S P S_opt := by
    rw [hs]; exact (hco.2.2.1 s).mp (hs ▸ hOpt.1)
  refine ⟨⟨s, hs⟩, hcr, fun S hS ↦ ?_⟩
  exact (hco.2.1 S S_opt hS.1 hOpt.1.1).mp
    (hOpt.2 S (isFeasibleP1_of_isFeasibleColocatedCR25 hNS hσ_S hα hL hΓ hcos hS))

/-- Closed-form harvested energy for the co-located C-E LoS channel
$\boldsymbol{H}_{\mathrm{EH}} = \alpha_{\mathrm{EH}}\boldsymbol{a}_{\mathrm{EH}}
\boldsymbol{a}_t^T(\theta)$ with $\|\boldsymbol{a}_{\mathrm{EH}}\|^2 = N_{\mathrm{EH}}$. -/
theorem harvestedEnergy_colocated_CE {M N_EH : ℕ} {θ : ℝ} {α_EH : ℂ} {a_EH : Fin N_EH → ℂ}
    (ha_EH : star a_EH ⬝ᵥ a_EH = (N_EH : ℂ)) (S : Matrix (Fin M) (Fin M) ℂ) :
    harvestedEnergy (α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ)) S =
      ‖α_EH‖ ^ 2 * (N_EH : ℝ) *
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) := by
  have hG : (α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ))ᴴ *
      (α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ)) =
      ((‖α_EH‖ ^ 2 * (N_EH : ℝ) : ℝ) : ℂ) •
        Matrix.vecMulVec (star (ulaSteeringVec M θ)) (ulaSteeringVec M θ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, smul_eq_mul, star_mul]
    have hα : α_EH * star α_EH = ((‖α_EH‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
    calc ∑ j_1, star (ulaSteeringVec M θ i) * star (a_EH j_1) * star α_EH *
          (α_EH * (a_EH j_1 * ulaSteeringVec M θ j))
        = (α_EH * star α_EH) * (∑ k, star (a_EH k) * a_EH k) *
            (star (ulaSteeringVec M θ i) * ulaSteeringVec M θ j) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ((‖α_EH‖ ^ 2 * (N_EH : ℝ) : ℝ) : ℂ) *
            (star (ulaSteeringVec M θ i) * ulaSteeringVec M θ j) := by
          rw [hα, show ∑ k, star (a_EH k) * a_EH k = (N_EH : ℂ) from ha_EH]; push_cast; ring
  rw [harvestedEnergy_eq_trace_conjTranspose_mul, hG, Matrix.smul_mul, Matrix.trace_smul,
    trace_vecMulVec_star_mul, smul_eq_mul, re_ofReal_mul]

/-- Closed-form communication rate for a single-antenna ID receiver
$\boldsymbol{H}_{\mathrm{ID}} = \boldsymbol{h}_{\mathrm{ID}}^H \in \mathbb{C}^{1 \times M}$. -/
theorem achievableRate_single_id {M : ℕ} (σ_ID_sq : ℝ) (h_ID : Fin M → ℂ)
    (S : Matrix (Fin M) (Fin M) ℂ) :
    achievableRate σ_ID_sq (Matrix.replicateRow (Fin 1) (star h_ID)) S =
      Real.logb 2 (1 + RCLike.re (star h_ID ⬝ᵥ (S *ᵥ h_ID)) / σ_ID_sq) := by
  have h00 : (Matrix.replicateRow (Fin 1) (star h_ID) * S *
      (Matrix.replicateRow (Fin 1) (star h_ID))ᴴ) 0 0 = star h_ID ⬝ᵥ (S *ᵥ h_ID) := by
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.conjTranspose_apply,
      dotProduct, mulVec, Finset.mul_sum, Finset.sum_mul, Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [achievableRate_def, Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.smul_apply, h00, smul_eq_mul, map_add, RCLike.one_re, re_ofReal_mul, one_div,
    div_eq_mul_inv, mul_comm _ σ_ID_sq⁻¹]

/-- Reduced convex feasibility predicate for the co-located C-E problem (eq. (26) /
`\label{33}`). -/
def IsFeasibleColocatedCE26 {M : ℕ} (N_S N_EH : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (α_EH : ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  S.PosSemidef ∧
    max (Γ_EH / (‖α_EH‖ ^ 2 * (N_EH : ℝ)))
      (((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹) ≤
      RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) ∧
    RCLike.re S.trace ≤ P
theorem isFeasibleColocatedCE26_def {M : ℕ} (N_S N_EH : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (α_EH : ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S = (S.PosSemidef ∧
      max (Γ_EH / (‖α_EH‖ ^ 2 * (N_EH : ℝ)))
        (((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹) ≤
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) ∧
      RCLike.re S.trace ≤ P) := by rfl
@[simp, grind =]
theorem isFeasibleColocatedCE26_iff {M : ℕ} (N_S N_EH : ℕ) (σ_S_sq : ℝ) (α : ℂ) (L : ℕ) (θ : ℝ)
    (α_EH : ℂ) (Γ_EH Γ_S P : ℝ) (S : Matrix (Fin M) (Fin M) ℂ) :
    IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S ↔ S.PosSemidef ∧
      max (Γ_EH / (‖α_EH‖ ^ 2 * (N_EH : ℝ)))
        (((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹) ≤
        RCLike.re (ulaSteeringVec M θ ⬝ᵥ (S *ᵥ star (ulaSteeringVec M θ))) ∧
      RCLike.re S.trace ≤ P := by exact Iff.rfl

/-- Any matrix satisfying `IsFeasibleColocatedCE26` is feasible for $(\mathrm{P}1)$ under the
co-located LoS EH channel. -/
theorem isFeasibleP1_of_isFeasibleColocatedCE26 {M N_S N_EH : ℕ} {σ_S_sq : ℝ} {α α_EH : ℂ}
    {L : ℕ} {θ Γ_EH Γ_S P : ℝ} {a_EH : Fin N_EH → ℂ} {S : Matrix (Fin M) (Fin M) ℂ}
    (hNS : 1 < N_S) (hNEH : 0 < N_EH) (hσ : 0 < σ_S_sq) (hα : α ≠ 0) (hα_EH : α_EH ≠ 0)
    (hL : 0 < L) (hΓ : 0 < Γ_S) (hcos : Real.cos θ ≠ 0) (ha_EH : star a_EH ⬝ᵥ a_EH = (N_EH : ℂ))
    (hCE : IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S) :
    IsFeasibleP1 σ_S_sq α L (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
      (α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ)) Γ_EH Γ_S P S := by
  have hgain : 0 < ‖α_EH‖ ^ 2 * (N_EH : ℝ) :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hα_EH)) (Nat.cast_pos.mpr hNEH)
  have hEH : Γ_EH ≤ harvestedEnergy (α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ)) S := by
    rw [harvestedEnergy_colocated_CE ha_EH S]
    exact (div_le_iff₀' hgain).mp ((le_max_left _ _).trans hCE.2.1)
  obtain ⟨hDen, hCRB⟩ := crb1_le_of_ula_quad_ge hNS hσ hα hL hΓ hcos hCE.1
    ((le_max_right _ _).trans hCE.2.1)
  exact ⟨hCE.1, hEH, hDen, hCRB, hCE.2.2⟩

/-- **Co-located C-E vertex and edge coincidence**: `pointCMinCovariance M P θ` simultaneously
achieves the C-min and E-max vertices, single-antenna ID rate comparison reduces to
`Re(h_ID^H S h_ID)`, rank-one `IsFeasibleP1` matches `IsFeasibleColocatedCE26`, and the C-R and
R-E tradeoff edges both specialize eq. (26). -/
theorem colocated_CE_cmin_emax_coincide {M N_S N_EH : ℕ} {σ_S_sq σ_ID_sq P θ Γ_EH Γ_S : ℝ}
    {α α_EH : ℂ} {L : ℕ} {a_EH : Fin N_EH → ℂ} (h_ID : Fin M → ℂ)
    (hM : 0 < M) (hNS : 1 < N_S) (hNEH : 0 < N_EH) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hα : α ≠ 0) (hα_EH : α_EH ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) (hP : 0 < P)
    (hcos : Real.cos θ ≠ 0) (ha_EH : star a_EH ⬝ᵥ a_EH = (N_EH : ℂ)) :
    let H_EH := α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ)
    let H_ID := Matrix.replicateRow (Fin 1) (star h_ID)
    let S_cmin := pointCMinCovariance M P θ
    (S_cmin.PosSemidef ∧ RCLike.re S_cmin.trace ≤ P ∧
      pointTargetCRB σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
        (pointTargetDerivMatrix M N_S θ) S_cmin = pointCMinValue M N_S σ_S_sq α L P θ ∧
      ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        harvestedEnergy H_EH S ≤ harvestedEnergy H_EH S_cmin) ∧
    (∀ S₁ S₂ : Matrix (Fin M) (Fin M) ℂ, S₁.PosSemidef → S₂.PosSemidef →
      (achievableRate σ_ID_sq H_ID S₁ ≤ achievableRate σ_ID_sq H_ID S₂ ↔
        RCLike.re (star h_ID ⬝ᵥ (S₁ *ᵥ h_ID)) ≤ RCLike.re (star h_ID ⬝ᵥ (S₂ *ᵥ h_ID)))) ∧
    (∀ s : Fin M → ℂ,
      IsFeasibleP1 σ_S_sq α L (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
        H_EH Γ_EH Γ_S P (Matrix.vecMulVec s (star s)) ↔
        IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P
          (Matrix.vecMulVec s (star s))) ∧
    (∀ s : Fin M → ℂ,
      IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH 0 Γ_S P (Matrix.vecMulVec s (star s)) ↔
        IsFeasibleCREdge1 σ_S_sq α L (pointTargetSteeringMatrix M N_S θ)
          (pointTargetDerivMatrix M N_S θ) Γ_S P (Matrix.vecMulVec s (star s))) ∧
    ((((∑ k : Fin N_S, (ulaPhaseOffset N_S k * Real.cos θ) ^ 2) * Γ_S1 σ_S_sq α L Γ_S)⁻¹ ≤
        Γ_EH / (‖α_EH‖ ^ 2 * (N_EH : ℝ))) →
      ∀ S : Matrix (Fin M) (Fin M) ℂ,
        IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S ↔
          IsFeasibleREEdge H_EH Γ_EH P S) := by
  intro H_EH H_ID S_cmin
  have hgain : 0 < ‖α_EH‖ ^ 2 * (N_EH : ℝ) :=
    mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hα_EH)) (Nat.cast_pos.mpr hNEH)
  have hquad_nonneg : ∀ S : Matrix (Fin M) (Fin M) ℂ, S.PosSemidef →
      0 ≤ RCLike.re (star h_ID ⬝ᵥ (S *ᵥ h_ID)) := fun S hS ↦
    (RCLike.nonneg_iff.mp (hS.dotProduct_mulVec_nonneg h_ID)).1
  have hS_cmin_psd := posSemidef_pointCMinCovariance M hP.le θ
  have hS_cmin_tr : RCLike.re S_cmin.trace ≤ P := (trace_pointCMinCovariance hM P θ).le
  have hrank1 : ∀ (g : ℝ) (s : Fin M → ℂ),
      IsFeasibleP1 σ_S_sq α L (pointTargetSteeringMatrix M N_S θ) (pointTargetDerivMatrix M N_S θ)
        H_EH g Γ_S P (Matrix.vecMulVec s (star s)) ↔
        IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH g Γ_S P
          (Matrix.vecMulVec s (star s)) := fun g s ↦ by
    have hr := crb1_rank1_le_iff (M := M) (N_S := N_S) hNS hσ_S hα hL hΓ hcos s
    constructor
    · rintro ⟨hPSD, hEH, hDen, hCRB, hTr⟩
      rw [harvestedEnergy_colocated_CE ha_EH] at hEH
      exact ⟨hPSD, max_le ((div_le_iff₀' hgain).mpr hEH)
        (by simpa only [re_quad_vecMulVec] using hr.mp ⟨hDen, hCRB⟩), hTr⟩
    · intro hCE; exact isFeasibleP1_of_isFeasibleColocatedCE26 hNS hNEH hσ_S hα hα_EH hL hΓ hcos
        ha_EH hCE
  refine ⟨⟨hS_cmin_psd, hS_cmin_tr,
    pointTargetCRB_pointCMinCovariance σ_S_sq α L P θ hM (by omega) hP, fun S hS hTr ↦ ?_⟩,
    fun S₁ S₂ hS₁ hS₂ ↦ ?_, hrank1 Γ_EH, fun s ↦ ?_, fun hmax S ↦ ?_⟩
  · rw [harvestedEnergy_colocated_CE ha_EH S, harvestedEnergy_colocated_CE ha_EH S_cmin,
      quadratic_pointCMinCovariance hM P θ]
    exact mul_le_mul_of_nonneg_left (quadratic_le_of_posSemidef_trace_le θ hS hTr) hgain.le
  · rw [achievableRate_single_id σ_ID_sq h_ID S₁, achievableRate_single_id σ_ID_sq h_ID S₂]
    have hx₁ : 0 < 1 + RCLike.re (star h_ID ⬝ᵥ (S₁ *ᵥ h_ID)) / σ_ID_sq :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hquad_nonneg S₁ hS₁) hσ_ID.le)
    have hx₂ : 0 < 1 + RCLike.re (star h_ID ⬝ᵥ (S₂ *ᵥ h_ID)) / σ_ID_sq :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (hquad_nonneg S₂ hS₂) hσ_ID.le)
    rw [(Real.strictMonoOn_logb one_lt_two).le_iff_le hx₁ hx₂]
    constructor <;> intro h
    · exact (div_le_div_iff_of_pos_right hσ_ID).mp (by linarith)
    · linarith [(div_le_div_iff_of_pos_right hσ_ID).mpr h]
  · rw [← hrank1 0 s, ← isFeasibleCREdge1_iff_isFeasibleP1_zero]
  · rw [isFeasibleColocatedCE26_iff, isFeasibleREEdge_iff, max_eq_left hmax,
      harvestedEnergy_colocated_CE ha_EH S, div_le_iff₀' hgain]

/-- **Co-located C-E rank-one collapse under $\boldsymbol{D}^* \succ \boldsymbol{0}$**: when
$N_{\mathrm{ID}} = 1$, $\boldsymbol{H}_{\mathrm{EH}}$ has the co-located LoS structure, and
$\boldsymbol{D}^* \succ \boldsymbol{0}$, any optimal solution $\boldsymbol{S}_{\mathrm{opt}}$
has rank at most one, satisfies `IsFeasibleColocatedCE26`, and solves (26). -/
theorem colocated_CE_rank_le_one_of_posDef_dualD
    {M N_S N_EH r_p d_p r_tilde : ℕ} {σ_S_sq σ_ID_sq θ Γ_EH Γ_S P : ℝ}
    {α α_EH : ℂ} {L : ℕ} {a_EH : Fin N_EH → ℂ} {h_ID : Fin M → ℂ}
    {D S_opt : Matrix (Fin M) (Fin M) ℂ} {Q₁ : Matrix (Fin M) (Fin r_p) ℂ}
    {Q₀ : Matrix (Fin M) (Fin d_p) ℂ} {σ_p : Fin r_p → ℝ}
    {U_p : Matrix (Fin 1) (Fin r_tilde) ℂ} {V_p : Matrix (Fin r_p) (Fin r_tilde) ℂ}
    {lam_p : Fin r_tilde → ℝ}
    (hNS : 1 < N_S) (hNEH : 0 < N_EH) (hσ_S : 0 < σ_S_sq) (hσ_ID : 0 < σ_ID_sq)
    (hα : α ≠ 0) (hα_EH : α_EH ≠ 0) (hL : 0 < L) (hΓ : 0 < Γ_S) (hcos : Real.cos θ ≠ 0)
    (ha_EH : star a_EH ⬝ᵥ a_EH = (N_EH : ℂ))
    (hD_pd : D.PosDef) (hDQ₀ : D * Q₀ = 0) (hQsum : Q₁ * Q₁ᴴ + Q₀ * Q₀ᴴ = 1)
    (hlam_pos : ∀ k, 0 < lam_p k) (hUU : U_pᴴ * U_p = 1) (hVV : V_pᴴ * V_p = 1)
    (hB_eq : Matrix.replicateRow (Fin 1) (star h_ID) * Q₁ *
      Matrix.diagonal (fun i ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ)) =
      U_p * Matrix.diagonal (fun k ↦ (lam_p k : ℂ)) * V_pᴴ)
    (hproj : Q₁ᴴ * S_opt * Q₁ = prop1S11 σ_ID_sq σ_p V_p lam_p)
    (hOpt : IsOptimalP1 σ_S_sq σ_ID_sq α L (pointTargetSteeringMatrix M N_S θ)
      (pointTargetDerivMatrix M N_S θ) (Matrix.replicateRow (Fin 1) (star h_ID))
      (α_EH • Matrix.vecMulVec a_EH (ulaSteeringVec M θ)) Γ_EH Γ_S P S_opt) :
    (∃ s : Fin M → ℂ, S_opt = Matrix.vecMulVec s (star s)) ∧
    IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S_opt ∧
    ∀ S : Matrix (Fin M) (Fin M) ℂ,
      IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S →
        RCLike.re (star h_ID ⬝ᵥ (S *ᵥ h_ID)) ≤ RCLike.re (star h_ID ⬝ᵥ (S_opt *ᵥ h_ID)) := by
  have hS_eq := (remark1_posDef_dualD_collapse hD_pd hDQ₀ hQsum hproj).2.2
  let S_inv := Matrix.diagonal (fun i : Fin r_p ↦ (((Real.sqrt (σ_p i))⁻¹ : ℝ) : ℂ))
  let w : Fin r_p → ℂ := fun j ↦ ∑ l : Fin M, star (h_ID l) * (Q₁ * S_inv) l j
  have hB_vmv : Matrix.replicateRow (Fin 1) (star h_ID) * Q₁ * S_inv =
      Matrix.vecMulVec (fun _ : Fin 1 ↦ (1 : ℂ)) w := by
    rw [Matrix.mul_assoc]; ext i j
    simp only [Matrix.mul_apply, Matrix.replicateRow_apply, vecMulVec_apply, Pi.star_apply, w,
      one_mul]
  obtain ⟨v, hv⟩ := rank_one_prop1S11_of_vecMulVec hlam_pos hUU hVV (hB_vmv.symm.trans hB_eq)
  let s : Fin M → ℂ := Q₁ *ᵥ v
  have hs : S_opt = Matrix.vecMulVec s (star s) := by
    rw [hS_eq, hv]; ext i j
    simp only [s, Matrix.mul_apply, vecMulVec_apply, Matrix.conjTranspose_apply, mulVec,
      dotProduct, Pi.star_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hM : 0 < M := by
    by_contra hM0; have h0 : M = 0 := by omega
    subst h0; have hden := hOpt.1.2.2.1
    rw [Subsingleton.elim S_opt 0, crb1Denom_def, crb1TraceAA_def, crb1TraceAdotAdot_def,
      crb1TraceAdotA_def] at hden
    simp at hden
  have hP_pos : 0 < P := lt_of_lt_of_le (by
      have hden := hOpt.1.2.2.1
      by_contra htr0; push Not at htr0
      have h0 : RCLike.re S_opt.trace = 0 :=
        le_antisymm htr0 (RCLike.nonneg_iff.mp hOpt.1.1.trace_nonneg).1
      rw [eq_zero_of_posSemidef_of_re_trace_zero hOpt.1.1 h0, crb1Denom_def, crb1TraceAA_def,
        crb1TraceAdotAdot_def, crb1TraceAdotA_def] at hden
      simp at hden) hOpt.1.2.2.2.2
  have hco := colocated_CE_cmin_emax_coincide (Γ_EH := Γ_EH) h_ID hM hNS hNEH hσ_S hσ_ID
    hα hα_EH hL hΓ hP_pos hcos ha_EH
  have hce : IsFeasibleColocatedCE26 N_S N_EH σ_S_sq α L θ α_EH Γ_EH Γ_S P S_opt := by
    rw [hs]; exact (hco.2.2.1 s).mp (hs ▸ hOpt.1)
  refine ⟨⟨s, hs⟩, hce, fun S hS ↦ ?_⟩
  exact (hco.2.1 S S_opt hS.1 hOpt.1.1).mp
    (hOpt.2 S (isFeasibleP1_of_isFeasibleColocatedCE26 hNS hNEH hσ_S hα hα_EH hL hΓ hcos ha_EH hS))

private lemma erratum_S_rank2_properties :
    let S_rank2 := hermitianTwoByTwo (1 / 2) (1 / 2) (-1 / 4)
    let a_t := ulaSteeringVec 2 0
    let e_vec : Fin 2 → ℂ := ![1, -1]
    S_rank2.PosSemidef ∧ RCLike.re S_rank2.trace = 1 ∧
      RCLike.re (a_t ⬝ᵥ (S_rank2 *ᵥ star a_t)) = 1 / 2 ∧
      RCLike.re (e_vec ⬝ᵥ (S_rank2 *ᵥ star e_vec)) = 3 / 2 ∧
      (0 < crb1Denom (pointTargetSteeringMatrix 2 4 0) (pointTargetDerivMatrix 2 4 0) S_rank2 ∧
        pointTargetCRB 1 1 1 (pointTargetSteeringMatrix 2 4 0)
          (pointTargetDerivMatrix 2 4 0) S_rank2 = 1 / (8 * Real.pi ^ 2)) ∧
      ((∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2) *
        Γ_S1 1 1 1 (1 / (8 * Real.pi ^ 2)))⁻¹ = 4 / 5 ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        RCLike.re (a_t ⬝ᵥ (S *ᵥ star a_t)) + RCLike.re (e_vec ⬝ᵥ (S *ᵥ star e_vec)) =
          2 * RCLike.re S.trace := by
  intro S_rank2 a_t e_vec
  have hS_psd : S_rank2.PosSemidef := by
    rw [posSemidef_hermitianTwoByTwo_iff]; norm_num
  have htr : RCLike.re S_rank2.trace = 1 := by
    simp [S_rank2, Matrix.trace, Fin.sum_univ_two, hermitianTwoByTwo_apply]; norm_num
  have ha0 : a_t = ![1, 1] := ulaSteeringVec_two_zero
  have hadot0 : ulaSteeringDerivVec 2 0 =
      ![((-Real.pi / 2 : ℝ) : ℂ) * Complex.I, ((Real.pi / 2 : ℝ) : ℂ) * Complex.I] :=
    ulaSteeringDerivVec_two_zero
  have hax : RCLike.re (a_t ⬝ᵥ (S_rank2 *ᵥ star a_t)) = 1 / 2 := by
    rw [ha0]; simp [S_rank2, dotProduct, mulVec, Fin.sum_univ_two, hermitianTwoByTwo_apply]
    norm_num
  have hex : RCLike.re (e_vec ⬝ᵥ (S_rank2 *ᵥ star e_vec)) = 3 / 2 := by
    simp [e_vec, S_rank2, dotProduct, mulVec, Fin.sum_univ_two, hermitianTwoByTwo_apply]
    norm_num
  have hcr : ∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2 = 5 * Real.pi ^ 2 := by
    simp only [Real.cos_zero, mul_one, sum_ulaPhaseOffset_sq_eq]; norm_num; ring
  have hAdot_quad : RCLike.re (ulaSteeringDerivVec 2 0 ⬝ᵥ
      (S_rank2 *ᵥ star (ulaSteeringDerivVec 2 0))) = 3 * Real.pi ^ 2 / 8 := by
    rw [hadot0]
    simp only [S_rank2, dotProduct, mulVec, Fin.sum_univ_two, hermitianTwoByTwo_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
      RCLike.re_to_complex, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im]
    ring
  have hcross : a_t ⬝ᵥ (S_rank2 *ᵥ star (ulaSteeringDerivVec 2 0)) = 0 := by
    rw [ha0, hadot0]; apply Complex.ext
    · simp only [S_rank2, dotProduct, mulVec, Fin.sum_univ_two, hermitianTwoByTwo_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, Complex.zero_re]
      ring
    · simp only [S_rank2, dotProduct, mulVec, Fin.sum_univ_two, hermitianTwoByTwo_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im, Complex.zero_im]
      ring
  have hAA : crb1TraceAA (pointTargetSteeringMatrix 2 4 0) S_rank2 = 2 := by
    rw [crb1TraceAA_def, conjTranspose_mul_pointTargetSteeringMatrix, Matrix.smul_mul,
      Matrix.trace_smul, trace_vecMulVec_star_mul, smul_eq_mul, ← Complex.ofReal_natCast,
      re_ofReal_mul]
    change (4 : ℝ) * RCLike.re (a_t ⬝ᵥ (S_rank2 *ᵥ star a_t)) = 2; rw [hax]; norm_num
  have hAdotAdot : crb1TraceAdotAdot (pointTargetDerivMatrix 2 4 0) S_rank2 = 4 * Real.pi ^ 2 := by
    rw [crb1TraceAdotAdot_def, conjTranspose_mul_pointTargetDerivMatrix, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      dotProduct_star_ulaSteeringDerivVec_self, trace_vecMulVec_star_mul, trace_vecMulVec_star_mul,
      smul_eq_mul, smul_eq_mul, map_add, ← Complex.ofReal_natCast, re_ofReal_mul, re_ofReal_mul]
    change 4 * RCLike.re (ulaSteeringDerivVec 2 0 ⬝ᵥ
        (S_rank2 *ᵥ star (ulaSteeringDerivVec 2 0))) +
      (∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2) *
        RCLike.re (a_t ⬝ᵥ (S_rank2 *ᵥ star a_t)) = 4 * Real.pi ^ 2
    rw [hAdot_quad, hax, show ∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2 =
        5 * Real.pi ^ 2 from hcr]
    ring
  have hAdotA : crb1TraceAdotA (pointTargetSteeringMatrix 2 4 0)
      (pointTargetDerivMatrix 2 4 0) S_rank2 = 0 := by
    rw [crb1TraceAdotA_def, conjTranspose_pointTargetDerivMatrix_mul_pointTargetSteeringMatrix,
      Matrix.smul_mul, Matrix.trace_smul, trace_vecMulVec_star_mul, smul_eq_mul, hcross, mul_zero]
  have hden_eq : crb1Denom (pointTargetSteeringMatrix 2 4 0)
      (pointTargetDerivMatrix 2 4 0) S_rank2 = 8 * Real.pi ^ 2 := by
    rw [crb1Denom_def, hAA, hAdotAdot, hAdotA, norm_zero, zero_pow two_ne_zero, sub_zero]; ring
  have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hcrb_eq : pointTargetCRB 1 1 1 (pointTargetSteeringMatrix 2 4 0)
      (pointTargetDerivMatrix 2 4 0) S_rank2 = 1 / (8 * Real.pi ^ 2) := by
    rw [pointTargetCRB_def, hAA, hden_eq]; norm_num
  have hthr : ((∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2) *
      Γ_S1 1 1 1 (1 / (8 * Real.pi ^ 2)))⁻¹ = 4 / 5 := by
    rw [hcr, Γ_S1_def]; field_simp [hpi2.ne']; norm_num
  have hsum_id : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      RCLike.re (a_t ⬝ᵥ (S *ᵥ star a_t)) + RCLike.re (e_vec ⬝ᵥ (S *ᵥ star e_vec)) =
        2 * RCLike.re S.trace := fun S ↦ by
    rw [ha0]
    simp only [e_vec, dotProduct, mulVec, Matrix.trace, Matrix.diag, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, star_one, star_neg, map_add,
      RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im,
      Complex.neg_re, Complex.neg_im]; ring
  exact ⟨hS_psd, htr, hax, hex, ⟨by rw [hden_eq]; positivity, hcrb_eq⟩, hthr, hsum_id⟩

/-- **Section IV-D1 Rank-One Erratum (lines 354–358, eq. (25))**: when $\boldsymbol{D}^*$ is
singular along $\boldsymbol{\dot{a}}_t^\dag$, problem $(\mathrm{P}1)$ for co-located C-R can be
strictly feasible with a rank-two covariance matrix achieving positive rate while every matrix
satisfying (25) is infeasible and every rank-one matrix is infeasible for $(\mathrm{P}1)$. -/
theorem erratum_colocated_CR_rank1_infeasible_rank2_feasible :
    let A := pointTargetSteeringMatrix 2 4 0
    let Adot := pointTargetDerivMatrix 2 4 0
    let H_ID : Matrix (Fin 1) (Fin 2) ℂ :=
      (1 : ℂ) • Matrix.vecMulVec (![(1 : ℂ)]) (ulaSteeringVec 2 0)
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ := !![1, -1]
    let Γ_EH : ℝ := 3 / 2
    let Γ_S : ℝ := 1 / (8 * Real.pi ^ 2)
    let P : ℝ := 1
    let S_rank2 := hermitianTwoByTwo (1 / 2) (1 / 2) (-1 / 4)
    IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P S_rank2 ∧
      0 < achievableRate 1 H_ID S_rank2 ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ, ¬ IsFeasibleColocatedCR25 4 1 1 1 0 H_EH Γ_EH Γ_S P S) ∧
      (∀ s : Fin 2 → ℂ, ¬ IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P
        (Matrix.vecMulVec s (star s))) := by
  intro A Adot H_ID H_EH Γ_EH Γ_S P S_rank2
  obtain ⟨hpsd, htr, hax, hex, ⟨hden, hcrb⟩, hthr, hsum⟩ := erratum_S_rank2_properties
  have hEH_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      harvestedEnergy H_EH S = RCLike.re ((![1, -1] : Fin 2 → ℂ) ⬝ᵥ
        (S *ᵥ star (![1, -1] : Fin 2 → ℂ))) := fun S ↦ by
    simp only [H_EH, harvestedEnergy_def, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, mulVec, Pi.star_apply,
      star_one, star_neg, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im]; ring
  have hS_feas : IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P S_rank2 :=
    ⟨hpsd, by rw [hEH_eq, hex], hden, hcrb.le, htr.le⟩
  have hrate_pos : 0 < achievableRate 1 H_ID S_rank2 := by
    have ha1 : star (![(1 : ℂ)]) ⬝ᵥ (![(1 : ℂ)]) = ((1 : ℕ) : ℂ) := by simp [dotProduct]
    dsimp only [H_ID]; rw [achievableRate_colocated_CR ha1 S_rank2, hax]
    exact Real.logb_pos one_lt_two (by norm_num)
  have hno_CR : ∀ S, ¬ IsFeasibleColocatedCR25 4 1 1 1 0 H_EH Γ_EH Γ_S P S := fun S hCR ↦ by
    have h1 := hCR.2.1; rw [hEH_eq] at h1
    have h2 := hCR.2.2.2; rw [hthr] at h2
    have htr' := hCR.2.2.1
    dsimp only [Γ_EH] at h1; dsimp only [P] at htr'
    linarith [hsum S]
  have hno_r1 : ∀ s : Fin 2 → ℂ,
      ¬ IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P (Matrix.vecMulVec s (star s)) := fun s hs ↦ by
    have ha1 : star (![(1 : ℂ)]) ⬝ᵥ (![(1 : ℂ)]) = ((1 : ℕ) : ℂ) := by simp [dotProduct]
    have hco := colocated_CR_cmin_rmax_coincide (M := 2) (N_S := 4) (N_ID := 1) (N_EH := 1)
      (σ_S_sq := 1) (σ_ID_sq := 1) (P := 1) (θ := 0) (Γ_EH := Γ_EH) (Γ_S := Γ_S) (α := 1)
      (α_ID := 1) (L := 1) H_EH (by omega) (by omega) (by omega) one_pos one_pos one_ne_zero
      one_ne_zero one_pos (by positivity) one_pos (by simp) ha1
    exact hno_CR (Matrix.vecMulVec s (star s)) ((hco.2.2.1 s).mp hs)
  exact ⟨hS_feas, hrate_pos, hno_CR, hno_r1⟩

/-- **Section IV-D2 Rank-One Erratum (lines 362–370, eq. (26))**: when $\boldsymbol{D}^*$ is
singular along $\boldsymbol{\dot{a}}_t^\dag$, problem $(\mathrm{P}1)$ for co-located C-E admits
a rank-two feasible solution achieving strictly higher communication rate than every feasible
solution to (26) and every rank-one feasible solution to $(\mathrm{P}1)$. -/
theorem erratum_colocated_CE_eq26_strictly_suboptimal :
    let A := pointTargetSteeringMatrix 2 4 0
    let Adot := pointTargetDerivMatrix 2 4 0
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ :=
      (1 : ℂ) • Matrix.vecMulVec (![(1 : ℂ)]) (ulaSteeringVec 2 0)
    let h_ID : Fin 2 → ℂ := ![1, -1]
    let H_ID := Matrix.replicateRow (Fin 1) (star h_ID)
    let Γ_EH : ℝ := 1 / 2
    let Γ_S : ℝ := 1 / (8 * Real.pi ^ 2)
    let P : ℝ := 1
    let S_rank2 := hermitianTwoByTwo (1 / 2) (1 / 2) (-1 / 4)
    IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P S_rank2 ∧
      achievableRate 1 H_ID S_rank2 = Real.logb 2 (5 / 2) ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        IsFeasibleColocatedCE26 4 1 1 1 1 0 1 Γ_EH Γ_S P S →
          achievableRate 1 H_ID S ≤ Real.logb 2 (11 / 5)) ∧
      (∀ s : Fin 2 → ℂ,
        IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P (Matrix.vecMulVec s (star s)) →
          achievableRate 1 H_ID (Matrix.vecMulVec s (star s)) ≤ Real.logb 2 (11 / 5)) ∧
      Real.logb 2 (11 / 5) < Real.logb 2 (5 / 2) := by
  intro A Adot H_EH h_ID H_ID Γ_EH Γ_S P S_rank2
  obtain ⟨hpsd, htr, hax, hex, ⟨hden, hcrb⟩, hthr, hsum⟩ := erratum_S_rank2_properties
  have ha1 : star (![(1 : ℂ)]) ⬝ᵥ (![(1 : ℂ)]) = ((1 : ℕ) : ℂ) := by simp [dotProduct]
  have hS_feas : IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P S_rank2 := by
    refine ⟨hpsd, ?_, hden, hcrb.le, htr.le⟩
    dsimp only [H_EH]; rw [harvestedEnergy_colocated_CE ha1 S_rank2, hax]; norm_num
  have hrate_s2 : achievableRate 1 H_ID S_rank2 = Real.logb 2 (5 / 2) := by
    have hstar : star h_ID = h_ID := by ext i; fin_cases i <;> simp [h_ID]
    have hstar' : star (![1, -1] : Fin 2 → ℂ) = ![1, -1] := hstar
    rw [achievableRate_single_id, hstar]
    have hex' : RCLike.re (h_ID ⬝ᵥ (S_rank2 *ᵥ h_ID)) = 3 / 2 := by
      have hex1 := hex; rw [hstar'] at hex1; exact hex1
    rw [hex']; norm_num
  have hCE_ub : ∀ S, IsFeasibleColocatedCE26 4 1 1 1 1 0 1 Γ_EH Γ_S P S →
      achievableRate 1 H_ID S ≤ Real.logb 2 (11 / 5) := fun S hCE ↦ by
    have hstar : star h_ID = h_ID := by ext i; fin_cases i <;> simp [h_ID]
    have hstar' : star (![1, -1] : Fin 2 → ℂ) = ![1, -1] := hstar
    have hq_nonneg : 0 ≤ RCLike.re (star h_ID ⬝ᵥ (S *ᵥ h_ID)) :=
      (RCLike.nonneg_iff.mp (hCE.1.dotProduct_mulVec_nonneg h_ID)).1
    have ha_ge : (4 / 5 : ℝ) ≤ RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S *ᵥ star (ulaSteeringVec 2 0))) :=
      by have h2 := (le_max_right _ _).trans hCE.2.1; rwa [hthr] at h2
    have hq_le : RCLike.re (star h_ID ⬝ᵥ (S *ᵥ h_ID)) ≤ 6 / 5 := by
      have hs := hsum S
      rw [hstar'] at hs
      have h_id_eq : RCLike.re (star h_ID ⬝ᵥ (S *ᵥ h_ID)) =
          RCLike.re ((![1, -1] : Fin 2 → ℂ) ⬝ᵥ (S *ᵥ (![1, -1] : Fin 2 → ℂ))) := by
        rw [hstar]
      have htr' := hCE.2.2; dsimp only [P] at htr'
      linarith
    rw [achievableRate_single_id]
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have hr1_ub : ∀ s : Fin 2 → ℂ,
      IsFeasibleP1 1 1 1 A Adot H_EH Γ_EH Γ_S P (Matrix.vecMulVec s (star s)) →
        achievableRate 1 H_ID (Matrix.vecMulVec s (star s)) ≤ Real.logb 2 (11 / 5) := fun s hs ↦ by
    have hco := colocated_CE_cmin_emax_coincide (M := 2) (N_S := 4) (N_EH := 1) (σ_S_sq := 1)
      (σ_ID_sq := 1) (P := 1) (θ := 0) (Γ_EH := Γ_EH) (Γ_S := Γ_S) (α := 1) (α_EH := 1)
      (L := 1) h_ID (by omega) (by omega) (by omega) one_pos one_pos one_ne_zero one_ne_zero
      one_pos (by positivity) one_pos (by simp) ha1
    exact hCE_ub _ ((hco.2.2.1 s).mp hs)
  exact ⟨hS_feas, hrate_s2, hCE_ub, hr1_ub,
    (Real.strictMonoOn_logb one_lt_two) (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Section III-B Footnote 9 Rank-One Erratum (line 175)**: when $\boldsymbol{D}^*$ is
singular along $\boldsymbol{\dot{a}}_t^\dag$, the point-target C-E tradeoff edge problem admits
a rank-two feasible solution achieving strictly higher harvested energy than every matrix satisfying
Footnote 9's simplified condition
$\boldsymbol{a}_t^T\boldsymbol{S}\boldsymbol{a}_t^\dag \ge
(\|\boldsymbol{\dot{a}}_r\|^2 \Gamma_{\mathrm{S},1})^{-1}$ and every rank-one feasible
solution to the C-E edge problem. -/
theorem erratum_footnote9_ce_edge_rank1_strictly_suboptimal :
    let A := pointTargetSteeringMatrix 2 4 0
    let Adot := pointTargetDerivMatrix 2 4 0
    let H_EH : Matrix (Fin 1) (Fin 2) ℂ := !![1, -1]
    let Γ_S : ℝ := 1 / (8 * Real.pi ^ 2)
    let P : ℝ := 1
    let S_rank2 := hermitianTwoByTwo (1 / 2) (1 / 2) (-1 / 4)
    IsFeasibleCEEdge1 1 1 1 A Adot Γ_S P S_rank2 ∧
      harvestedEnergy H_EH S_rank2 = 3 / 2 ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
        ((∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2) * Γ_S1 1 1 1 Γ_S)⁻¹ ≤
          RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S *ᵥ star (ulaSteeringVec 2 0))) →
        harvestedEnergy H_EH S ≤ 6 / 5) ∧
      (∀ s : Fin 2 → ℂ,
        IsFeasibleCEEdge1 1 1 1 A Adot Γ_S P (Matrix.vecMulVec s (star s)) →
          harvestedEnergy H_EH (Matrix.vecMulVec s (star s)) ≤ 6 / 5) ∧
      (6 / 5 : ℝ) < 3 / 2 := by
  intro A Adot H_EH Γ_S P S_rank2
  obtain ⟨hpsd, htr, _, hex, ⟨hden, hcrb⟩, hthr, hsum⟩ := erratum_S_rank2_properties
  have hEH_eq : ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
      harvestedEnergy H_EH S = RCLike.re ((![1, -1] : Fin 2 → ℂ) ⬝ᵥ
        (S *ᵥ star (![1, -1] : Fin 2 → ℂ))) := fun S ↦ by
    simp only [H_EH, harvestedEnergy_def, Matrix.trace, Matrix.diag, Fin.sum_univ_one,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, dotProduct, mulVec, Pi.star_apply,
      star_one, star_neg, RCLike.re_to_complex, Complex.add_re, Complex.mul_re, Complex.one_re,
      Complex.one_im, Complex.neg_re, Complex.neg_im]; ring
  have hS_feas : IsFeasibleCEEdge1 1 1 1 A Adot Γ_S P S_rank2 :=
    ⟨hpsd, hden, hcrb.le, htr.le⟩
  have hE_s2 : harvestedEnergy H_EH S_rank2 = 3 / 2 := by rw [hEH_eq, hex]
  have hfn9_ub : ∀ S : Matrix (Fin 2) (Fin 2) ℂ, S.PosSemidef → RCLike.re S.trace ≤ P →
      ((∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2) * Γ_S1 1 1 1 Γ_S)⁻¹ ≤
        RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ (S *ᵥ star (ulaSteeringVec 2 0))) →
      harvestedEnergy H_EH S ≤ 6 / 5 := by
    intro S _ hStr hthresh
    rw [hthr] at hthresh
    have hs := hsum S
    rw [hEH_eq]
    dsimp only [P] at hStr
    linarith
  have hr1_ub : ∀ s : Fin 2 → ℂ,
      IsFeasibleCEEdge1 1 1 1 A Adot Γ_S P (Matrix.vecMulVec s (star s)) →
        harvestedEnergy H_EH (Matrix.vecMulVec s (star s)) ≤ 6 / 5 := by
    intro s hs
    have hquad : ((∑ k : Fin 4, (ulaPhaseOffset 4 k * Real.cos 0) ^ 2) * Γ_S1 1 1 1 Γ_S)⁻¹ ≤
        RCLike.re (ulaSteeringVec 2 0 ⬝ᵥ
          (Matrix.vecMulVec s (star s) *ᵥ star (ulaSteeringVec 2 0))) := by
      rw [re_quad_vecMulVec]
      exact (crb1_rank1_le_iff (M := 2) (N_S := 4) (by omega) one_pos one_ne_zero one_pos
        (by positivity) (by simp) s).mp ⟨hs.2.1, hs.2.2.1⟩
    exact hfn9_ub (Matrix.vecMulVec s (star s)) hs.1 hs.2.2.2 hquad
  exact ⟨hS_feas, hE_s2, hfn9_ub, hr1_ub, by norm_num⟩

end Papers.arxiv_2211_10605
