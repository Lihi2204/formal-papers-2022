module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Bai, Hui-Ming Wang, Peng Liu, "Robust
   IRS-aided Secrecy Transmission with Location Optimization", arXiv:2207.14575 (v1),
   https://arxiv.org/abs/2207.14575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14575.BeamformingOutage

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Physical Stage-2 Non-I.i.D. Refutation and Repaired `M × M` BTI-I Outage Guarantee

This module formalizes the exact post-deployment (Stage-2) eavesdropper channel uncertainty model
(`FINAL_VERSION.tex`, Section II.B, eq. (4), lines 244–251, and Section III.B,
eqs. (24)–(30), lines 488–543) of Jiale Bai, Hui-Ming Wang, and Peng Liu, *Robust IRS-aided
Secrecy Transmission with Location Optimization* (`arXiv:2207.14575v1`):

* **Refutation of the Stage-2 I.i.D. `M × N_t` Vectorization Claim (`N_t ≥ 2`)**:
  In Stage 2, $\mathbf{H}_{AI}$ is deterministic and known, so $\widetilde{\mathbf{G}}_{AE} =
  \mathrm{diag}(\widetilde{\mathbf{h}}_{IE}^*) \mathbf{H}_{AI}$ depends solely on
  $\mathbf{h}_{IE}^{\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$. Although every
  individual entry $(m, n)$ of $\mathrm{diag}(\widetilde{\mathbf{h}}_{IE}^*)
  \overline{\mathbf{H}}_{AI}$ has marginal law
  $\mathcal{CN}\!\left(0, \frac{\kappa L_{AI} L_{IE}}{(\kappa + 1)^2}\right)$, distinct columns in
  the same row share $\widetilde{h}_{IE, m}^*$ and have nonzero cross-covariance whenever
  $N_t \ge 2$, refuting $\mathrm{vec}(\widetilde{\mathbf{G}}_{AE}) \sim
  \mathcal{CN}(\mathbf{0}, \delta_{AE}^2 \mathbf{I}_{M N_t})$
  (`erratum_stageTwo_colVec_not_iid_cscg`).
* **Repaired `M × M` Physical Stage-2 BTI-I Secrecy-Outage Guarantee**:
  Expressing the Stage-2 trace quadratic-plus-linear form directly in terms of
  $\mathbf{h}_{IE}^{\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$ and the $M \times M$
  Hermitian matrix $\frac{L_{IE}}{\kappa + 1}\,\mathrm{diag}(\boldsymbol{\phi}^*) \mathbf{H}_{AI}
  \mathbf{F} \mathbf{H}_{AI}^H \mathrm{diag}(\boldsymbol{\phi})$ yields an exact Stage-2
  Bernstein-Type Inequality-I secrecy-outage bound directly on
  `cascadedChannel (ricianChannelIJ L_IE κ (h_nlos ω) ω_I ω_E) H_AI`
  (`stageTwoQuadMatrix`, `stageTwoLinVector`, `secrecyRate_ge_iff_stageTwo_bti_quad`,
  `stageTwoBtiDeterministicMargin`, `measureReal_stageTwo_secrecyOutage_le_of_bti`).

## Main declarations

* `Papers.arxiv_2207_14575.erratum_stageTwo_colVec_not_iid_cscg`.
* `Papers.arxiv_2207_14575.stageTwoQuadMatrix`,
  `Papers.arxiv_2207_14575.isHermitian_stageTwoQuadMatrix`,
  `Papers.arxiv_2207_14575.posSemidef_stageTwoQuadMatrix`,
  `Papers.arxiv_2207_14575.stageTwoLinVector`.
* `Papers.arxiv_2207_14575.secrecyRate_ge_iff_stageTwo_bti_quad`,
  `Papers.arxiv_2207_14575.stageTwoBtiDeterministicMargin`,
  `Papers.arxiv_2207_14575.measureReal_stageTwo_secrecyOutage_le_of_bti`.

## Source correspondence

* `FINAL_VERSION.tex` (`arXiv:2207.14575v1`):
  * Section II.B (`\eqref{EveError}`, lines 244–251) & Section III.B (`\eqref{trans}`–`\eqref{BTI}`,
    lines 488–543): `erratum_stageTwo_colVec_not_iid_cscg`, `stageTwoQuadMatrix`,
    `stageTwoLinVector`, `secrecyRate_ge_iff_stageTwo_bti_quad`,
    `stageTwoBtiDeterministicMargin`, `measureReal_stageTwo_secrecyOutage_le_of_bti`.

## Formalization Notes

* Equations (4) and (25) (`FINAL_VERSION.tex`, lines 251 and 502–503) treat
  $\mathrm{vec}(\widetilde{\mathbf{G}}_{AE})$ in Stage 2 as i.i.d.
  $\mathcal{CN}(\mathbf{0}, \delta_{AE}^2 \mathbf{I}_{M N_t})$; for $N_t \ge 2$, same-row entries
  are colinear (`erratum_stageTwo_colVec_not_iid_cscg`), and BTI-I must be applied directly to
  $\mathbf{h}_{IE}^{\mathrm{NLoS}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_M)$
  (`measureReal_stageTwo_secrecyOutage_le_of_bti`).
-/

@[expose] public section

open Complex MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix NNReal

namespace Papers.arxiv_2207_14575

section PhysicalStageTwo

/-- **Refutation of Stage-2 I.i.D. Vectorization Claim (Eqs. (4) & (25), `N_t ≥ 2`)**:
for `M ≥ 1`, `N_t ≥ 2`, `L_{AI}, L_{IE}, κ > 0`, and `H_AI = detChannelAI M N_t L_AI κ ω_I`, every
individual entry `(m, n)` of `diag(\widetilde{h}_{IE}^*) H_AI` has marginal law
`𝒞𝒩(0, κ L_{AI} L_{IE} / (κ + 1)^2)`, yet `colVec (diag(\widetilde{h}_{IE}^*) H_AI)` does NOT
follow the isotropic joint law `𝒞𝒩(0, (κ L_{AI} L_{IE} / (κ + 1)^2) I_{N_t × M})` assumed in
eq. (25) because distinct columns in row `m` share `\widetilde{h}_{IE, m}^*`. -/
theorem erratum_stageTwo_colVec_not_iid_cscg {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {M N_t : ℕ} (hM : 0 < M) (hNt : 2 ≤ N_t)
    {L_AI L_IE κ : ℝ} (hL_AI : 0 < L_AI) (hL_IE : 0 < L_IE) (hκ : 0 < κ)
    {h_nlos : Ω → Fin M → ℂ} (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (ω_I : EuclideanSpace ℝ (Fin 2)) :
    let H_AI := detChannelAI M N_t L_AI κ ω_I
    let v_AE := κ * L_AI * L_IE / (κ + 1) ^ 2
    (∀ (m : Fin M) (n : Fin N_t),
      HasLaw (fun ω (_ : Fin 1) ↦
          (Matrix.diagonal (star (randChannelIJ L_IE κ (h_nlos ω))) * H_AI) m n)
        (properComplexGaussianMeasure 0 (scalarCscgCov v_AE)) P_meas) ∧
    ¬ HasLaw (fun ω ↦
        colVec (Matrix.diagonal (star (randChannelIJ L_IE κ (h_nlos ω))) * H_AI))
      (properComplexGaussianMeasure 0
        ((v_AE : ℂ) • (1 : Matrix (Fin N_t × Fin M) (Fin N_t × Fin M) ℂ))) P_meas := by
  intro H_AI v_AE
  have hκ1 : (0 : ℝ) < κ + 1 := by linarith
  have hv_pos : 0 < v_AE := by dsimp [v_AE]; positivity
  have hH_norm : ∀ (m : Fin M) (n : Fin N_t), ‖H_AI m n‖ = √(κ * L_AI / (κ + 1)) := fun m n ↦ by
    simp [H_AI, detChannelAI_def, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨fun m n ↦ ?_, fun h_iid ↦ ?_⟩
  · have hm := hasLaw_stageTwo_randCascaded_apply hL_IE.le hκ.le hh H_AI m n
    have hvar : L_IE * ‖H_AI m n‖ ^ 2 / (κ + 1) = v_AE := by
      rw [hH_norm m n, Real.sq_sqrt (by positivity)]
      dsimp [v_AE]
      field_simp [hκ1.ne']
    rwa [hvar] at hm
  · let m₀ : Fin M := ⟨0, hM⟩
    let n₀ : Fin N_t := ⟨0, by omega⟩
    let n₁ : Fin N_t := ⟨1, by omega⟩
    have hne : (n₀, m₀) ≠ (n₁, m₀) := fun h ↦ by
      have := congrArg Prod.fst h
      simp [n₀, n₁] at this
    let Z : Ω → Fin N_t × Fin M → ℂ := fun ω ↦
      colVec (Matrix.diagonal (star (randChannelIJ L_IE κ (h_nlos ω))) * H_AI)
    let μ0 : Fin N_t × Fin M → ℂ := 0
    let C_iid : Matrix (Fin N_t × Fin M) (Fin N_t × Fin M) ℂ := (v_AE : ℂ) • 1
    have hC_psd : C_iid.PosSemidef := by
      simpa [C_iid] using
        (Matrix.PosSemidef.one (n := Fin N_t × Fin M) (R := ℂ)).smul hv_pos.le
    have hint_zero : ∫ ω, Z ω (n₀, m₀) * star (Z ω (n₁, m₀)) ∂P_meas = 0 := by
      have hmap : ∫ ω, (Z ω (n₀, m₀) - μ0 (n₀, m₀)) * star (Z ω (n₁, m₀) - μ0 (n₁, m₀)) ∂P_meas =
          ∫ z, (z (n₀, m₀) - μ0 (n₀, m₀)) * star (z (n₁, m₀) - μ0 (n₁, m₀))
            ∂properComplexGaussianMeasure μ0 C_iid := by
        have hcont : Continuous (fun z : Fin N_t × Fin M → ℂ ↦
            (z (n₀, m₀) - μ0 (n₀, m₀)) * star (z (n₁, m₀) - μ0 (n₁, m₀))) := by fun_prop
        rw [← (show HasLaw Z (properComplexGaussianMeasure μ0 C_iid) P_meas from h_iid).map_eq,
          integral_map h_iid.aemeasurable hcont.aestronglyMeasurable]
      rw [integral_mul_conj_sub_properComplexGaussianMeasure μ0 hC_psd (n₀, m₀) (n₁, m₀)] at hmap
      have hC0 : C_iid (n₀, m₀) (n₁, m₀) = 0 := by
        simp [C_iid, hne]
      rw [hC0] at hmap
      simpa [μ0] using hmap
    let K : ℂ := ((L_IE / (κ + 1) : ℝ) : ℂ) * (H_AI m₀ n₀ * star (H_AI m₀ n₁))
    have hZ_prod : ∀ ω, Z ω (n₀, m₀) * star (Z ω (n₁, m₀)) =
        (‖h_nlos ω m₀ - (0 : Fin M → ℂ) m₀‖ ^ 2) • K := fun ω ↦ by
      have hentry : ∀ n : Fin N_t, Z ω (n, m₀) =
          (√(L_IE / (κ + 1)) : ℂ) * star (h_nlos ω m₀) * H_AI m₀ n := fun n ↦ by
        simp [Z, colVec_apply, randChannelIJ_def, Matrix.mul_apply, Matrix.diagonal_apply]
        ring
      have hsq : (√(L_IE / (κ + 1)) : ℂ) * (√(L_IE / (κ + 1)) : ℂ) =
          ((L_IE / (κ + 1) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hmod : starRingEnd ℂ (h_nlos ω m₀) * h_nlos ω m₀ =
          ((‖h_nlos ω m₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']; norm_cast
      rw [hentry n₀, hentry n₁, Pi.zero_apply, sub_zero, Complex.real_smul]
      dsimp only [K]
      simp only [star_mul', RCLike.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
      linear_combination
        (starRingEnd ℂ (h_nlos ω m₀) * h_nlos ω m₀ *
          (H_AI m₀ n₀ * starRingEnd ℂ (H_AI m₀ n₁))) * hsq +
        (((L_IE / (κ + 1) : ℝ) : ℂ) * (H_AI m₀ n₀ * starRingEnd ℂ (H_AI m₀ n₁))) * hmod
    have hmean1 : ∫ ω, ‖h_nlos ω m₀ - (0 : Fin M → ℂ) m₀‖ ^ 2 ∂P_meas = 1 := by
      have hcont : Continuous (fun z : Fin M → ℂ ↦ ‖z m₀ - (0 : Fin M → ℂ) m₀‖ ^ 2) := by
        fun_prop
      have hmap : ∫ ω, ‖h_nlos ω m₀ - (0 : Fin M → ℂ) m₀‖ ^ 2 ∂P_meas =
          ∫ z, ‖z m₀ - (0 : Fin M → ℂ) m₀‖ ^ 2
            ∂properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ) := by
        rw [← hh.map_eq, integral_map hh.aemeasurable hcont.aestronglyMeasurable]
      rw [hmap, integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 Matrix.PosSemidef.one m₀]
      simp
    have hint_K : ∫ ω, Z ω (n₀, m₀) * star (Z ω (n₁, m₀)) ∂P_meas = K := by
      simp_rw [hZ_prod]
      rw [integral_smul_const, hmean1, one_smul]
    have hK_zero : K = 0 := hint_K.symm.trans hint_zero
    have hK_norm : ‖K‖ = v_AE := by
      have hstar_norm : ‖star (H_AI m₀ n₁)‖ = √(κ * L_AI / (κ + 1)) := by
        rw [norm_star, hH_norm m₀ n₁]
      dsimp only [K, v_AE]
      rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hL_IE.le hκ1.le), hH_norm m₀ n₀, hstar_norm,
        Real.mul_self_sqrt (by positivity)]
      field_simp [hκ1.ne']
    rw [hK_zero, norm_zero] at hK_norm
    linarith

/-- Physical Stage-2 `M × M` Hermitian quadratic matrix
`C_{AE}^{(2)} = (L_{IE} / (κ + 1)) • (diag(ϕ^*) H_{AI} F H_{AI}^H diag(ϕ))` for the exact
post-deployment channel uncertainty `h_{IE}^{NLoS} ~ 𝒞𝒩(0, I_M)` in eq. (4). -/
noncomputable def stageTwoQuadMatrix {M N_t : ℕ} (L_IE κ : ℝ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((L_IE / (κ + 1) : ℝ) : ℂ) •
    (Matrix.diagonal (star ϕ) * H_AI * F * H_AIᴴ * Matrix.diagonal ϕ)

/-- Definitional unfolding of `stageTwoQuadMatrix`. -/
theorem stageTwoQuadMatrix_def {M N_t : ℕ} (L_IE κ : ℝ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) :
    stageTwoQuadMatrix L_IE κ H_AI F ϕ =
      ((L_IE / (κ + 1) : ℝ) : ℂ) •
        (Matrix.diagonal (star ϕ) * H_AI * F * H_AIᴴ * Matrix.diagonal ϕ) := rfl

/-- `stageTwoQuadMatrix L_IE κ H_AI F ϕ` is Hermitian whenever `F` is Hermitian. -/
theorem isHermitian_stageTwoQuadMatrix {M N_t : ℕ} (L_IE κ : ℝ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian) (ϕ : Fin M → ℂ) :
    (stageTwoQuadMatrix L_IE κ H_AI F ϕ).IsHermitian := by
  ext m₁ m₂
  simp only [stageTwoQuadMatrix_def, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.diagonal_apply, Pi.star_apply, smul_eq_mul, ite_mul, mul_ite,
    zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    RCLike.star_def, map_mul, map_sum, starRingEnd_self_apply, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
  have hF_entry : starRingEnd ℂ (F n₂ n₁) = F n₁ n₂ := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hF n₁) n₂
  rw [hF_entry]
  ring

private lemma posSemidef_mul_conjTranspose_self {M N_t : ℕ}
    (B : Matrix (Fin M) (Fin N_t) ℂ) {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) :
    (B * F * Bᴴ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hF.isHermitian.eq, Matrix.mul_assoc]
  · have hquad : star x ⬝ᵥ ((B * F * Bᴴ) *ᵥ x) = star (Bᴴ *ᵥ x) ⬝ᵥ (F *ᵥ (Bᴴ *ᵥ x)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hv : star x ᵥ* B = star (Bᴴ *ᵥ x) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hv]
    rw [hquad]
    exact hF.dotProduct_mulVec_nonneg _

/-- `stageTwoQuadMatrix L_IE κ H_AI F ϕ` is positive semidefinite for `L_IE ≥ 0`, `κ ≥ 0`, and
`F ⪰ 0`. -/
theorem posSemidef_stageTwoQuadMatrix {M N_t : ℕ} {L_IE κ : ℝ}
    (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ)
    (H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) (ϕ : Fin M → ℂ) :
    (stageTwoQuadMatrix L_IE κ H_AI F ϕ).PosSemidef := by
  let B : Matrix (Fin M) (Fin N_t) ℂ := Matrix.diagonal (star ϕ) * H_AI
  have hrew : stageTwoQuadMatrix L_IE κ H_AI F ϕ =
      ((L_IE / (κ + 1) : ℝ) : ℂ) • (B * F * Bᴴ) := by
    dsimp only [B]
    rw [stageTwoQuadMatrix_def, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, star_star]
    simp only [Matrix.mul_assoc]
  rw [hrew]
  have hκ1 : 0 < κ + 1 := by linarith
  have hc : (0 : ℂ) ≤ ((L_IE / (κ + 1) : ℝ) : ℂ) :=
    Complex.nonneg_iff.mpr ⟨div_nonneg hL_IE hκ1.le, rfl⟩
  exact (posSemidef_mul_conjTranspose_self B hF).smul hc

/-- Physical Stage-2 linear coefficient vector
`c_{AE}^{(2)} = √(L_{IE} / (κ + 1)) • (diag(ϕ^*) H_{AI} F (\overline{G}_{AE}^H ϕ))` on `Fin M`. -/
noncomputable def stageTwoLinVector {M N_t : ℕ} (L_IE κ : ℝ)
    (H_AI G_bar_AE : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) : Fin M → ℂ :=
  ((√(L_IE / (κ + 1)) : ℝ) : ℂ) •
    ((Matrix.diagonal (star ϕ) * H_AI * F) *ᵥ (G_bar_AEᴴ *ᵥ ϕ))

/-- Definitional unfolding of `stageTwoLinVector`. -/
theorem stageTwoLinVector_def {M N_t : ℕ} (L_IE κ : ℝ)
    (H_AI G_bar_AE : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) :
    stageTwoLinVector L_IE κ H_AI G_bar_AE F ϕ =
      ((√(L_IE / (κ + 1)) : ℝ) : ℂ) •
        ((Matrix.diagonal (star ϕ) * H_AI * F) *ᵥ (G_bar_AEᴴ *ᵥ ϕ)) := rfl

/-- **Physical Stage-2 Quadratic-Plus-Linear Equivalence (`\eqref{EveError}` & `\eqref{trans}`)**:
under the exact post-deployment channel `G_{AE} = cascadedChannel (ricianChannelIJ L_IE κ h_nlos
ω_I ω_E) H_AI` with `σ² > 0` and `L_{IE}, κ ≥ 0`, `R ≤ secrecyRate σ² G_{AB} G_{AE} ϕ f` holds iff
`Re (h_nlos^H C_{AE}^{(2)} h_nlos + 2 h_nlos^H c_{AE}^{(2)}) ≤ c₁`. -/
theorem secrecyRate_ge_iff_stageTwo_bti_quad {M N_t : ℕ} {σ_sq R L_IE κ : ℝ}
    (hσ : 0 < σ_sq) (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ)
    (G_AB H_AI : Matrix (Fin M) (Fin N_t) ℂ) (h_nlos : Fin M → ℂ)
    (ω_I ω_E : EuclideanSpace ℝ (Fin 2)) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    let G_bar := cascadedChannel (detChannelIJ M L_IE κ ω_I ω_E) H_AI
    R ≤ secrecyRate σ_sq G_AB
        (cascadedChannel (ricianChannelIJ L_IE κ h_nlos ω_I ω_E) H_AI) ϕ f ↔
      (star h_nlos ⬝ᵥ (stageTwoQuadMatrix L_IE κ H_AI (outerSelf f) ϕ *ᵥ h_nlos) +
        2 * (star h_nlos ⬝ᵥ stageTwoLinVector L_IE κ H_AI G_bar (outerSelf f) ϕ)).re ≤
        stageTwoConstTerm σ_sq R G_AB G_bar (outerSelf f) (outerSelf ϕ) := by
  intro G_bar
  rw [secrecyRate_ge_iff_trace hσ]
  set F := outerSelf f
  set Q := outerSelf ϕ
  set G_tilde := cascadedChannel (randChannelIJ L_IE κ h_nlos) H_AI
  have hsplit : cascadedChannel (ricianChannelIJ L_IE κ h_nlos ω_I ω_E) H_AI =
      G_bar + G_tilde := by
    rw [ricianChannelIJ_eq_det_add_rand hL_IE κ]
    ext m n
    simp only [G_bar, G_tilde, cascadedChannel_def, Matrix.add_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, Pi.add_apply, Pi.star_apply, star_add, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsplit]
  have hF : F.IsHermitian := isHermitian_outerSelf f
  have hQ : Q.IsHermitian := isHermitian_outerSelf ϕ
  have hexpand : ((G_bar + G_tilde) * F * (G_bar + G_tilde)ᴴ * Q).trace =
      (G_bar * F * G_barᴴ * Q).trace + (G_tilde * F * G_tildeᴴ * Q).trace +
        (G_bar * F * G_tildeᴴ * Q).trace + (G_tilde * F * G_barᴴ * Q).trace := by
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.trace_add]
    ring
  have hcross_symm : ((G_bar * F * G_tildeᴴ * Q).trace).re =
      ((G_tilde * F * G_barᴴ * Q).trace).re := by
    have hconj : (G_bar * F * G_tildeᴴ * Q).trace = star ((G_tilde * F * G_barᴴ * Q).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
      have hF_entry : starRingEnd ℂ (F n₂ n₁) = F n₁ n₂ := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hF n₁) n₂
      have hQ_entry : starRingEnd ℂ (Q m₁ m₂) = Q m₂ m₁ := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hQ m₂) m₁
      rw [hF_entry, hQ_entry]
      ring
    rw [hconj]; simp [RCLike.star_def]
  have hκ1 : 0 < κ + 1 := by linarith
  have hquad_eq : (G_tilde * F * G_tildeᴴ * Q).trace =
      star h_nlos ⬝ᵥ (stageTwoQuadMatrix L_IE κ H_AI F ϕ *ᵥ h_nlos) := by
    have hsq : (√(L_IE / (κ + 1)) : ℂ) * (√(L_IE / (κ + 1)) : ℂ) =
        ((L_IE / (κ + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hL_IE hκ1.le)]
    simp only [G_tilde, Q, cascadedChannel_def, randChannelIJ_def, outerSelf_def,
      stageTwoQuadMatrix_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.smul_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Pi.smul_apply, smul_eq_mul, ite_mul, mul_ite, zero_mul,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      RCLike.star_def, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦
      Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
    linear_combination
      (starRingEnd ℂ (h_nlos m₁) * starRingEnd ℂ (ϕ m₁) * H_AI m₁ n₁ * F n₁ n₂ *
        starRingEnd ℂ (H_AI m₂ n₂) * ϕ m₂ * h_nlos m₂) * hsq
  have hlin_eq : (G_tilde * F * G_barᴴ * Q).trace =
      star h_nlos ⬝ᵥ stageTwoLinVector L_IE κ H_AI G_bar F ϕ := by
    simp only [G_tilde, Q, cascadedChannel_def, randChannelIJ_def, outerSelf_def,
      stageTwoLinVector_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, Pi.smul_apply, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, RCLike.star_def, map_mul, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
    ring
  rw [hexpand, Complex.add_re, Complex.add_re, Complex.add_re, hcross_symm,
    hquad_eq, hlin_eq, stageTwoConstTerm_def, Complex.add_re, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  constructor <;> intro h <;> linarith

/-- Deterministic Bernstein-Type Inequality-I margin on `Fin M` for the physical Stage-2 channel
`cascadedChannel (ricianChannelIJ L_IE κ (h_nlos ω) ω_I ω_E) H_AI`. -/
noncomputable def stageTwoBtiDeterministicMargin {M N_t : ℕ}
    (σ_sq R L_IE κ p_out : ℝ)
    (G_AB H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_E : EuclideanSpace ℝ (Fin 2))
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian)
    (ϕ : Fin M → ℂ) : ℝ :=
  let G_bar := cascadedChannel (detChannelIJ M L_IE κ ω_I ω_E) H_AI
  let C := stageTwoQuadMatrix L_IE κ H_AI F ϕ
  let hC := isHermitian_stageTwoQuadMatrix L_IE κ H_AI hF ϕ
  let c := stageTwoLinVector L_IE κ H_AI G_bar F ϕ
  let ϱ := -Real.log p_out
  C.trace.re + √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖C m₁ m₂‖ ^ 2) + 2 * ∑ m, ‖c m‖ ^ 2) +
    ϱ * hC.maxEigenvaluePosPart - stageTwoConstTerm σ_sq R G_AB G_bar F (outerSelf ϕ)

/-- **Repaired Physical Stage-2 BTI-I Secrecy-Outage Guarantee (`\eqref{EveError}` & Lemma 1)**:
when `h_nlos ~ 𝒞𝒩(0, I_M)`, `0 < σ²`, `0 ≤ L_{IE}`, `0 ≤ κ`, `0 < p_out ≤ 1`, and
`stageTwoBtiDeterministicMargin ≤ 0`, the physical post-deployment secrecy outage probability
satisfies `Pr{R_s(G_AB, cascadedChannel (ricianChannelIJ L_IE κ (h_nlos ω) ω_I ω_E) H_AI) < R} ≤
p_out`. -/
theorem measureReal_stageTwo_secrecyOutage_le_of_bti {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M N_t : ℕ}
    {σ_sq R L_IE κ p_out : ℝ}
    (hσ : 0 < σ_sq) (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ) (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    {h_nlos : Ω → Fin M → ℂ} (hh : HasLaw h_nlos (properComplexGaussianMeasure 0 1) P_meas)
    (ω_I ω_E : EuclideanSpace ℝ (Fin 2)) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ)
    (hbti : stageTwoBtiDeterministicMargin σ_sq R L_IE κ p_out G_AB H_AI ω_I ω_E
      (isHermitian_outerSelf f) ϕ ≤ 0) :
    P_meas.real {ω | secrecyRate σ_sq G_AB
      (cascadedChannel (ricianChannelIJ L_IE κ (h_nlos ω) ω_I ω_E) H_AI) ϕ f < R} ≤ p_out := by
  let ϱ : ℝ := -Real.log p_out
  have hϱ : 0 ≤ ϱ := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  let G_bar := cascadedChannel (detChannelIJ M L_IE κ ω_I ω_E) H_AI
  let C := stageTwoQuadMatrix L_IE κ H_AI (outerSelf f) ϕ
  let hC := isHermitian_stageTwoQuadMatrix L_IE κ H_AI (isHermitian_outerSelf f) ϕ
  let c := stageTwoLinVector L_IE κ H_AI G_bar (outerSelf f) ϕ
  have htail := hh.measureReal_quadForm_add_two_re_dotProduct_gt_le hC c hϱ
  have hsub : {ω | secrecyRate σ_sq G_AB
      (cascadedChannel (ricianChannelIJ L_IE κ (h_nlos ω) ω_I ω_E) H_AI) ϕ f < R} ⊆
      {ω | C.trace.re + √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖C m₁ m₂‖ ^ 2) + 2 * ∑ m, ‖c m‖ ^ 2) +
        ϱ * hC.maxEigenvaluePosPart <
        (star (h_nlos ω) ⬝ᵥ (C *ᵥ h_nlos ω) + 2 * (star (h_nlos ω) ⬝ᵥ c)).re} := by
    intro ω hω
    change secrecyRate σ_sq G_AB
      (cascadedChannel (ricianChannelIJ L_IE κ (h_nlos ω) ω_I ω_E) H_AI) ϕ f < R at hω
    have hnot : ¬ (star (h_nlos ω) ⬝ᵥ (C *ᵥ h_nlos ω) + 2 * (star (h_nlos ω) ⬝ᵥ c)).re ≤
        stageTwoConstTerm σ_sq R G_AB G_bar (outerSelf f) (outerSelf ϕ) := fun hle ↦ by
      have hge := (secrecyRate_ge_iff_stageTwo_bti_quad hσ hL_IE hκ G_AB H_AI (h_nlos ω)
        ω_I ω_E ϕ f).mpr hle
      linarith
    have hmargin : C.trace.re +
        √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖C m₁ m₂‖ ^ 2) + 2 * ∑ m, ‖c m‖ ^ 2) +
        ϱ * hC.maxEigenvaluePosPart ≤
        stageTwoConstTerm σ_sq R G_AB G_bar (outerSelf f) (outerSelf ϕ) := by
      dsimp only [stageTwoBtiDeterministicMargin] at hbti
      linarith
    exact lt_of_le_of_lt hmargin (lt_of_not_ge hnot)
  have hexp : Real.exp (-ϱ) = p_out := by dsimp [ϱ]; rw [neg_neg, Real.exp_log hp0]
  exact ((measureReal_mono hsub (measure_ne_top P_meas _)).trans htail).trans_eq hexp

end PhysicalStageTwo

end Papers.arxiv_2207_14575
