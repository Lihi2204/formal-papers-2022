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

public import PaperLib.Probability.Concentration.ComplexGaussianQuadratic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2207_14575.LocationOptimization
public import Papers.arxiv_2207_14575.OutageBounds

import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Stage-2 BTI-I Robust Beamforming, Rank-One SDR Recovery, and Minimax Synthesis

This module formalizes Section III.B, Section III.C (`Algorithm Analysis`),
Section IV (`FINAL_VERSION.tex`, lines 688–722, eqs. (35)–(38)), and Appendix F
(`Proof of Proposition 6`) of Jiale Bai, Hui-Ming Wang, and Peng Liu, *Robust IRS-aided Secrecy
Transmission with Location Optimization* (`arXiv:2207.14575v1`):

* Kronecker-product vectorization of the Stage-2 eavesdropper channel uncertainty
  $\mathrm{Tr}(\widetilde{\mathbf{G}}_{AE}\mathbf{F}\widetilde{\mathbf{G}}_{AE}^H\mathbf{Q})
  + 2\,\mathrm{Re}\,\mathrm{Tr}(\overline{\mathbf{G}}_{AE}\mathbf{F}
  \widetilde{\mathbf{G}}_{AE}^H\mathbf{Q}) \le c_1$ (`FINAL_VERSION.tex`, lines 499–525,
  eqs. (22)–(26)).
* Safe deterministic Bernstein-Type Inequality-I (BTI-I) reformulation (`FINAL_VERSION.tex`,
  line 539, eq. (27)) via
  `ProbabilityTheory.HasLaw.measureReal_quadForm_add_two_re_dotProduct_gt_le` from
  `PaperLib.Probability.Concentration.ComplexGaussianQuadratic`, together with its SOC/LMI
  slack-variable epigraph equivalence (eq. (31) and eq. (34)).
* Rank-one beamforming recovery $\widetilde{\mathbf{F}}^* = (\mathbf{F}^* \mathbf{h}_b)
  (\mathbf{F}^* \mathbf{h}_b)^H / (\mathbf{h}_b^H \mathbf{F}^* \mathbf{h}_b)$ from any positive
  semidefinite SDR solution $\mathbf{F}^* \succeq \mathbf{0}$ (Proposition 6, Appendix F), proving
  $\mathrm{rank}(\widetilde{\mathbf{F}}^*) = 1$, $\mathbf{0} \preceq \widetilde{\mathbf{F}}^*
  \preceq \mathbf{F}^*$, $\mathrm{Re}\,\mathrm{Tr}(\widetilde{\mathbf{F}}^*) \le
  \mathrm{Re}\,\mathrm{Tr}(\mathbf{F}^*)$, exact preservation of Bob's signal power,
  non-increasing Eve signal power for every realization, preservation of the secrecy outage
  probability constraint eq. (20b), and monotonicity of the quadratic BTI-I matrix
  terms.
* Monotone convergence of the alternating optimization objective sequence (Section III.C,
  Algorithm 3), the end-to-end worst-case eavesdropper box minimax secrecy rate bound (Section IV,
  eqs. (35)–(38)), and a joint intended-domain non-vacuity witness on the system parameters of
  Table II.

## Main declarations

* `Papers.arxiv_2207_14575.colVec`, `Papers.arxiv_2207_14575.stageTwoConstTerm`,
  `Papers.arxiv_2207_14575.btiQuadMatrix`, `Papers.arxiv_2207_14575.btiLinVector`,
  `Papers.arxiv_2207_14575.secrecyRate_ge_iff_bti_quad`.
* `Papers.arxiv_2207_14575.btiDeterministicMargin`,
  `Papers.arxiv_2207_14575.measureReal_secrecyOutage_le_of_bti`,
  `Papers.arxiv_2207_14575.btiSlackFeasible`,
  `Papers.arxiv_2207_14575.btiDeterministicMargin_le_zero_iff_slack`.
* `Papers.arxiv_2207_14575.rankOneRecoveryVec`,
  `Papers.arxiv_2207_14575.rankOneRecoveryMatrix`,
  `Papers.arxiv_2207_14575.rank_rankOneRecoveryMatrix_eq_one`,
  `Papers.arxiv_2207_14575.sub_rankOneRecoveryMatrix_posSemidef`,
  `Papers.arxiv_2207_14575.re_trace_rankOneRecoveryMatrix_le`,
  `Papers.arxiv_2207_14575.quadForm_hb_rankOneRecoveryMatrix_eq`,
  `Papers.arxiv_2207_14575.re_quadForm_he_rankOneRecoveryMatrix_le`,
  `Papers.arxiv_2207_14575.measureReal_secrecyRate_ge_rankOneRecovery`.
* `Papers.arxiv_2207_14575.ao_objective_monotone_convergent`,
  `Papers.arxiv_2207_14575.minimax_worstCase_eve_secrecyRate_bound`,
  `Papers.arxiv_2207_14575.exists_intended_domain_irs_secrecy_witness`.

## Source correspondence

* `FINAL_VERSION.tex` (`arXiv:2207.14575v1`):
  * Section III.B (`FINAL_VERSION.tex`, lines 499–635, eqs. (22)–(34)):
    `colVec`, `stageTwoConstTerm`, `btiQuadMatrix`, `btiLinVector`,
    `secrecyRate_ge_iff_bti_quad`, `btiDeterministicMargin`,
    `measureReal_secrecyOutage_le_of_bti`, `btiSlackFeasible`,
    `btiDeterministicMargin_le_zero_iff_slack`.
  * Proposition 6 & Appendix F (`FINAL_VERSION.tex`, lines 555–595, 882–896):
    `rankOneRecoveryVec`, `rankOneRecoveryMatrix`, `rank_rankOneRecoveryMatrix_eq_one`,
    `sub_rankOneRecoveryMatrix_posSemidef`, `re_trace_rankOneRecoveryMatrix_le`,
    `quadForm_hb_rankOneRecoveryMatrix_eq`, `re_quadForm_he_rankOneRecoveryMatrix_le`,
    `measureReal_secrecyRate_ge_rankOneRecovery`.
  * Section III.C & Section IV (`Algorithm 3`, `FINAL_VERSION.tex`, lines 688–722, eqs. (35)–(38)):
    `ao_objective_monotone_convergent`, `minimax_worstCase_eve_secrecyRate_bound`,
    `exists_intended_domain_irs_secrecy_witness`.

## Formalization Notes

* Equations (31b) and (34b) (`FINAL_VERSION.tex`, lines 580 and
  633) write the SOC second block as `2 a_{AE}` instead of `√2 a_{AE}` (which matches eq. (27),
  line 539, where the variance term is `‖vec(A_{AE})‖² + 2‖a_{AE}‖²`). Using
  `√2 a_{AE}` yields exact equivalence (`btiDeterministicMargin_le_zero_iff_slack`), while the
  paper's `2 a_{AE}` SOC constraint is strictly stronger and still implies the BTI-I bound
  (`btiSlackConservative_implies_margin_le_zero`).
* Appendix F (`FINAL_VERSION.tex`, lines 888–896) proves that $\widetilde{\mathbf{F}}^*$ preserves
  Bob's SNR, does not increase Eve's SNR or transmit power, and therefore satisfies the exact
  outage probability constraint eq. (20b) (`FINAL_VERSION.tex`, line 477, formalized in
  `measureReal_secrecyRate_ge_rankOneRecovery`), while inferring eq. (27) directly from
  eq. (20b). Although the linear-term norm `‖a_{AE}(\widetilde{\mathbf{F}}^*)‖₂` can
  exceed `‖a_{AE}(\mathbf{F}^*)‖₂` in isolation (`exists_rankOneRecovery_btiLin_increase`), the
  companion module `Papers.arxiv_2207_14575.StageTwoOptimality` proves that the full eq. (27)
  deterministic margin `btiDeterministicMargin` and SDP epigraph `btiSlackFeasible` (with exact
  variance term `2‖a_{AE}‖₂²`) DO satisfy Proposition 6 rank-one exactness
  (`btiDeterministicMargin_rankOneRecovery_le`, `btiSlackFeasible_rankOneRecovery`), whereas the
  printed `4‖a_{AE}‖₂²` SOC variant in eq. (31b) can be violated
  (`erratum_btiSlackConservative_rankOneRecovery`). `Papers.arxiv_2207_14575.StageTwoChannel`
  refutes the i.i.d. `M × N_t` Stage-2 noise assumption of eqs. (23)–(25) and establishes the
  physical `M × M` Stage-2 BTI-I outage guarantee (`measureReal_stageTwo_secrecyOutage_le_of_bti`).
-/

public section

open Complex MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Kronecker Matrix NNReal

namespace Papers.arxiv_2207_14575

/-! ### 1. Kronecker-Product Vectorization of Stage-2 Outage Condition (Eqs. (22)–(26)) -/

section StageTwoVectorization

/-- Column-stacking vectorization `vec(A)` of an `M × N_t` matrix `A`, indexed by `(n, m)` so
that `(Fᵀ ⊗ₖ Q) *ᵥ colVec A = colVec (Q * A * F)`. -/
def colVec {M N_t : ℕ} (A : Matrix (Fin M) (Fin N_t) ℂ) : Fin N_t × Fin M → ℂ :=
  fun p ↦ A p.2 p.1

/-- Definitional unfolding of `colVec`. -/
theorem colVec_def {M N_t : ℕ} (A : Matrix (Fin M) (Fin N_t) ℂ) (p : Fin N_t × Fin M) :
    colVec A p = A p.2 p.1 := by rfl

@[simp]
theorem colVec_apply {M N_t : ℕ} (A : Matrix (Fin M) (Fin N_t) ℂ) (n : Fin N_t) (m : Fin M) :
    colVec A (n, m) = A m n := by rfl

/-- Deterministic right-hand side constant `c₁` in eq. (22):
`2^{-R} (σ² + Re Tr(G_{AB} F G_{AB}^H Q)) - σ² - Re Tr(\overline{G}_{AE} F \overline{G}_{AE}^H Q)`.
-/
noncomputable def stageTwoConstTerm {M N_t : ℕ} (σ_sq R : ℝ)
    (G_AB G_bar_AE : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (2 : ℝ) ^ (-R) * (σ_sq + ((G_AB * F * G_ABᴴ * Q).trace).re) -
    σ_sq - ((G_bar_AE * F * G_bar_AEᴴ * Q).trace).re

/-- Definitional unfolding of `stageTwoConstTerm`. -/
theorem stageTwoConstTerm_def {M N_t : ℕ} (σ_sq R : ℝ)
    (G_AB G_bar_AE : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    stageTwoConstTerm σ_sq R G_AB G_bar_AE F Q =
      (2 : ℝ) ^ (-R) * (σ_sq + ((G_AB * F * G_ABᴴ * Q).trace).re) -
        σ_sq - ((G_bar_AE * F * G_bar_AEᴴ * Q).trace).re := by rfl

/-- Hermitian Kronecker matrix `A_{AE} = δ² (Fᵀ ⊗ₖ Q)` in eq. (23). -/
noncomputable def btiQuadMatrix {M N_t : ℕ} (δ : ℝ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    Matrix (Fin N_t × Fin M) (Fin N_t × Fin M) ℂ :=
  ((δ ^ 2 : ℝ) : ℂ) • (Fᵀ ⊗ₖ Q)

/-- Definitional unfolding of `btiQuadMatrix`. -/
theorem btiQuadMatrix_def {M N_t : ℕ} (δ : ℝ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    btiQuadMatrix δ F Q = ((δ ^ 2 : ℝ) : ℂ) • (Fᵀ ⊗ₖ Q) := by rfl

/-- `btiQuadMatrix δ F Q` is Hermitian whenever `F` and `Q` are Hermitian. -/
theorem isHermitian_btiQuadMatrix {M N_t : ℕ} (δ : ℝ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.IsHermitian) :
    (btiQuadMatrix δ F Q).IsHermitian := by
  ext ⟨n₁, m₁⟩ ⟨n₂, m₂⟩
  simp only [btiQuadMatrix_def, Matrix.conjTranspose_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, Matrix.transpose_apply, smul_eq_mul, RCLike.star_def, star_mul',
    Complex.conj_ofReal]
  have hF_entry : starRingEnd ℂ (F n₁ n₂) = F n₂ n₁ := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hF n₂) n₁
  have hQ_entry : starRingEnd ℂ (Q m₂ m₁) = Q m₁ m₂ := by
    simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hQ m₁) m₂
  rw [hF_entry, hQ_entry]

/-- `btiQuadMatrix δ F Q` is positive semidefinite whenever `F` and `Q` are positive semidefinite.
-/
theorem posSemidef_btiQuadMatrix {M N_t : ℕ} (δ : ℝ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    (btiQuadMatrix δ F Q).PosSemidef := by
  have hFT : Fᵀ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        congrFun (congrFun hF.isHermitian j) i
    · intro x
      have hnonneg := hF.dotProduct_mulVec_nonneg (star x)
      have heq : star x ⬝ᵥ (Fᵀ *ᵥ x) = star (star x) ⬝ᵥ (F *ᵥ star x) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [heq]
      exact hnonneg
  have hδ : (0 : ℂ) ≤ ((δ ^ 2 : ℝ) : ℂ) := Complex.nonneg_iff.mpr ⟨sq_nonneg δ, rfl⟩
  simpa [btiQuadMatrix_def] using (hFT.kronecker hQ).smul hδ

/-- Linear coefficient vector `a_{AE} = δ (Fᵀ ⊗ₖ Q) vec(\overline{G}_{AE})` in eq. (24). -/
noncomputable def btiLinVector {M N_t : ℕ} (δ : ℝ)
    (G_bar_AE : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    Fin N_t × Fin M → ℂ :=
  ((δ : ℂ) • (Fᵀ ⊗ₖ Q)) *ᵥ colVec G_bar_AE

/-- Definitional unfolding of `btiLinVector`. -/
theorem btiLinVector_def {M N_t : ℕ} (δ : ℝ)
    (G_bar_AE : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    btiLinVector δ G_bar_AE F Q = ((δ : ℂ) • (Fᵀ ⊗ₖ Q)) *ᵥ colVec G_bar_AE := by rfl

/-- Kronecker trace identity: `Tr(A * F * Bᴴ * Q) = vec(B)ᴴ * (Fᵀ ⊗ₖ Q) * vec(A)`. -/
private lemma trace_mul_conjTranspose_mul_eq_kronecker {M N_t : ℕ}
    (A B : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    (A * F * Bᴴ * Q).trace =
      star (colVec B) ⬝ᵥ ((Fᵀ ⊗ₖ Q) *ᵥ colVec A) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.mulVec, Matrix.kronecker_apply, Matrix.transpose_apply, colVec_apply,
    Pi.star_apply, RCLike.star_def, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∀ f : Fin M → Fin M → Fin N_t → Fin N_t → ℂ,
      (∑ m₁, ∑ m₂, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁) = ∑ n₂, ∑ m₂, ∑ n₁, ∑ m₁, f m₁ m₂ n₂ n₁ := by
    intro f
    calc (∑ m₁, ∑ m₂, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁)
        = ∑ m₂, ∑ m₁, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁ := Finset.sum_comm
      _ = ∑ m₂, ∑ n₂, ∑ m₁, ∑ n₁, f m₁ m₂ n₂ n₁ := by
            congr 1; ext m₂; exact Finset.sum_comm
      _ = ∑ n₂, ∑ m₂, ∑ m₁, ∑ n₁, f m₁ m₂ n₂ n₁ := Finset.sum_comm
      _ = ∑ n₂, ∑ m₂, ∑ n₁, ∑ m₁, f m₁ m₂ n₂ n₁ := by
            congr 1; ext n₂; congr 1; ext m₂; exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun (n₂ : Fin N_t) _ ↦
    Finset.sum_congr rfl fun (m₂ : Fin M) _ ↦
      Finset.sum_congr rfl fun (n₁ : Fin N_t) _ ↦
        Finset.sum_congr rfl fun (m₁ : Fin M) _ ↦ ?_
  ring

/-- Quadratic form identity (eq. (23)):
`Re Tr((δ U) F (δ U)ᴴ Q) = Re (uᴴ A_{AE} u)` where `u = vec(U)`. -/
theorem re_trace_quad_eq_quadForm {M N_t : ℕ} (δ : ℝ)
    (U : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    (((δ : ℂ) • U * F * ((δ : ℂ) • U)ᴴ * Q).trace).re =
      (star (colVec U) ⬝ᵥ (btiQuadMatrix δ F Q *ᵥ colVec U)).re := by
  congr 1
  have htr : (((δ : ℂ) • U * F * ((δ : ℂ) • U)ᴴ * Q).trace) =
      ((δ ^ 2 : ℝ) : ℂ) * (U * F * Uᴴ * Q).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, RCLike.star_def, map_mul, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun (m₁ : Fin M) _ ↦ Finset.sum_congr rfl fun (m₂ : Fin M) _ ↦
      Finset.sum_congr rfl fun (n₂ : Fin N_t) _ ↦ Finset.sum_congr rfl fun (n₁ : Fin N_t) _ ↦ ?_
    push_cast
    ring
  rw [htr, trace_mul_conjTranspose_mul_eq_kronecker, btiQuadMatrix_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Linear cross-term identity (eq. (24)):
`Re Tr(\overline{G} F (δ U)ᴴ Q) = Re (uᴴ a_{AE})`. -/
theorem re_trace_cross_eq_dotProduct {M N_t : ℕ} (δ : ℝ)
    (G_bar U : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    ((G_bar * F * ((δ : ℂ) • U)ᴴ * Q).trace).re =
      (star (colVec U) ⬝ᵥ btiLinVector δ G_bar F Q).re := by
  congr 1
  have htr1 : ((G_bar * F * ((δ : ℂ) • U)ᴴ * Q).trace) =
      (δ : ℂ) * (G_bar * F * Uᴴ * Q).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, smul_eq_mul, RCLike.star_def, map_mul, Complex.conj_ofReal,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun (m₁ : Fin M) _ ↦ Finset.sum_congr rfl fun (m₂ : Fin M) _ ↦
      Finset.sum_congr rfl fun (n₂ : Fin N_t) _ ↦ Finset.sum_congr rfl fun (n₁ : Fin N_t) _ ↦ ?_
    ring
  rw [htr1, trace_mul_conjTranspose_mul_eq_kronecker, btiLinVector_def,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Exact Quadratic-Plus-Linear Equivalence (Eqs. (22)–(25))**:
for `G_{AE} = \overline{G}_{AE} + δ U` and `σ² > 0`,
`R ≤ secrecyRate σ² G_{AB} G_{AE} ϕ f ↔ Re (uᴴ A_{AE} u + 2 uᴴ a_{AE}) ≤ c₁`. -/
theorem secrecyRate_ge_iff_bti_quad {M N_t : ℕ} {σ_sq R δ : ℝ} (hσ : 0 < σ_sq)
    (G_AB G_bar U : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ) :
    R ≤ secrecyRate σ_sq G_AB (G_bar + (δ : ℂ) • U) ϕ f ↔
      (star (colVec U) ⬝ᵥ (btiQuadMatrix δ (outerSelf f) (outerSelf ϕ) *ᵥ colVec U) +
        2 * (star (colVec U) ⬝ᵥ btiLinVector δ G_bar (outerSelf f) (outerSelf ϕ))).re ≤
        stageTwoConstTerm σ_sq R G_AB G_bar (outerSelf f) (outerSelf ϕ) := by
  rw [secrecyRate_ge_iff_trace hσ]
  set F := outerSelf f
  set Q := outerSelf ϕ
  have hF : F.IsHermitian := isHermitian_outerSelf f
  have hQ : Q.IsHermitian := isHermitian_outerSelf ϕ
  have hexpand : ((G_bar + (δ : ℂ) • U) * F * (G_bar + (δ : ℂ) • U)ᴴ * Q).trace =
      (G_bar * F * G_barᴴ * Q).trace + (((δ : ℂ) • U) * F * ((δ : ℂ) • U)ᴴ * Q).trace +
        (G_bar * F * ((δ : ℂ) • U)ᴴ * Q).trace + (((δ : ℂ) • U) * F * G_barᴴ * Q).trace := by
    rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
      Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul]
    simp only [Matrix.trace_add]
    ring
  have hcross_symm : ((((δ : ℂ) • U) * F * G_barᴴ * Q).trace).re =
      ((G_bar * F * ((δ : ℂ) • U)ᴴ * Q).trace).re := by
    have hconj : (((δ : ℂ) • U) * F * G_barᴴ * Q).trace =
        star ((G_bar * F * ((δ : ℂ) • U)ᴴ * Q).trace) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (m₂ : Fin M) _ ↦
        Finset.sum_congr rfl fun (m₁ : Fin M) _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun (n₁ : Fin N_t) _ ↦
        Finset.sum_congr rfl fun (n₂ : Fin N_t) _ ↦ ?_
      have hF_entry : starRingEnd ℂ (F n₂ n₁) = F n₁ n₂ := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hF n₁) n₂
      have hQ_entry : starRingEnd ℂ (Q m₁ m₂) = Q m₂ m₁ := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hQ m₂) m₁
      rw [hF_entry, hQ_entry]
      ring
    rw [hconj]
    simp [RCLike.star_def]
  rw [hexpand, Complex.add_re, Complex.add_re, Complex.add_re, hcross_symm,
    re_trace_quad_eq_quadForm, re_trace_cross_eq_dotProduct,
    stageTwoConstTerm_def, Complex.add_re, Complex.mul_re]
  simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  constructor <;> intro h <;> linarith

end StageTwoVectorization

/-! ### 2. BTI-I Safe Outage Guarantee and SOC/LMI Slack Equivalence (Eqs. (26)–(34)) -/

section BtiOutageGuarantee

/-- Deterministic Bernstein-Type Inequality-I left-hand margin in eq. (27):
`Re Tr(A_{AE}) + √(2 ϱ) √(‖A_{AE}‖_F² + 2‖a_{AE}‖₂²) + ϱ λ⁺(A_{AE}) - c₁` with `ϱ = -log p_out`. -/
@[expose] noncomputable def btiDeterministicMargin {M N_t : ℕ} (σ_sq R δ p_out : ℝ)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.IsHermitian) : ℝ :=
  let A := btiQuadMatrix δ F Q
  let hA := isHermitian_btiQuadMatrix δ hF hQ
  let a := btiLinVector δ G_bar F Q
  let ϱ := -Real.log p_out
  A.trace.re + √(2 * ϱ) * √((∑ p, ∑ q, ‖A p q‖ ^ 2) + 2 * ∑ p, ‖a p‖ ^ 2) +
    ϱ * hA.maxEigenvaluePosPart - stageTwoConstTerm σ_sq R G_AB G_bar F Q

/-- **Safe BTI-I Secrecy Outage Probability Theorem (Lemma 1 & Eq. (27))**:
when `u ~ 𝒞𝒩(0, I_{N_t × M})`, `0 < p_out ≤ 1`, and `btiDeterministicMargin ≤ 0`, the secrecy
outage probability satisfies `P{R_s < R} ≤ p_out`. -/
theorem measureReal_secrecyOutage_le_of_bti {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M N_t : ℕ}
    {σ_sq R δ p_out : ℝ} (hσ : 0 < σ_sq) (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ)
    {u : Ω → (Fin N_t × Fin M) → ℂ}
    (hu : HasLaw u (properComplexGaussianMeasure 0 1) P_meas)
    (ϕ : Fin M → ℂ) (f : Fin N_t → ℂ)
    (hbti : btiDeterministicMargin σ_sq R δ p_out G_AB G_bar
      (isHermitian_outerSelf f) (isHermitian_outerSelf ϕ) ≤ 0) :
    P_meas.real {ω | secrecyRate σ_sq G_AB
      (G_bar + (δ : ℂ) • Matrix.of fun m n ↦ u ω (n, m)) ϕ f < R} ≤ p_out := by
  let ϱ : ℝ := -Real.log p_out
  have hϱ : 0 ≤ ϱ := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  let A := btiQuadMatrix δ (outerSelf f) (outerSelf ϕ)
  let hA := isHermitian_btiQuadMatrix δ (isHermitian_outerSelf f) (isHermitian_outerSelf ϕ)
  let a := btiLinVector δ G_bar (outerSelf f) (outerSelf ϕ)
  have htail := hu.measureReal_quadForm_add_two_re_dotProduct_gt_le hA a hϱ
  have hsub : {ω | secrecyRate σ_sq G_AB
      (G_bar + (δ : ℂ) • Matrix.of fun m n ↦ u ω (n, m)) ϕ f < R} ⊆
      {ω | A.trace.re + √(2 * ϱ) * √((∑ p, ∑ q, ‖A p q‖ ^ 2) + 2 * ∑ p, ‖a p‖ ^ 2) +
        ϱ * hA.maxEigenvaluePosPart <
        (star (u ω) ⬝ᵥ (A *ᵥ u ω) + 2 * (star (u ω) ⬝ᵥ a)).re} := by
    intro ω hω
    change secrecyRate σ_sq G_AB
      (G_bar + (δ : ℂ) • Matrix.of fun m n ↦ u ω (n, m)) ϕ f < R at hω
    have hnot : ¬ (star (u ω) ⬝ᵥ (A *ᵥ u ω) + 2 * (star (u ω) ⬝ᵥ a)).re ≤
        stageTwoConstTerm σ_sq R G_AB G_bar (outerSelf f) (outerSelf ϕ) := by
      intro hle
      have hcol : colVec (Matrix.of fun m n ↦ u ω (n, m)) = u ω := by
        ext ⟨n, m⟩; rfl
      rw [← hcol] at hle
      have hge := (secrecyRate_ge_iff_bti_quad hσ G_AB G_bar
        (Matrix.of fun m n ↦ u ω (n, m)) ϕ f).mpr hle
      linarith
    have hgt := lt_of_not_ge hnot
    have hmargin : A.trace.re + √(2 * ϱ) * √((∑ p, ∑ q, ‖A p q‖ ^ 2) + 2 * ∑ p, ‖a p‖ ^ 2) +
        ϱ * hA.maxEigenvaluePosPart ≤
        stageTwoConstTerm σ_sq R G_AB G_bar (outerSelf f) (outerSelf ϕ) := by
      dsimp only [btiDeterministicMargin] at hbti
      linarith
    exact lt_of_le_of_lt hmargin hgt
  have hexp : Real.exp (-ϱ) = p_out := by
    dsimp [ϱ]
    rw [neg_neg, Real.exp_log hp0]
  exact ((measureReal_mono hsub (measure_ne_top P_meas _)).trans htail).trans_eq hexp

/-- Slack-variable SOC + LMI feasibility predicate for eqs. (31) and (34) with exact variance
coefficient `2` on `‖a_{AE}‖₂²`. -/
@[expose] def btiSlackFeasible {M N_t : ℕ} (σ_sq R δ p_out : ℝ)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ)
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ)
    (ζ υ : ℝ) : Prop :=
  let A := btiQuadMatrix δ F Q
  let a := btiLinVector δ G_bar F Q
  let ϱ := -Real.log p_out
  0 ≤ υ ∧
    ((υ : ℂ) • (1 : Matrix (Fin N_t × Fin M) (Fin N_t × Fin M) ℂ) - A).PosSemidef ∧
    √((∑ p, ∑ q, ‖A p q‖ ^ 2) + 2 * ∑ p, ‖a p‖ ^ 2) ≤ ζ ∧
    A.trace.re + √(2 * ϱ) * ζ + ϱ * υ - stageTwoConstTerm σ_sq R G_AB G_bar F Q ≤ 0

/-- Equivalence between `υ I - A ⪰ 0` (with `0 ≤ υ`) and `λ⁺(A) ≤ υ` for Hermitian `A`. -/
private lemma maxEigenvaluePosPart_le_iff_sub_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) {υ : ℝ} :
    hA.maxEigenvaluePosPart ≤ υ ↔
      0 ≤ υ ∧ ((υ : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_left : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec := hA.spectral_theorem
  constructor
  · intro hle
    have hυ0 : 0 ≤ υ := hA.maxEigenvaluePosPart_nonneg.trans hle
    refine ⟨hυ0, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, star_sub, RCLike.star_def, mul_ite, mul_one, mul_zero]
      have hA_ij : starRingEnd ℂ (A j i) = A i j := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hA i) j
      rw [hA_ij]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro x
      let z : ι → ℂ := Uᴴ *ᵥ x
      have hx : x = U *ᵥ z := by
        dsimp [z]; rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
      have hquad : star x ⬝ᵥ (((υ : ℂ) • 1 - A) *ᵥ x) =
          ∑ k : ι, ((υ - hA.eigenvalues k : ℝ) : ℂ) * ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
        conv_lhs => rw [hx]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        have h1 : star (U *ᵥ z) ⬝ᵥ (U *ᵥ z) = star z ⬝ᵥ z := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_left,
            Matrix.one_mulVec]
        have h2 : star (U *ᵥ z) ⬝ᵥ (A *ᵥ (U *ᵥ z)) =
            star z ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ z) := by
          have hdiag : Uᴴ * A * U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
              hA.conjStarAlgAut_star_eigenvectorUnitary
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hdiag]
        rw [h1, h2]
        simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
          RCLike.ofReal_eq_complex_ofReal, Pi.star_apply, RCLike.star_def, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hzk : starRingEnd ℂ (z k) * z k = ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.conj_mul']; norm_cast
        calc (υ : ℂ) * (starRingEnd ℂ (z k) * z k) -
              starRingEnd ℂ (z k) * ((hA.eigenvalues k : ℂ) * z k)
            = ((υ : ℂ) - (hA.eigenvalues k : ℂ)) * (starRingEnd ℂ (z k) * z k) := by ring
          _ = ((υ - hA.eigenvalues k : ℝ) : ℂ) * ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
              rw [hzk]; push_cast; ring
      rw [hquad]
      have hre_nonneg : 0 ≤ ∑ k : ι, (υ - hA.eigenvalues k) * ‖z k‖ ^ 2 := by
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
        linarith [hA.eigenvalues_le_maxEigenvaluePosPart k]
      have him_zero :
          (∑ k : ι, ((υ - hA.eigenvalues k : ℝ) : ℂ) * ((‖z k‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
        simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          zero_mul, add_zero, Finset.sum_const_zero]
      rw [Complex.nonneg_iff]
      refine ⟨?_, him_zero.symm⟩
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        sub_zero]
      exact hre_nonneg
  · rintro ⟨hυ0, hpsd⟩
    rw [Matrix.IsHermitian.maxEigenvaluePosPart_def]
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => simpa using hυ0
    | insert k s hk ih =>
      rw [Finset.fold_insert hk]
      refine max_le (max_le ?_ hυ0) ih
      let v : ι → ℂ := U *ᵥ Pi.single k 1
      have hv_nonneg := hpsd.dotProduct_mulVec_nonneg v
      have hquad : star v ⬝ᵥ (((υ : ℂ) • 1 - A) *ᵥ v) = ((υ - hA.eigenvalues k : ℝ) : ℂ) := by
        dsimp [v]
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul]
        have h1 : star (U *ᵥ Pi.single k 1) ⬝ᵥ (U *ᵥ Pi.single k 1) = 1 := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_left,
            Matrix.one_mulVec]
          simp
        have h2 : star (U *ᵥ Pi.single k 1) ⬝ᵥ (A *ᵥ (U *ᵥ Pi.single k 1)) =
            (hA.eigenvalues k : ℂ) := by
          have hdiag : Uᴴ * A * U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
            simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
              hA.conjStarAlgAut_star_eigenvectorUnitary
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, hdiag]
          simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
            RCLike.ofReal_eq_complex_ofReal, Pi.star_apply]
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            simp [Pi.single_eq_of_ne hjk]
          · intro hk_mem
            exact False.elim (hk_mem (Finset.mem_univ k))
        rw [h1, h2]
        simp only [Complex.real_smul, mul_one, Complex.ofReal_sub]
      rw [hquad, Complex.nonneg_iff, Complex.ofReal_re] at hv_nonneg
      linarith [hv_nonneg.1]

/-- **Exact Slack-Variable Epigraph Equivalence (Eqs. (27), (31), (34))**:
for Hermitian `F, Q` and `0 < p_out ≤ 1`, `btiDeterministicMargin ≤ 0` holds iff there exist slack
variables `ζ, υ` satisfying `btiSlackFeasible`. -/
theorem btiDeterministicMargin_le_zero_iff_slack {M N_t : ℕ} {σ_sq R δ p_out : ℝ}
    (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.IsHermitian) :
    btiDeterministicMargin σ_sq R δ p_out G_AB G_bar hF hQ ≤ 0 ↔
      ∃ ζ υ : ℝ, btiSlackFeasible σ_sq R δ p_out G_AB G_bar F Q ζ υ := by
  let A := btiQuadMatrix δ F Q
  let hA := isHermitian_btiQuadMatrix δ hF hQ
  let a := btiLinVector δ G_bar F Q
  let ϱ := -Real.log p_out
  have hϱ : 0 ≤ ϱ := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  constructor
  · intro hle
    refine ⟨√((∑ p, ∑ q, ‖A p q‖ ^ 2) + 2 * ∑ p, ‖a p‖ ^ 2), hA.maxEigenvaluePosPart, ?_⟩
    obtain ⟨hυ0, hpsd⟩ := (maxEigenvaluePosPart_le_iff_sub_posSemidef hA).mp le_rfl
    exact ⟨hυ0, hpsd, le_rfl, hle⟩
  · rintro ⟨ζ, υ, hυ0, hpsd, hζ, hlin⟩
    have hυ : hA.maxEigenvaluePosPart ≤ υ :=
      (maxEigenvaluePosPart_le_iff_sub_posSemidef hA).mpr ⟨hυ0, hpsd⟩
    dsimp only [btiDeterministicMargin]
    have h1 : √(2 * ϱ) * √((∑ p, ∑ q, ‖A p q‖ ^ 2) + 2 * ∑ p, ‖a p‖ ^ 2) ≤
        √(2 * ϱ) * ζ := mul_le_mul_of_nonneg_left hζ (Real.sqrt_nonneg _)
    have h2 : ϱ * hA.maxEigenvaluePosPart ≤ ϱ * υ := mul_le_mul_of_nonneg_left hυ hϱ
    linarith

/-- Conservative implication from the paper's eqs. (31b)/(34b) variant with `4 ‖a_{AE}‖₂²`:
any `(ζ, υ)` satisfying the `2 a_{AE}` SOC constraint also satisfies `btiDeterministicMargin ≤ 0`.
-/
theorem btiSlackConservative_implies_margin_le_zero {M N_t : ℕ} {σ_sq R δ p_out : ℝ}
    (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.IsHermitian)
    {ζ υ : ℝ} (hυ0 : 0 ≤ υ)
    (hpsd : ((υ : ℂ) • (1 : Matrix (Fin N_t × Fin M) (Fin N_t × Fin M) ℂ) -
      btiQuadMatrix δ F Q).PosSemidef)
    (hζ : √((∑ p, ∑ q, ‖btiQuadMatrix δ F Q p q‖ ^ 2) +
      4 * ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2) ≤ ζ)
    (hlin : (btiQuadMatrix δ F Q).trace.re + √(2 * (-Real.log p_out)) * ζ +
      (-Real.log p_out) * υ - stageTwoConstTerm σ_sq R G_AB G_bar F Q ≤ 0) :
    btiDeterministicMargin σ_sq R δ p_out G_AB G_bar hF hQ ≤ 0 := by
  refine (btiDeterministicMargin_le_zero_iff_slack hp0 hp1 G_AB G_bar hF hQ).mpr
    ⟨ζ, υ, hυ0, hpsd, ?_, hlin⟩
  refine le_trans ?_ hζ
  refine Real.sqrt_le_sqrt ?_
  have ha_nonneg : 0 ≤ ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end BtiOutageGuarantee

/-! ### 3. Rank-One Beamforming Recovery from SDR (Proposition 6, Appendix F) -/

section RankOneRecovery

/-- Rank-one recovered beamforming vector
`\widetilde{f}^* = (h_b^H F^* h_b)^{-1/2} F^* h_b` in Appendix F. -/
@[expose] noncomputable def rankOneRecoveryVec {N_t : ℕ}
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (h_b : Fin N_t → ℂ) : Fin N_t → ℂ :=
  ((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ) • (F *ᵥ h_b)

/-- Rank-one recovered covariance matrix `\widetilde{F}^* = \widetilde{f}^* \widetilde{f}^{*H}`
in Appendix F. -/
@[expose] noncomputable def rankOneRecoveryMatrix {N_t : ℕ}
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (h_b : Fin N_t → ℂ) : Matrix (Fin N_t) (Fin N_t) ℂ :=
  outerSelf (rankOneRecoveryVec F h_b)

/-- Definitional unfolding of `rankOneRecoveryMatrix`. -/
theorem rankOneRecoveryMatrix_def {N_t : ℕ}
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (h_b : Fin N_t → ℂ) :
    rankOneRecoveryMatrix F h_b = outerSelf (rankOneRecoveryVec F h_b) := by rfl

/-- `rankOneRecoveryMatrix F h_b` is positive semidefinite. -/
theorem posSemidef_rankOneRecoveryMatrix {N_t : ℕ}
    (F : Matrix (Fin N_t) (Fin N_t) ℂ) (h_b : Fin N_t → ℂ) :
    (rankOneRecoveryMatrix F h_b).PosSemidef :=
  posSemidef_outerSelf _

/-- Quadratic form identity `(F *ᵥ h_b) ⬝ᵥ star (F *ᵥ h_b)` and `outerSelf` scaling
`\widetilde{F}^* = (h_b^H F h_b)^{-1} (F h_b)(F h_b)^H` when `0 < Re(h_b^H F h_b)`. -/
theorem rankOneRecoveryMatrix_eq_inv_smul_outerSelf {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re) :
    rankOneRecoveryMatrix F h_b =
      (((star h_b ⬝ᵥ (F *ᵥ h_b)).re)⁻¹ : ℂ) • outerSelf (F *ᵥ h_b) := by
  ext i j
  simp only [rankOneRecoveryMatrix_def, rankOneRecoveryVec, outerSelf_def, Pi.smul_apply,
    Matrix.smul_apply, smul_eq_mul, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  have hsq : ((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ) *
      ((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ) =
      (((star h_b ⬝ᵥ (F *ᵥ h_b)).re)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos.le,
      Complex.ofReal_inv]
  calc ((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ) * (F *ᵥ h_b) i *
        (((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ) * starRingEnd ℂ ((F *ᵥ h_b) j))
      = (((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ) *
          ((√((star h_b ⬝ᵥ (F *ᵥ h_b)).re))⁻¹ : ℂ)) *
          ((F *ᵥ h_b) i * starRingEnd ℂ ((F *ᵥ h_b) j)) := by ring
    _ = (((star h_b ⬝ᵥ (F *ᵥ h_b)).re)⁻¹ : ℂ) *
          ((F *ᵥ h_b) i * starRingEnd ℂ ((F *ᵥ h_b) j)) := by rw [hsq]

/-- Exact signal power invariance at Bob:
`h_b^H \widetilde{F}^* h_b = h_b^H F^* h_b` for Hermitian `F^*` with `0 < Re(h_b^H F^* h_b)`. -/
theorem quadForm_hb_rankOneRecoveryMatrix_eq {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian) {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re) :
    star h_b ⬝ᵥ (rankOneRecoveryMatrix F h_b *ᵥ h_b) = star h_b ⬝ᵥ (F *ᵥ h_b) := by
  have him : (star h_b ⬝ᵥ (F *ᵥ h_b)).im = 0 := by
    have hconj : star (star h_b ⬝ᵥ (F *ᵥ h_b)) = star h_b ⬝ᵥ (F *ᵥ h_b) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hF_ji : starRingEnd ℂ (F i j) = F j i := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hF j) i
      rw [hF_ji]
      ring
    have him_eq := congrArg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him_eq
    linarith
  rw [rankOneRecoveryMatrix_eq_inv_smul_outerSelf hpos, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  have hquad : star h_b ⬝ᵥ (outerSelf (F *ᵥ h_b) *ᵥ h_b) =
      (star h_b ⬝ᵥ (F *ᵥ h_b)) * star (star h_b ⬝ᵥ (F *ᵥ h_b)) := by
    set v : Fin N_t → ℂ := F *ᵥ h_b
    simp only [dotProduct, Matrix.mulVec, outerSelf_def, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  generalize hr : (star h_b ⬝ᵥ (F *ᵥ h_b)).re = r at hpos him ⊢
  have hreal : star h_b ⬝ᵥ (F *ᵥ h_b) = (r : ℂ) := Complex.ext hr him
  have hne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [hreal, RCLike.star_def, Complex.conj_ofReal, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Rank-One Property (`Proposition 6`)**: `rankOneRecoveryMatrix F h_b` has exact matrix rank `1`
whenever `F` is Hermitian and `0 < Re(h_b^H F h_b)`. -/
theorem rank_rankOneRecoveryMatrix_eq_one {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.IsHermitian) {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re) :
    (rankOneRecoveryMatrix F h_b).rank = 1 := by
  apply le_antisymm
  · rw [rankOneRecoveryMatrix_def]
    have hcol : ∀ j : Fin N_t,
        (outerSelf (rankOneRecoveryVec F h_b)).col j =
          star (rankOneRecoveryVec F h_b j) • rankOneRecoveryVec F h_b := fun j ↦ by
      ext i; simp [outerSelf_def, mul_comm]
    let lin1 : (Fin 1 → ℂ) →ₗ[ℂ] (Fin N_t → ℂ) :=
      Fintype.linearCombination ℂ (fun _ : Fin 1 ↦ rankOneRecoveryVec F h_b)
    have hrange : LinearMap.range (outerSelf (rankOneRecoveryVec F h_b)).mulVecLin ≤
        LinearMap.range lin1 := by
      rintro _ ⟨x, rfl⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      change MulOpposite.op (x j) • (outerSelf (rankOneRecoveryVec F h_b)).col j ∈
        LinearMap.range lin1
      rw [hcol j, ← smul_assoc]
      refine ⟨Finsupp.single 0 (MulOpposite.op (x j) • star (rankOneRecoveryVec F h_b j)), ?_⟩
      simp [lin1, Fintype.linearCombination_apply, Finsupp.single_apply]
    have hcard : Module.finrank ℂ (LinearMap.range lin1) ≤ 1 := by
      simpa using LinearMap.finrank_range_le lin1
    exact (Submodule.finrank_mono hrange).trans hcard
  · refine Nat.one_le_iff_ne_zero.mpr fun hzero ↦ ?_
    have hmem : (rankOneRecoveryMatrix F h_b).mulVecLin h_b ∈
        LinearMap.range (rankOneRecoveryMatrix F h_b).mulVecLin :=
      LinearMap.mem_range_self _ h_b
    rw [Submodule.finrank_eq_zero.mp hzero, Submodule.mem_bot, Matrix.mulVecLin_apply] at hmem
    have hq := quadForm_hb_rankOneRecoveryMatrix_eq hF hpos
    rw [hmem, dotProduct_zero] at hq
    have hre0 := congrArg Complex.re hq
    simp at hre0
    linarith

/-- Positive semidefinite Cauchy-Schwarz inequality:
`‖x^H F h_b‖² ≤ Re(x^H F x) * Re(h_b^H F h_b)` for `F ⪰ 0`. -/
private lemma norm_sq_dotProduct_mulVec_le_of_posSemidef {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) (x h_b : Fin N_t → ℂ) :
    ‖star x ⬝ᵥ (F *ᵥ h_b)‖ ^ 2 ≤
      (star x ⬝ᵥ (F *ᵥ x)).re * (star h_b ⬝ᵥ (F *ᵥ h_b)).re := by
  by_cases hc : star x ⬝ᵥ (F *ᵥ h_b) = 0
  · rw [hc, norm_zero, sq, zero_mul]
    have hx_nonneg : 0 ≤ (star x ⬝ᵥ (F *ᵥ x)).re :=
      (Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg x)).1
    have hb_nonneg : 0 ≤ (star h_b ⬝ᵥ (F *ᵥ h_b)).re :=
      (Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg h_b)).1
    exact mul_nonneg hx_nonneg hb_nonneg
  · set c : ℂ := star x ⬝ᵥ (F *ᵥ h_b)
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let θ : ℂ := star c / (‖c‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by
      simp [θ, Complex.norm_real, div_self hc_pos.ne']
    have hθ_mul : θ * c = (‖c‖ : ℂ) := by
      dsimp [θ]
      rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')
    have hF_herm : F.IsHermitian := hF.isHermitian
    have hcross : star h_b ⬝ᵥ (F *ᵥ x) = star c := by
      dsimp [c]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hF_ij : starRingEnd ℂ (F j i) = F i j := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hF_herm i) j
      rw [hF_ij]
      ring
    have hquad_t : ∀ t : ℝ, 0 ≤ (star x ⬝ᵥ (F *ᵥ x)).re - 2 * ‖c‖ * t +
        (star h_b ⬝ᵥ (F *ᵥ h_b)).re * t ^ 2 := fun t ↦ by
      let z : Fin N_t → ℂ := x - ((t : ℂ) * θ) • h_b
      have hz_nonneg : 0 ≤ (star z ⬝ᵥ (F *ᵥ z)).re :=
        (Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg z)).1
      have hz_expand : star z ⬝ᵥ (F *ᵥ z) =
          star x ⬝ᵥ (F *ᵥ x) - ((t : ℂ) * θ) * c -
            ((t : ℂ) * star θ) * star c + ((t ^ 2 : ℝ) : ℂ) * (star h_b ⬝ᵥ (F *ᵥ h_b)) := by
        dsimp [z]
        rw [star_sub, star_smul, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
        simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
        have hθ2 : θ * starRingEnd ℂ θ = 1 := by
          rw [Complex.mul_conj', hθ_norm]; norm_num
        dsimp only [c]
        have hθ2' : (t : ℂ) * θ * ((t : ℂ) * starRingEnd ℂ θ * (star h_b ⬝ᵥ (F *ᵥ h_b))) =
            ((t ^ 2 : ℝ) : ℂ) * (star h_b ⬝ᵥ (F *ᵥ h_b)) := by
          calc (t : ℂ) * θ * ((t : ℂ) * starRingEnd ℂ θ * (star h_b ⬝ᵥ (F *ᵥ h_b)))
              = (t : ℂ) * (t : ℂ) * (θ * starRingEnd ℂ θ) * (star h_b ⬝ᵥ (F *ᵥ h_b)) := by ring
            _ = ((t ^ 2 : ℝ) : ℂ) * (star h_b ⬝ᵥ (F *ᵥ h_b)) := by
              rw [hθ2, mul_one]; push_cast; ring
        rw [hθ2']
        ring
      have hre1 : (((t : ℂ) * θ) * c).re = t * (θ * c).re := by
        rw [mul_assoc]; simp [Complex.mul_re]
      have hre2 : (((t : ℂ) * star θ) * star c).re = t * (star θ * star c).re := by
        rw [mul_assoc]; simp [Complex.mul_re]
      have hre3 : (θ * c).re = ‖c‖ := by
        rw [hθ_mul]; simp
      have hre4 : (star θ * star c).re = ‖c‖ := by
        have hconj : star θ * star c = star (θ * c) := by simp [mul_comm]
        rw [hconj, RCLike.star_def, Complex.conj_re, hre3]
      have hre5 : (((t ^ 2 : ℝ) : ℂ) * (star h_b ⬝ᵥ (F *ᵥ h_b))).re =
          t ^ 2 * (star h_b ⬝ᵥ (F *ᵥ h_b)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hz_expand, Complex.add_re, Complex.sub_re, Complex.sub_re, hre1, hre2, hre3, hre4,
        hre5] at hz_nonneg
      linarith
    have hb_nonneg : 0 ≤ (star h_b ⬝ᵥ (F *ᵥ h_b)).re :=
      (Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg h_b)).1
    rcases eq_or_lt_of_le hb_nonneg with hb0 | hb_pos
    · have hlin := hquad_t ((star x ⬝ᵥ (F *ᵥ x)).re / (2 * ‖c‖) + 1)
      rw [← hb0, zero_mul, add_zero] at hlin
      have hmul : 2 * ‖c‖ * ((star x ⬝ᵥ (F *ᵥ x)).re / (2 * ‖c‖) + 1) =
          (star x ⬝ᵥ (F *ᵥ x)).re + 2 * ‖c‖ := by
        field_simp [hc_pos.ne']
      linarith
    · have hmin := hquad_t (‖c‖ / (star h_b ⬝ᵥ (F *ᵥ h_b)).re)
      have hmul := mul_le_mul_of_nonneg_right hmin hb_pos.le
      have heq : ((star x ⬝ᵥ (F *ᵥ x)).re - 2 * ‖c‖ * (‖c‖ / (star h_b ⬝ᵥ (F *ᵥ h_b)).re) +
          (star h_b ⬝ᵥ (F *ᵥ h_b)).re * (‖c‖ / (star h_b ⬝ᵥ (F *ᵥ h_b)).re) ^ 2) *
          (star h_b ⬝ᵥ (F *ᵥ h_b)).re =
          (star x ⬝ᵥ (F *ᵥ x)).re * (star h_b ⬝ᵥ (F *ᵥ h_b)).re - ‖c‖ ^ 2 := by
        field_simp [hb_pos.ne']
        ring
      linarith

/-- **Loewner Dominance `F^* - \widetilde{F}^* ⪰ 0` (`Proposition 6`, Appendix F)**:
for every positive semidefinite `F^* ⪰ 0` with `0 < Re(h_b^H F^* h_b)`, the rank-one recovered
matrix satisfies `0 ⪯ \widetilde{F}^* ⪯ F^*`. -/
theorem sub_rankOneRecoveryMatrix_posSemidef {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re) :
    (F - rankOneRecoveryMatrix F h_b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hF.isHermitian.sub (isHermitian_outerSelf _)) fun x ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, rankOneRecoveryMatrix_eq_inv_smul_outerSelf hpos,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hquad : star x ⬝ᵥ (outerSelf (F *ᵥ h_b) *ᵥ x) =
      ((‖star x ⬝ᵥ (F *ᵥ h_b)‖ ^ 2 : ℝ) : ℂ) := by
    have hmul : star x ⬝ᵥ (outerSelf (F *ᵥ h_b) *ᵥ x) =
        (star x ⬝ᵥ (F *ᵥ h_b)) * star (star x ⬝ᵥ (F *ᵥ h_b)) := by
      set v : Fin N_t → ℂ := F *ᵥ h_b
      simp only [dotProduct, Matrix.mulVec, outerSelf_def, Pi.star_apply, star_sum, star_mul',
        star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul, RCLike.star_def, Complex.mul_conj']
    norm_cast
  rw [hquad, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have him_x : (star x ⬝ᵥ (F *ᵥ x)).im = 0 :=
    (Complex.nonneg_iff.mp (hF.dotProduct_mulVec_nonneg x)).2.symm
  have hcs := norm_sq_dotProduct_mulVec_le_of_posSemidef hF x h_b
  rw [Complex.nonneg_iff]
  refine ⟨?_, ?_⟩
  · simp only [Complex.sub_re, Complex.ofReal_re]
    have hdiv : ((star h_b ⬝ᵥ (F *ᵥ h_b)).re)⁻¹ * ‖star x ⬝ᵥ (F *ᵥ h_b)‖ ^ 2 ≤
        (star x ⬝ᵥ (F *ᵥ x)).re := by
      rw [inv_mul_eq_div, div_le_iff₀ hpos]
      exact hcs
    linarith
  · rw [Complex.sub_im, Complex.ofReal_im, him_x, sub_zero]

/-- **Non-Increasing Transmit Power (`Proposition 6`, Appendix F)**:
`∑ n, ‖\widetilde{f}^*_n‖² = Re Tr(\widetilde{F}^*) ≤ Re Tr(F^*)`. -/
theorem re_trace_rankOneRecoveryMatrix_le {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re) :
    (∑ n : Fin N_t, ‖rankOneRecoveryVec F h_b n‖ ^ 2) ≤ F.trace.re := by
  rw [← re_trace_outerSelf, ← rankOneRecoveryMatrix_def]
  have hsub := sub_rankOneRecoveryMatrix_posSemidef hF hpos
  have hdiag : ∀ n : Fin N_t, 0 ≤ ((F - rankOneRecoveryMatrix F h_b) n n).re := fun n ↦ by
    have h1 := (Complex.nonneg_iff.mp (hsub.dotProduct_mulVec_nonneg (Pi.single n 1))).1
    have hquad_n :
        star (Pi.single n (1 : ℂ)) ⬝ᵥ ((F - rankOneRecoveryMatrix F h_b) *ᵥ Pi.single n 1) =
          (F - rankOneRecoveryMatrix F h_b) n n := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single n]
        · simp
        · intro j _ hjn; simp [Pi.single_eq_of_ne hjn]
        · intro hn; exact False.elim (hn (Finset.mem_univ n))
      · intro i _ hin; simp [Pi.single_eq_of_ne hin]
      · intro hn; exact False.elim (hn (Finset.mem_univ n))
    rwa [hquad_n] at h1
  have hsum : 0 ≤ ((F - rankOneRecoveryMatrix F h_b).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun n _ ↦ hdiag n
  rw [Matrix.trace_sub, Complex.sub_re] at hsum
  linarith

/-- **Non-Increasing Eavesdropper Signal Power (`Proposition 6`, Appendix F)**:
for EVERY realization `h_e : Fin N_t → ℂ`, `Re(h_e^H \widetilde{F}^* h_e) ≤ Re(h_e^H F^* h_e)`. -/
theorem re_quadForm_he_rankOneRecoveryMatrix_le {N_t : ℕ}
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re) (h_e : Fin N_t → ℂ) :
    (star h_e ⬝ᵥ (rankOneRecoveryMatrix F h_b *ᵥ h_e)).re ≤
      (star h_e ⬝ᵥ (F *ᵥ h_e)).re := by
  have hsub := sub_rankOneRecoveryMatrix_posSemidef hF hpos
  have h1 := (Complex.nonneg_iff.mp (hsub.dotProduct_mulVec_nonneg h_e)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re] at h1
  linarith

/-- **Secrecy Outage Constraint Preservation under Rank-One Recovery (`Proposition 6`, Eq. (20b))**:
for any PSD SDR matrix `F^* ⪰ 0` with `0 < Re(h_b^H F^* h_b)`, the rank-one beamformer
`\widetilde{f}^* = rankOneRecoveryVec F^* h_b` achieves at least the SDR secrecy rate on every
channel realization, so its secrecy outage probability `Pr{R_s < R}` is at most the SDR outage
probability. -/
theorem measureReal_secrecyRate_ge_rankOneRecovery {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} [IsProbabilityMeasure P_meas] {M N_t : ℕ}
    {σ_sq R : ℝ} (hσ : 0 < σ_sq)
    (G_AB : Matrix (Fin M) (Fin N_t) ℂ) (G_AE : Ω → Matrix (Fin M) (Fin N_t) ℂ)
    (ϕ : Fin M → ℂ) {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) :
    let h_b : Fin N_t → ℂ := fun n ↦ star ((star ϕ ⬝ᵥ (G_AB.col n)))
    0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re →
      P_meas.real {ω | secrecyRate σ_sq G_AB (G_AE ω) ϕ (rankOneRecoveryVec F h_b) < R} ≤
        P_meas.real {ω | ((G_AE ω * F * (G_AE ω)ᴴ * outerSelf ϕ).trace).re >
          (2 : ℝ) ^ (-R) * (σ_sq + ((G_AB * F * G_ABᴴ * outerSelf ϕ).trace).re) - σ_sq} := by
  intro h_b hpos
  have hb_eq : ∀ G : Matrix (Fin M) (Fin N_t) ℂ,
      let h : Fin N_t → ℂ := fun n ↦ star (star ϕ ⬝ᵥ G.col n)
      ∀ X : Matrix (Fin N_t) (Fin N_t) ℂ,
        ((G * X * Gᴴ * outerSelf ϕ).trace).re = (star h ⬝ᵥ (X *ᵥ h)).re := by
    intro G h X
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      outerSelf_def, dotProduct, Matrix.mulVec, Matrix.col_apply, h, Pi.star_apply,
      RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply]
    simp only [Finset.sum_mul, Finset.mul_sum]
    have hswap : ∀ f : Fin M → Fin M → Fin N_t → Fin N_t → ℂ,
        (∑ m₁, ∑ m₂, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁) = ∑ n₁, ∑ n₂, ∑ m₁, ∑ m₂, f m₁ m₂ n₂ n₁ := by
      intro f
      calc (∑ m₁, ∑ m₂, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁)
          = ∑ m₁, ∑ n₂, ∑ m₂, ∑ n₁, f m₁ m₂ n₂ n₁ := by
              congr 1; ext m₁; exact Finset.sum_comm
        _ = ∑ n₂, ∑ m₁, ∑ m₂, ∑ n₁, f m₁ m₂ n₂ n₁ := Finset.sum_comm
        _ = ∑ n₂, ∑ m₁, ∑ n₁, ∑ m₂, f m₁ m₂ n₂ n₁ := by
              congr 1; ext n₂; congr 1; ext m₁; exact Finset.sum_comm
        _ = ∑ n₂, ∑ n₁, ∑ m₁, ∑ m₂, f m₁ m₂ n₂ n₁ := by
              congr 1; ext n₂; exact Finset.sum_comm
        _ = ∑ n₁, ∑ n₂, ∑ m₁, ∑ m₂, f m₁ m₂ n₂ n₁ := Finset.sum_comm
    rw [hswap]
    congr 1; ext n₁; congr 1; ext n₂
    rw [Finset.sum_comm]
    congr 1; ext m₂; congr 1; ext m₁
    ring
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P_meas _)
  change secrecyRate σ_sq G_AB (G_AE ω) ϕ (rankOneRecoveryVec F h_b) < R at hω
  change (2 : ℝ) ^ (-R) * (σ_sq + ((G_AB * F * G_ABᴴ * outerSelf ϕ).trace).re) - σ_sq <
    ((G_AE ω * F * (G_AE ω)ᴴ * outerSelf ϕ).trace).re
  by_contra! hle
  have hquad_B : ((G_AB * rankOneRecoveryMatrix F h_b * G_ABᴴ * outerSelf ϕ).trace).re =
      ((G_AB * F * G_ABᴴ * outerSelf ϕ).trace).re := by
    rw [hb_eq G_AB (rankOneRecoveryMatrix F h_b), hb_eq G_AB F,
      quadForm_hb_rankOneRecoveryMatrix_eq hF.isHermitian hpos]
  have hquad_E : ((G_AE ω * rankOneRecoveryMatrix F h_b * (G_AE ω)ᴴ * outerSelf ϕ).trace).re ≤
      ((G_AE ω * F * (G_AE ω)ᴴ * outerSelf ϕ).trace).re := by
    rw [hb_eq (G_AE ω) (rankOneRecoveryMatrix F h_b), hb_eq (G_AE ω) F]
    exact re_quadForm_he_rankOneRecoveryMatrix_le hF hpos _
  have htrace_tilde : ((G_AE ω * rankOneRecoveryMatrix F h_b * (G_AE ω)ᴴ * outerSelf ϕ).trace).re ≤
      (2 : ℝ) ^ (-R) *
        (σ_sq + ((G_AB * rankOneRecoveryMatrix F h_b * G_ABᴴ * outerSelf ϕ).trace).re) - σ_sq := by
    rw [hquad_B]
    exact hquad_E.trans hle
  have hge := (secrecyRate_ge_iff_trace hσ G_AB (G_AE ω) ϕ (rankOneRecoveryVec F h_b)).mpr
    htrace_tilde
  linarith

/-- Monotonicity of the quadratic BTI-I matrix `A_{AE}` under rank-one recovery:
`0 ⪯ A_{AE}(\widetilde{F}^*) ⪯ A_{AE}(F^*)` and
`Re Tr(A_{AE}(\widetilde{F}^*)) ≤ Re Tr(A_{AE}(F^*))`. -/
theorem btiQuad_monotone_rankOneRecovery {M N_t : ℕ} (δ : ℝ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef) {h_b : Fin N_t → ℂ}
    (hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re)
    {Q : Matrix (Fin M) (Fin M) ℂ} (hQ : Q.PosSemidef) :
    (btiQuadMatrix δ F Q - btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q).PosSemidef ∧
      (btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q).trace.re ≤
        (btiQuadMatrix δ F Q).trace.re := by
  have hsub := sub_rankOneRecoveryMatrix_posSemidef hF hpos
  have hkron := posSemidef_btiQuadMatrix δ hsub hQ
  have heq : btiQuadMatrix δ (F - rankOneRecoveryMatrix F h_b) Q =
      btiQuadMatrix δ F Q - btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q := by
    ext ⟨n₁, m₁⟩ ⟨n₂, m₂⟩
    simp only [btiQuadMatrix_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [heq] at hkron
  refine ⟨hkron, ?_⟩
  have hdiag : ∀ p : Fin N_t × Fin M,
      0 ≤ ((btiQuadMatrix δ F Q - btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q) p p).re :=
    fun p ↦ by
      have h1 := (Complex.nonneg_iff.mp (hkron.dotProduct_mulVec_nonneg (Pi.single p 1))).1
      have hquad_p :
          star (Pi.single p (1 : ℂ)) ⬝ᵥ
              ((btiQuadMatrix δ F Q - btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q) *ᵥ
                Pi.single p 1) =
            (btiQuadMatrix δ F Q - btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q) p p := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single p]
        · rw [Finset.sum_eq_single p]
          · simp
          · intro j _ hjp; simp [Pi.single_eq_of_ne hjp]
          · intro hp; exact False.elim (hp (Finset.mem_univ p))
        · intro i _ hip; simp [Pi.single_eq_of_ne hip]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      rwa [hquad_p] at h1
  have hsum :
      0 ≤ ((btiQuadMatrix δ F Q - btiQuadMatrix δ (rankOneRecoveryMatrix F h_b) Q).trace).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact Finset.sum_nonneg fun p _ ↦ hdiag p
  rw [Matrix.trace_sub, Complex.sub_re] at hsum
  linarith

/-- **Appendix F Nuance Witness**: on `Fin 2`, `0 ⪯ \widetilde{F}^* ⪯ F^*` does not imply
`‖\widetilde{F}^* v‖² ≤ ‖F^* v‖²` for arbitrary `v` (`F^* = [[2, 1], [1, 1]]`, `h_b = (1, 0)`,
`v = (-2, 1)`), explaining why `‖a_{AE}(\widetilde{F}^*)‖₂` can exceed `‖a_{AE}(F^*)‖₂` when
`\overline{G}_{AE} ≠ 0` even though the exact outage constraint holds. -/
theorem exists_rankOneRecovery_btiLin_increase :
    ∃ (F : Matrix (Fin 2) (Fin 2) ℂ) (h_b v : Fin 2 → ℂ),
      F.PosSemidef ∧ 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re ∧
      (∑ n : Fin 2, ‖(F *ᵥ v) n‖ ^ 2) <
        (∑ n : Fin 2, ‖(rankOneRecoveryMatrix F h_b *ᵥ v) n‖ ^ 2) := by
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), 1], ![1, 1]]
  let h_b : Fin 2 → ℂ := ![(1 : ℂ), 0]
  let v : Fin 2 → ℂ := ![(-2 : ℂ), 1]
  have hF : F.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [F]
    · intro x
      rw [Complex.nonneg_iff]
      have hquad : star x ⬝ᵥ (F *ᵥ x) =
          (x 0 + x 1) * star (x 0 + x 1) + x 0 * star (x 0) := by
        simp only [F, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
          RCLike.star_def, map_add]
        ring
      rw [hquad, Complex.add_re, Complex.add_im, RCLike.star_def, Complex.mul_conj',
        Complex.mul_conj']
      norm_cast
      refine ⟨by positivity, by simp⟩
  have hpos : 0 < (star h_b ⬝ᵥ (F *ᵥ h_b)).re := by
    simp [F, h_b, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  refine ⟨F, h_b, v, hF, hpos, ?_⟩
  have hnorm1 : (∑ n : Fin 2, ‖(F *ᵥ v) n‖ ^ 2) = 10 := by
    have hv1 : F *ᵥ v = ![(-3 : ℂ), -1] := by
      ext i; fin_cases i <;> simp [F, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hv1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg, norm_one, Complex.norm_ofNat]
    norm_num
  have hnorm2 : (∑ n : Fin 2, ‖(rankOneRecoveryMatrix F h_b *ᵥ v) n‖ ^ 2) = 45 / 4 := by
    have hmat : rankOneRecoveryMatrix F h_b =
        Matrix.of ![![(2 : ℂ), 1], ![1, (1 / 2 : ℂ)]] := by
      rw [rankOneRecoveryMatrix_eq_inv_smul_outerSelf hpos]
      have hd : (star h_b ⬝ᵥ (F *ᵥ h_b)).re = 2 := by
        simp [F, h_b, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hd]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [F, h_b, outerSelf_def]
    have hv2 : rankOneRecoveryMatrix F h_b *ᵥ v = ![(-3 : ℂ), (-3 / 2 : ℂ)] := by
      rw [hmat]
      ext i; fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [hv2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_div, norm_neg, Complex.norm_ofNat]
    norm_num
  linarith

end RankOneRecovery

/-! ### 4. Algorithm 3 Convergence, Minimax Synthesis, and Intended-Domain Witness -/

section SynthesisAndWitness

/-- **Algorithm 3 Monotone Convergence (Section III.C, lines 666–670)**:
any alternating optimization target secrecy rate sequence `R : ℕ → ℝ` satisfying `R n ≤ R (n + 1)`
and bounded above by `R_max` converges to `⨆ n, R n`. -/
theorem ao_objective_monotone_convergent {R : ℕ → ℝ} {R_max : ℝ}
    (hmono : ∀ n : ℕ, R n ≤ R (n + 1)) (hbdd : ∀ n : ℕ, R n ≤ R_max) :
    Filter.Tendsto R Filter.atTop (nhds (⨆ n : ℕ, R n)) :=
  tendsto_atTop_ciSup (monotone_nat_of_le_succ hmono) ⟨R_max, Set.forall_mem_range.mpr hbdd⟩

/-- **Section IV Worst-Case Eavesdropper Box Minimax Secrecy Bound (Eqs. (35)–(38))**:
when `ω_I` lies outside the suspicious box `Ω_E`, evaluating the Stage-1 quantile bounds at the
closest box point `ω_E^* = boxClosestPoint xMin xMax yMin yMax ω_I` upper-bounds `R_B - R_E`
uniformly across all eavesdropper locations `ω_E ∈ Ω_E`. -/
theorem minimax_worstCase_eve_secrecyRate_bound
    {σ_sq α_B α_E L_0 ρ_AI ρ xMin xMax yMin yMax R_B R_E : ℝ}
    {ω_A ω_B ω_I ω_E : EuclideanSpace ℝ (Fin 2)}
    (hσ : 0 < σ_sq) (hαB : 0 ≤ α_B) (hαE : 0 ≤ α_E) (hL0 : 0 < L_0) (hρ : 0 ≤ ρ)
    (hdA : ω_I ≠ ω_A) (hdB : ω_I ≠ ω_B)
    (hωE : ω_E ∈ planarBox xMin xMax yMin yMax)
    (hsep : ω_I ≠ boxClosestPoint xMin xMax yMin yMax ω_I)
    (hE_star : α_E ≤ ((2 : ℝ) ^ R_E - 1) * σ_sq /
      (pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I (boxClosestPoint xMin xMax yMin yMax ω_I)) ρ))
    (hB_star : ((2 : ℝ) ^ R_B - 1) * σ_sq /
      (pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI *
        pathLoss L_0 (euclideanDist ω_I ω_B) ρ) ≤ α_B) :
    R_B - R_E ≤
      Real.logb 2 (locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B
        (boxClosestPoint xMin xMax yMin yMax ω_I) ω_I) ∧
      Real.logb 2 (locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B
        (boxClosestPoint xMin xMax yMin yMax ω_I) ω_I) ≤
        Real.logb 2 (locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_E ω_I) := by
  set ω_star := boxClosestPoint xMin xMax yMin yMax ω_I
  have hL_AI : 0 < pathLoss L_0 (euclideanDist ω_I ω_A) ρ_AI :=
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdA) ρ_AI
  have hL_IB : 0 < pathLoss L_0 (euclideanDist ω_I ω_B) ρ :=
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdB) ρ
  have hL_IE_star : 0 < pathLoss L_0 (euclideanDist ω_I ω_star) ρ :=
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hsep) ρ
  have h1 := rate_diff_le_logb_ratio hαE hαB hL_AI hL_IB hL_IE_star hσ hE_star hB_star
  rw [← locationRatioObj_def] at h1
  have hratio_pos : 0 < locationRatioObj σ_sq α_B α_E L_0 ρ_AI ρ ω_A ω_B ω_star ω_I := by
    rw [locationRatioObj_def]
    positivity
  have hratio_le := locationRatioObj_boxClosestPoint_le
    (ρ_AI := ρ_AI) (ω_A := ω_A) (ω_B := ω_B) hσ.le hαB hαE hL0 hρ hωE hsep
  exact ⟨h1, (Real.logb_le_logb (by norm_num) hratio_pos
    (hratio_pos.trans_le hratio_le)).mpr hratio_le⟩

/-- **Joint Intended-Domain Non-Vacuity Witness (Table II Geometry, `M = 2, N_t = 2`)**:
verifies simultaneously on the paper's Table II planar layout (`ω_A = (0, 0)`, `ω_B = (100, 15)`,
`ω_E = (95, 13)`, `Ω_I = [0, 105] × [20, 30]`, `ω_I = (100, 20)`, `Ω_E = [50, 98] × [5, 13]`)
that `ω_I ∈ Ω_I`, `ω_E ∈ Ω_E`, `ω_I` is distinct from `ω_A`, `ω_B`, `ω_E` and separated from `Ω_E`,
path losses are strictly positive, and the LoS-aligned beamformer `f^*` and phase shift `ϕ^*`
satisfy exact transmit power `P` and unit-modulus `|ϕ^*_m| = 1`. -/
theorem exists_intended_domain_irs_secrecy_witness {P L_0 : ℝ} (hP : 0 < P) (hL0 : 0 < L_0) :
    let ω_A := planarPoint 0 0
    let ω_B := planarPoint 100 15
    let ω_E := planarPoint 95 13
    let ω_I := planarPoint 100 20
    ω_I ∈ planarBox 0 105 20 30 ∧
      ω_E ∈ planarBox 50 98 5 13 ∧
      ω_I ≠ ω_A ∧ ω_I ≠ ω_B ∧ ω_I ≠ ω_E ∧
      ω_I ≠ boxClosestPoint 50 98 5 13 ω_I ∧
      0 < pathLoss L_0 (euclideanDist ω_I ω_A) (2.2 : ℝ) ∧
      0 < pathLoss L_0 (euclideanDist ω_I ω_B) (3 : ℝ) ∧
      0 < pathLoss L_0 (euclideanDist ω_I ω_E) (3 : ℝ) ∧
      (∀ m : Fin 2, ‖losAlignedPhase 2 ω_I ω_B m‖ = 1) ∧
      (∑ n : Fin 2, ‖losAlignedBeamformer 2 P ω_I n‖ ^ 2) = P := by
  intro ω_A ω_B ω_E ω_I
  have hboxI : ω_I ∈ planarBox 0 105 20 30 := by
    rw [mem_planarBox_iff]
    simp only [ω_I, planarPoint_ofLp_zero, planarPoint_ofLp_one, mem_Icc]
    norm_num
  have hboxE : ω_E ∈ planarBox 50 98 5 13 := by
    rw [mem_planarBox_iff]
    simp only [ω_E, planarPoint_ofLp_zero, planarPoint_ofLp_one, mem_Icc]
    norm_num
  have hdA : ω_I ≠ ω_A := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [ω_I, ω_A] at this
  have hdB : ω_I ≠ ω_B := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [ω_I, ω_B] at this
  have hdE : ω_I ≠ ω_E := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [ω_I, ω_E] at this
  have hsep : ω_I ≠ boxClosestPoint 50 98 5 13 ω_I := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp [ω_I, boxClosestPoint_def, clampCoord_def] at this
    norm_num at this
  exact ⟨hboxI, hboxE, hdA, hdB, hdE, hsep,
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdA) _,
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdB) _,
    pathLoss_pos hL0 (euclideanDist_pos_of_ne hdE) _,
    fun m ↦ norm_losAlignedPhase_apply 2 ω_I ω_B m,
    sum_norm_sq_losAlignedBeamformer (by norm_num : 0 < (2 : ℕ)) hP.le ω_I⟩

end SynthesisAndWitness

end Papers.arxiv_2207_14575
