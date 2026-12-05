module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Finitely Repeated
   Adversarial Quantum Hypothesis Testing", arXiv:2212.02314 (v1),
   https://arxiv.org/abs/2212.02314. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02314.LocalRobustness

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Counterexamples on Quantum Density Matrices for Source Discrepancies

Self-contained witnesses on finite-dimensional density matrices (`Matrix.IsDensityMatrix` and
`Matrix.PosDef`) illustrating four mathematical discrepancies in Yinan Hu and Quanyan Zhu,
*Finitely Repeated Adversarial Quantum Hypothesis Testing* (`arXiv:2212.02314v1`), proved under
standard Lean axioms.

## Main declarations

- **Reciprocal Bayesian threshold ratio** (`MAIN_IFAC_draft.tex`, lines 226–231):
  `exists_bayesianRisk_lt_inverted_threshold_helstromProj` exhibits positive definite qubit
  density matrices `ρ₁, ρ₀` and positive costs `c₀ = 1, c₁ = 2` for which the Helstrom projector
  at `c₀ / c₁` achieves strictly lower counterfactual Bayesian risk (`1 < 2`) than at the
  inverted ratio `c₁ / c₀`.
- **Product-state factorization vs. convex separability of optimal Gibbs states**
  (`MAIN_IFAC_draft.tex`, lines 391–412):
  - `exists_product_eigenbasis_not_piKronecker_optimalAttackerAlt` exhibits commuting positive
    definite qubit density matrices `ρ₁, ρ₀` at `n = 2, τ = 1, β = 1` such that both
    `ρ₁^{⊗ 2} - β⁻¹ • Π₁^{2*}` and `log ρ₁^{⊗ 2} - β⁻¹ • Π₁^{2*}` are diagonal in the
    computational product basis (`IsConvexProductSeparable`), yet `optimalAttackerAlt` does not
    factor as any single tensor product `Matrix.piKronecker α`.
  - `twoQubitSinglet`, `singlet_eigenvector_of_two_qubit_helstrom_combination`, and
    `exists_entangled_eigenvector_swap_invariant_helstrom` show that on two qubits (`n = 2`),
    the entangled antisymmetric vector `|01⟩ - |10⟩` is an eigenvector of
    `ρ₁^{⊗ 2} - β⁻¹ • helstromProj τ (ρ₁^{⊗ 2}) (ρ₀^{⊗ 2})` for every pair of Hermitian
    single-qubit matrices `ρ₁, ρ₀` and all `τ, β : ℝ`.
- **Weight coupling and normalization in quantum Wasserstein distance** (`MAIN_IFAC_draft.tex`,
  lines 423–432 and 465–476):
  - `literalUncoupledWasserstein` and `literal_uncoupled_wasserstein_eq_zero` show that omitting
    the weight factors `c_i` in the decomposition constraint collapses the infimum to `0` on
    every pair of states admitting a neighboring density-pair decomposition (including all
    single-site density matrices via `literalUncoupledWasserstein_fin_one_eq_zero`, contrasted
    with `quantumWassersteinOne > 0` in
    `exists_literalUncoupledWasserstein_zero_lt_quantumWassersteinOne`).
  - `quantumWassersteinOne_fin_one_strictly_lt_schattenNorm_one` shows that for distinct
    single-site density matrices `σ₁ ≠ σ₀`, `quantumWassersteinOne σ₁ σ₀ = (1 / 2) * ‖σ₁ - σ₀‖₁`
    is strictly smaller than `‖σ₁ - σ₀‖₁`, while
    `exists_isLocallyRobust_kraus_quantumWassersteinOne_tensorState_gt` exhibits a
    trace-preserving qubit Kraus channel with `IsLocallyRobust ε E` and a positive definite qubit
    state `ρ₁` whose `3`-copy product state satisfies
    `quantumWassersteinOne (tensorState 3 (E ρ₁)) (tensorState 3 ρ₁) > ε`.
- **Acceptance-boundary emptiness and noncommuting Helstrom vs. relative-entropy rates**
  (`MAIN_IFAC_draft.tex`, lines 448–461 and 478–493):
  - `literalTheoremOneRegion` and `literalTheoremOneRegion_empty_of_ne_one` show that
    `{σ | σ.IsDensityMatrix ∧ σ - τ • ρ₀^{⊗ n} = Π₁^{n*}} = ∅` for every `τ > 0` with `τ ≠ 1`
    and all density matrices `ρ₁, ρ₀` (and for all `τ > 1` without assuming `ρ₁.IsDensityMatrix`
    in `literalTheoremOneRegion_empty_of_gt_one`).
  - `exists_noncommuting_untainted_missRate_gt_sanov_bound` exhibits noncommuting qubit states
    (`ρ₁` positive definite, `ρ₀` a pure density matrix) at `ε = 0, τ = 1` for which the
    single-letter relative-entropy region `{ν | ν.IsDensityMatrix ∧ S(ν ‖ ρ₀) ≤ S(ν ‖ ρ₁)}`
    reduces to `{ρ₀}` with `S(ρ₀ ‖ ρ₁) = Real.log (25 / 12)`, whereas the untainted Helstrom
    miss rate satisfies `1 - detectionRate Π₁^{n*} (ρ₁^{⊗ n}) ≥ (1 / 2) * (1 / 2) ^ n`, strictly
    exceeding `Real.exp (-n * S(ρ₀ ‖ ρ₁)) = (12 / 25) ^ n` for all `n ≥ 17` with a strictly
    positive asymptotic log-rate gap above `-S(ρ₀ ‖ ρ₁)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder Matrix MatrixOrder Kronecker InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2212_02314

/-! ### Private Real-Diagonal & Quadratic-Form Helpers -/

section RealDiagHelpers

variable {𝕜 ι : Type*} [RCLike 𝕜]

private def realDiag [DecidableEq ι] (d : ι → ℝ) : Matrix ι ι 𝕜 :=
  Matrix.diagonal fun i ↦ (d i : 𝕜)

private lemma realDiag_apply_eq [DecidableEq ι] (d : ι → ℝ) (i : ι) :
    (realDiag d : Matrix ι ι 𝕜) i i = (d i : 𝕜) := by simp [realDiag]

private lemma realDiag_apply_ne [DecidableEq ι] (d : ι → ℝ) {i j : ι} (h : i ≠ j) :
    (realDiag d : Matrix ι ι 𝕜) i j = 0 := by simp [realDiag, h]

private lemma isHermitian_realDiag [DecidableEq ι] (d : ι → ℝ) :
    (realDiag d : Matrix ι ι 𝕜).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simp [realDiag]
  · simp [realDiag, h, Ne.symm h]

private lemma posDef_realDiag [DecidableEq ι] {d : ι → ℝ} (hd : ∀ i, 0 < d i) :
    (realDiag d : Matrix ι ι 𝕜).PosDef := by
  rw [realDiag, Matrix.posDef_diagonal_iff]
  exact fun i ↦ RCLike.pos_iff.mpr ⟨by simpa using hd i, by simp⟩

private lemma isDensityMatrix_realDiag [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hsum : ∑ i, d i = 1) :
    (realDiag d : Matrix ι ι 𝕜).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
  · have hsq : (realDiag (fun i ↦ Real.sqrt (d i)) : Matrix ι ι 𝕜)ᴴ *
        realDiag (fun i ↦ Real.sqrt (d i)) = realDiag d := by
      ext i j
      rw [(isHermitian_realDiag _).eq]
      by_cases h : i = j
      · subst h; simp [realDiag, ← RCLike.ofReal_mul, Real.mul_self_sqrt (hd i)]
      · simp [realDiag, h]
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · simp [realDiag, Matrix.trace_diagonal, ← RCLike.ofReal_sum, hsum]

private lemma fin2_realDiag_posDef_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) :
    (realDiag ![a, b] : Matrix (Fin 2) (Fin 2) 𝕜).PosDef ∧
      (realDiag ![a, b] : Matrix (Fin 2) (Fin 2) 𝕜).IsDensityMatrix :=
  ⟨posDef_realDiag (fun i ↦ by fin_cases i <;> simp [ha, hb]),
    isDensityMatrix_realDiag (fun i ↦ by fin_cases i <;> simp [ha.le, hb.le])
      (by simp [Fin.sum_univ_two, hab])⟩

private lemma realDiag_mul [Fintype ι] [DecidableEq ι] (d₁ d₂ : ι → ℝ) :
    (realDiag d₁ : Matrix ι ι 𝕜) * realDiag d₂ = realDiag (fun i ↦ d₁ i * d₂ i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [realDiag]
  · simp [realDiag, h]

private lemma realDiag_sub_smul [DecidableEq ι] (d₁ d₂ : ι → ℝ) (τ : ℝ) :
    (realDiag d₁ : Matrix ι ι 𝕜) - τ • realDiag d₂ = realDiag (fun i ↦ d₁ i - τ * d₂ i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [realDiag, RCLike.real_smul_eq_coe_mul]
  · simp [realDiag, h]

private lemma re_trace_realDiag [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    RCLike.re (realDiag d : Matrix ι ι 𝕜).trace = ∑ i, d i := by
  simp [realDiag, Matrix.trace_diagonal]

private lemma cfc_realDiag [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (realDiag d : Matrix ι ι 𝕜) = realDiag (fun i ↦ f (d i)) := by
  have hD : (realDiag d : Matrix ι ι 𝕜).IsHermitian := isHermitian_realDiag d
  have heig (j : ι) :
      (realDiag d : Matrix ι ι 𝕜).toEuclideanLin (EuclideanSpace.single j (1 : 𝕜)) =
        (d j : 𝕜) • EuclideanSpace.single j (1 : 𝕜) := by
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
      PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, realDiag, Matrix.mulVec_diagonal]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  ext i j
  have hcfc_j := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f (heig j)
  have hlhs : ((cfc f (realDiag d : Matrix ι ι 𝕜)).toEuclideanLin
      (EuclideanSpace.single j (1 : 𝕜))).ofLp i = cfc f (realDiag d : Matrix ι ι 𝕜) i j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [← hlhs, hcfc_j]
  simp only [PiLp.smul_apply, EuclideanSpace.single, smul_eq_mul, realDiag]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma tensorState_realDiag [DecidableEq ι] (n : ℕ) (d : ι → ℝ) :
    tensorState n (realDiag d : Matrix ι ι 𝕜) =
      realDiag (fun ω : Fin n → ι ↦ ∏ k : Fin n, d (ω k)) := by
  ext σ τ
  rw [tensorState_def, Matrix.piKronecker_apply]
  by_cases h : σ = τ
  · subst h; simp [realDiag]
  · have hex : ∃ k : Fin n, σ k ≠ τ k := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    rw [realDiag_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [realDiag, hk₀])

private lemma exp_realDiag [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    NormedSpace.exp (realDiag d : Matrix ι ι 𝕜) = realDiag (fun i ↦ Real.exp (d i)) := by
  rw [realDiag, Matrix.exp_diagonal]
  exact congrArg Matrix.diagonal
    (funext fun i ↦ by rw [Pi.exp_def]; exact RCLike.exp_ofReal (d i))

private lemma re_inner_nonneg_of_posSemidef [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι 𝕜}
    (hQ : Q.PosSemidef) (v : EuclideanSpace 𝕜 ι) :
    0 ≤ RCLike.re (inner 𝕜 v (Q.toEuclideanLin v)) := by
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm] using (RCLike.le_iff_re_im.mp (hQ.dotProduct_mulVec_nonneg v.ofLp)).1

end RealDiagHelpers

/-! ### Counterexample 1: Inverted Bayesian Threshold Ratio -/

section InvertedBayesianThreshold

/-- Concrete positive definite single-qubit witness showing that the Helstrom projector at the
optimal threshold `c₀ / c₁` achieves strictly smaller Bayesian risk (`1 < 2`) than the projector
at the inverted ratio `c₁ / c₀`. -/
theorem exists_bayesianRisk_lt_inverted_threshold_helstromProj (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜) (c₀ c₁ : ℝ),
      0 < c₀ ∧ 0 < c₁ ∧
      ρ₁.PosDef ∧ ρ₀.PosDef ∧
      ρ₁.IsDensityMatrix ∧ ρ₀.IsDensityMatrix ∧
      bayesianRisk c₀ c₁ (helstromProj (c₀ / c₁) ρ₁ ρ₀) ρ₁ ρ₀ <
        bayesianRisk c₀ c₁ (helstromProj (c₁ / c₀) ρ₁ ρ₀) ρ₁ ρ₀ := by
  let d₁ : Fin 2 → ℝ := ![3 / 5, 2 / 5]
  let d₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  obtain ⟨hρ₁_pd, hρ₁_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 3 / 5) (b := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hρ₀_pd, hρ₀_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨realDiag d₁, realDiag d₀, 1, 2, by norm_num, by norm_num,
    hρ₁_pd, hρ₀_pd, hρ₁_d, hρ₀_d, ?_⟩
  have hP_opt : helstromProj ((1 : ℝ) / 2) (realDiag d₁ : Matrix (Fin 2) (Fin 2) 𝕜)
      (realDiag d₀) = 1 := by
    rw [helstromProj_def, realDiag_sub_smul, cfc_realDiag]
    ext i j; by_cases h : i = j
    · subst h; fin_cases i <;> simp [realDiag, d₁, d₀] <;> norm_num
    · simp [realDiag, h]
  have hP_inv : helstromProj ((2 : ℝ) / 1) (realDiag d₁ : Matrix (Fin 2) (Fin 2) 𝕜)
      (realDiag d₀) = 0 := by
    rw [helstromProj_def, realDiag_sub_smul, cfc_realDiag]
    ext i j; by_cases h : i = j
    · subst h; fin_cases i <;> simp [realDiag, d₁, d₀] <;> norm_num
    · simp [realDiag, h]
  rw [hP_opt, hP_inv, bayesianRisk_def, bayesianRisk_def]
  simp only [sub_self, zero_mul, Matrix.trace_zero, map_zero, mul_zero, zero_add,
    one_mul, sub_zero, add_zero, re_trace_realDiag, Fin.sum_univ_two, d₁, d₀]
  norm_num

end InvertedBayesianThreshold

/-! ### Counterexample 2: Separability of Optimal Two-Copy Gibbs States -/

section OptimalGibbsSeparability

/-- Commuting positive definite single-qubit density matrices `ρ₁, ρ₀` at `n = 2, τ = 1, β = 1`
for which both `ρ₁^{⊗ 2} - β⁻¹ • Π₁^{2*}` and `log ρ₁^{⊗ 2} - β⁻¹ • Π₁^{2*}` are diagonal in the
computational product basis (`IsConvexProductSeparable` holds), yet `optimalAttackerAlt` does not
factor as any tensor product `Matrix.piKronecker α`. -/
theorem exists_product_eigenbasis_not_piKronecker_optimalAttackerAlt (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ₁.PosDef ∧ ρ₀.PosDef ∧
      ρ₁.IsDensityMatrix ∧ ρ₀.IsDensityMatrix ∧
      Commute ρ₁ ρ₀ ∧
      (let P := helstromProj 1 (tensorState 2 ρ₁) (tensorState 2 ρ₀)
       (∃ d₁ : (Fin 2 → Fin 2) → ℝ,
          tensorState 2 ρ₁ - (1 : ℝ)⁻¹ • P = Matrix.diagonal fun ω ↦ (d₁ ω : 𝕜)) ∧
       (∃ d₂ : (Fin 2 → Fin 2) → ℝ,
          cfc Real.log (tensorState 2 ρ₁) - (1 : ℝ)⁻¹ • P =
            Matrix.diagonal fun ω ↦ (d₂ ω : 𝕜)) ∧
       IsConvexProductSeparable 2 (optimalAttackerAlt 2 1 ρ₁ P) ∧
       ¬∃ α : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜,
          optimalAttackerAlt 2 1 ρ₁ P = Matrix.piKronecker α) := by
  let d₁ : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let d₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let ρ₁ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag d₁
  let ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag d₀
  obtain ⟨hρ₁_pd, hρ₁_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 3 / 4) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hρ₀_pd, hρ₀_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hcomm : Commute ρ₁ ρ₀ := by
    change ρ₁ * ρ₀ = ρ₀ * ρ₁
    dsimp only [ρ₁, ρ₀]; rw [realDiag_mul, realDiag_mul]
    exact congrArg realDiag (funext fun i ↦ mul_comm _ _)
  refine ⟨ρ₁, ρ₀, hρ₁_pd, hρ₀_pd, hρ₁_d, hρ₀_d, hcomm, ?_⟩
  intro P
  let q₁ : (Fin 2 → Fin 2) → ℝ := fun ω ↦ ∏ k : Fin 2, d₁ (ω k)
  let q₀ : (Fin 2 → Fin 2) → ℝ := fun ω ↦ ∏ k : Fin 2, d₀ (ω k)
  let p : (Fin 2 → Fin 2) → ℝ :=
    fun ω ↦ (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (q₁ ω - 1 * q₀ ω)
  have hρ₁_2 : tensorState 2 ρ₁ = realDiag q₁ := tensorState_realDiag 2 d₁
  have hρ₀_2 : tensorState 2 ρ₀ = realDiag q₀ := tensorState_realDiag 2 d₀
  have hP_diag : P = realDiag p := by
    change helstromProj 1 (tensorState 2 ρ₁) (tensorState 2 ρ₀) = realDiag p
    rw [helstromProj_def, hρ₁_2, hρ₀_2, realDiag_sub_smul, cfc_realDiag]
  have hlin_diag : tensorState 2 ρ₁ - (1 : ℝ)⁻¹ • P =
      Matrix.diagonal fun ω ↦ ((q₁ ω - (1 : ℝ)⁻¹ * p ω : ℝ) : 𝕜) := by
    rw [hρ₁_2, hP_diag, realDiag_sub_smul]; rfl
  have hlog_diag : cfc Real.log (tensorState 2 ρ₁) - (1 : ℝ)⁻¹ • P =
      Matrix.diagonal fun ω ↦ ((Real.log (q₁ ω) - (1 : ℝ)⁻¹ * p ω : ℝ) : 𝕜) := by
    rw [hρ₁_2, cfc_realDiag, hP_diag, realDiag_sub_smul]; rfl
  have hsep : IsConvexProductSeparable 2 (optimalAttackerAlt 2 1 ρ₁ P) := by
    have hH_eq : (1 : ℝ)⁻¹ • P - cfc Real.log (tensorState 2 ρ₁) =
        Matrix.diagonal fun ω ↦ (((1 : ℝ)⁻¹ * p ω - Real.log (q₁ ω) : ℝ) : 𝕜) := by
      rw [hρ₁_2, cfc_realDiag, hP_diag]
      ext σ τ; by_cases h : σ = τ
      · subst h; simp [realDiag]
      · simp [realDiag, h]
    change IsConvexProductSeparable 2
      (Matrix.gibbsDensity ((1 : ℝ)⁻¹ • P - cfc Real.log (tensorState 2 ρ₁)) 1)
    rw [hH_eq]
    exact isConvexProductSeparable_gibbsDensity_diagonal 2 _
  refine ⟨⟨_, hlin_diag⟩, ⟨_, hlog_diag⟩, hsep, ?_⟩
  rintro ⟨α, hα⟩
  let u : (Fin 2 → Fin 2) → ℝ := fun ω ↦ Real.log (q₁ ω) - (1 : ℝ)⁻¹ * p ω
  let E : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) 𝕜 :=
    NormedSpace.exp (cfc Real.log (tensorState 2 ρ₁) - (1 : ℝ)⁻¹ • P)
  have hE_diag : E = realDiag (fun ω ↦ Real.exp (u ω)) := by
    dsimp only [E, u]; rw [hlog_diag]; exact exp_realDiag u
  let Z : ℝ := RCLike.re E.trace
  have hZ_pos : 0 < Z := by
    dsimp only [Z]; rw [hE_diag, re_trace_realDiag]
    exact Finset.sum_pos (fun ω _ ↦ Real.exp_pos (u ω)) Finset.univ_nonempty
  have hopt_entry (ω : Fin 2 → Fin 2) :
      optimalAttackerAlt 2 1 ρ₁ P ω ω = ((Z⁻¹ * Real.exp (u ω) : ℝ) : 𝕜) := by
    rw [optimalAttackerAlt_eq_exp_div]
    change (Z⁻¹ • E) ω ω = _
    rw [hE_diag, Matrix.smul_apply, realDiag_apply_eq, RCLike.real_smul_eq_coe_mul,
      RCLike.ofReal_mul]
  let ω00 : Fin 2 → Fin 2 := ![0, 0]
  let ω01 : Fin 2 → Fin 2 := ![0, 1]
  let ω10 : Fin 2 → Fin 2 := ![1, 0]
  let ω11 : Fin 2 → Fin 2 := ![1, 1]
  have hpi_rel :
      Matrix.piKronecker α ω00 ω00 * Matrix.piKronecker α ω11 ω11 =
        Matrix.piKronecker α ω01 ω01 * Matrix.piKronecker α ω10 ω10 := by
    simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, ω00, ω01, ω10, ω11,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [← hα, hopt_entry ω00, hopt_entry ω11, hopt_entry ω01, hopt_entry ω10,
    ← RCLike.ofReal_mul, ← RCLike.ofReal_mul] at hpi_rel
  have hreal_rel := RCLike.ofReal_injective hpi_rel
  have hu00 : Real.exp (u ω00) = (9 / 16 : ℝ) * Real.exp (-1) := by
    have hq : q₁ ω00 = 9 / 16 := by simp [q₁, Fin.prod_univ_two, ω00, d₁]; norm_num
    have hp : p ω00 = 1 := by simp [p, q₁, q₀, Fin.prod_univ_two, ω00, d₁, d₀]; norm_num
    dsimp only [u]
    rw [hq, hp, inv_one, one_mul, sub_eq_add_neg, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 9 / 16)]
  have hu11 : Real.exp (u ω11) = 1 / 16 := by
    have hq : q₁ ω11 = 1 / 16 := by simp [q₁, Fin.prod_univ_two, ω11, d₁]; norm_num
    have hp : p ω11 = 0 := by simp [p, q₁, q₀, Fin.prod_univ_two, ω11, d₁, d₀]; norm_num
    dsimp only [u]; rw [hq, hp, mul_zero, sub_zero, Real.exp_log (by norm_num)]
  have hu01 : Real.exp (u ω01) = 3 / 16 := by
    have hq : q₁ ω01 = 3 / 16 := by simp [q₁, Fin.prod_univ_two, ω01, d₁]; norm_num
    have hp : p ω01 = 0 := by simp [p, q₁, q₀, Fin.prod_univ_two, ω01, d₁, d₀]; norm_num
    dsimp only [u]; rw [hq, hp, mul_zero, sub_zero, Real.exp_log (by norm_num)]
  have hu10 : Real.exp (u ω10) = 3 / 16 := by
    have hq : q₁ ω10 = 3 / 16 := by simp [q₁, Fin.prod_univ_two, ω10, d₁]; norm_num
    have hp : p ω10 = 0 := by simp [p, q₁, q₀, Fin.prod_univ_two, ω10, d₁, d₀]; norm_num
    dsimp only [u]; rw [hq, hp, mul_zero, sub_zero, Real.exp_log (by norm_num)]
  rw [hu00, hu11, hu01, hu10] at hreal_rel
  have hZ_ne : Z⁻¹ ≠ 0 := inv_ne_zero hZ_pos.ne'
  have hexp_eq : Real.exp (-1) = 1 := by
    have hcancel : (Z⁻¹ * Z⁻¹ * (9 / 256)) * Real.exp (-1) =
        (Z⁻¹ * Z⁻¹ * (9 / 256)) * 1 := by linarith
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hZ_ne hZ_ne) (by norm_num)) hcancel
  have hexp_lt : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- The unnormalized two-qubit singlet vector `|01⟩ - |10⟩` in
`EuclideanSpace 𝕜 (Fin 2 → Fin 2)`. -/
def twoQubitSinglet (𝕜 : Type*) [RCLike 𝕜] : EuclideanSpace 𝕜 (Fin 2 → Fin 2) :=
  EuclideanSpace.single ![0, 1] (1 : 𝕜) - EuclideanSpace.single ![1, 0] (1 : 𝕜)

/-- Definitional unfolding of `twoQubitSinglet`. -/
theorem twoQubitSinglet_def (𝕜 : Type*) [RCLike 𝕜] :
    twoQubitSinglet 𝕜 =
      EuclideanSpace.single ![0, 1] (1 : 𝕜) - EuclideanSpace.single ![1, 0] (1 : 𝕜) := rfl

/-- Coordinate evaluation of `twoQubitSinglet`. -/
@[simp]
theorem twoQubitSinglet_apply {𝕜 : Type*} [RCLike 𝕜] (ω : Fin 2 → Fin 2) :
    (twoQubitSinglet 𝕜).ofLp ω =
      (if ω 0 = 0 ∧ ω 1 = 1 then (1 : 𝕜) else 0) -
        (if ω 0 = 1 ∧ ω 1 = 0 then (1 : 𝕜) else 0) := by
  have hiff (a b : Fin 2) : (ω = ![a, b]) ↔ (ω 0 = a ∧ ω 1 = b) := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1⟩; ext k; fin_cases k <;> simp [h0, h1]
  simp [twoQubitSinglet, EuclideanSpace.single, hiff]

/-- `twoQubitSinglet 𝕜` is nonzero and is not a tensor-product state `u ⊗ v` for any
single-qubit vectors `u, v : Fin 2 → 𝕜`. -/
theorem twoQubitSinglet_entangled (𝕜 : Type*) [RCLike 𝕜] :
    twoQubitSinglet 𝕜 ≠ 0 ∧
      ¬∃ u v : Fin 2 → 𝕜,
        ∀ ω : Fin 2 → Fin 2, (twoQubitSinglet 𝕜).ofLp ω = u (ω 0) * v (ω 1) := by
  refine ⟨?_, ?_⟩
  · intro hzero
    have hval : (twoQubitSinglet 𝕜).ofLp ![0, 1] = 0 := by rw [hzero]; rfl
    simp at hval
  · rintro ⟨u, v, huv⟩
    have e00 := huv ![0, 0]
    have e01 := huv ![0, 1]
    have e10 := huv ![1, 0]
    have e11 := huv ![1, 1]
    simp only [twoQubitSinglet_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte,
      sub_self, sub_zero, zero_sub] at e00 e01 e10 e11
    have hprod : (u 0 * v 0) * (u 1 * v 1) = (u 0 * v 1) * (u 1 * v 0) := by ring
    rw [← e00, ← e11, ← e01, ← e10] at hprod
    norm_num at hprod

private lemma toEuclideanLin_tensorState_two_singlet {𝕜 : Type*} [RCLike 𝕜]
    (M : Matrix (Fin 2) (Fin 2) 𝕜) :
    (tensorState 2 M).toEuclideanLin (twoQubitSinglet 𝕜) =
      (M 0 0 * M 1 1 - M 0 1 * M 1 0) • twoQubitSinglet 𝕜 := by
  have hsingle (A : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) 𝕜) (γ ω : Fin 2 → Fin 2) :
      (A.toEuclideanLin (EuclideanSpace.single γ (1 : 𝕜))).ofLp ω = A ω γ := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  ext ω
  rw [twoQubitSinglet_def, map_sub, PiLp.sub_apply, hsingle, hsingle,
    PiLp.smul_apply, ← twoQubitSinglet_def, twoQubitSinglet_apply, smul_eq_mul,
    tensorState_def, Matrix.piKronecker_apply, Matrix.piKronecker_apply,
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize ω 0 = a
  generalize ω 1 = b
  fin_cases a <;> fin_cases b <;> simp <;> ring

private lemma det_two_eq_ofReal_re_of_isHermitian {𝕜 : Type*} [RCLike 𝕜]
    {M : Matrix (Fin 2) (Fin 2) 𝕜} (hM : M.IsHermitian) :
    M 0 0 * M 1 1 - M 0 1 * M 1 0 = ((RCLike.re (M 0 0 * M 1 1 - M 0 1 * M 1 0) : ℝ) : 𝕜) := by
  have h00 : star (M 0 0) = M 0 0 := by simpa using congrFun (congrArg (· 0) hM.eq) 0
  have h11 : star (M 1 1) = M 1 1 := by simpa using congrFun (congrArg (· 1) hM.eq) 1
  have h01 : star (M 0 1) = M 1 0 := by simpa using congrFun (congrArg (· 1) hM.eq) 0
  have h10 : star (M 1 0) = M 0 1 := by simpa using congrFun (congrArg (· 0) hM.eq) 1
  have hconj : star (M 0 0 * M 1 1 - M 0 1 * M 1 0) = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [star_sub, star_mul', star_mul', h00, h11, h01, h10]; ring
  exact (RCLike.conj_eq_iff_re.mp hconj).symm

/-- For every pair of Hermitian single-qubit matrices `ρ₁, ρ₀` and all parameters `τ, β : ℝ`,
the entangled state `twoQubitSinglet 𝕜` is an eigenvector of
`tensorState 2 ρ₁ - β⁻¹ • helstromProj τ (tensorState 2 ρ₁) (tensorState 2 ρ₀)`. -/
theorem singlet_eigenvector_of_two_qubit_helstrom_combination {𝕜 : Type*} [RCLike 𝕜]
    {ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜} (hρ₁ : ρ₁.IsHermitian) (hρ₀ : ρ₀.IsHermitian)
    (τ β : ℝ) :
    ∃ μ : ℝ,
      (tensorState 2 ρ₁ -
          β⁻¹ • helstromProj τ (tensorState 2 ρ₁) (tensorState 2 ρ₀)).toEuclideanLin
        (twoQubitSinglet 𝕜) = (μ : 𝕜) • twoQubitSinglet 𝕜 := by
  let δ₁ : ℝ := RCLike.re (ρ₁ 0 0 * ρ₁ 1 1 - ρ₁ 0 1 * ρ₁ 1 0)
  let δ₀ : ℝ := RCLike.re (ρ₀ 0 0 * ρ₀ 1 1 - ρ₀ 0 1 * ρ₀ 1 0)
  have h1 : (tensorState 2 ρ₁).toEuclideanLin (twoQubitSinglet 𝕜) =
      (δ₁ : 𝕜) • twoQubitSinglet 𝕜 := by
    rw [toEuclideanLin_tensorState_two_singlet, det_two_eq_ofReal_re_of_isHermitian hρ₁]
  have h0 : (tensorState 2 ρ₀).toEuclideanLin (twoQubitSinglet 𝕜) =
      (δ₀ : 𝕜) • twoQubitSinglet 𝕜 := by
    rw [toEuclideanLin_tensorState_two_singlet, det_two_eq_ofReal_re_of_isHermitian hρ₀]
  set Δ := tensorState 2 ρ₁ - τ • tensorState 2 ρ₀
  have hΔ : Δ.IsHermitian :=
    (Matrix.IsHermitian.piKronecker fun _ ↦ hρ₁).sub
      ((Matrix.IsHermitian.piKronecker fun _ ↦ hρ₀).smul (IsSelfAdjoint.all τ))
  have hsmul_real (r : ℝ) (M : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) 𝕜)
      (v : EuclideanSpace 𝕜 (Fin 2 → Fin 2)) :
      (r • M).toEuclideanLin v = (r : 𝕜) • M.toEuclideanLin v := by
    have hcoe : r • M = (r : 𝕜) • M := by ext σ ω; simp [RCLike.real_smul_eq_coe_mul]
    rw [hcoe, map_smul, LinearMap.smul_apply]
  have hΔ_eig :
      Δ.toEuclideanLin (twoQubitSinglet 𝕜) = ((δ₁ - τ * δ₀ : ℝ) : 𝕜) • twoQubitSinglet 𝕜 := by
    dsimp only [Δ]
    rw [map_sub, LinearMap.sub_apply, hsmul_real, h1, h0, smul_smul, ← sub_smul]
    push_cast; rfl
  have hP_eig := hΔ.toEuclideanLin_cfc_apply_of_apply_eq_smul
    ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) hΔ_eig
  refine ⟨δ₁ - β⁻¹ * (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) (δ₁ - τ * δ₀), ?_⟩
  rw [map_sub, LinearMap.sub_apply, hsmul_real, h1, helstromProj_def, hP_eig, smul_smul,
    ← sub_smul]
  push_cast; rfl

/-- Universal entangled-eigenvector witness on two qubits: there exists a nonzero non-product
vector `ψ` that is an eigenvector of
`tensorState 2 ρ₁ - β⁻¹ • helstromProj τ (ρ₁^{⊗ 2}) (ρ₀^{⊗ 2})` for every pair of Hermitian qubit
matrices `ρ₁, ρ₀` and all `τ, β : ℝ`. -/
theorem exists_entangled_eigenvector_swap_invariant_helstrom (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ψ : EuclideanSpace 𝕜 (Fin 2 → Fin 2),
      ψ ≠ 0 ∧
      (¬∃ u v : Fin 2 → 𝕜, ∀ ω : Fin 2 → Fin 2, ψ.ofLp ω = u (ω 0) * v (ω 1)) ∧
      ∀ {ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜}, ρ₁.IsHermitian → ρ₀.IsHermitian →
        ∀ τ β : ℝ, ∃ μ : ℝ,
          (tensorState 2 ρ₁ -
              β⁻¹ • helstromProj τ (tensorState 2 ρ₁) (tensorState 2 ρ₀)).toEuclideanLin
            ψ = (μ : 𝕜) • ψ := by
  obtain ⟨hne, hent⟩ := twoQubitSinglet_entangled 𝕜
  exact ⟨twoQubitSinglet 𝕜, hne, hent,
    fun hρ₁ hρ₀ τ β ↦ singlet_eigenvector_of_two_qubit_helstrom_combination hρ₁ hρ₀ τ β⟩

end OptimalGibbsSeparability

/-! ### Counterexample 3: Uncoupled Wasserstein Formula & Multi-Copy Normalization -/

section WassersteinDiscrepancies

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- The uncoupled optimization formula minimizing `∑ i, c i` subject to
`σ₁ - σ₀ = ∑ i, (τ₁ i - τ₀ i)` without multiplying each term `τ₁ i - τ₀ i` by `c i`. -/
def literalUncoupledWasserstein [Fintype m] {n : ℕ}
    (σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) : ℝ :=
  sInf {r : ℝ | ∃ (c : Fin n → ℝ)
    (τ₁ τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
    (∀ i, 0 ≤ c i) ∧
    (∀ i, (τ₁ i).IsDensityMatrix ∧ (τ₀ i).IsDensityMatrix) ∧
    (∀ i, partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)) ∧
    σ₁ - σ₀ = ∑ i : Fin n, (τ₁ i - τ₀ i) ∧
    r = ∑ i : Fin n, c i}

/-- Definitional unfolding of `literalUncoupledWasserstein`. -/
theorem literalUncoupledWasserstein_def [Fintype m] {n : ℕ}
    (σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜) :
    literalUncoupledWasserstein σ₁ σ₀ =
      sInf {r : ℝ | ∃ (c : Fin n → ℝ)
        (τ₁ τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜),
        (∀ i, 0 ≤ c i) ∧
        (∀ i, (τ₁ i).IsDensityMatrix ∧ (τ₀ i).IsDensityMatrix) ∧
        (∀ i, partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)) ∧
        σ₁ - σ₀ = ∑ i : Fin n, (τ₁ i - τ₀ i) ∧
        r = ∑ i : Fin n, c i} := rfl

/-- Whenever `σ₁ - σ₀` admits at least one decomposition `∑ i, (τ₁ i - τ₀ i)` into neighboring
density-matrix pairs, choosing `c = 0` collapses `literalUncoupledWasserstein σ₁ σ₀` to `0`. -/
theorem literal_uncoupled_wasserstein_eq_zero [Fintype m] {n : ℕ}
    {σ₁ σ₀ : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hdecomp : ∃ τ₁ τ₀ : Fin n → Matrix (Fin n → m) (Fin n → m) 𝕜,
      (∀ i, (τ₁ i).IsDensityMatrix ∧ (τ₀ i).IsDensityMatrix) ∧
      (∀ i, partialTraceCompl i (τ₁ i) = partialTraceCompl i (τ₀ i)) ∧
      σ₁ - σ₀ = ∑ i : Fin n, (τ₁ i - τ₀ i)) :
    literalUncoupledWasserstein σ₁ σ₀ = 0 := by
  obtain ⟨τ₁, τ₀, hdens, hpt, hsum⟩ := hdecomp
  refine le_antisymm ?_
    (Real.sInf_nonneg fun _ ⟨c, _, _, hc, _, _, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun i _ ↦ hc i)
  refine csInf_le ⟨0, fun _ ⟨c, _, _, hc, _, _, _, hr⟩ ↦ hr ▸ Finset.sum_nonneg fun i _ ↦ hc i⟩ ?_
  exact ⟨0, τ₁, τ₀, fun _ ↦ le_rfl, hdens, hpt, hsum, by simp⟩

/-- For any single-site (`n = 1`) density matrices `σ₁, σ₀`,
`literalUncoupledWasserstein σ₁ σ₀ = 0`. -/
theorem literalUncoupledWasserstein_fin_one_eq_zero [Fintype m]
    {σ₁ σ₀ : Matrix (Fin 1 → m) (Fin 1 → m) 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) :
    literalUncoupledWasserstein σ₁ σ₀ = 0 := by
  refine literal_uncoupled_wasserstein_eq_zero ⟨fun _ ↦ σ₁, fun _ ↦ σ₀, fun _ ↦ ⟨hσ₁, hσ₀⟩,
    fun i ↦ ?_, by simp⟩
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  rw [← sub_eq_zero, ← partialTraceCompl_sub, partialTraceCompl_zero_eq_zero_iff_trace_zero,
    Matrix.trace_sub, hσ₁.trace, hσ₀.trace, sub_self]

end WassersteinDiscrepancies

/-- Explicit single-qubit witness (`PosDef` density matrices `σ₁ ≠ σ₀`) where
`literalUncoupledWasserstein σ₁ σ₀ = 0` while `quantumWassersteinOne σ₁ σ₀ > 0`. -/
theorem exists_literalUncoupledWasserstein_zero_lt_quantumWassersteinOne
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ σ₁ σ₀ : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) 𝕜,
      σ₁.PosDef ∧ σ₀.PosDef ∧
      σ₁.IsDensityMatrix ∧ σ₀.IsDensityMatrix ∧
      literalUncoupledWasserstein σ₁ σ₀ = 0 ∧
      0 < quantumWassersteinOne σ₁ σ₀ := by
  let ρ₁ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag ![3 / 4, 1 / 4]
  let ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag ![1 / 4, 3 / 4]
  obtain ⟨hρ₁_pd, hρ₁_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 3 / 4) (b := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hρ₀_pd, hρ₀_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 1 / 4) (b := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  let σ₁ := tensorState 1 ρ₁
  let σ₀ := tensorState 1 ρ₀
  have hσ₁_d : σ₁.IsDensityMatrix := IsDensityMatrix.tensorState 1 hρ₁_d
  have hσ₀_d : σ₀.IsDensityMatrix := IsDensityMatrix.tensorState 1 hρ₀_d
  have hne : σ₁ ≠ σ₀ := by
    intro h
    have hval := congrFun (congrArg (· (fun _ ↦ 0)) h) (fun _ ↦ 0)
    simp only [σ₁, σ₀, tensorState_def, Matrix.piKronecker_apply, Fin.prod_univ_one,
      ρ₁, ρ₀, realDiag, Matrix.diagonal_apply_eq, Matrix.cons_val_zero] at hval
    have hre := RCLike.ofReal_injective hval
    norm_num at hre
  refine ⟨σ₁, σ₀, PosDef.tensorState 1 hρ₁_pd, PosDef.tensorState 1 hρ₀_pd,
    hσ₁_d, hσ₀_d, literalUncoupledWasserstein_fin_one_eq_zero hσ₁_d hσ₀_d, ?_⟩
  exact lt_of_le_of_ne (quantumWassersteinOne_nonneg σ₁ σ₀)
    (Ne.symm ((quantumWassersteinOne_eq_zero_iff hσ₁_d hσ₀_d).not.mpr hne))

section WassersteinNormalization

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- For any distinct single-site (`n = 1`) density matrices `σ₁ ≠ σ₀`,
`quantumWassersteinOne σ₁ σ₀` equals `(1 / 2) * schattenNorm 1 (σ₁ - σ₀)` and is strictly smaller
than `schattenNorm 1 (σ₁ - σ₀)`. -/
theorem quantumWassersteinOne_fin_one_strictly_lt_schattenNorm_one [Fintype m] [DecidableEq m]
    {σ₁ σ₀ : Matrix (Fin 1 → m) (Fin 1 → m) 𝕜}
    (hσ₁ : σ₁.IsDensityMatrix) (hσ₀ : σ₀.IsDensityMatrix) (hne : σ₁ ≠ σ₀) :
    quantumWassersteinOne σ₁ σ₀ = (1 / 2 : ℝ) * Matrix.schattenNorm 1 (σ₁ - σ₀) ∧
      quantumWassersteinOne σ₁ σ₀ < Matrix.schattenNorm 1 (σ₁ - σ₀) := by
  obtain ⟨f₀⟩ := hσ₁.nonempty
  have _ : Nonempty m := ⟨f₀ 0⟩
  have heq := quantumWassersteinOne_fin_one_eq hσ₁.isHermitian hσ₀.isHermitian
    (by rw [hσ₁.trace, hσ₀.trace])
  have hpos : 0 < Matrix.schattenNorm 1 (σ₁ - σ₀) := by
    refine lt_of_le_of_ne (Matrix.schattenNorm_nonneg 1 _) (Ne.symm ?_)
    exact (Matrix.schattenNorm_eq_zero_iff zero_lt_one).not.mpr (sub_ne_zero.mpr hne)
  exact ⟨heq, by linarith⟩

private lemma marginal_eq_zero_of_partialTraceCompl_eq_zero [Fintype m] {n : ℕ}
    {i j : Fin n} (hij : j ≠ i) {X : Matrix (Fin n → m) (Fin n → m) 𝕜}
    (hpt : partialTraceCompl i X = 0) :
    Matrix.marginal j X = 0 := by
  classical
  ext a b
  rw [Matrix.marginal_apply, Matrix.zero_apply]
  let iSub : {k : Fin n // k ≠ j} := ⟨i, hij.symm⟩
  let eSplit := Matrix.piSplitRight iSub (fun _ : {k : Fin n // k ≠ j} ↦ m)
  rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  let q : m → ({k : Fin n // k ≠ i} → m) := fun c k ↦
    if hkj : k.1 = j then c else s ⟨⟨k.1, hkj⟩, fun h ↦ k.2 (congrArg Subtype.val h)⟩
  have hcfg (c t : m) :
      (Matrix.piSplitRight j (fun _ : Fin n ↦ m)).symm (eSplit.symm (s, t), c) =
        (Matrix.piSplitRight i (fun _ : Fin n ↦ m)).symm (q c, t) := by
    funext k
    by_cases hki : k = i
    · subst hki
      rw [Matrix.piSplitRight_symm_apply_self,
        Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin n ↦ m) hij.symm]
      exact Matrix.piSplitRight_symm_apply_self (α := fun _ : {r : Fin n // r ≠ j} ↦ m) iSub s t
    · rw [Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin n ↦ m) hki]
      by_cases hkj : k = j
      · subst hkj; simp [q, Matrix.piSplitRight_symm_apply_self]
      · rw [Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin n ↦ m) hkj]
        have hsub_ne : (⟨k, hkj⟩ : {r : Fin n // r ≠ j}) ≠ iSub :=
          fun h ↦ hki (congrArg Subtype.val h)
        simp only [q, hkj, ↓reduceDIte]
        exact Matrix.piSplitRight_symm_apply_ne
          (α := fun _ : {r : Fin n // r ≠ j} ↦ m) hsub_ne s t
  have hsum_eq :
      (∑ t : m,
        X ((Matrix.piSplitRight j (fun _ : Fin n ↦ m)).symm (eSplit.symm (s, t), a))
          ((Matrix.piSplitRight j (fun _ : Fin n ↦ m)).symm (eSplit.symm (s, t), b))) =
      partialTraceCompl i X (q a) (q b) := by
    rw [partialTraceCompl_apply]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hcfg a t, hcfg b t]
  rw [hsum_eq, hpt, Matrix.zero_apply]

private lemma quantumWassersteinOne_tensorState_diagonal_ge {n : ℕ} {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (n : ℝ) * (a - b) ≤
      quantumWassersteinOne
        (tensorState n (realDiag ![a, 1 - a] : Matrix (Fin 2) (Fin 2) 𝕜))
        (tensorState n (realDiag ![b, 1 - b] : Matrix (Fin 2) (Fin 2) 𝕜)) := by
  let α : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag ![a, 1 - a]
  let ρ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag ![b, 1 - b]
  have hα_d : α.IsDensityMatrix :=
    isDensityMatrix_realDiag (fun i ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_two])
  have hρ_d : ρ.IsDensityMatrix :=
    isDensityMatrix_realDiag (fun i ↦ by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_two])
  have hαn_d : (tensorState n α).IsDensityMatrix := IsDensityMatrix.tensorState n hα_d
  have hρn_d : (tensorState n ρ).IsDensityMatrix := IsDensityMatrix.tensorState n hρ_d
  obtain ⟨c₀, D₀, h₀⟩ := exists_isWassersteinDecomp (hαn_d.isHermitian.sub hρn_d.isHermitian)
    (by rw [Matrix.trace_sub, hαn_d.trace, hρn_d.trace, sub_self])
  refine le_csInf ⟨∑ i, c₀ i, c₀, D₀, h₀, rfl⟩ ?_
  rintro r ⟨c, D, ⟨_, _, hD_pt, hD_n, hD_sum⟩, rfl⟩
  let Z : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag ![1, -1]
  have hZ_unit : Zᴴ * Z = 1 := by
    rw [(isHermitian_realDiag _).eq, realDiag_mul]
    ext i j; by_cases h : i = j
    · subst h; fin_cases i <;> simp [realDiag]
    · simp [realDiag, h]
  let Z_lift : Fin n → Matrix (Fin n → Fin 2) (Fin n → Fin 2) 𝕜 :=
    fun j ↦ Matrix.subsystemLift (α := fun _ : Fin n ↦ Fin 2) j Z
  have hZlift_norm (j : Fin n) : ‖Z_lift j‖ ≤ 1 := by
    have hunit : (Z_lift j)ᴴ * Z_lift j = 1 := by
      dsimp only [Z_lift]
      rw [← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul, hZ_unit,
        Matrix.subsystemLift_one]
    have hsq : ‖Z_lift j‖ * ‖Z_lift j‖ = 1 := by
      rw [← CStarRing.norm_star_mul_self, Matrix.star_eq_conjTranspose, hunit, norm_one]
    nlinarith [norm_nonneg (Z_lift j)]
  have htr_single (j : Fin n) :
      RCLike.re (Z_lift j * (tensorState n α - tensorState n ρ)).trace = 2 * (a - b) := by
    have htrM (M : Matrix (Fin 2) (Fin 2) 𝕜) (htr1 : M.trace = 1) :
        (Z_lift j * tensorState n M).trace = (Z * M).trace := by
      dsimp only [Z_lift]
      rw [← Matrix.trace_mul_marginal, tensorState_def,
        Matrix.marginal_piKronecker_of_trace_one _ fun _ _ ↦ htr1]
    rw [mul_sub, Matrix.trace_sub, map_sub, htrM α hα_d.trace, htrM ρ hρ_d.trace]
    dsimp only [Z, α, ρ]
    rw [realDiag_mul, realDiag_mul, re_trace_realDiag, re_trace_realDiag]
    simp [Fin.sum_univ_two]; ring
  have hsum_lhs :
      ∑ j : Fin n, RCLike.re (Z_lift j * (tensorState n α - tensorState n ρ)).trace =
        2 * ((n : ℝ) * (a - b)) := by
    simp [htr_single, mul_left_comm]
  have hsum_rhs :
      ∑ j : Fin n, RCLike.re (Z_lift j * (tensorState n α - tensorState n ρ)).trace ≤
        2 * ∑ i : Fin n, c i := by
    rw [hD_sum]
    have hexpand (j : Fin n) :
        RCLike.re (Z_lift j * ∑ i : Fin n, D i).trace =
          ∑ i : Fin n, RCLike.re (Z_lift j * D i).trace := by
      rw [Finset.mul_sum, Matrix.trace_sum, map_sum]
    simp_rw [hexpand]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiag_only :
        ∑ j : Fin n, RCLike.re (Z_lift j * D i).trace = RCLike.re (Z_lift i * D i).trace := by
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
      dsimp only [Z_lift]
      rw [← Matrix.trace_mul_marginal,
        marginal_eq_zero_of_partialTraceCompl_eq_zero hji (hD_pt i),
        mul_zero, Matrix.trace_zero, map_zero]
    rw [hdiag_only]
    calc RCLike.re (Z_lift i * D i).trace
        ≤ |RCLike.re (Z_lift i * D i).trace| := le_abs_self _
      _ ≤ ‖(Z_lift i * D i).trace‖ := RCLike.abs_re_le_norm _
      _ ≤ ‖Z_lift i‖ * Matrix.schattenNorm 1 (D i) :=
          norm_trace_mul_le_l2OpNorm_mul_schattenNorm_one _ _
      _ ≤ 1 * (2 * c i) :=
          mul_le_mul (hZlift_norm i) (hD_n i) (Matrix.schattenNorm_nonneg 1 _) zero_le_one
      _ = 2 * c i := one_mul _
  linarith

private lemma schattenNorm_one_submatrix_perm {p : Type*} [Fintype p] [DecidableEq p]
    (e : p ≃ p) (W : Matrix p p 𝕜) :
    Matrix.schattenNorm 1 (W.submatrix e e) = Matrix.schattenNorm 1 W := by
  let U : Matrix p p 𝕜 := (1 : Matrix p p 𝕜).submatrix e id
  have hU1 : Uᴴ * U = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
      id_eq, U, Matrix.one_apply]
    rw [Fintype.sum_eq_single (e.symm i)]
    · simp
    · intro k hk
      have hne : e k ≠ i := fun h ↦ hk (e.injective (by simpa using h))
      simp [hne]
  have hWe : ∀ A : Matrix p p 𝕜, A.submatrix e e = U * A * Uᴴ := fun A ↦ by
    ext i j; simp [Matrix.mul_apply, U, Matrix.one_apply]
  have habs : CFC.abs (W.submatrix e e) = (CFC.abs W).submatrix e e := by
    have hnonneg : 0 ≤ (CFC.abs W).submatrix e e :=
      Matrix.nonneg_iff_posSemidef.mpr ((Matrix.posSemidef_abs W).submatrix e)
    have hmul : (CFC.abs W).submatrix e e * (CFC.abs W).submatrix e e =
        star (W.submatrix e e) * (W.submatrix e e) := by
      rw [hWe W, hWe (CFC.abs W), Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc (U * CFC.abs W * Uᴴ) * (U * CFC.abs W * Uᴴ)
          = U * CFC.abs W * (Uᴴ * U) * CFC.abs W * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (CFC.abs W * CFC.abs W) * Uᴴ := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * (Wᴴ * W) * Uᴴ := by rw [CFC.abs_mul_abs, Matrix.star_eq_conjTranspose]
        _ = U * (Wᴴ * (1 * W)) * Uᴴ := by rw [Matrix.one_mul]
        _ = U * (Wᴴ * ((Uᴴ * U) * W)) * Uᴴ := by rw [hU1]
        _ = U * (Wᴴ * Uᴴ) * (U * W * Uᴴ) := by simp only [Matrix.mul_assoc]
    rw [CFC.abs]
    exact (CFC.sqrt_eq_iff _ _ (star_mul_self_nonneg _) hnonneg).mpr hmul
  rw [Matrix.schattenNorm_eq_re_trace_rpow 1 (W.submatrix e e),
    Matrix.schattenNorm_eq_re_trace_rpow 1 W, habs,
    CFC.rpow_one _ ((Matrix.posSemidef_abs W).submatrix e).nonneg,
    CFC.rpow_one _ (Matrix.posSemidef_abs W).nonneg]
  simp only [div_self one_ne_zero, Real.rpow_one, Matrix.trace, Matrix.diag_apply,
    Matrix.submatrix_apply]
  rw [Equiv.sum_comp e (fun i ↦ CFC.abs W i i)]

end WassersteinNormalization

/-- Multi-copy scaling witness: there exist a positive tolerance `ε > 0`, a trace-preserving
single-qubit Kraus channel `K` satisfying `IsLocallyRobust ε (krausChannelLM K)`, and a positive
definite single-qubit density matrix `ρ₁` such that on `n = 3` copies,
`quantumWassersteinOne (tensorState 3 (krausChannelLM K ρ₁)) (tensorState 3 ρ₁) > ε`. -/
theorem exists_isLocallyRobust_kraus_quantumWassersteinOne_tensorState_gt
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (ε : ℝ) (K : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜) (ρ₁ : Matrix (Fin 2) (Fin 2) 𝕜),
      0 < ε ∧
      isTracePreservingKraus K ∧
      IsLocallyRobust ε (krausChannelLM K) ∧
      ρ₁.PosDef ∧ ρ₁.IsDensityMatrix ∧
      ε < quantumWassersteinOne (tensorState 3 (krausChannelLM K ρ₁)) (tensorState 3 ρ₁) := by
  let sw : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let pauliX : Matrix (Fin 2) (Fin 2) 𝕜 := (1 : Matrix (Fin 2) (Fin 2) 𝕜).submatrix sw id
  have hX_herm : pauliX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, sw, Matrix.one_apply]
  have hX_sq : pauliX * pauliX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliX, sw, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.one_apply]
  have hX_conj (M : Matrix (Fin 2) (Fin 2) 𝕜) :
      pauliXᴴ * M * pauliX = M.submatrix sw sw := by
    rw [hX_herm.eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, sw, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  let K : Fin 2 → Matrix (Fin 2) (Fin 2) 𝕜 :=
    ![((4 / 5 : ℝ) : 𝕜) • (1 : Matrix (Fin 2) (Fin 2) 𝕜), ((3 / 5 : ℝ) : 𝕜) • pauliX]
  have hK_tp : isTracePreservingKraus K := by
    rw [isTracePreservingKraus_def, Fin.sum_univ_two]
    dsimp only [K]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_smul,
      RCLike.star_def, RCLike.conj_ofReal, Matrix.conjTranspose_one, hX_herm.eq,
      smul_mul_smul_comm, one_mul, hX_sq, ← add_smul]
    norm_cast; norm_num
  have hK_diff (M : Matrix (Fin 2) (Fin 2) 𝕜) :
      krausChannelLM K M - M = ((9 / 25 : ℝ) : 𝕜) • (M.submatrix sw sw - M) := by
    simp only [krausChannelLM_apply, krausAction_def, Fin.sum_univ_two, K,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.conjTranspose_smul,
      RCLike.star_def, RCLike.conj_ofReal, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, mul_one, hX_conj]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  let ε : ℝ := 18 / 25
  have hK_rob : IsLocallyRobust ε (krausChannelLM K) := by
    rw [isLocallyRobust_def, diamondNorm_def]
    refine csSup_le ⟨0, 0, by simp [Matrix.schattenNorm_zero zero_lt_one], ?_⟩ ?_
    · have h0 : channelTensorId (krausChannelLM K - LinearMap.id) 0 = 0 := by
        have h00 : (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) 𝕜) =
            (0 : Matrix (Fin 2) (Fin 2) 𝕜) ⊗ₖ (0 : Matrix (Fin 2) (Fin 2) 𝕜) := by
          ext ⟨a, b⟩ ⟨c, d⟩; simp
        rw [h00, channelTensorId_kronecker, map_zero, ← h00]
      rw [h0, Matrix.schattenNorm_zero zero_lt_one]
    · rintro r ⟨W, hW, rfl⟩
      let eProd : Fin 2 × Fin 2 ≃ Fin 2 × Fin 2 := Equiv.prodCongr sw (Equiv.refl (Fin 2))
      have hct : channelTensorId (krausChannelLM K - LinearMap.id) W =
          ((9 / 25 : ℝ) : 𝕜) • (W.submatrix eProd eProd - W) := by
        rw [channelTensorId_sub]
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
        change (krausChannelLM K (Matrix.of fun a b ↦ W (a, i₂) (b, j₂)) -
          (Matrix.of fun a b ↦ W (a, i₂) (b, j₂))) i₁ j₁ = _
        rw [hK_diff]
        simp [eProd]
      rw [hct, Matrix.schattenNorm_smul zero_lt_one, RCLike.norm_ofReal,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 25)]
      have htri : Matrix.schattenNorm 1 (W.submatrix eProd eProd - W) ≤ 2 := by
        calc Matrix.schattenNorm 1 (W.submatrix eProd eProd - W)
            = Matrix.schattenNorm 1 (W.submatrix eProd eProd + (-1 : 𝕜) • W) := by
              rw [sub_eq_add_neg, neg_one_smul]
          _ ≤ Matrix.schattenNorm 1 (W.submatrix eProd eProd) +
                Matrix.schattenNorm 1 ((-1 : 𝕜) • W) :=
              Matrix.schattenNorm_add_le le_rfl _ _
          _ = Matrix.schattenNorm 1 W + Matrix.schattenNorm 1 W := by
              rw [schattenNorm_one_submatrix_perm eProd W, Matrix.schattenNorm_smul zero_lt_one,
                norm_neg, norm_one, one_mul]
          _ ≤ 1 + 1 := add_le_add hW hW
          _ = 2 := by norm_num
      dsimp only [ε]; linarith
  let ρ₁ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag ![9 / 10, 1 / 10]
  obtain ⟨hρ₁_pd, hρ₁_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 9 / 10) (b := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num)
  have hEρ₁ : krausChannelLM K ρ₁ = realDiag ![153 / 250, (1 : ℝ) - 153 / 250] := by
    have hsub : krausChannelLM K ρ₁ = ρ₁ + ((9 / 25 : ℝ) : 𝕜) • (ρ₁.submatrix sw sw - ρ₁) :=
      sub_eq_iff_eq_add'.mp (hK_diff ρ₁)
    rw [hsub]
    ext i j
    fin_cases i <;> fin_cases j
    · change ρ₁ 0 0 + ((9 / 25 : ℝ) : 𝕜) * (ρ₁ 1 1 - ρ₁ 0 0) = (((153 / 250 : ℝ)) : 𝕜)
      dsimp only [ρ₁]; rw [realDiag_apply_eq, realDiag_apply_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
    · simp [ρ₁, realDiag, sw]
    · simp [ρ₁, realDiag, sw]
    · change ρ₁ 1 1 + ((9 / 25 : ℝ) : 𝕜) * (ρ₁ 0 0 - ρ₁ 1 1) = (((1 - 153 / 250 : ℝ)) : 𝕜)
      dsimp only [ρ₁]; rw [realDiag_apply_eq, realDiag_apply_eq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast; ring
  have hρ₁_alt : ρ₁ = realDiag ![9 / 10, (1 : ℝ) - 9 / 10] := by
    refine congrArg realDiag (funext fun i ↦ ?_)
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  refine ⟨ε, K, ρ₁, by dsimp only [ε]; norm_num, hK_tp, hK_rob, hρ₁_pd, hρ₁_d, ?_⟩
  rw [quantumWassersteinOne_symm, hEρ₁, hρ₁_alt]
  have hge := quantumWassersteinOne_tensorState_diagonal_ge (𝕜 := 𝕜) (n := 3)
    (a := 9 / 10) (b := 153 / 250) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only [ε]; linarith

/-! ### Counterexample 4: Acceptance-Boundary Emptiness & Noncommuting Miss-Rate Gap -/

section TheoremOneDiscrepancies

section RegionEmptiness

variable {𝕜 m : Type*} [RCLike 𝕜]

/-- The acceptance-boundary region `{σ | σ.IsDensityMatrix ∧ σ - τ • ρ₀^{⊗ n} = Π₁^{n*}}`. -/
def literalTheoremOneRegion [Fintype m] [DecidableEq m] (n : ℕ) (τ : ℝ)
    (ρ₁ ρ₀ : Matrix m m 𝕜) : Set (Matrix (Fin n → m) (Fin n → m) 𝕜) :=
  {σ | σ.IsDensityMatrix ∧
    σ - τ • tensorState n ρ₀ = helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)}

/-- Definitional unfolding of `literalTheoremOneRegion`. -/
theorem literalTheoremOneRegion_def [Fintype m] [DecidableEq m] (n : ℕ) (τ : ℝ)
    (ρ₁ ρ₀ : Matrix m m 𝕜) :
    literalTheoremOneRegion n τ ρ₁ ρ₀ =
      {σ | σ.IsDensityMatrix ∧
        σ - τ • tensorState n ρ₀ = helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)} := rfl

/-- Membership characterization for `literalTheoremOneRegion`. -/
@[simp]
theorem mem_literalTheoremOneRegion_iff [Fintype m] [DecidableEq m] {n : ℕ} {τ : ℝ}
    {ρ₁ ρ₀ : Matrix m m 𝕜} {σ : Matrix (Fin n → m) (Fin n → m) 𝕜} :
    σ ∈ literalTheoremOneRegion n τ ρ₁ ρ₀ ↔
      σ.IsDensityMatrix ∧
        σ - τ • tensorState n ρ₀ = helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀) :=
  Iff.rfl

/-- For every threshold `τ > 1` and every density matrix `ρ₀` (and arbitrary `ρ₁`),
`literalTheoremOneRegion n τ ρ₁ ρ₀ = ∅`. -/
theorem literalTheoremOneRegion_empty_of_gt_one [Fintype m] [DecidableEq m] (n : ℕ)
    {τ : ℝ} (hτ : 1 < τ) (ρ₁ : Matrix m m 𝕜) {ρ₀ : Matrix m m 𝕜} (hρ₀ : ρ₀.IsDensityMatrix) :
    literalTheoremOneRegion n τ ρ₁ ρ₀ = ∅ := by
  ext σ
  simp only [mem_literalTheoremOneRegion_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hσ, heq⟩
  have hP_psd := (isEffect_iff_posSemidef.mp
    (isEffect_helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀))).1
  have hP_nonneg :
      0 ≤ RCLike.re (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)).trace := by
    simpa using (RCLike.le_iff_re_im.mp hP_psd.trace_nonneg).1
  have htr := congrArg (fun X ↦ RCLike.re X.trace) heq
  simp only [Matrix.trace_sub, Matrix.trace_smul, map_sub, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, hσ.re_trace, (IsDensityMatrix.tensorState n hρ₀).re_trace,
    mul_one] at htr
  linarith

/-- For every positive threshold `0 < τ` with `τ ≠ 1` and all density matrices `ρ₁, ρ₀`,
`literalTheoremOneRegion n τ ρ₁ ρ₀ = ∅` because `RCLike.re (Π₁^{n*}).trace` is a natural number
while `1 - τ < 1` is nonzero. -/
theorem literalTheoremOneRegion_empty_of_ne_one [Fintype m] [DecidableEq m] (n : ℕ)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_ne : τ ≠ 1)
    {ρ₁ ρ₀ : Matrix m m 𝕜} (hρ₁ : ρ₁.IsDensityMatrix) (hρ₀ : ρ₀.IsDensityMatrix) :
    literalTheoremOneRegion n τ ρ₁ ρ₀ = ∅ := by
  ext σ
  simp only [mem_literalTheoremOneRegion_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hσ, heq⟩
  set Δ := tensorState n ρ₁ - τ • tensorState n ρ₀
  have hΔ : Δ.IsHermitian :=
    (IsDensityMatrix.tensorState n hρ₁).isHermitian.sub
      ((IsDensityMatrix.tensorState n hρ₀).isHermitian.smul (IsSelfAdjoint.all τ))
  let k : ℕ := (Finset.univ.filter fun ω : Fin n → m ↦ 0 < hΔ.eigenvalues ω).card
  have hP_nat : RCLike.re (helstromProj τ (tensorState n ρ₁) (tensorState n ρ₀)).trace =
      (k : ℝ) := by
    rw [helstromProj_def, hΔ.trace_cfc, map_sum]
    simp only [RCLike.ofReal_re, Set.indicator_apply, Set.mem_Ioi, Pi.one_apply]
    simp [k, Finset.sum_boole]
  have htr := congrArg (fun X ↦ RCLike.re X.trace) heq
  simp only [Matrix.trace_sub, Matrix.trace_smul, map_sub, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, hσ.re_trace, (IsDensityMatrix.tensorState n hρ₀).re_trace,
    mul_one, hP_nat] at htr
  have hk_lt : (k : ℝ) < ((1 : ℕ) : ℝ) := by simp [← htr]; linarith
  have hk_zero : k = 0 := Nat.lt_one_iff.mp (Nat.cast_lt.mp hk_lt)
  rw [hk_zero, Nat.cast_zero] at htr
  exact hτ_ne (by linarith)

end RegionEmptiness

section NoncommutingMissRateGap

private lemma vonNeumannEntropy_eq_zero_of_isHermitian_idempotent {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {P : Matrix ι ι 𝕜} (hP : P.IsHermitian) (hP_sq : P * P = P) :
    P.vonNeumannEntropy = 0 := by
  rw [hP.vonNeumannEntropy_eq_sum_negMulLog]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  set μ : ℝ := hP.eigenvalues i
  let v := hP.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hP.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v.ofLp ≠ 0 := by
    intro h0
    have hv0 : v = 0 := by ext j; exact congrFun h0 j
    rw [hv0, norm_zero] at hv_norm
    norm_num at hv_norm
  have heig : P *ᵥ v.ofLp = (μ : 𝕜) • v.ofLp := by
    simpa [μ, v, RCLike.real_smul_eq_coe_mul] using hP.mulVec_eigenvectorBasis i
  have heig2 : (P * P) *ᵥ v.ofLp = ((μ * μ : ℝ) : 𝕜) • v.ofLp := by
    rw [← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, heig, smul_smul, ← RCLike.ofReal_mul]
  rw [hP_sq, heig] at heig2
  have hsub : (((μ * μ - μ : ℝ) : 𝕜)) • v.ofLp = 0 := by
    rw [RCLike.ofReal_sub, sub_smul, heig2, sub_self]
  rcases smul_eq_zero.mp hsub with hμ0 | hv0
  · rw [← RCLike.ofReal_zero] at hμ0
    have hreal : μ * μ - μ = 0 := RCLike.ofReal_injective hμ0
    have hor : μ = 0 ∨ μ = 1 := by
      have hfac : μ * (μ - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rcases hor with h0 | h1
    · rw [h0, Real.negMulLog_zero]
    · rw [h1, Real.negMulLog_one]
  · exact False.elim (hv_ne hv0)

private lemma inner_toEuclideanLin_left_of_isHermitian {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {Q : Matrix ι ι 𝕜} (hQ : Q.IsHermitian)
    (u v : EuclideanSpace 𝕜 ι) :
    inner 𝕜 (Q.toEuclideanLin u) v = inner 𝕜 u (Q.toEuclideanLin v) := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.inner_eq_star_dotProduct]
  rw [Matrix.star_mulVec, hQ.eq, dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma toEuclideanLin_mul_apply {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι 𝕜) (v : EuclideanSpace 𝕜 ι) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma re_inner_compl_helstromProj_le {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] {Δ : Matrix ι ι 𝕜} (hΔ : Δ.IsHermitian)
    (x : EuclideanSpace 𝕜 ι) :
    let P := cfc ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) Δ
    RCLike.re (inner 𝕜 ((1 - P).toEuclideanLin x) (Δ.toEuclideanLin ((1 - P).toEuclideanLin x))) ≤
      RCLike.re (inner 𝕜 x (Δ.toEuclideanLin x)) := by
  intro P
  have hP_herm : P.IsHermitian := (isEffect_cfc_indicator Δ (Set.Ioi (0 : ℝ))).isHermitian
  have h1P_herm : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP_herm
  have hfin := Δ.finite_real_spectrum
  have hP_Δ : P * Δ = cfc (fun t : ℝ ↦ max t 0) Δ := by
    dsimp only [P]; rw [hΔ.cfc_mul]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t
    · simp [ht, max_eq_left ht.le]
    · simp [ht, max_eq_right (le_of_not_gt ht)]
  have hP_sq : P * P = P := by
    dsimp only [P]
    rw [← cfc_mul _ _ Δ (hfin.continuousOn _) (hfin.continuousOn _)]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht : 0 < t <;> simp [ht]
  have hΔ_P : Δ * P = P * Δ := by
    dsimp only [P]; rw [hΔ.mul_cfc, hΔ.cfc_mul]
    exact cfc_congr fun t _ ↦ mul_comm _ _
  have hdiff_eq : Δ - (1 - P) * Δ * (1 - P) = cfc (fun t : ℝ ↦ max t 0) Δ := by
    have halg : Δ - (1 - P) * Δ * (1 - P) = P * Δ + Δ * P - P * Δ * P := by noncomm_ring
    have hPΔP : P * Δ * P = P * Δ := calc
      P * Δ * P = P * (Δ * P) := Matrix.mul_assoc P Δ P
      _ = P * (P * Δ) := by rw [hΔ_P]
      _ = (P * P) * Δ := (Matrix.mul_assoc P P Δ).symm
      _ = P * Δ := by rw [hP_sq]
    rw [halg, hΔ_P, hPΔP, add_sub_cancel_right, hP_Δ]
  have hpsd : (Δ - (1 - P) * Δ * (1 - P)).PosSemidef := by
    rw [hdiff_eq]
    exact Matrix.posSemidef_cfc_of_nonneg fun t _ ↦ le_max_right t 0
  have hnonneg : 0 ≤ RCLike.re (inner 𝕜 x ((Δ - (1 - P) * Δ * (1 - P)).toEuclideanLin x)) :=
    re_inner_nonneg_of_posSemidef hpsd x
  have hadj :
      inner 𝕜 ((1 - P).toEuclideanLin x) (Δ.toEuclideanLin ((1 - P).toEuclideanLin x)) =
        inner 𝕜 x (((1 - P) * Δ * (1 - P)).toEuclideanLin x) := by
    rw [inner_toEuclideanLin_left_of_isHermitian h1P_herm, ← toEuclideanLin_mul_apply,
      ← toEuclideanLin_mul_apply, Matrix.mul_assoc]
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, ← hadj] at hnonneg
  linarith

private lemma norm_sq_toEuclideanLin_le_re_trace_conjTranspose_mul {𝕜 ι : Type*} [RCLike 𝕜]
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι 𝕜) {φ : EuclideanSpace 𝕜 ι} (hφ : ‖φ‖ = 1) :
    ‖M.toEuclideanLin φ‖ ^ 2 ≤ RCLike.re (Mᴴ * M).trace := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hrow (σ : ι) : ‖(M.toEuclideanLin φ).ofLp σ‖ ^ 2 ≤ ∑ τ : ι, ‖M σ τ‖ ^ 2 := by
    let rσ : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun τ : ι ↦ star (M σ τ))
    have hval : (M.toEuclideanLin φ).ofLp σ = inner 𝕜 rσ φ := by
      simp only [rσ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, star_star]
      exact Finset.sum_congr rfl fun τ _ ↦ mul_comm _ _
    have hcs : ‖inner 𝕜 rσ φ‖ ≤ ‖rσ‖ * ‖φ‖ := norm_inner_le_norm rσ φ
    rw [hφ, mul_one] at hcs
    have hsq : ‖inner 𝕜 rσ φ‖ ^ 2 ≤ ‖rσ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    rw [hval]
    refine hsq.trans ?_
    rw [PiLp.norm_sq_eq_of_L2]
    exact le_of_eq (Finset.sum_congr rfl fun τ _ ↦ by simp [rσ])
  have htr : RCLike.re (Mᴴ * M).trace = ∑ σ : ι, ∑ τ : ι, ‖M σ τ‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [htr]
  exact Finset.sum_le_sum fun σ _ ↦ hrow σ

/-- Noncommuting single-qubit density matrices (`ρ₁` positive definite, `ρ₀` a pure rank-one
density matrix) at `ε = 0, τ = 1` for which `{ν | ν.IsDensityMatrix ∧ S(ν ‖ ρ₀) ≤ S(ν ‖ ρ₁)}`
equals `{ρ₀}` with `S(ρ₀ ‖ ρ₁) = Real.log (25 / 12)`, while the untainted Helstrom miss rate
satisfies `(1 / 2) * (1 / 2) ^ n ≤ 1 - detectionRate Π₁^{n*} (ρ₁^{⊗ n})` for all `n ≥ 2`,
strictly exceeding `Real.exp (-n * S(ρ₀ ‖ ρ₁))` for all `n ≥ 17` and maintaining a uniform
positive asymptotic log-rate gap `Real.log (25 / 24) / 2 > 0` for all `n ≥ 34`. -/
theorem exists_noncommuting_untainted_missRate_gt_sanov_bound (𝕜 : Type*) [RCLike 𝕜] :
    ∃ ρ₁ ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜,
      ρ₁.PosDef ∧ ρ₁.IsDensityMatrix ∧ ρ₀.IsDensityMatrix ∧ ¬Commute ρ₁ ρ₀ ∧
      {ν : Matrix (Fin 2) (Fin 2) 𝕜 |
        ν.IsDensityMatrix ∧ Matrix.relativeEntropy ν ρ₀ ≤ Matrix.relativeEntropy ν ρ₁} =
          {ρ₀} ∧
      Matrix.relativeEntropy ρ₀ ρ₁ = ((Real.log (25 / 12) : ℝ) : EReal) ∧
      (∀ n : ℕ, 2 ≤ n →
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤
          1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
            (tensorState n ρ₁)) ∧
      (∀ n : ℕ, 17 ≤ n →
        Real.exp (-(n : ℝ) * (Matrix.relativeEntropy ρ₀ ρ₁).toReal) <
          1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
            (tensorState n ρ₁)) ∧
      (∀ n : ℕ, 34 ≤ n →
        -(Matrix.relativeEntropy ρ₀ ρ₁).toReal + Real.log (25 / 24) / 2 ≤
          (n : ℝ)⁻¹ * Real.log
            (1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
              (tensorState n ρ₁))) ∧
      0 < Real.log (25 / 24) / 2 := by
  let d₁ : Fin 2 → ℝ := ![16 / 25, 9 / 25]
  let ρ₁ : Matrix (Fin 2) (Fin 2) 𝕜 := realDiag d₁
  let ρ₀ : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun _ _ ↦ ((1 / 2 : ℝ) : 𝕜)
  obtain ⟨hρ₁_pd, hρ₁_d⟩ := fin2_realDiag_posDef_density (𝕜 := 𝕜) (a := 16 / 25) (b := 9 / 25)
    (by norm_num) (by norm_num) (by norm_num)
  have hρ₀_herm : ρ₀.IsHermitian := by ext i j; simp [ρ₀]
  have hρ₀_sq : ρ₀ * ρ₀ = ρ₀ := by
    ext i j
    simp only [ρ₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]
    push_cast; ring
  have hρ₀_d : ρ₀.IsDensityMatrix := by
    refine Matrix.isDensityMatrix_iff.mpr ⟨?_, ?_⟩
    · have h1 : ρ₀ᴴ * ρ₀ = ρ₀ := by rw [hρ₀_herm.eq, hρ₀_sq]
      rw [← h1]; exact Matrix.posSemidef_conjTranspose_mul_self ρ₀
    · simp only [ρ₀, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply]
      push_cast; ring
  have hnot_comm : ¬Commute ρ₁ ρ₀ := by
    intro hcomm
    have h01 := congrFun (congrArg (· 0) hcomm.eq) 1
    simp only [ρ₁, ρ₀, realDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.diagonal_apply, zero_ne_one, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
      d₁, Matrix.cons_val_zero, Matrix.cons_val_one, ← RCLike.ofReal_mul] at h01
    have hre := RCLike.ofReal_injective h01
    norm_num at hre
  have hrel_ρ₀_ρ₁ : Matrix.relativeEntropy ρ₀ ρ₁ = ((Real.log (25 / 12) : ℝ) : EReal) := by
    have hker : LinearMap.ker ρ₁.mulVecLin ≤ LinearMap.ker ρ₀.mulVecLin := by
      rw [LinearMap.ker_eq_bot.mpr hρ₁_pd.mulVec_injective]; exact bot_le
    rw [hρ₀_herm.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker,
      vonNeumannEntropy_eq_zero_of_isHermitian_idempotent hρ₀_herm hρ₀_sq,
      show cfc Real.log ρ₁ = realDiag (fun i ↦ Real.log (d₁ i)) from cfc_realDiag _ d₁]
    have htr : RCLike.re (ρ₀ * realDiag (fun i ↦ Real.log (d₁ i))).trace =
        Real.log (12 / 25) := by
      simp only [ρ₀, realDiag, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.diagonal_apply, zero_ne_one, one_ne_zero,
        ↓reduceIte, mul_zero, add_zero, zero_add, d₁, Matrix.cons_val_zero,
        Matrix.cons_val_one, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, RCLike.ofReal_re]
      have hmul : (1 / 2 : ℝ) * Real.log (16 / 25) + (1 / 2 : ℝ) * Real.log (9 / 25) =
          (1 / 2 : ℝ) * Real.log ((12 / 25 : ℝ) ^ 2) := by
        rw [← mul_add, ← Real.log_mul (by norm_num) (by norm_num)]; congr 2; norm_num
      rw [hmul, Real.log_pow]; ring
    have hneg_log : -Real.log (12 / 25) = Real.log (25 / 12) := by
      rw [← Real.log_inv]; norm_num
    rw [htr, neg_zero, zero_sub, hneg_log]
  have hsanov_set :
      {ν : Matrix (Fin 2) (Fin 2) 𝕜 |
        ν.IsDensityMatrix ∧ Matrix.relativeEntropy ν ρ₀ ≤ Matrix.relativeEntropy ν ρ₁} =
          {ρ₀} := by
    ext ν
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hν_d, hle⟩
      have hne_top₁ : Matrix.relativeEntropy ν ρ₁ ≠ ⊤ := by
        rw [Matrix.relativeEntropy_of_posDef hρ₁_pd]; exact EReal.coe_ne_top _
      have hne_top₀ : Matrix.relativeEntropy ν ρ₀ ≠ ⊤ := fun htop ↦
        hne_top₁ (top_unique (htop ▸ hle))
      have hker : LinearMap.ker ρ₀.mulVecLin ≤ LinearMap.ker ν.mulVecLin :=
        not_not.mp (Matrix.relativeEntropy_eq_top_iff.not.mp hne_top₀)
      let v : Fin 2 → 𝕜 := ![1, -1]
      have hv_ker₀ : v ∈ LinearMap.ker ρ₀.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        ext i; simp [ρ₀, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hv_kerν : ν *ᵥ v = 0 := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hker hv_ker₀
      have hrow0 : ν 0 0 = ν 0 1 := by
        have h0 : ν 0 0 + -ν 0 1 = 0 := by
          simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_kerν 0
        exact add_neg_eq_zero.mp h0
      have hrow1 : ν 1 0 = ν 1 1 := by
        have h1 : ν 1 0 + -ν 1 1 = 0 := by
          simpa [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv_kerν 1
        exact add_neg_eq_zero.mp h1
      have h00_sa : star (ν 0 0) = ν 0 0 := by
        simpa using congrFun (congrArg (· 0) hν_d.isHermitian.eq) 0
      have h10_eq : ν 1 0 = ν 0 0 := by
        have h10 : star (ν 0 1) = ν 1 0 := by
          simpa using congrFun (congrArg (· 1) hν_d.isHermitian.eq) 0
        rw [← h10, ← hrow0, h00_sa]
      have h11_eq : ν 1 1 = ν 0 0 := hrow1.symm.trans h10_eq
      have h00_val : ν 0 0 = ((1 / 2 : ℝ) : 𝕜) := by
        have htr := hν_d.trace
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, h11_eq] at htr
        have h2 : (2 : 𝕜) * ν 0 0 = 1 := by linear_combination htr
        apply mul_left_cancel₀ (by norm_num : (2 : 𝕜) ≠ 0)
        rw [h2]; push_cast; ring
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00_val
      · exact hrow0.symm.trans h00_val
      · exact h10_eq.trans h00_val
      · exact h11_eq.trans h00_val
    · rintro rfl
      refine ⟨hρ₀_d, ?_⟩
      rw [Matrix.relativeEntropy_self, hrel_ρ₀_ρ₁, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact Real.log_nonneg (by norm_num)
  have hmiss_ge_diff (n : ℕ) :
      (1 / 2 : ℝ) ^ n - (193 / 625 : ℝ) ^ n ≤
        1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
          (tensorState n ρ₁) := by
    let A := tensorState n ρ₁
    let B := tensorState n ρ₀
    let P := helstromProj 1 A B
    let s : Fin 2 → ℝ := ![4 / 5, 3 / 5]
    let A_sqrt : Matrix (Fin n → Fin 2) (Fin n → Fin 2) 𝕜 :=
      realDiag (fun ω : Fin n → Fin 2 ↦ ∏ k : Fin n, s (ω k))
    have hAsqrt_herm : A_sqrt.IsHermitian := isHermitian_realDiag _
    have hAsqrt_sq : A_sqrt * A_sqrt = A := by
      dsimp only [A_sqrt, A, ρ₁]
      rw [realDiag_mul, tensorState_realDiag]
      refine congrArg realDiag (funext fun ω ↦ ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      generalize ω k = b
      fin_cases b <;> simp [s, d₁] <;> norm_num
    let φ_n : EuclideanSpace 𝕜 (Fin n → Fin 2) :=
      WithLp.toLp 2 (fun ω : Fin n → Fin 2 ↦ ((∏ k : Fin n, s (ω k) : ℝ) : 𝕜))
    have hφ_apply (ω : Fin n → Fin 2) :
        φ_n.ofLp ω = ((∏ k : Fin n, s (ω k) : ℝ) : 𝕜) := rfl
    have hφ_norm : ‖φ_n‖ = 1 := by
      have hsq : ‖φ_n‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hterm (ω : Fin n → Fin 2) :
            ‖(φ_n.ofLp ω)‖ ^ 2 = ∏ k : Fin n, (s (ω k)) ^ 2 := by
          simp only [hφ_apply, RCLike.norm_ofReal, sq_abs, Finset.prod_pow]
        simp_rw [hterm]
        rw [← Fintype.prod_sum (f := fun _ : Fin n ↦ fun b : Fin 2 ↦ (s b) ^ 2)]
        have hsum1 : ∑ b : Fin 2, (s b) ^ 2 = 1 := by simp [Fin.sum_univ_two, s]; norm_num
        simp [hsum1]
      nlinarith [norm_nonneg φ_n]
    let ones_n : EuclideanSpace 𝕜 (Fin n → Fin 2) :=
      WithLp.toLp 2 (fun _ : Fin n → Fin 2 ↦ (1 : 𝕜))
    have hones_apply (σ : Fin n → Fin 2) : ones_n.ofLp σ = 1 := rfl
    have hones_sq : ‖ones_n‖ ^ 2 = (2 : ℝ) ^ n := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [hones_apply]
    have hones_inner (u : EuclideanSpace 𝕜 (Fin n → Fin 2)) :
        inner 𝕜 ones_n u = ∑ σ : Fin n → Fin 2, u.ofLp σ := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hones_apply]
    have hB_entry (σ τ : Fin n → Fin 2) : B σ τ = (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) := by
      simp [B, ρ₀, tensorState_def, Matrix.piKronecker_apply]
    have hB_quad (u : EuclideanSpace 𝕜 (Fin n → Fin 2)) :
        RCLike.re (inner 𝕜 u (B.toEuclideanLin u)) =
          (1 / 2 : ℝ) ^ n * ‖inner 𝕜 ones_n u‖ ^ 2 := by
      have hBu (σ : Fin n → Fin 2) :
          (B.toEuclideanLin u).ofLp σ = (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * inner 𝕜 ones_n u := by
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          hB_entry, ← Finset.mul_sum, hones_inner]
      have hinn : inner 𝕜 u (B.toEuclideanLin u) =
          (((1 / 2 : ℝ) ^ n : ℝ) : 𝕜) * (star (inner 𝕜 ones_n u) * inner 𝕜 ones_n u) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, hBu]
        rw [← Finset.mul_sum, mul_assoc, mul_comm (inner 𝕜 ones_n u)]
        congr 2
        rw [hones_inner, star_sum]
      rw [hinn, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul,
        RCLike.ofReal_re]
    let x : EuclideanSpace 𝕜 (Fin n → Fin 2) := A_sqrt.toEuclideanLin φ_n
    have hx_apply (ω : Fin n → Fin 2) : x.ofLp ω = ((∏ k : Fin n, d₁ (ω k) : ℝ) : 𝕜) := by
      simp only [x, A_sqrt, realDiag, Matrix.toLpLin_apply, hφ_apply,
        Matrix.mulVec_diagonal, ← RCLike.ofReal_mul, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
      generalize ω k = b; fin_cases b <;> simp [s, d₁] <;> norm_num
    have hones_x : inner 𝕜 ones_n x = 1 := by
      rw [hones_inner]
      simp only [hx_apply, ← RCLike.ofReal_sum]
      rw [← Fintype.prod_sum (f := fun _ : Fin n ↦ fun b : Fin 2 ↦ d₁ b)]
      have hsum1 : ∑ b : Fin 2, d₁ b = 1 := by simp [Fin.sum_univ_two, d₁]; norm_num
      simp [hsum1]
    have hx_A : RCLike.re (inner 𝕜 x (A.toEuclideanLin x)) = (193 / 625 : ℝ) ^ n := by
      have hA_diag : A = realDiag (fun ω : Fin n → Fin 2 ↦ ∏ k : Fin n, d₁ (ω k)) :=
        tensorState_realDiag n d₁
      have hAx (ω : Fin n → Fin 2) :
          (A.toEuclideanLin x).ofLp ω = ((∏ k : Fin n, (d₁ (ω k)) ^ 2 : ℝ) : 𝕜) := by
        rw [hA_diag]
        simp only [realDiag, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
          hx_apply, ← RCLike.ofReal_mul, ← Finset.prod_mul_distrib, sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, hAx,
        hx_apply, RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
        ← RCLike.ofReal_sum, RCLike.ofReal_re, ← Finset.prod_mul_distrib]
      have hcube (ω : Fin n → Fin 2) :
          (∏ k : Fin n, (d₁ (ω k)) ^ 2 * d₁ (ω k)) = ∏ k : Fin n, (d₁ (ω k)) ^ 3 :=
        Finset.prod_congr rfl fun k _ ↦ by ring
      simp_rw [hcube]
      rw [← Fintype.prod_sum (f := fun _ : Fin n ↦ fun b : Fin 2 ↦ (d₁ b) ^ 3)]
      have hsum_cube : ∑ b : Fin 2, (d₁ b) ^ 3 = 193 / 625 := by
        simp [Fin.sum_univ_two, d₁]; norm_num
      simp only [hsum_cube, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hΔ_herm : (A - (1 : ℝ) • B).IsHermitian :=
      (IsDensityMatrix.tensorState n hρ₁_d).isHermitian.sub
        ((IsDensityMatrix.tensorState n hρ₀_d).isHermitian.smul (IsSelfAdjoint.all 1))
    have horth := re_inner_compl_helstromProj_le hΔ_herm x
    have hP_eq : cfc ((Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (A - (1 : ℝ) • B) = P :=
      (helstromProj_def 1 A B).symm
    dsimp only at horth
    rw [hP_eq, one_smul] at horth
    let y := (1 - P).toEuclideanLin x
    have hy_A_nonneg : 0 ≤ RCLike.re (inner 𝕜 y (A.toEuclideanLin y)) :=
      re_inner_nonneg_of_posSemidef (IsDensityMatrix.tensorState n hρ₁_d).posSemidef y
    have hΔ_x : RCLike.re (inner 𝕜 x ((A - B).toEuclideanLin x)) =
        (193 / 625 : ℝ) ^ n - (1 / 2 : ℝ) ^ n := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, hx_A, hB_quad x, hones_x,
        norm_one, one_pow, mul_one]
    have hΔ_y : RCLike.re (inner 𝕜 y ((A - B).toEuclideanLin y)) =
        RCLike.re (inner 𝕜 y (A.toEuclideanLin y)) -
          (1 / 2 : ℝ) ^ n * ‖inner 𝕜 ones_n y‖ ^ 2 := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub, hB_quad y]
    rw [hΔ_x, hΔ_y] at horth
    have hlow1 : (1 / 2 : ℝ) ^ n - (193 / 625 : ℝ) ^ n ≤
        (1 / 2 : ℝ) ^ n * ‖inner 𝕜 ones_n y‖ ^ 2 := by linarith
    have h1P_herm : (1 - P).IsHermitian :=
      Matrix.isHermitian_one.sub (isHermitian_helstromProj 1 A B)
    have h1P_sq : (1 - P) * (1 - P) = 1 - P := by
      have hP_sq : P * P = P := helstromProj_mul_self 1
        (IsDensityMatrix.tensorState n hρ₁_d).isHermitian
        (IsDensityMatrix.tensorState n hρ₀_d).isHermitian
      calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
        _ = 1 - P := by rw [hP_sq]; abel
    have hones_y_eq : inner 𝕜 ones_n y = inner 𝕜 ((1 - P).toEuclideanLin ones_n) y := by
      rw [show y = (1 - P).toEuclideanLin x from rfl,
        inner_toEuclideanLin_left_of_isHermitian h1P_herm,
        ← toEuclideanLin_mul_apply (1 - P) (1 - P) x, h1P_sq]
    have h1P_ones_le : ‖(1 - P).toEuclideanLin ones_n‖ ^ 2 ≤ ‖ones_n‖ ^ 2 := by
      have hP_nonneg : 0 ≤ RCLike.re (inner 𝕜 ones_n (P.toEuclideanLin ones_n)) :=
        re_inner_nonneg_of_posSemidef
          (isEffect_iff_posSemidef.mp (isEffect_helstromProj 1 A B)).1 ones_n
      have hself : ‖(1 - P).toEuclideanLin ones_n‖ ^ 2 =
          RCLike.re (inner 𝕜 ((1 - P).toEuclideanLin ones_n)
            ((1 - P).toEuclideanLin ones_n)) := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      have hadj :
          inner 𝕜 ((1 - P).toEuclideanLin ones_n) ((1 - P).toEuclideanLin ones_n) =
            inner 𝕜 ones_n ((1 - P).toEuclideanLin ones_n) := by
        rw [inner_toEuclideanLin_left_of_isHermitian h1P_herm,
          ← toEuclideanLin_mul_apply (1 - P) (1 - P) ones_n, h1P_sq]
      have hone :
          (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) 𝕜).toEuclideanLin ones_n = ones_n := by
        ext ω; simp [Matrix.toEuclideanLin]
      rw [hself, hadj, map_sub, LinearMap.sub_apply, hone, inner_sub_right, map_sub,
        inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      linarith
    have hcs_sq : ‖inner 𝕜 ones_n y‖ ^ 2 ≤ (2 : ℝ) ^ n * ‖y‖ ^ 2 := by
      rw [hones_y_eq]
      have hcs : ‖inner 𝕜 ((1 - P).toEuclideanLin ones_n) y‖ ≤
          ‖(1 - P).toEuclideanLin ones_n‖ * ‖y‖ :=
        norm_inner_le_norm ((1 - P).toEuclideanLin ones_n) y
      have hnn : 0 ≤ ‖inner 𝕜 ((1 - P).toEuclideanLin ones_n) y‖ := norm_nonneg _
      have hsq := pow_le_pow_left₀ hnn hcs 2
      rw [mul_pow] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (h1P_ones_le.trans_eq hones_sq) (sq_nonneg _))
    have hy_low : (1 / 2 : ℝ) ^ n - (193 / 625 : ℝ) ^ n ≤ ‖y‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hcs_sq (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n)
      have hcancel : (1 / 2 : ℝ) ^ n * ((2 : ℝ) ^ n * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      rw [hcancel] at hmul
      exact hlow1.trans hmul
    have hy_comp : y = ((1 - P) * A_sqrt).toEuclideanLin φ_n :=
      (toEuclideanLin_mul_apply (1 - P) A_sqrt φ_n).symm
    have hy_tr : ‖y‖ ^ 2 ≤ 1 - detectionRate P A := by
      rw [hy_comp]
      refine (norm_sq_toEuclideanLin_le_re_trace_conjTranspose_mul
        ((1 - P) * A_sqrt) hφ_norm).trans_eq ?_
      have hprod_eq : ((1 - P) * A_sqrt)ᴴ * ((1 - P) * A_sqrt) =
          A_sqrt * ((1 - P) * A_sqrt) := by
        rw [Matrix.conjTranspose_mul, hAsqrt_herm.eq, h1P_herm.eq]
        calc A_sqrt * (1 - P) * ((1 - P) * A_sqrt)
            = A_sqrt * ((1 - P) * (1 - P) * A_sqrt) := by simp only [Matrix.mul_assoc]
          _ = A_sqrt * ((1 - P) * A_sqrt) := by rw [h1P_sq]
      rw [hprod_eq, Matrix.trace_mul_comm A_sqrt ((1 - P) * A_sqrt),
        Matrix.mul_assoc, hAsqrt_sq, ← one_sub_detectionRate_eq
          (IsDensityMatrix.tensorState n hρ₁_d)]
    exact hy_low.trans hy_tr
  have hmiss_ge_half (n : ℕ) (hn : 2 ≤ n) :
      (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n ≤
        1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
          (tensorState n ρ₁) := by
    have hratio : (193 / 625 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      have hrw : (193 / 625 : ℝ) ^ n = (386 / 625 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]; congr 1; norm_num
      rw [hrw]
      have hpow_le : (386 / 625 : ℝ) ^ n ≤ (386 / 625 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hsq_le : (386 / 625 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
      exact mul_le_mul_of_nonneg_right (hpow_le.trans hsq_le) (pow_nonneg (by norm_num) n)
    linarith [hmiss_ge_diff n]
  have h17_strict (n : ℕ) (hn : 17 ≤ n) :
      Real.exp (-(n : ℝ) * (Matrix.relativeEntropy ρ₀ ρ₁).toReal) <
        1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
          (tensorState n ρ₁) := by
    have htoReal : (Matrix.relativeEntropy ρ₀ ρ₁).toReal = Real.log (25 / 12) := by
      rw [hrel_ρ₀_ρ₁, EReal.toReal_coe]
    have hexp_eq : Real.exp (-(n : ℝ) * Real.log (25 / 12)) = (12 / 25 : ℝ) ^ n := by
      have hlog_inv : -Real.log (25 / 12) = Real.log (12 / 25) := by
        rw [← Real.log_inv]; norm_num
      have hmul : -(n : ℝ) * Real.log (25 / 12) = (n : ℝ) * Real.log (12 / 25) := by
        rw [← hlog_inv]; ring
      rw [hmul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 12 / 25)]
    rw [htoReal, hexp_eq]
    have hlt : (12 / 25 : ℝ) ^ n < (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
      have hrw : (12 / 25 : ℝ) ^ n = (24 / 25 : ℝ) ^ n * (1 / 2 : ℝ) ^ n := by
        rw [← mul_pow]; congr 1; norm_num
      rw [hrw]
      have hpow_le : (24 / 25 : ℝ) ^ n ≤ (24 / 25 : ℝ) ^ 17 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have h17_lt : (24 / 25 : ℝ) ^ 17 < 1 / 2 := by norm_num
      exact mul_lt_mul_of_pos_right (hpow_le.trans_lt h17_lt) (pow_pos (by norm_num) n)
    exact hlt.trans_le (hmiss_ge_half n (by omega))
  have h34_rate (n : ℕ) (hn : 34 ≤ n) :
      -(Matrix.relativeEntropy ρ₀ ρ₁).toReal + Real.log (25 / 24) / 2 ≤
        (n : ℝ)⁻¹ * Real.log
          (1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
            (tensorState n ρ₁)) := by
    have htoReal : (Matrix.relativeEntropy ρ₀ ρ₁).toReal = Real.log (25 / 12) := by
      rw [hrel_ρ₀_ρ₁, EReal.toReal_coe]
    rw [htoReal]
    have h17_num : (2 : ℝ) < (25 / 24 : ℝ) ^ 17 := by norm_num
    have hlog2_lt : Real.log 2 < 17 * Real.log (25 / 24) := by
      have h := Real.log_lt_log (by norm_num) h17_num
      rwa [Real.log_pow] at h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_le : Real.log 2 / (n : ℝ) ≤ Real.log (25 / 24) / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      have hn34 : (34 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos_log : 0 < Real.log (25 / 24) := Real.log_pos (by norm_num)
      nlinarith
    have hmiss_low := hmiss_ge_half n (by omega)
    have hlog_mono :
        Real.log ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) ≤
          Real.log (1 - detectionRate (helstromProj 1 (tensorState n ρ₁) (tensorState n ρ₀))
            (tensorState n ρ₁)) :=
      Real.log_le_log (mul_pos (by norm_num) (pow_pos (by norm_num) n)) hmiss_low
    have hlog_half_pow :
        (n : ℝ)⁻¹ * Real.log ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) =
          -Real.log 2 - Real.log 2 / (n : ℝ) := by
      have hp : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ (n + 1))⁻¹ := by
        have h12 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
        rw [h12, inv_pow, ← mul_inv, ← pow_succ']
      rw [hp, Real.log_inv, Real.log_pow]
      push_cast; field_simp [hn_pos.ne']; ring
    have hsplit_25_12 : Real.log (25 / 12) = Real.log 2 + Real.log (25 / 24) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; congr 1; norm_num
    have hmul_mono := mul_le_mul_of_nonneg_left hlog_mono (inv_nonneg.mpr hn_pos.le)
    rw [hlog_half_pow] at hmul_mono
    linarith
  have hgap_pos : 0 < Real.log (25 / 24) / 2 :=
    half_pos (Real.log_pos (by norm_num))
  exact ⟨ρ₁, ρ₀, hρ₁_pd, hρ₁_d, hρ₀_d, hnot_comm, hsanov_set, hrel_ρ₀_ρ₁,
    hmiss_ge_half, h17_strict, h34_rate, hgap_pos⟩

end NoncommutingMissRateGap

end TheoremOneDiscrepancies

end Papers.arxiv_2212_02314
