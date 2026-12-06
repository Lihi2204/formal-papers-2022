module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isin M. Balci, Efstathios Bakolas, "Exact
   SDP Formulation for Discrete-Time Covariance Steering with Wasserstein Terminal Cost",
   arXiv:2205.10740, https://arxiv.org/abs/2205.10740. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10740.DeterministicOptimality

/-!
# Section 6 Numerical Witnesses and Source Discrepancy Counterexamples

Collects (1) joint intended-domain non-vacuity witnesses built from the Section 6 numerical
experiment systems of Balci–Bakolas (`arXiv:2205.10740v1`), proving simultaneously all hypotheses
of Problem 1, Lemma 1, Theorem 1, Theorem 2, and Theorem 3 alongside concrete policy and SDP
inhabitants; and (2) compiling counterexamples on canonical carriers witnessing every mathematical
erratum identified in `arXiv:2205.10740v1`.

## Main declarations

- Section 6 non-vacuity witnesses:
  - `sec6Problem`, `sec6Problem_isUnit_A`, `sec6Problem_posDef_R`, `sec6Problem_posDef_S₀`,
    `sec6Problem_posDef_W`, `sec6Problem_posDef_Sd`, `sec6Problem_nonSingularStateCov`,
    `sec6Theorem3_hypotheses_joint`: full parameter bundle for `main.tex` lines 681–687 (`N = 60`,
    `λ = 0.5`).
  - `doubleIntegratorProblem`, `doubleIntegratorProblem_isUnit_A`,
    `doubleIntegratorProblem_posDef_S₀`, `doubleIntegratorProblem_posDef_R`,
    `doubleIntegratorProblem_posSemidef_W`, `doubleIntegratorProblem_posDef_Sd`: 2D/3D double
    integrator family from `main.tex` line 689 (`Δt = 0.05`, `n = 2, 3`).
- Source discrepancy counterexamples (`README.md#formalization-notes`):
  - `erratum_eq9b_counterexample`: Eq. (9b) (`main.tex` line 195) sign typo
    `Θ (I - G_u Θ)⁻¹ ≠ K`.
  - `erratum_thm1_singular_stateCov_witness`: failure of Assumption 1 (`NonSingularStateCov`) under
    Problem 1's `W_k ⪰ 0` assumption and failure of `(Σ_k)⁻¹`, contrasted with pseudoinverse
    matching (`equivalence_policies_pseudoInv`).
  - `erratum_eq21_missing_transpose_counterexample`: Eq. (21) (`main.tex` line 407) missing
    transpose `tr(R_k (K_k Σ_k K_k + Q_k)) ≠ tr(R_k (K_k Σ_k K_kᵀ + Q_k))`.
  - `erratum_lemma3_singular_M_counterexample` & `erratum_lemma3_square_not_monotone`: Lemma 3
    (`main.tex` lines 454–498) singular `M = 0` unboundedness and failure of `X ↦ X²` Löwner
    monotonicity / forward Eq. (26a) equivalence.
  - `erratum_thm2_singular_sigma_counterexample` &
    `erratum_thm2_nonunique_minimizer_counterexample`: Theorem 2 (`main.tex` lines 523–542) forced
    singular `Σ₁'' = 0` and non-unique NLP/SDP covariance minimizers breaking
    `K'_k = P''_k (Σ''_k)⁻¹` and `Q'_k = M''_k - P''_k (Σ''_k)⁻¹ P''_kᵀ` (also showing necessity of
    `IsUnit (P.A k)` in Theorem 3).
  - `erratum_eq32b_weak_duality_fails` & `erratum_thm3_dual_unattained`: Theorem 3 proof (`main.tex`
    lines 598–659) failure of weak duality under literal Eq. (32b) `Q₁₁ = R - Y H Yᵀ`, and
    unattained dual supremum / empty complementary slackness at boundary points of the corrected
    dual Eq. (32).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2205_10740

/-! ### 1. Non-Singular State Covariance Under Positive-Definite Noise -/

section NonSingularStateCovCriterion

variable {N : ℕ} {ι κ : Type*}

/-- General sufficiency criterion: for any Problem 1 instance with `Σ₀ ≻ 0` and `W_k ≻ 0`
(for all `k`), Assumption 1 (`NonSingularStateCov P`) holds unconditionally over all `π ∈ Π₁`. -/
theorem nonSingularStateCov_of_posDef [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (P : CovarianceSteeringProblem N ι κ)
    (hS₀ : P.S₀.PosDef) (hW : ∀ k : Fin N, (P.W k).PosDef) :
    NonSingularStateCov P := by
  rw [nonSingularStateCov_iff]
  intro π k
  have hmom := equivalence_policies_causal_pseudoInv P hS₀.posSemidef
    (fun j ↦ (hW j).posSemidef) (π.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π) (memLp_controlSeq_stateHistory P π)
  let π₂ := matchedRandomizedPolicyCausal P (π.toCausalPolicy P)
    (memLp_stateSeq_stateHistory P π) (memLp_controlSeq_stateHistory P π)
  have hcov : TauCeti.covMatrix
      ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω k) =
      randStateCov P π₂.K π₂.Q k := by
    rw [hmom.2.2.1 k,
      covMatrix_stateSeq_randomized P hS₀.posSemidef (fun j ↦ (hW j).posSemidef) π₂ k]
  rw [hcov]
  exact randStateCov_posDef_of_posDef P hS₀ hW π₂.K π₂.posSemidef_Q k

end NonSingularStateCovCriterion

/-! ### 2. Joint Intended-Domain Witnesses (Section 6) -/

section Section6Witnesses

/-- Concrete 2-state, 1-control discrete-time system from Section 6 (`main.tex` lines 681–687):
`A = [[1, 0.175], [-0.343, 1]]`, `B = [[0.789], [0.415]]`, `W = 0.5 I₂`, `R = 1`,
`μ₀ = [4, 3]ᵀ`, `Σ₀ = I₂`, `μ_d = 0`, `Σ_d = [[3, -2], [-2, 3]]`. -/
def sec6Problem (N : ℕ) (lam : ℝ) : CovarianceSteeringProblem N (Fin 2) (Fin 1) where
  A _ := !![(1 : ℝ), 175 / 1000; -343 / 1000, 1]
  B _ := !![(789 / 1000 : ℝ); 415 / 1000]
  W _ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  R _ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  μ₀ := WithLp.toLp 2 ![4, 3]
  S₀ := (1 : Matrix (Fin 2) (Fin 2) ℝ)
  μd := 0
  Sd := !![(3 : ℝ), -2; -2, 3]
  lam := lam

lemma sec6Problem_isUnit_A (N : ℕ) (lam : ℝ) (k : Fin N) :
    IsUnit ((sec6Problem N lam).A k) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : ((sec6Problem N lam).A k).det = 1 + (175 / 1000 : ℝ) * (343 / 1000) := by
    rw [Matrix.det_fin_two]
    simp [sec6Problem]
    ring
  rw [hdet]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

lemma sec6Problem_posDef_R (N : ℕ) (lam : ℝ) (k : Fin N) :
    ((sec6Problem N lam).R k).PosDef :=
  Matrix.PosDef.one

lemma sec6Problem_posDef_S₀ (N : ℕ) (lam : ℝ) :
    (sec6Problem N lam).S₀.PosDef :=
  Matrix.PosDef.one

lemma sec6Problem_posDef_W (N : ℕ) (lam : ℝ) (k : Fin N) :
    ((sec6Problem N lam).W k).PosDef :=
  Matrix.PosDef.one.smul (by norm_num)

lemma sec6Problem_posDef_Sd (N : ℕ) (lam : ℝ) :
    (sec6Problem N lam).Sd.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sec6Problem]
  · have hq : star x ⬝ᵥ (sec6Problem N lam).Sd *ᵥ x =
        2 * (x 0 - x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sec6Problem]
      ring
    rw [hq]
    by_contra hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    apply hx
    ext i
    fin_cases i <;> simp [h0, h1]

lemma sec6Problem_nonSingularStateCov (N : ℕ) (lam : ℝ) :
    NonSingularStateCov (sec6Problem N lam) :=
  nonSingularStateCov_of_posDef (sec6Problem N lam)
    (sec6Problem_posDef_S₀ N lam) (sec6Problem_posDef_W N lam)

/-- Explicit admissible state-history policy for `sec6Problem` (`v = 0`, unit step-0 feedback). -/
def sec6StateHistoryPolicy (N : ℕ) : StateHistoryPolicy N (Fin 2) (Fin 1) where
  v _ := 0
  K _ _ := !![(-1 / 2 : ℝ), 0]

/-- Explicit admissible randomized policy for `sec6Problem`. -/
def sec6RandomizedPolicy (N : ℕ) : RandomizedPolicy N (Fin 2) (Fin 1) where
  v _ := 0
  K _ := !![(-1 / 2 : ℝ), 0]
  Q _ := (1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  posSemidef_Q _ := Matrix.PosSemidef.one.smul (by norm_num)

/-- Explicit SDP feasible point for `sec6Problem N (1 / 2)`. -/
def sec6SdpFeasible (N : ℕ) (lam : ℝ) : SdpFeasible (sec6Problem N lam) :=
  SdpFeasible.ofRandomized (sec6Problem N lam)
    (sec6Problem_posDef_S₀ N lam).posSemidef
    (fun k ↦ (sec6Problem_posDef_W N lam k).posSemidef)
    (sec6Problem_posDef_Sd N lam)
    (sec6RandomizedPolicy N)

/-- Joint non-vacuity theorem for the paper's `N = 60, λ = 0.5` Section 6 benchmark system:
all standing Problem 1 hypotheses, Assumption 1 (`NonSingularStateCov`), Theorem 3's
invertibility hypothesis `IsUnit (P.A k)`, and the exact objective / DCP / Bures–SDP identities
hold jointly on a single non-trivial domain instance with concrete `Π₁`, `Π₂`, and `SdpFeasible`
inhabitants. -/
theorem sec6Theorem3_hypotheses_joint :
    let P := sec6Problem 60 (1 / 2)
    (∀ k, IsUnit (P.A k)) ∧
    (∀ k, (P.R k).PosDef) ∧
    P.S₀.PosDef ∧
    (∀ k, (P.W k).PosDef) ∧
    P.Sd.PosDef ∧
    0 < P.lam ∧
    NonSingularStateCov P ∧
    Nonempty (StateHistoryPolicy 60 (Fin 2) (Fin 1)) ∧
    Nonempty (RandomizedPolicy 60 (Fin 2) (Fin 1)) ∧
    Nonempty (SdpFeasible P) ∧
    realObjective P ((sec6StateHistoryPolicy 60).toCausalPolicy P) =
      dcpJ P (concatV (sec6StateHistoryPolicy 60).v)
        (qParamOfGain P (sec6StateHistoryPolicy 60).gainMat) ∧
    sdpObjective P (sec6SdpFeasible 60 (1 / 2)) =
      nlpObjective P (sec6RandomizedPolicy 60) := by
  let P := sec6Problem 60 (1 / 2)
  refine ⟨sec6Problem_isUnit_A 60 (1 / 2), sec6Problem_posDef_R 60 (1 / 2),
    sec6Problem_posDef_S₀ 60 (1 / 2), sec6Problem_posDef_W 60 (1 / 2),
    sec6Problem_posDef_Sd 60 (1 / 2), by norm_num [P, sec6Problem],
    sec6Problem_nonSingularStateCov 60 (1 / 2),
    ⟨sec6StateHistoryPolicy 60⟩, ⟨sec6RandomizedPolicy 60⟩, ⟨sec6SdpFeasible 60 (1 / 2)⟩,
    ?_, ?_⟩
  · exact realObjective_stateHistory_eq_dcpJ P
      (sec6Problem_posDef_S₀ 60 (1 / 2)).posSemidef
      (fun k ↦ (sec6Problem_posDef_W 60 (1 / 2) k).posSemidef)
      (sec6Problem_posDef_Sd 60 (1 / 2)).posSemidef
      (sec6StateHistoryPolicy 60)
  · exact sdpObjective_ofRandomized P
      (sec6Problem_posDef_S₀ 60 (1 / 2)).posSemidef
      (fun k ↦ (sec6Problem_posDef_W 60 (1 / 2) k).posSemidef)
      (sec6Problem_posDef_Sd 60 (1 / 2))
      (sec6RandomizedPolicy 60)

/-- General `n`-dimensional double integrator system from Section 6 (`main.tex` line 689):
`A_k = [[I_n, Δt I_n], [0, I_n]]`, `B_k = [[0], [I_n]]`, with positive-definite `R_k = I_n`,
`Σ₀ = I_{2n}`, `Σ_d = I_{2n}`, and `W_k = [[0, 0], [0, I_n]]`. -/
def doubleIntegratorProblem (N n : ℕ) (dt lam : ℝ) :
    CovarianceSteeringProblem N (Fin n ⊕ Fin n) (Fin n) where
  A _ := Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (dt • (1 : Matrix (Fin n) (Fin n) ℝ))
    0 (1 : Matrix (Fin n) (Fin n) ℝ)
  B _ := Matrix.fromRows (0 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)
  W _ := Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)
  R _ := (1 : Matrix (Fin n) (Fin n) ℝ)
  μ₀ := 0
  S₀ := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  μd := 0
  Sd := (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  lam := lam

lemma doubleIntegratorProblem_isUnit_A (N n : ℕ) (dt lam : ℝ) (k : Fin N) :
    IsUnit ((doubleIntegratorProblem N n dt lam).A k) := by
  let invA : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) ((-dt) • (1 : Matrix (Fin n) (Fin n) ℝ))
      0 (1 : Matrix (Fin n) (Fin n) ℝ)
  refine isUnit_iff_exists.mpr ⟨invA, ?_, ?_⟩
  · rw [doubleIntegratorProblem, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  · rw [doubleIntegratorProblem, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp

lemma doubleIntegratorProblem_posDef_R (N n : ℕ) (dt lam : ℝ) (k : Fin N) :
    ((doubleIntegratorProblem N n dt lam).R k).PosDef :=
  Matrix.PosDef.one

lemma doubleIntegratorProblem_posDef_S₀ (N n : ℕ) (dt lam : ℝ) :
    (doubleIntegratorProblem N n dt lam).S₀.PosDef :=
  Matrix.PosDef.one

lemma doubleIntegratorProblem_posDef_Sd (N n : ℕ) (dt lam : ℝ) :
    (doubleIntegratorProblem N n dt lam).Sd.PosDef :=
  Matrix.PosDef.one

lemma doubleIntegratorProblem_posSemidef_W (N n : ℕ) (dt lam : ℝ) (k : Fin N) :
    ((doubleIntegratorProblem N n dt lam).W k).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, doubleIntegratorProblem]
    simp [Matrix.fromBlocks_transpose]
  · have hq : star x ⬝ᵥ (doubleIntegratorProblem N n dt lam).W k *ᵥ x =
        (x ∘ Sum.inr) ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (x ∘ Sum.inr)) := by
      simp only [doubleIntegratorProblem, star_trivial, dotProduct, Matrix.mulVec,
        Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        mul_zero, Finset.sum_const_zero, zero_add, add_zero, Function.comp_apply]
    rw [hq]
    simpa only [star_trivial] using
      (Matrix.PosSemidef.one (n := Fin n) (R := ℝ)).dotProduct_mulVec_nonneg (x ∘ Sum.inr)

/-- Non-vacuity check for the 2D and 3D double integrator benchmarks (`N = 60`, `Δt = 0.05`,
`λ = 0.5`). -/
theorem doubleIntegrator_2d_3d_joint :
    (∀ k : Fin 60, IsUnit ((doubleIntegratorProblem 60 2 (1 / 20) (1 / 2)).A k)) ∧
    (∀ k : Fin 60, IsUnit ((doubleIntegratorProblem 60 3 (1 / 20) (1 / 2)).A k)) ∧
    (doubleIntegratorProblem 60 2 (1 / 20) (1 / 2)).S₀.PosDef ∧
    (doubleIntegratorProblem 60 3 (1 / 20) (1 / 2)).Sd.PosDef :=
  ⟨doubleIntegratorProblem_isUnit_A 60 2 (1 / 20) (1 / 2),
    doubleIntegratorProblem_isUnit_A 60 3 (1 / 20) (1 / 2),
    doubleIntegratorProblem_posDef_S₀ 60 2 (1 / 20) (1 / 2),
    doubleIntegratorProblem_posDef_Sd 60 3 (1 / 20) (1 / 2)⟩

end Section6Witnesses

/-! ### 3. Compiling Counterexamples for Source Discrepancies -/

section ErrataCounterexamples

/-- Helper problem for the Eq. (9b) counterexample (`N = 2`, 1D integrator). -/
def erratumEq9bProblem : CovarianceSteeringProblem 2 (Fin 1) (Fin 1) where
  A _ := 1
  B _ := 1
  W _ := 1
  R _ := 1
  μ₀ := 0
  S₀ := 1
  μd := 0
  Sd := 1
  lam := 1

/-- Helper state-history policy for the Eq. (9b) counterexample (`K_{0,0} = 1`, `K_{1,1} = 1`). -/
def erratumEq9bPolicy : StateHistoryPolicy 2 (Fin 1) (Fin 1) where
  v _ := 0
  K k τ := if k.1 = 0 then (1 : Matrix (Fin 1) (Fin 1) ℝ) else if τ.1 = 1 then 1 else 0

private lemma erratumEq9b_gainMat_eq :
    erratumEq9bPolicy.gainMat =
      Matrix.of fun (jk : Fin 1 × Fin 2) (iτ : Fin 1 × Fin 3) ↦
        if (jk.2.1 = 0 ∧ iτ.2.1 = 0) ∨ (jk.2.1 = 1 ∧ iτ.2.1 = 1) then (1 : ℝ) else 0 := by
  ext ⟨j, k⟩ ⟨i, τ⟩
  fin_cases j; fin_cases i; fin_cases k <;> fin_cases τ <;>
    simp [StateHistoryPolicy.gainMat_apply, erratumEq9bPolicy]

private lemma erratumEq9b_guMat_entry (τ : Fin 3) (k : Fin 2) :
    guMat erratumEq9bProblem (0, τ) (0, k) =
      if (τ.1 = 1 ∧ k.1 = 0) ∨ (τ.1 = 2 ∧ (k.1 = 0 ∨ k.1 = 1)) then (1 : ℝ) else 0 := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun r ↦ if r = k then WithLp.toLp 2 ![1] else 0
  have hmean := concatStateMean_eq erratumEq9bProblem v
  have h0 : (gammaMat erratumEq9bProblem).toEuclideanLin erratumEq9bProblem.μ₀ = 0 := by
    change (gammaMat erratumEq9bProblem).toEuclideanLin 0 = 0
    exact map_zero _
  rw [h0, zero_add] at hmean
  have hlhs : (guMat erratumEq9bProblem).toEuclideanLin (concatV v) (0, τ) =
      guMat erratumEq9bProblem (0, τ) (0, k) := by
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have h1 : ∀ j : Fin 1, (∑ k' : Fin 2, guMat erratumEq9bProblem (0, τ) (j, k') *
        concatV v (j, k')) =
        ∑ k' : Fin 2, guMat erratumEq9bProblem (0, τ) (j, k') * v k' j := fun j ↦ by
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [concatV_apply]
    simp_rw [h1]
    rw [Finset.sum_eq_single (0 : Fin 1) (fun j _ hj ↦ by fin_cases j; contradiction)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single k]
    · simp [v]
    · intro k' _ hk'; simp [v, hk']
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hrhs : concatStateMean erratumEq9bProblem v (0, τ) = stateMean erratumEq9bProblem v τ 0 :=
    concatStateMean_apply erratumEq9bProblem v 0 τ
  have hev := congrFun (congrArg WithLp.ofLp hmean) (0, τ)
  change concatStateMean erratumEq9bProblem v (0, τ) =
    (guMat erratumEq9bProblem).toEuclideanLin (concatV v) (0, τ) at hev
  rw [hlhs, hrhs] at hev
  rw [← hev]
  have hs0 : stateMean erratumEq9bProblem v 0 0 = 0 := by rw [stateMean_zero]; rfl
  have hs1 : stateMean erratumEq9bProblem v 1 0 = v 0 0 := by
    have h1 : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [h1, stateMean_succ]
    change ((erratumEq9bProblem.A 0).toEuclideanLin (stateMean erratumEq9bProblem v 0) +
      (erratumEq9bProblem.B 0).toEuclideanLin (v 0)) 0 = v 0 0
    have hA0 : erratumEq9bProblem.A 0 = 1 := rfl
    have hB0 : erratumEq9bProblem.B 0 = 1 := rfl
    rw [hA0, hB0, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.add_apply, hs0, zero_add]
    rfl
  have hs2 : stateMean erratumEq9bProblem v 2 0 = v 0 0 + v 1 0 := by
    have h2 : (2 : Fin 3) = (1 : Fin 2).succ := rfl
    rw [h2, stateMean_succ]
    change ((erratumEq9bProblem.A 1).toEuclideanLin (stateMean erratumEq9bProblem v 1) +
      (erratumEq9bProblem.B 1).toEuclideanLin (v 1)) 0 = v 0 0 + v 1 0
    have hA1 : erratumEq9bProblem.A 1 = 1 := rfl
    have hB1 : erratumEq9bProblem.B 1 = 1 := rfl
    rw [hA1, hB1, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.add_apply, hs1]
    rfl
  fin_cases τ
  · change stateMean erratumEq9bProblem v 0 0 = _
    rw [hs0]; fin_cases k <;> simp
  · change stateMean erratumEq9bProblem v 1 0 = _
    rw [hs1]; fin_cases k <;> simp [v]
  · change stateMean erratumEq9bProblem v 2 0 = _
    rw [hs2]; fin_cases k <;> simp [v]

private lemma erratumEq9b_guMat_eq :
    guMat erratumEq9bProblem =
      Matrix.of fun (iτ : Fin 1 × Fin 3) (jk : Fin 1 × Fin 2) ↦
        if (iτ.2.1 = 1 ∧ jk.2.1 = 0) ∨ (iτ.2.1 = 2 ∧ (jk.2.1 = 0 ∨ jk.2.1 = 1)) then (1 : ℝ)
        else 0 := by
  ext ⟨i, τ⟩ ⟨j, k⟩
  fin_cases i; fin_cases j
  exact erratumEq9b_guMat_entry τ k

/-- **Erratum 1 — Eq. `\eqref{eq:variable-transformation1-eq2}` (`main.tex` line 195)**:
The paper writes `K = Θ (I - G_u Θ)⁻¹` as the inverse of `Θ = K (I - G_u K)⁻¹`. For a `N = 2`
scalar system (`A_k = B_k = 1`, `K_{0,0} = 1`, `K_{1,1} = 1`, zero elsewhere), `(I - G_u Θ)` is
invertible yet `Θ (I - G_u Θ)⁻¹ ≠ K` (its `(1, 0)` block equals `2` rather than `0`), while the
corrected formula `gainOfQParam P Θ = Θ (I + G_u Θ)⁻¹` recovers `K` identically. -/
theorem erratum_eq9b_counterexample :
    let P := erratumEq9bProblem
    let K := erratumEq9bPolicy.gainMat
    let Θ := qParamOfGain P K
    IsUnit (1 - guMat P * Θ) ∧
    gainOfQParam P Θ = K ∧
    Θ * (1 - guMat P * Θ)⁻¹ ≠ K := by
  let P := erratumEq9bProblem
  let K := erratumEq9bPolicy.gainMat
  let Θ := qParamOfGain P K
  have hK_cau : IsCausalTimeBlock K := erratumEq9bPolicy.isCausalTimeBlock_gainMat
  have hgain : gainOfQParam P Θ = K := gainOfQParam_qParamOfGain P hK_cau
  have hguK : guMat P * K =
      Matrix.of fun (a : Fin 1 × Fin 3) (b : Fin 1 × Fin 3) ↦
        if (a.2.1 = 1 ∧ b.2.1 = 0) ∨ (a.2.1 = 2 ∧ (b.2.1 = 0 ∨ b.2.1 = 1)) then (1 : ℝ)
        else 0 := by
    change guMat erratumEq9bProblem * erratumEq9bPolicy.gainMat = _
    rw [erratumEq9b_guMat_eq, erratumEq9b_gainMat_eq]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hinv_sub : (1 - guMat P * K)⁻¹ =
      Matrix.of fun (a : Fin 1 × Fin 3) (b : Fin 1 × Fin 3) ↦
        if a.2.1 = b.2.1 then (1 : ℝ)
        else if (a.2.1 = 1 ∧ b.2.1 = 0) ∨ (a.2.1 = 2 ∧ b.2.1 = 1) then 1
        else if a.2.1 = 2 ∧ b.2.1 = 0 then 2 else 0 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.sub_mul, Matrix.one_mul, hguK]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  have hΘ_eq : Θ =
      Matrix.of fun (jk : Fin 1 × Fin 2) (iτ : Fin 1 × Fin 3) ↦
        if (jk.2.1 = 0 ∧ iτ.2.1 = 0) ∨ (jk.2.1 = 1 ∧ (iτ.2.1 = 0 ∨ iτ.2.1 = 1)) then (1 : ℝ)
        else 0 := by
    have hqdef : Θ = K * (1 - guMat P * K)⁻¹ := qParamOfGain_def P K
    rw [hqdef, hinv_sub]
    change erratumEq9bPolicy.gainMat * _ = _
    rw [erratumEq9b_gainMat_eq]
    ext ⟨j, k⟩ ⟨i, τ⟩
    fin_cases j; fin_cases i
    fin_cases k <;> fin_cases τ <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hguΘ : guMat P * Θ =
      Matrix.of fun (a : Fin 1 × Fin 3) (b : Fin 1 × Fin 3) ↦
        if (a.2.1 = 1 ∧ b.2.1 = 0) ∨ (a.2.1 = 2 ∧ b.2.1 = 1) then (1 : ℝ)
        else if a.2.1 = 2 ∧ b.2.1 = 0 then 2 else 0 := by
    change guMat erratumEq9bProblem * Θ = _
    rw [erratumEq9b_guMat_eq, hΘ_eq]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  let S : Matrix (Fin 1 × Fin 3) (Fin 1 × Fin 3) ℝ :=
    Matrix.of fun a b ↦
      if a.2.1 = b.2.1 then 1
      else if (a.2.1 = 1 ∧ b.2.1 = 0) ∨ (a.2.1 = 2 ∧ b.2.1 = 1) then 1
      else if a.2.1 = 2 ∧ b.2.1 = 0 then 3 else 0
  have hleft : (1 - guMat P * Θ) * S = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hguΘ]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j
    fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  have hright : S * (1 - guMat P * Θ) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hguΘ]
    ext ⟨i, a⟩ ⟨j, b⟩
    fin_cases i; fin_cases j
    fin_cases a <;> fin_cases b <;>
      simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    norm_num
  have hunit : IsUnit (1 - guMat P * Θ) := isUnit_iff_exists.mpr ⟨S, hleft, hright⟩
  have hinv_minus : (1 - guMat P * Θ)⁻¹ = S := Matrix.inv_eq_right_inv hleft
  have hne : Θ * (1 - guMat P * Θ)⁻¹ ≠ K := by
    intro heq
    have hent := congrFun (congrFun heq (0, (1 : Fin 2))) (0, (0 : Fin 3))
    rw [hinv_minus, hΘ_eq] at hent
    change _ = erratumEq9bPolicy.gainMat (0, (1 : Fin 2)) (0, (0 : Fin 3)) at hent
    rw [erratumEq9b_gainMat_eq] at hent
    simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three] at hent
  exact ⟨hunit, hgain, hne⟩

/-- Helper Problem 1 instance (`W_k = 0 ⪰ 0`, `Σ₀ = I₂ ≻ 0`) showing Assumption 1 can fail under
Problem 1's standing assumptions (`main.tex` line 141 vs Theorem 1 lines 362–385). -/
def erratumThm1Problem : CovarianceSteeringProblem 2 (Fin 2) (Fin 2) where
  A _ := 1
  B _ := 1
  W _ := 0
  R _ := 1
  μ₀ := 0
  S₀ := 1
  μd := 0
  Sd := 1
  lam := 1

/-- Helper state-history policy driving the step-1 state covariance to a rank-1 projection. -/
def erratumThm1Policy : StateHistoryPolicy 2 (Fin 2) (Fin 2) where
  v _ := 0
  K k τ :=
    if k.1 = 0 then !![(-1 / 2 : ℝ), 1 / 2; 1 / 2, -1 / 2]
    else if τ.1 = 1 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else 0

/-- **Erratum 2 — Theorem 1 (`main.tex` lines 362–385) omits Assumption 1 while invoking Lemma 1**:
Under Problem 1's standing hypotheses (`Σ₀, Σ_d, R_k ≻ 0`, `W_k ⪰ 0`, `λ > 0`), Assumption 1
(`NonSingularStateCov`) fails (`Σ₁` is rank-1 singular with `det Σ₁ = 0`). Consequently Lemma 1's
inverse `(Σ₁)⁻¹` does not exist (`¬ IsUnit Σ₁`), whereas the unconditional pseudoinverse matching
(`equivalence_policies_pseudoInv`) matches all moments and validates Theorem 1
(`optimal_randomized_le_stateHistory`). -/
theorem erratum_thm1_singular_stateCov_witness :
    let P := erratumThm1Problem
    let π := erratumThm1Policy
    let S₁ := TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 1)
    let S₂ := TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 2)
    P.S₀.PosDef ∧ P.Sd.PosDef ∧ (∀ k, (P.R k).PosDef) ∧ (∀ k, (P.W k).PosSemidef) ∧
    0 < P.lam ∧ ¬ NonSingularStateCov P ∧ ¬ S₁.PosDef ∧ ¬ IsUnit S₁ ∧
    ∃ π₂ : RandomizedPolicy 2 (Fin 2) (Fin 2),
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω 1) = S₁ ∧
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π₂.toCausalPolicy P) ω 2) =
        S₂ := by
  let P := erratumThm1Problem
  let π := erratumThm1Policy
  have hS₀ : P.S₀.PosDef := Matrix.PosDef.one
  have hSd : P.Sd.PosDef := Matrix.PosDef.one
  have hR : ∀ k, (P.R k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hW : ∀ k, (P.W k).PosSemidef := fun _ ↦ Matrix.PosSemidef.zero
  have hS₁_calc :
      TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 1) =
        !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] := by
    have hX0 := memLp_stateSeq_stateHistory P π 0
    have hU0 := memLp_controlSeq_stateHistory P π 0
    have heq : (1 : Fin 3) = (0 : Fin 2).succ := rfl
    rw [heq, covMatrix_stateSeq_succ_causal P hS₀.posSemidef hW (π.toCausalPolicy P) 0 hX0 hU0]
    have hS0_cov :
        TauCeti.covMatrix ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 0) =
          1 := by
      have h0 : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 0) = initStateRV :=
        funext fun ω ↦ stateSeq_zero P _ ω
      rw [h0, map_initStateRV_noiseMeasure P hS₀.posSemidef hW,
        TauCeti.Probability.covMatrix_multivariateGaussian P.μ₀ hS₀.posSemidef]
      rfl
    have hμ₀ : P.μ₀ = 0 := rfl
    have hctrl0 : (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0) =
        fun ω ↦ (π.K 0 0).toEuclideanLin (stateSeq P (π.toCausalPolicy P) ω 0) := by
      funext ω
      simp [controlSeq_eq, StateHistoryPolicy.toCausalPolicy_law, stateMean_zero, hμ₀, π,
        erratumThm1Policy]
    have hL0 : crossCovMatrix (noiseMeasure P)
        (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0)
        (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 0) =
        !![(-1 / 2 : ℝ), 1 / 2; 1 / 2, -1 / 2] := by
      let C := π.K 0 0
      have h0 : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 0) = initStateRV :=
        funext fun ω ↦ stateSeq_zero P _ ω
      have hfn1 : (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0) =
          fun ω ↦ C.toEuclideanLin (initStateRV ω) := by
        funext ω
        exact (congrFun hctrl0 ω).trans (congrArg (fun x ↦ C.toEuclideanLin x) (congrFun h0 ω))
      have haff1 : (fun ω ↦ C.toEuclideanLin (initStateRV ω)) =
          fun ω ↦
            (C * initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2)).toEuclideanLin ω + 0 := by
        funext ω
        simp only [add_zero, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          toEuclideanLin_initStateProjMat]
      have haff2 : (initStateRV (N := 2) (ι := Fin 2) (κ := Fin 2)) =
          fun ω ↦ (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2)).toEuclideanLin ω + 0 := by
        funext ω; rw [add_zero, toEuclideanLin_initStateProjMat]
      change crossCovMatrix (noiseMeasure P)
        (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0)
        (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 0) = _
      rw [hfn1, h0, haff1, haff2, crossCovMatrix_affine_noiseMeasure P hS₀.posSemidef hW]
      have hid := covMatrix_affine_noiseMeasure P hS₀.posSemidef hW
        (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2)) 0
      rw [← haff2, map_initStateRV_noiseMeasure P hS₀.posSemidef hW,
        TauCeti.Probability.covMatrix_multivariateGaussian P.μ₀ hS₀.posSemidef] at hid
      calc C * initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2) * noiseCov P.S₀ P.W *
            (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2))ᵀ
          = C * (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2) * noiseCov P.S₀ P.W *
              (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2))ᵀ) := by
            simp only [Matrix.mul_assoc]
        _ = C * P.S₀ := by rw [← hid]
        _ = !![(-1 / 2 : ℝ), 1 / 2; 1 / 2, -1 / 2] := by
            have hC_eq : C = !![(-1 / 2 : ℝ), 1 / 2; 1 / 2, -1 / 2] := rfl
            have hPS0 : P.S₀ = 1 := rfl
            rw [hPS0, Matrix.mul_one, hC_eq]
    have hU0_cov : TauCeti.covMatrix
        ((noiseMeasure P).map fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0) =
        !![(1 / 2 : ℝ), -1 / 2; -1 / 2, 1 / 2] := by
      let C := π.K 0 0
      have h0 : (fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 0) = initStateRV :=
        funext fun ω ↦ stateSeq_zero P _ ω
      have hfn : (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0) =
          fun ω ↦ C.toEuclideanLin (initStateRV ω) := by
        funext ω
        exact (congrFun hctrl0 ω).trans (congrArg (fun x ↦ C.toEuclideanLin x) (congrFun h0 ω))
      change TauCeti.covMatrix
        ((noiseMeasure P).map (fun ω ↦ controlSeq P (π.toCausalPolicy P) ω 0)) = _
      rw [hfn]
      have haff1 : (fun ω ↦ C.toEuclideanLin (initStateRV ω)) =
          fun ω ↦
            (C * initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2)).toEuclideanLin ω + 0 := by
        funext ω
        simp only [add_zero, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
          toEuclideanLin_initStateProjMat]
      have haff2 : (initStateRV (N := 2) (ι := Fin 2) (κ := Fin 2)) =
          fun ω ↦ (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2)).toEuclideanLin ω + 0 := by
        funext ω; rw [add_zero, toEuclideanLin_initStateProjMat]
      have hid := covMatrix_affine_noiseMeasure P hS₀.posSemidef hW
        (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2)) 0
      rw [← haff2, map_initStateRV_noiseMeasure P hS₀.posSemidef hW,
        TauCeti.Probability.covMatrix_multivariateGaussian P.μ₀ hS₀.posSemidef] at hid
      rw [haff1, covMatrix_affine_noiseMeasure P hS₀.posSemidef hW]
      have hC_eq : C = !![(-1 / 2 : ℝ), 1 / 2; 1 / 2, -1 / 2] := rfl
      have hPS0 : P.S₀ = 1 := rfl
      calc C * initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2) * noiseCov P.S₀ P.W *
            (C * initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2))ᵀ
          = C * (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2) * noiseCov P.S₀ P.W *
              (initStateProjMat (N := 2) (ι := Fin 2) (κ := Fin 2))ᵀ) * Cᵀ := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = C * P.S₀ * Cᵀ := by rw [← hid]
        _ = !![(1 / 2 : ℝ), -1 / 2; -1 / 2, 1 / 2] := by
            rw [hPS0, Matrix.mul_one, hC_eq]
            ext i j; fin_cases i <;> fin_cases j <;>
              · rw [Matrix.mul_apply, Fin.sum_univ_two]
                simp only [Matrix.transpose_apply]
                norm_num
    have hcast0 : (0 : Fin 2).castSucc = 0 := rfl
    rw [hcast0, hS0_cov, hL0, hU0_cov]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [P, erratumThm1Problem] <;> norm_num
  have hnot_pd : ¬ (TauCeti.covMatrix
      ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 1)).PosDef := by
    intro hpd
    rw [hS₁_calc] at hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![1, -1]) (by
      intro h0
      have := congrFun h0 0
      norm_num at this)
    rw [star_trivial] at hpos
    have hzero : (![(1 : ℝ), -1]) ⬝ᵥ !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2] *ᵥ ![1, -1] = 0 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    linarith
  have hnot_unit : ¬ IsUnit (TauCeti.covMatrix
      ((noiseMeasure P).map fun ω ↦ stateSeq P (π.toCausalPolicy P) ω 1)) := by
    intro hu
    rw [hS₁_calc, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two] at hu
    norm_num at hu
  have hnot_assump : ¬ NonSingularStateCov P := by
    rw [nonSingularStateCov_iff]
    intro h
    exact hnot_pd (h π 1)
  obtain ⟨π₂, _, _, hcov_x, _⟩ := equivalence_policies_pseudoInv P hS₀.posSemidef hW π
  exact ⟨hS₀, hSd, hR, hW, zero_lt_one, hnot_assump, hnot_pd, hnot_unit,
    π₂, (hcov_x 1).symm, (hcov_x 2).symm⟩

/-- **Erratum 3 — Eq. `\eqref{eq:objective-NLP-beforeSDP}` (`main.tex` L407) missing transpose**:
For `K_k = [[0, 1], [-1, 0]]`, `Σ_k = I₂`, `R_k = I₂`, and `Q_k = 0`, the paper's expression
`tr(R_k (K_k Σ_k K_k + Q_k))` equals `-2` (and is ill-typed whenever `m ≠ n`), whereas the true
running covariance cost `tr(R_k (K_k Σ_k K_kᵀ + Q_k))` equals `2`. -/
theorem erratum_eq21_missing_transpose_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
    let K : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
    (R * (K * S * K + Q)).trace = -2 ∧
    (R * (K * S * Kᵀ + Q)).trace = 2 ∧
    (R * (K * S * K + Q)).trace ≠ (R * (K * S * Kᵀ + Q)).trace := by
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let S : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 0
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
  have h1 : (R * (K * S * K + Q)).trace = -2 := by
    rw [Matrix.one_mul, Matrix.mul_one, add_zero, Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
    dsimp [K]
    norm_num
  have h2 : (R * (K * S * Kᵀ + Q)).trace = 2 := by
    rw [Matrix.one_mul, Matrix.mul_one, add_zero, Matrix.trace]
    simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply]
    dsimp [K]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- **Erratum 4a — Lemma 3 (`main.tex` lines 454–475) singular `M` domain error**:
Lemma 3 assumes only `M ∈ S_n^+` yet forms `M^{-1/2}`. At `M = 0 ∈ S₂^+` and `N = I₂`, even
with `(CFC.sqrt M)⁻¹ = 0`, `buresLmiSet N M` contains every `L ∈ S₂^+` and `-tr(L)` is unbounded
below, whereas `buresNegTrace 0 I₂ = 0`. -/
theorem erratum_lemma3_singular_M_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    let N : Matrix (Fin 2) (Fin 2) ℝ := 1
    M.PosSemidef ∧ N.PosDef ∧
    buresNegTrace M N = 0 ∧
    ∀ t : ℝ, 0 ≤ t → t • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ buresLmiSet N M ∧
      -(t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).trace = -2 * t := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 0
  let N : Matrix (Fin 2) (Fin 2) ℝ := 1
  refine ⟨Matrix.PosSemidef.zero, Matrix.PosDef.one, ?_, fun t ht ↦ ?_⟩
  · rw [buresNegTrace_def]
    simp [CFC.sqrt_zero]
  · refine ⟨(mem_buresLmiSet_iff N M _).mpr ⟨Matrix.PosSemidef.one.smul ht, ?_⟩, ?_⟩
    · have h0 : (CFC.sqrt M)⁻¹ = 0 := by simp [M, CFC.sqrt_zero]
      rw [h0, Matrix.zero_mul, Matrix.mul_zero]
      change (Matrix.fromBlocks (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 1).PosSemidef
      rw [Matrix.fromBlocks_one]
      exact Matrix.PosSemidef.one
    · simp only [Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
      ring

/-- **Erratum 4b — Lemma 3 (`main.tex` lines 487, 495) false `X ↦ X²` Löwner monotonicity**:
For `A = [[1, 1], [1, 1]]` and `B = [[2, 1], [1, 1]]`, `0 ≤ A ≤ B` yet `¬ (A * A ≤ B * B)`
(witnessed by `[1, -4]`). Setting `M = I₂ ≻ 0`, `N = B² ≻ 0`, `L = A ⪰ 0` satisfies
`L ≤ (√M N √M)^{1/2} = B`, yet `L ∉ buresLmiSet N M`, refuting both Eq. (26a) (`⇒`) and line 495. -/
theorem erratum_lemma3_square_not_monotone :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
    A.PosSemidef ∧ B.PosDef ∧ (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
    (B * B).PosDef ∧ A ≤ B ∧ ¬ (A * A ≤ B * B) ∧
    A ≤ CFC.sqrt (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) * (B * B) *
      CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    A ∉ buresLmiSet (B * B) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 1]
  have hA_psd : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    · have hq : star x ⬝ᵥ A *ᵥ x = (x 0 + x 1) ^ 2 := by
        simp [A, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hq]; exact sq_nonneg _
  have hBA_psd : (B - A).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
    · have hq : star x ⬝ᵥ (B - A) *ᵥ x = x 0 ^ 2 := by
        simp [A, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hq]; exact sq_nonneg _
  have hAleB : A ≤ B := Matrix.le_iff.mpr hBA_psd
  have hB_pd : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    · have hq : star x ⬝ᵥ B *ᵥ x = x 0 ^ 2 + (x 0 + x 1) ^ 2 := by
        simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hq]
      by_contra hle
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
      have h1 : x 0 + x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
      have h1' : x 1 = 0 := by linarith
      apply hx; ext i; fin_cases i <;> simp [h0, h1']
  have hBB_pd : (B * B).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    · have hq : star x ⬝ᵥ (B * B) *ᵥ x = (2 * x 0 + x 1) ^ 2 + (x 0 + x 1) ^ 2 := by
        simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.mul_apply]; ring
      rw [hq]
      by_contra hle
      have h0 : 2 * x 0 + x 1 = 0 := by
        nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + x 1)]
      have h1 : x 0 + x 1 = 0 := by
        nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + x 1)]
      have hx0 : x 0 = 0 := by linarith
      have hx1 : x 1 = 0 := by linarith
      apply hx; ext i; fin_cases i <;> simp [hx0, hx1]
  have hnot_sq : ¬ (A * A ≤ B * B) := by
    intro hle
    have hpsd := Matrix.le_iff.mp hle
    have hnonneg := hpsd.dotProduct_mulVec_nonneg ![1, -4]
    have hval : star (![(1 : ℝ), -4]) ⬝ᵥ (B * B - A * A) *ᵥ ![1, -4] = -5 := by
      simp [A, B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  have hsqrt : CFC.sqrt (CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) * (B * B) *
      CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)) = B := by
    rw [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
    exact CFC.sqrt_mul_self B hB_pd.posSemidef.nonneg
  have hnot_mem : A ∉ buresLmiSet (B * B) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_buresLmiSet_iff_sq_le Matrix.PosDef.one hA_psd, CFC.sqrt_one, Matrix.one_mul,
      Matrix.mul_one]
    exact hnot_sq
  exact ⟨hA_psd, hB_pd, Matrix.PosDef.one, hBB_pd, hAleB, hnot_sq, by rw [hsqrt]; exact hAleB,
    hnot_mem⟩

/-- Helper Problem 1 instance (`A₀ = B₀ = 0`, `W_k = 0`) forcing singular `Σ₁'' = 0`. -/
def erratumThm2SingProblem : CovarianceSteeringProblem 2 (Fin 1) (Fin 1) where
  A k := if k.1 = 0 then 0 else 1
  B k := if k.1 = 0 then 0 else 1
  W _ := 0
  R _ := 1
  μ₀ := 0
  S₀ := 1
  μd := 0
  Sd := 1
  lam := 1

/-- **Erratum 5a — Theorem 2 (`main.tex` lines 523–542) forced singular `Σ₁'' = 0`**:
Theorem 2 writes `(Σ_k'')⁻¹` unconditionally without assuming `W_k ≻ 0` or `Σ_k'' ≻ 0`. On this
Problem 1 instance (`N = 2`, `A₀ = B₀ = 0`, `W_k = 0`, `Σ₀ = Σ_d = R_k = λ = 1`), every SDP
feasible point has `x.S 1 = 0`, so `(x.S 1)⁻¹` fails to exist as an actual inverse. -/
theorem erratum_thm2_singular_sigma_counterexample :
    let P := erratumThm2SingProblem
    P.S₀.PosDef ∧ P.Sd.PosDef ∧ (∀ k, (P.R k).PosDef) ∧ (∀ k, (P.W k).PosSemidef) ∧
    0 < P.lam ∧ (∀ x : SdpFeasible P, x.S 1 = 0) := by
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, fun _ ↦ Matrix.PosDef.one,
    fun _ ↦ Matrix.PosSemidef.zero, zero_lt_one, fun x ↦ ?_⟩
  have h1 : x.S (0 : Fin 2).succ = _ := x.S_succ 0
  simpa [erratumThm2SingProblem] using h1

/-- Helper Problem 1 instance (`N = 1`, `A₀ = 0`, `B₀ = W₀ = Σ₀ = R₀ = λ = 1`, `Σ_d = 16`)
admitting infinitely many covariance minimizers. -/
def erratumThm2NonUniqueProblem : CovarianceSteeringProblem 1 (Fin 1) (Fin 1) where
  A _ := 0
  B _ := 1
  W _ := 1
  R _ := 1
  μ₀ := 0
  S₀ := 1
  μd := 0
  Sd := (16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  lam := 1

private lemma sqrt_fin_one_smul {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt ((c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c • 1 := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := c • 1
  have hX_psd : X.PosSemidef := Matrix.PosSemidef.one.smul hc
  have hXX : X * X = (c ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    simp [X, smul_smul, sq]
  rw [← hXX]
  exact CFC.sqrt_mul_self X hX_psd.nonneg

private lemma erratumThm2NonUnique_nlp_formula (π : RandomizedPolicy 1 (Fin 1) (Fin 1)) :
    let v0 := π.v 0 0
    let m := (π.K 0 0 0) ^ 2 + π.Q 0 0 0
    let s := Real.sqrt (m + 1)
    nlpObjective erratumThm2NonUniqueProblem π = 2 * v0 ^ 2 + 2 * (s - 2) ^ 2 + 7 := by
  let P := erratumThm2NonUniqueProblem
  let v0 := π.v 0 0
  let m := (π.K 0 0 0) ^ 2 + π.Q 0 0 0
  let s := Real.sqrt (m + 1)
  have hq0 : 0 ≤ π.Q 0 0 0 := by
    have hnn := (π.posSemidef_Q 0).dotProduct_mulVec_nonneg ![1]
    simpa [dotProduct, Matrix.mulVec] using hnn
  have hm0 : 0 ≤ m := add_nonneg (sq_nonneg _) hq0
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = m + 1 := Real.sq_sqrt (by linarith)
  have hS1 : randStateCov P π.K π.Q 1 = (m + 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h0 : randStateCov P π.K π.Q (0 : Fin 1).castSucc = 1 := randStateCov_zero P π.K π.Q
    have heq : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [heq, randStateCov_succ, h0]
    ext i j; fin_cases i; fin_cases j
    simp [P, erratumThm2NonUniqueProblem, m, Matrix.mul_apply]
    ring
  have hU0 : randControlCov P π.K π.Q 0 = m • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [randControlCov_def]
    have h0 : randStateCov P π.K π.Q (0 : Fin 1).castSucc = 1 := randStateCov_zero P π.K π.Q
    rw [h0]
    ext i j; fin_cases i; fin_cases j
    simp [m, Matrix.mul_apply, sq]
  have hSd_sqrt : CFC.sqrt P.Sd = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have h16 : P.Sd = ((4 : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      change (16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = _
      norm_num
    rw [h16]
    exact sqrt_fin_one_smul (by norm_num)
  have hBures_sqrt : CFC.sqrt (CFC.sqrt P.Sd * randStateCov P π.K π.Q 1 * CFC.sqrt P.Sd) =
      (4 * s) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hSd_sqrt, hS1]
    have hmul : ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) * ((m + 1) • 1) * ((4 : ℝ) • 1) =
        ((4 * s) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      rw [mul_pow, hs_sq]
      congr 1; ring
    rw [hmul]
    exact sqrt_fin_one_smul (mul_nonneg (by norm_num) hs_nonneg)
  have hmean1 : stateMean P π.v 1 = π.v 0 := by
    have heq : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [heq, stateMean_succ]
    ext i; fin_cases i
    simp [P, erratumThm2NonUniqueProblem]
  have hv_inner : ⟪π.v 0, (P.R 0).toEuclideanLin (π.v 0)⟫_ℝ = v0 ^ 2 := by
    have hR0 : P.R 0 = 1 := rfl
    rw [hR0, Matrix.toLpLin_one, LinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_one]
    simp [v0, sq]
  have hv_norm : ‖stateMean P π.v 1 - P.μd‖ ^ 2 = v0 ^ 2 := by
    rw [hmean1]
    have hμ : (P.μd : EuclideanSpace ℝ (Fin 1)) = 0 := rfl
    rw [hμ, sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_one]
    simp [v0, sq]
  rw [nlpObjective_def, Fin.sum_univ_one]
  change (⟪π.v 0, (P.R 0).toEuclideanLin (π.v 0)⟫_ℝ +
      (P.R 0 * randControlCov P π.K π.Q 0).trace) +
    P.lam * (‖stateMean P π.v 1 - P.μd‖ ^ 2 +
      (randStateCov P π.K π.Q 1 + P.Sd).trace -
      2 * (CFC.sqrt (CFC.sqrt P.Sd * randStateCov P π.K π.Q 1 * CFC.sqrt P.Sd)).trace) = _
  rw [hv_inner, hv_norm, hU0, hBures_sqrt, hS1]
  simp only [P, erratumThm2NonUniqueProblem, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, mul_one, one_mul]
  have h2 :
      2 * v0 ^ 2 + 2 * (s - 2) ^ 2 + 7 =
        v0 ^ 2 + m + (v0 ^ 2 + (m + 1 + 16) - 2 * (4 * s)) := by
    have hm_eq : m + 1 = s ^ 2 := hs_sq.symm
    nlinarith [hm_eq]
  exact h2.symm

/-- First NLP minimizer `(K' = 0, Q' = 3)` for the non-unique Theorem 2 counterexample. -/
def erratumThm2NonUnique_pi1 : RandomizedPolicy 1 (Fin 1) (Fin 1) where
  v := 0
  K := 0
  Q _ := (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  posSemidef_Q _ := Matrix.PosSemidef.one.smul (by norm_num)

/-- Second NLP minimizer `(K' = 1, Q' = 2)` for the non-unique Theorem 2 counterexample. -/
def erratumThm2NonUnique_pi2 : RandomizedPolicy 1 (Fin 1) (Fin 1) where
  v := 0
  K _ := 1
  Q _ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  posSemidef_Q _ := Matrix.PosSemidef.one.smul (by norm_num)

/-- SDP minimizer image of `erratumThm2NonUnique_pi2` in `SdpFeasible`. -/
def erratumThm2NonUnique_x2 : SdpFeasible erratumThm2NonUniqueProblem :=
  SdpFeasible.ofRandomized erratumThm2NonUniqueProblem
    Matrix.PosDef.one.posSemidef
    (fun _ ↦ Matrix.PosDef.one.posSemidef)
    (Matrix.PosDef.one.smul (by norm_num))
    erratumThm2NonUnique_pi2

/-- **Erratum 5b — Theorem 2 (`main.tex` lines 523–542) non-uniqueness of covariance minimizers**:
On a regular Problem 1 instance with strictly positive-definite noise (`N = 1`, `W₀ = 1 ≻ 0`,
`Σ₀ = 1 ≻ 0`, `Σ_d = 16 ≻ 0`, `R₀ = 1 ≻ 0`, `λ = 1`), both `(K' = 0, Q' = 3)` and
`(K' = 1, Q' = 2)` minimize `J_NLP` (`J_NLP = 7`), and their images minimize `J_SDP` (with
`Σ₀'' = 1 ≻ 0`, `Σ₁'' = 4 ≻ 0`), violating the literal cross-minimizer identities
`K'_k = P''_k (Σ''_k)⁻¹` and `Q'_k = M''_k - P''_k (Σ''_k)⁻¹ (P''_k)ᵀ`. Moreover `Q' = 3 ≠ 0`
at an NLP minimizer confirms that `IsUnit (P.A k)` is essential in Theorem 3. -/
theorem erratum_thm2_nonunique_minimizer_counterexample :
    let P := erratumThm2NonUniqueProblem
    let π₁ := erratumThm2NonUnique_pi1
    let x₂ := erratumThm2NonUnique_x2
    (P.S₀.PosDef ∧ (∀ k, (P.W k).PosDef) ∧ (∀ k, (P.R k).PosDef) ∧ P.Sd.PosDef ∧ 0 < P.lam) ∧
    (∀ π, nlpObjective P π₁ ≤ nlpObjective P π) ∧
    (∀ x : SdpFeasible P, sdpObjective P x₂ ≤ sdpObjective P x) ∧
    (x₂.S 0).PosDef ∧ (x₂.S 1).PosDef ∧
    π₁.K 0 ≠ x₂.Pmat 0 * (x₂.S 0)⁻¹ ∧
    π₁.Q 0 ≠ x₂.M 0 - x₂.Pmat 0 * (x₂.S 0)⁻¹ * (x₂.Pmat 0)ᵀ ∧
    π₁.Q 0 ≠ 0 := by
  let P := erratumThm2NonUniqueProblem
  let π₁ := erratumThm2NonUnique_pi1
  let π₂ := erratumThm2NonUnique_pi2
  let x₂ := erratumThm2NonUnique_x2
  have hS₀ : P.S₀.PosDef := Matrix.PosDef.one
  have hW : ∀ k, (P.W k).PosDef := fun _ ↦ Matrix.PosDef.one
  have hSd : P.Sd.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hval₁ : nlpObjective P π₁ = 7 := by
    rw [erratumThm2NonUnique_nlp_formula π₁]
    have hm : ((π₁.K 0 0 0) ^ 2 + π₁.Q 0 0 0) + 1 = (2 : ℝ) ^ 2 := by
      simp [π₁, erratumThm2NonUnique_pi1]; norm_num
    rw [hm, Real.sqrt_sq (by norm_num)]
    simp [π₁, erratumThm2NonUnique_pi1]
  have hval₂ : nlpObjective P π₂ = 7 := by
    rw [erratumThm2NonUnique_nlp_formula π₂]
    have hm : ((π₂.K 0 0 0) ^ 2 + π₂.Q 0 0 0) + 1 = (2 : ℝ) ^ 2 := by
      simp [π₂, erratumThm2NonUnique_pi2]; norm_num
    rw [hm, Real.sqrt_sq (by norm_num)]
    simp [π₂, erratumThm2NonUnique_pi2]
  have hmin₁ : ∀ π : RandomizedPolicy 1 (Fin 1) (Fin 1), nlpObjective P π₁ ≤ nlpObjective P π := by
    intro π
    rw [hval₁, erratumThm2NonUnique_nlp_formula π]
    nlinarith [sq_nonneg (π.v 0 0), sq_nonneg (Real.sqrt ((π.K 0 0 0) ^ 2 + π.Q 0 0 0 + 1) - 2)]
  have hmin₂ : ∀ π : RandomizedPolicy 1 (Fin 1) (Fin 1), nlpObjective P π₂ ≤ nlpObjective P π := by
    intro π
    rw [hval₂]; exact hval₁ ▸ hmin₁ π
  have hmin_x₂ : ∀ x : SdpFeasible P, sdpObjective P x₂ ≤ sdpObjective P x :=
    ((sdp_nlp_minimizer_equivalence P hS₀.posSemidef (fun k ↦ (hW k).posSemidef) hSd
      zero_le_one).2 π₂ hmin₂).1
  have hS0_pd : (x₂.S 0).PosDef := by
    rw [← x₂.randStateCov_toRandomized 0, randStateCov_zero]
    exact hS₀
  have hS1_pd : (x₂.S 1).PosDef := by
    rw [← x₂.randStateCov_toRandomized 1]
    exact randStateCov_posDef_of_posDef P hS₀ hW x₂.toRandomized.K
      x₂.toRandomized.posSemidef_Q 1
  have hK_ne : π₁.K 0 ≠ x₂.Pmat 0 * (x₂.S 0)⁻¹ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hPS0 : P.S₀ = 1 := rfl
    have hto : x₂.Pmat 0 * (x₂.S 0)⁻¹ = π₂.K 0 := by
      have hP0 : x₂.Pmat 0 = π₂.K 0 * randStateCov P π₂.K π₂.Q 0 :=
        SdpFeasible.ofRandomized_Pmat _ _ _ π₂ 0
      have hS0' : x₂.S 0 = randStateCov P π₂.K π₂.Q 0 :=
        SdpFeasible.ofRandomized_S _ _ _ π₂ 0
      rw [hP0, hS0', randStateCov_zero P π₂.K π₂.Q, hPS0, inv_one, Matrix.mul_one, Matrix.mul_one]
    rw [hto] at h00
    simp [π₁, π₂, erratumThm2NonUnique_pi1, erratumThm2NonUnique_pi2] at h00
  have hQ_ne : π₁.Q 0 ≠ x₂.M 0 - x₂.Pmat 0 * (x₂.S 0)⁻¹ * (x₂.Pmat 0)ᵀ := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hPS0 : P.S₀ = 1 := rfl
    have hxM : x₂.M 0 = randControlCov P π₂.K π₂.Q 0 :=
      SdpFeasible.ofRandomized_M _ _ _ π₂ 0
    have hxP : x₂.Pmat 0 = π₂.K 0 * randStateCov P π₂.K π₂.Q 0 :=
      SdpFeasible.ofRandomized_Pmat _ _ _ π₂ 0
    have hxS : x₂.S 0 = randStateCov P π₂.K π₂.Q 0 :=
      SdpFeasible.ofRandomized_S _ _ _ π₂ 0
    have hS0_eq : randStateCov P π₂.K π₂.Q 0 = 1 := by
      rw [randStateCov_zero P π₂.K π₂.Q, hPS0]
    have hcast : (0 : Fin 1).castSucc = 0 := rfl
    rw [hxM, hxP, hxS, randControlCov_def, hcast, hS0_eq] at h00
    have hK2 : π₂.K 0 = 1 := rfl
    have hQ2 : π₂.Q 0 = (2 : ℝ) • 1 := rfl
    have hQ1 : π₁.Q 0 = (3 : ℝ) • 1 := rfl
    rw [hK2, hQ2, hQ1, inv_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h00
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
      smul_eq_mul, mul_one] at h00
    norm_num at h00
  have hQ0_ne : π₁.Q 0 ≠ 0 := by
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp [π₁, erratumThm2NonUnique_pi1] at h00
  exact ⟨⟨hS₀, hW, fun _ ↦ Matrix.PosDef.one, hSd, zero_lt_one⟩, hmin₁, hmin_x₂,
    hS0_pd, hS1_pd, hK_ne, hQ_ne, hQ0_ne⟩

/-- Primal feasible witness for the Eq. (32b) weak-duality failure counterexample. -/
def erratumEq32bFeasible :
    SingleStepFeasible !![(1 / 100 : ℝ), 0; 0, 1] !![(101 / 100 : ℝ), 0; 0, 1]
      !![(0 : ℝ), 1; 0, 0] where
  M := !![0, 0; 0, 1]
  P := 0
  eq_Z := by
    rw [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, add_zero]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.transpose_apply]
        norm_num
  lmi := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
    · rw [Matrix.transpose_zero]
      have hq : star v ⬝ᵥ
          Matrix.fromBlocks !![(0 : ℝ), 0; 0, 1] 0 0 !![(1 / 100 : ℝ), 0; 0, 1] *ᵥ v =
          (v (Sum.inl 1)) ^ 2 + (1 / 100 : ℝ) * (v (Sum.inr 0)) ^ 2 +
            (v (Sum.inr 1)) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two]
        ring
      rw [hq]
      positivity

/-- **Erratum 6a — Theorem 3 proof Eq. `\eqref{eq:theorem3-dual-constr1}` (`main.tex` line 603)
weak duality failure**:
Eq. (32b) writes `Q₁₁ = R - Y H Yᵀ` instead of `Q₁₁ = R - Yᵀ H Y` (ill-typed when `m ≠ n`). Even
when `m = n = 2`, on `S = diag(1/100, 1) ≻ 0`, `R = I₂ ≻ 0`, `Y = [[0, 1], [0, 0]]`,
`Z = S + diag(1, 0)`, the primal feasible point `(M = diag(0, 1), P = 0)` has cost `tr(R M) = 1`,
while `(H = diag(10, 0), Q₁₁ = I₂, Q₁₂ = [[0, 0], [-10, 0]], Q₂₂ = diag(100, 0))` satisfies all
constraints of the paper's literal dual Eq. (32) yet attains dual objective `9 > 1`, violating weak
duality. -/
theorem erratum_eq32b_weak_duality_fails :
    let S : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 100, 0; 0, 1]
    let Z : Matrix (Fin 2) (Fin 2) ℝ := !![101 / 100, 0; 0, 1]
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
    let x : SingleStepFeasible S Z Y := erratumEq32bFeasible
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![10, 0; 0, 0]
    let Q₁₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₁₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -10, 0]
    let Q₂₂ : Matrix (Fin 2) (Fin 2) ℝ := !![100, 0; 0, 0]
    S.PosDef ∧ R.PosDef ∧ Hᵀ = H ∧
    (Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂).PosSemidef ∧
    Q₁₁ = R - Y * H * Yᵀ ∧ Q₁₂ᵀ = -(H * Y) ∧
    (R * x.M).trace < (H * (Z - S) - Q₂₂ * S).trace := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 100, 0; 0, 1]
  let Z : Matrix (Fin 2) (Fin 2) ℝ := !![101 / 100, 0; 0, 1]
  let R : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  let x : SingleStepFeasible S Z Y := erratumEq32bFeasible
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![10, 0; 0, 0]
  let Q₁₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Q₁₂ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; -10, 0]
  let Q₂₂ : Matrix (Fin 2) (Fin 2) ℝ := !![100, 0; 0, 0]
  have hS_pd : S.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [S]
    · have hq : star v ⬝ᵥ S *ᵥ v = (1 / 100 : ℝ) * (v 0) ^ 2 + (v 1) ^ 2 := by
        simp [S, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hq]
      by_contra hle
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv; ext i; fin_cases i <;> simp [h0, h1]
  have hH_symm : Hᵀ = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hQ_psd : (Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [Q₁₁, Q₁₂, Q₂₂]
    · have hq : star v ⬝ᵥ Matrix.fromBlocks Q₁₁ Q₁₂ Q₁₂ᵀ Q₂₂ *ᵥ v =
          (v (Sum.inl 0)) ^ 2 + (v (Sum.inl 1) - 10 * v (Sum.inr 0)) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, Q₁₁, Q₁₂, Q₂₂]
        ring
      rw [hq]
      positivity
  have hQ11 : Q₁₁ = R - Y * H * Yᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two]
        simp only [Matrix.transpose_apply]
        dsimp [Q₁₁, R, Y, H]
        norm_num
  have hQ12 : Q₁₂ᵀ = -(H * Y) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · rw [Matrix.transpose_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two]
        dsimp [Q₁₂, H, Y]
        norm_num
  have hgap : (R * x.M).trace < (H * (Z - S) - Q₂₂ * S).trace := by
    have hpr : (R * x.M).trace = 1 := by
      dsimp only [R, x, erratumEq32bFeasible]
      rw [Matrix.one_mul, Matrix.trace]
      simp only [Matrix.diag_apply, Fin.sum_univ_two]
      norm_num
    have hdu : (H * (Z - S) - Q₂₂ * S).trace = 9 := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply]
      dsimp [H, Z, S, Q₂₂]
      norm_num
    linarith
  exact ⟨hS_pd, Matrix.PosDef.one, hH_symm, hQ_psd, hQ11, hQ12, hgap⟩

/-- Boundary primal feasible witness `(M = 1, P = -1)` for `S = 1, R = 1, Y = 1, Z = 0`. -/
def erratumThm3BoundaryFeasible :
    SingleStepFeasible (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) where
  M := 1
  P := -1
  eq_Z := by simp
  lmi := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp
    · rw [Matrix.transpose_neg, Matrix.transpose_one]
      have hq : star v ⬝ᵥ Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1) (-1) 1 *ᵥ v =
          (v (Sum.inl 0) - v (Sum.inr 0)) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
        ring
      rw [hq]
      exact sq_nonneg _

/-- **Erratum 6b — Theorem 3 proof (`main.tex` lines 613–641) unverified Slater condition**:
Even for the corrected dual `SingleStepDualFeasible R Y`, on the boundary feasible point
`S = 1 ≻ 0`, `R = 1 ≻ 0`, `Y = 1`, `Z = 0` (`1 × 1`), `(M = 1, P = -1)` is the unique primal
feasible point (so Slater's strict feasibility fails) with `tr(R M) = 1` and `M - P S⁻¹ Pᵀ = 0`,
yet every dual feasible `d : SingleStepDualFeasible 1 1` satisfies
`tr(H (Z - S) - Q₂₂ S) < 1`, so no optimal dual attains zero gap and complementary slackness
Eq. (33) has no solution. -/
theorem erratum_thm3_dual_unattained :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Y : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x : SingleStepFeasible S Z Y := erratumThm3BoundaryFeasible
    S.PosDef ∧ R.PosDef ∧ x.M - x.P * S⁻¹ * x.Pᵀ = 0 ∧ (R * x.M).trace = 1 ∧
    ∀ d : SingleStepDualFeasible R Y, (d.H * (Z - S) - d.Q₂₂ * S).trace < 1 := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Y : Matrix (Fin 1) (Fin 1) ℝ := 1
  let x : SingleStepFeasible S Z Y := erratumThm3BoundaryFeasible
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one, ?_, ?_, fun d ↦ ?_⟩
  · change (1 : Matrix (Fin 1) (Fin 1) ℝ) - (-1) * 1⁻¹ * (-1)ᵀ = 0
    simp
  · change ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1).trace = 1
    simp
  · let h := d.H 0 0
    let q22 := d.Q₂₂ 0 0
    have hq11_eq : d.Q₁₁ 0 0 = 1 - h := by
      have ht := congrFun (congrFun d.eq_Q₁₁ 0) 0
      simpa [R, Y, h] using ht
    have hq12_eq : d.Q₁₂ 0 0 = -h := by
      have ht := congrFun (congrFun d.eq_Q₁₂T 0) 0
      simpa [Y, h] using ht
    have hq_quad : ∀ a b : ℝ, 0 ≤ (1 - h) * a ^ 2 - 2 * h * a * b + q22 * b ^ 2 := by
      intro a b
      have hnn := d.posSemidef_Q.dotProduct_mulVec_nonneg
        (Sum.elim (fun _ ↦ a) (fun _ ↦ b))
      have hexp :
          star (Sum.elim (fun _ ↦ a) (fun _ ↦ b)) ⬝ᵥ
            Matrix.fromBlocks d.Q₁₁ d.Q₁₂ d.Q₁₂ᵀ d.Q₂₂ *ᵥ Sum.elim (fun _ ↦ a) (fun _ ↦ b) =
            (1 - h) * a ^ 2 - 2 * h * a * b + q22 * b ^ 2 := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
          Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.transpose_apply, hq11_eq, hq12_eq, q22]
        ring
      linarith
    have h1mh_nonneg : 0 ≤ 1 - h := by simpa using hq_quad 1 0
    have hq22_nonneg : 0 ≤ q22 := by simpa using hq_quad 0 1
    have h1mh_pos : 0 < 1 - h := by
      refine lt_of_le_of_ne h1mh_nonneg ?_
      intro heq
      have h_eq1 : h = 1 := by linarith
      have hneg := hq_quad (q22 + 1) 1
      rw [← heq, h_eq1] at hneg
      nlinarith
    have hdet : h ^ 2 ≤ (1 - h) * q22 := by
      have hquad := hq_quad h (1 - h)
      have hfact : (1 - h) * h ^ 2 - 2 * h * h * (1 - h) + q22 * (1 - h) ^ 2 =
          (1 - h) * ((1 - h) * q22 - h ^ 2) := by ring
      rw [hfact] at hquad
      have hdiff_nonneg : 0 ≤ (1 - h) * q22 - h ^ 2 :=
        nonneg_of_mul_nonneg_right hquad h1mh_pos
      linarith
    have hstrict : 0 < 1 + h + q22 := by
      have hprod : 0 < (1 - h) * (1 + h + q22) := by
        have hid : (1 - h) * (1 + h + q22) = 1 - h ^ 2 + (1 - h) * q22 := by ring
        rw [hid]
        linarith
      exact pos_of_mul_pos_right hprod h1mh_pos.le
    have hdual : (d.H * (Z - S) - d.Q₂₂ * S).trace = -h - q22 := by
      simp [Z, S, h, q22, Matrix.trace, Matrix.diag_apply]
    linarith

end ErrataCounterexamples

end Papers.arxiv_2205_10740
