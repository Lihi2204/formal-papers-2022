module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Mitra, "Quantifying unsharpness of
   observables in an outcome-independent way", arXiv:2201.02578 (v1),
   https://arxiv.org/abs/2201.02578, DOI: https://doi.org/10.1007/s10773-022-05219-2. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02578.Defs

/-!
# Instrument-Independent Unsharpness Measures and Conjecture 1 Resolution

Formalization of Section 4 of Arindam Mitra, *"Quantifying unsharpness of observables in an
outcome-independent way"* (`arXiv:2201.02578v1`):
- Section 4.1 (, Eqs. (21)–(32)): optimality of `optRepeatInstrument`,
  spectral formula $\mathcal{E}(\mathcal{A}) = 1 - x_{\min}$, relabeling and unitary invariance,
  Remark 2 on faithfulness (qubit faithfulness and qutrit witnesses
  `exRemark2Qutrit`, `exRemark2QutritZero`), and Lemmas 3–4 comparing
  $\mathcal{E}, \mathcal{E}'$ with $\mathcal{E}^L, \mathcal{E}'^L$ and proving the tight bound
  $1 - 1/n_{\mathcal{A}}$.
- Section 4.2: Theorem 3, Proposition 1, Theorem 4, Proposition 2, and full resolution of
  Conjecture 1:
  disproof (`not_conjecture1_sigma`, `not_conjecture1_unsharpness`) of the
  $\mathcal{E}$ / $(\Sigma_1 \ge \Sigma_2)$ half via `conjecture1Counterexample` (+ non-vacuity
  `conjecture1_hypotheses_nonempty`), and unconditional qubit proof
  (`qubit_sigmaPrime2_le_sigmaPrime1`, `qubit_unsharpnessAvg_le_whiteNoisePOVM`,
  `qubit_unsharpnessAvg_whiteNoisePOVM_antitone`) of the $\mathcal{E}'$ /
  $(\Sigma'_1 \ge \Sigma'_2)$ half.

## Formalization Notes

- Conjecture 1: the $\mathcal{E}$ / $(\Sigma_1 \ge \Sigma_2)$ half is false for
  4-outcome qubit observables (`conjecture1Counterexample`), whereas the
  $\mathcal{E}'$ / $(\Sigma'_1 \ge \Sigma'_2)$ half holds for all finite qubit POVMs.
- Remark 2: nonzero effects ($A_i \ne 0$) are required when
  $n_{\mathcal{A}} \ge d$ (`exRemark2QutritZero`).
-/

public section

namespace Papers.arxiv_2201_02578

open QuantumInformation
open scoped InnerProductSpace ComplexOrder

section HelperLemmas

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, x i ^ 2 := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) x

private lemma minEigenvalue_eq_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H] {S T : H →ₗ[ℂ] H}
    (hST : S = T) (hS : S.IsSymmetric) (hT : T.IsSymmetric) :
    hS.minEigenvalue = hT.minEigenvalue := by subst hST; rfl

private lemma trace_eq_re_of_isPositive {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsPositive) :
    LinearMap.trace ℂ H T = ((LinearMap.trace ℂ H T).re : ℂ) :=
  Complex.ext rfl (Complex.nonneg_iff.mp hT.trace_nonneg).2.symm

private lemma opNorm_unitaryConj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (T : H →ₗ[ℂ] H) (U : H ≃ₗᵢ[ℂ] H) :
    ‖(U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap).toContinuousLinearMap‖ =
      ‖T.toContinuousLinearMap‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    change ‖U.symm (T (U x))‖ ≤ ‖T.toContinuousLinearMap‖ * ‖x‖
    rw [U.symm.norm_map, ← U.norm_map x]; exact T.toContinuousLinearMap.le_opNorm (U x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hnorm : ‖T x‖ =
        ‖(U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap).toContinuousLinearMap (U.symm x)‖ := by
      change ‖T x‖ = ‖U.symm (T (U (U.symm x)))‖; rw [U.symm.norm_map, U.apply_symm_apply]
    change ‖T x‖ ≤ _; rw [hnorm, ← U.symm.norm_map x]
    exact (U.symm.toLinearMap ∘ₗ T ∘ₗ U.toLinearMap).toContinuousLinearMap.le_opNorm (U.symm x)

private lemma affine_monotone_iff {a b : ℝ} (ha : 0 ≤ a) :
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → 0 ≤ (1 - lam) * (a - lam * b)) ↔ b ≤ a := by
  refine ⟨fun h ↦ ?_, fun hba lam _ hlam1 ↦ mul_nonneg (sub_nonneg.mpr hlam1) ?_⟩
  · by_contra hba; push Not at hba
    have hb_pos : 0 < b := lt_of_le_of_lt ha hba
    let lam : ℝ := (a + b) / (2 * b)
    have hlam0 : 0 ≤ lam := div_nonneg (add_nonneg ha hb_pos.le) (by linarith)
    have hlam_lt : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hnn := nonneg_of_mul_nonneg_right (h lam hlam0 hlam_lt.le) (sub_pos.mpr hlam_lt)
    have hval : a - lam * b = (a - b) / 2 := by dsimp [lam]; field_simp [hb_pos.ne']; ring
    linarith
  · by_cases hb : b ≤ 0
    · nlinarith
    · push Not at hb; nlinarith

end HelperLemmas

section Section4_1_CompatibilityAndBounds

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Every $\mathcal{A}$-compatible quantum instrument has repeatability probability at most
$\mathcal{Q}(\rho; \mathcal{A}) = \mathrm{Re}\,\mathrm{Tr}(\rho\,\mathcal{X}^{\mathcal{A}})$. -/
theorem instRepeatProb_le_maxRepeatProb {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) {I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hI : IsCompatibleOperatorInstrument I A) : instRepeatProb ρ A I ≤ maxRepeatProb ρ A := by
  rw [instRepeatProb_def, maxRepeatProb_def, xMatrix_def, Finset.mul_sum]
  simp_rw [mul_smul_comm, map_sum, map_smul, smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hIρ : (I i ρ).IsPositive :=
    (hI.isOperatorInstrument.isCompletelyPositive i).isPositive hρ.isPositive
  have hle := hIρ.re_trace_mul_le_opNorm_mul_re_trace (hA.isPositive i)
  rwa [hI.trace_apply i ρ] at hle

/-- Selected unit eigenvector of $A_i$ attaining its operator norm $\|A_i\|$. -/
noncomputable def optEigenvector [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (i : ι) : H :=
  (hA.isPositive i).exists_unit_eigenvector_opNorm.choose

/-- Definitional expansion of `optEigenvector`. -/
lemma optEigenvector_def [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (i : ι) :
    optEigenvector hA i = (hA.isPositive i).exists_unit_eigenvector_opNorm.choose := by rfl

/-- Unit norm property of `optEigenvector`. -/
lemma norm_optEigenvector [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (i : ι) :
    ‖optEigenvector hA i‖ = 1 :=
  (hA.isPositive i).exists_unit_eigenvector_opNorm.choose_spec.1

/-- Eigenvalue equation $A_i v_i = \|A_i\| v_i$ for `optEigenvector`. -/
lemma apply_optEigenvector [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (i : ι) :
    A i (optEigenvector hA i) = (‖(A i).toContinuousLinearMap‖ : ℂ) • optEigenvector hA i :=
  (hA.isPositive i).exists_unit_eigenvector_opNorm.choose_spec.2.1

/-- Rayleigh quotient $\langle v_i, A_i v_i \rangle = \|A_i\|$ for `optEigenvector`. -/
lemma inner_optEigenvector [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (i : ι) :
    ⟪optEigenvector hA i, A i (optEigenvector hA i)⟫_ℂ = (‖(A i).toContinuousLinearMap‖ : ℂ) :=
  (hA.isPositive i).exists_unit_eigenvector_opNorm.choose_spec.2.2

/-- The measure-and-prepare instrument
$\Theta^{\mathcal{A}}_i(\rho) = \mathrm{Tr}(\rho A_i)\,|v_i\rangle\langle v_i|$ maximizing
outcome repeatability among all $\mathcal{A}$-compatible instruments. -/
noncomputable def optRepeatInstrument [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) := fun i ↦
  { toFun := fun ρ ↦ LinearMap.trace ℂ H (ρ * A i) •
      (InnerProductSpace.rankOne ℂ (optEigenvector hA i) (optEigenvector hA i) : H →ₗ[ℂ] H)
    map_add' := fun ρ₁ ρ₂ ↦ by simp [add_mul, add_smul]
    map_smul' := fun c ρ ↦ by simp [smul_smul] }

/-- Definitional expansion of `optRepeatInstrument`. -/
lemma optRepeatInstrument_def [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    optRepeatInstrument hA = fun i ↦
      { toFun := fun ρ ↦ LinearMap.trace ℂ H (ρ * A i) •
          (InnerProductSpace.rankOne ℂ (optEigenvector hA i) (optEigenvector hA i) : H →ₗ[ℂ] H)
        map_add' := fun ρ₁ ρ₂ ↦ by simp [add_mul, add_smul]
        map_smul' := fun c ρ ↦ by simp [smul_smul] } := by rfl

/-- Evaluation of `optRepeatInstrument` on an operator $\rho$. -/
@[simp]
lemma optRepeatInstrument_apply [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (i : ι) (ρ : H →ₗ[ℂ] H) :
    optRepeatInstrument hA i ρ = LinearMap.trace ℂ H (ρ * A i) •
      (InnerProductSpace.rankOne ℂ (optEigenvector hA i) (optEigenvector hA i) : H →ₗ[ℂ] H) := by
  rfl

/-- The measure-and-prepare map `optRepeatInstrument hA` is a quantum instrument. -/
theorem isQuantumInstrument_optRepeatInstrument [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : IsOperatorInstrument (optRepeatInstrument hA) := by
  refine ⟨fun i ↦ ?_, fun ρ ↦ ?_⟩
  · let b := (hA.isPositive i).isSymmetric.eigenvectorBasis rfl
    let μ := (hA.isPositive i).isSymmetric.eigenvalues rfl
    let v := optEigenvector hA i
    let L : Fin (Module.finrank ℂ H) → (H →ₗ[ℂ] H) := fun k ↦
      ((Real.sqrt (μ k) : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ v (b k) : H →ₗ[ℂ] H)
    have hkraus : optRepeatInstrument hA i = krausLinearSuperop L := by
      ext σ x
      rw [optRepeatInstrument_apply, krausLinearSuperop_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
      have hterm : ∀ k : Fin (Module.finrank ℂ H), (L k ∘ₗ σ ∘ₗ (L k).adjoint) x =
          ⟪b k, (σ * A i) (b k)⟫_ℂ • (InnerProductSpace.rankOne ℂ v v : H →ₗ[ℂ] H) x :=
        fun k ↦ by
        have h1 : (InnerProductSpace.rankOne ℂ v (b k) : H →ₗ[ℂ] H).adjoint =
            (InnerProductSpace.rankOne ℂ (b k) v : H →ₗ[ℂ] H) := by
          refine LinearMap.ext fun y ↦ ext_inner_left ℂ fun w ↦ ?_
          rw [LinearMap.adjoint_inner_right]
          simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
            inner_smul_left, inner_smul_right, inner_conj_symm]; ring
        have hadj : (L k).adjoint =
            ((Real.sqrt (μ k) : ℝ) : ℂ) • (InnerProductSpace.rankOne ℂ (b k) v : H →ₗ[ℂ] H) := by
          change (((Real.sqrt (μ k) : ℝ) : ℂ) •
            (InnerProductSpace.rankOne ℂ v (b k) : H →ₗ[ℂ] H)).adjoint = _
          rw [LinearMap.adjoint.map_smulₛₗ, h1, starRingEnd_apply, Complex.star_def,
            Complex.conj_ofReal]
        have hsqrt : ((Real.sqrt (μ k) : ℝ) : ℂ) * ((Real.sqrt (μ k) : ℝ) : ℂ) = (μ k : ℂ) := by
          rw [← Complex.ofReal_mul,
            Real.mul_self_sqrt ((hA.isPositive i).nonneg_eigenvalues rfl k)]
        have hAb : A i (b k) = (μ k : ℂ) • b k :=
          (hA.isPositive i).isSymmetric.apply_eigenvectorBasis rfl k
        rw [hadj]
        simp only [L, LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply, mul_apply_eq_comp, hAb, LinearMap.map_smul,
          inner_smul_right, smul_smul]
        congr 1
        have hre : ((Real.sqrt (μ k) : ℝ) : ℂ) *
              (((Real.sqrt (μ k) : ℝ) : ℂ) * ⟪v, x⟫_ℂ * ⟪b k, σ (b k)⟫_ℂ) =
            (((Real.sqrt (μ k) : ℝ) : ℂ) * ((Real.sqrt (μ k) : ℝ) : ℂ)) *
              ⟪b k, σ (b k)⟫_ℂ * ⟪v, x⟫_ℂ := by ring
        rw [hre, hsqrt]
      simp_rw [hterm, ← Finset.sum_smul, ← LinearMap.trace_eq_sum_inner (σ * A i) b]; rfl
    rw [hkraus]; exact isCompletelyPositiveSuperop_krausLinearSuperop L
  · simp only [LinearMap.sum_apply, optRepeatInstrument_apply, map_sum, map_smul, smul_eq_mul,
      trace_rankOne_self_eq_norm_sq, norm_optEigenvector, Complex.ofReal_one, one_pow, mul_one]
    rw [← map_sum, ← Finset.mul_sum, hA.sum_eq_one, mul_one]

/-- The measure-and-prepare instrument `optRepeatInstrument hA` is $\mathcal{A}$-compatible. -/
theorem isCompatibleInstrument_optRepeatInstrument [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : IsCompatibleOperatorInstrument (optRepeatInstrument hA) A := by
  refine ⟨isQuantumInstrument_optRepeatInstrument hA, fun i ρ ↦ ?_⟩
  rw [optRepeatInstrument_apply, map_smul, trace_rankOne_self_eq_norm_sq,
    norm_optEigenvector, Complex.ofReal_one, one_pow, smul_eq_mul, mul_one]

/-- Attainment of maximum repeatability probability by `optRepeatInstrument hA`:
$\mathcal{Q}(\rho; \mathcal{A}) = \mathcal{Q}(\rho; \mathcal{A}; \mathcal{J}^{\mathcal{A}})$. -/
theorem maxRepeatProb_eq_instRepeatProb_optRepeatInstrument [Nontrivial H]
    (ρ : H →ₗ[ℂ] H) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    maxRepeatProb ρ A = instRepeatProb ρ A (optRepeatInstrument hA) := by
  rw [maxRepeatProb_def, instRepeatProb_def, xMatrix_def, Finset.mul_sum]
  simp_rw [mul_smul_comm, map_sum, map_smul, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, optRepeatInstrument_apply, smul_mul_assoc, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htr : LinearMap.trace ℂ H ((InnerProductSpace.rankOne ℂ (optEigenvector hA i)
      (optEigenvector hA i) : H →ₗ[ℂ] H) * A i) = (‖(A i).toContinuousLinearMap‖ : ℂ) := by
    rw [LinearMap.trace_mul_comm, trace_mul_rankOne_self, inner_optEigenvector hA i]
  rw [htr, mul_comm (LinearMap.trace ℂ H (ρ * A i)), Complex.re_ofReal_mul]

/-- Optimality of $\mathcal{E}(\rho; \mathcal{A})$ among all $\mathcal{A}$-compatible
instruments. -/
theorem unsharpnessState_le_instUnsharpnessStateI {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) {I : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    (hI : IsCompatibleOperatorInstrument I A) : unsharpnessState ρ A ≤
      instUnsharpnessStateI ρ A I := by
  rw [unsharpnessState_def, instUnsharpnessStateI_def]
  linarith [instRepeatProb_le_maxRepeatProb hρ hA hI]

/-- Attainment of $\mathcal{E}(\rho; \mathcal{A})$ by `optRepeatInstrument hA`. -/
theorem unsharpnessState_eq_instUnsharpnessStateI_optRepeatInstrument [Nontrivial H]
    (ρ : H →ₗ[ℂ] H) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpnessState ρ A = instUnsharpnessStateI ρ A (optRepeatInstrument hA) := by
  rw [unsharpnessState_def, instUnsharpnessStateI_def,
    maxRepeatProb_eq_instRepeatProb_optRepeatInstrument ρ hA]

/-- Nonnegativity of $\mathcal{E}(\rho; \mathcal{A})$ for any density operator $\rho$ and POVM
$\mathcal{A}$. -/
theorem unsharpnessState_nonneg {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : 0 ≤ unsharpnessState ρ A := by
  rw [unsharpnessState_eq_re_trace hρ A]
  exact re_trace_mul_nonneg_of_isPositive hρ.isPositive (xMatrix_le_one hA)

/-- Upper bound $\mathcal{E}(\rho; \mathcal{A}) \le \mathcal{E}(\mathcal{A})$ for any density
operator $\rho$ and POVM $\mathcal{A}$. -/
theorem unsharpnessState_le_unsharpness {ρ : H →ₗ[ℂ] H} (hρ : IsDensityOperator ρ)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : unsharpnessState ρ A ≤ unsharpness A := by
  rw [unsharpnessState_eq_re_trace hρ A, unsharpness_def]
  simpa [hρ.trace_eq_one] using
    hρ.isPositive.re_trace_mul_le_opNorm_mul_re_trace (xMatrix_le_one hA)

/-- Attainment of $\mathcal{E}(\mathcal{A}) = \max_\rho \mathcal{E}(\rho; \mathcal{A})$ by a
pure state. -/
theorem exists_isDensityOperator_unsharpnessState_eq [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ∃ ρ : H →ₗ[ℂ] H, IsDensityOperator ρ ∧ unsharpnessState ρ A = unsharpness A := by
  obtain ⟨v, hv_norm, _, hv_op⟩ :=
    (xMatrix_isPositive hA).exists_unit_eigenvector_one_sub_opNorm (xMatrix_le_one hA)
  let ρ : H →ₗ[ℂ] H := (InnerProductSpace.rankOne ℂ v v : H →ₗ[ℂ] H)
  refine ⟨ρ, isDensityOperator_rankOne hv_norm, ?_⟩
  rw [unsharpnessState_def, maxRepeatProb_def, unsharpness_def, hv_op, RCLike.re_to_complex,
    LinearMap.trace_mul_comm, trace_mul_rankOne_self (xMatrix A) v]

/-- Spectral formula $\mathcal{E}(\mathcal{A}) = 1 - x^{\mathcal{A}}_{\min}$ on a nontrivial
Hilbert space. -/
theorem unsharpness_eq_one_sub_xMin [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpness A = 1 - xMin hA := by
  rw [unsharpness_def, xMin_def]
  exact (xMatrix_isPositive hA).opNorm_one_sub_eq_one_sub_minEigenvalue (xMatrix_le_one hA)

/-- Invariance of $\mathcal{X}^{\mathcal{A}}$ under outcome relabeling by
$e : \kappa \simeq \iota$. -/
theorem xMatrix_comp_equiv {κ : Type*} [Fintype κ] (A : ι → (H →ₗ[ℂ] H)) (e : κ ≃ ι) :
    xMatrix (A ∘ e) = xMatrix A := by
  rw [xMatrix_def, xMatrix_def]
  exact Equiv.sum_comp e fun i ↦ (‖(A i).toContinuousLinearMap‖ : ℂ) • A i

/-- Invariance of $\mathcal{E}(\mathcal{A})$ under outcome relabeling by
$e : \kappa \simeq \iota$. -/
theorem unsharpness_comp_equiv {κ : Type*} [Fintype κ] (A : ι → (H →ₗ[ℂ] H)) (e : κ ≃ ι) :
    unsharpness (A ∘ e) = unsharpness A := by
  rw [unsharpness_def, unsharpness_def, xMatrix_comp_equiv]

/-- Invariance of $\mathcal{E}'(\mathcal{A})$ under outcome relabeling by
$e : \kappa \simeq \iota$. -/
theorem unsharpnessAvg_comp_equiv {κ : Type*} [Fintype κ] (A : ι → (H →ₗ[ℂ] H)) (e : κ ≃ ι) :
    unsharpnessAvg (A ∘ e) = unsharpnessAvg A := by
  rw [unsharpnessAvg_eq_one_sub, unsharpnessAvg_eq_one_sub, xMatrix_comp_equiv]

/-- Unitary covariance of the $X$-matrix:
$\mathcal{X}^{\mathcal{A}^U} = U^\dagger \mathcal{X}^{\mathcal{A}} U$. -/
theorem xMatrix_unitaryConj (A : ι → (H →ₗ[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) :
    xMatrix (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) =
      U.symm.toLinearMap ∘ₗ xMatrix A ∘ₗ U.toLinearMap := by
  rw [xMatrix_def, xMatrix_def]
  have hnorm : ∀ i : ι,
      ‖(U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap).toContinuousLinearMap‖ =
        ‖(A i).toContinuousLinearMap‖ := fun i ↦ opNorm_unitaryConj (A i) U
  simp_rw [hnorm]; ext x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (U.symm.toLinearEquiv.map_smul _ _).symm

/-- Unitary invariance of $\mathcal{E}(\mathcal{A})$ in the Heisenberg picture. -/
theorem unsharpness_unitaryConj (A : ι → (H →ₗ[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) :
    unsharpness (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) = unsharpness A := by
  rw [unsharpness_def, unsharpness_def, xMatrix_unitaryConj]
  have hsub : (1 : H →ₗ[ℂ] H) - U.symm.toLinearMap ∘ₗ xMatrix A ∘ₗ U.toLinearMap =
      U.symm.toLinearMap ∘ₗ ((1 : H →ₗ[ℂ] H) - xMatrix A) ∘ₗ U.toLinearMap := by ext x; simp
  rw [hsub, opNorm_unitaryConj]

/-- Unitary invariance of $\mathcal{E}'(\mathcal{A})$ in the Heisenberg picture. -/
theorem unsharpnessAvg_unitaryConj (A : ι → (H →ₗ[ℂ] H)) (U : H ≃ₗᵢ[ℂ] H) :
    unsharpnessAvg (fun i ↦ U.symm.toLinearMap ∘ₗ A i ∘ₗ U.toLinearMap) = unsharpnessAvg A := by
  rw [unsharpnessAvg_eq_one_sub, unsharpnessAvg_eq_one_sub, xMatrix_unitaryConj]
  have htr : LinearMap.trace ℂ H (U.symm.toLinearMap ∘ₗ xMatrix A ∘ₗ U.toLinearMap) =
      LinearMap.trace ℂ H (xMatrix A) := by
    change LinearMap.trace ℂ H (U.symm.toLinearMap * (xMatrix A * U.toLinearMap)) = _
    rw [LinearMap.trace_mul_comm, mul_assoc]
    have hid : U.toLinearMap * U.symm.toLinearMap = 1 := by ext x; simp
    rw [hid, mul_one]
  rw [htr]

end Section4_1_CompatibilityAndBounds

section Remark2_Faithfulness

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Every sharp observable satisfies $\mathcal{E}(\mathcal{A}) = 0$. -/
theorem unsharpness_eq_zero_of_isSharpPOVM {A : ι → (H →ₗ[ℂ] H)} (hA : IsSharpPOVM A) :
    unsharpness A = 0 := by
  have hx : xMatrix A = 1 := by
    rw [xMatrix_def, ← hA.isPOVM.sum_eq_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : A i = 0
    · simp [hi]
    · obtain ⟨x, hx0⟩ : ∃ x : H, A i x ≠ 0 := by
        by_contra h; push Not at h; exact hi (LinearMap.ext h)
      have heig : A i (A i x) = A i x := by change (A i * A i) x = A i x; rw [hA.sq_eq_self i]
      have hge : 1 ≤ ‖(A i).toContinuousLinearMap‖ := by
        have hle := (A i).toContinuousLinearMap.le_opNorm (A i x)
        change ‖A i (A i x)‖ ≤ ‖(A i).toContinuousLinearMap‖ * ‖A i x‖ at hle
        rw [heig] at hle
        exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.mpr hx0)
      rw [le_antisymm (hA.isPOVM.opNorm_le_one i) hge, Complex.ofReal_one, one_smul]
  rw [unsharpness_def, hx, sub_self]; simp

/-- Every sharp observable on a nontrivial space satisfies $\mathcal{E}'(\mathcal{A}) = 0$. -/
theorem unsharpnessAvg_eq_zero_of_isSharpPOVM [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsSharpPOVM A) : unsharpnessAvg A = 0 := by
  have hle := unsharpnessState_le_unsharpness isDensityOperator_maximallyMixedState hA.isPOVM
  have hnn := unsharpnessState_nonneg isDensityOperator_maximallyMixedState hA.isPOVM
  rw [← unsharpnessAvg_def] at hle hnn; linarith [unsharpness_eq_zero_of_isSharpPOVM hA]

/-- On a nontrivial Hilbert space, $\mathcal{E}(\mathcal{A}) = 0$ if and only if
$\mathcal{E}'(\mathcal{A}) = 0$. -/
theorem unsharpness_eq_zero_iff_unsharpnessAvg_eq_zero [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : unsharpness A = 0 ↔ unsharpnessAvg A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := unsharpnessState_le_unsharpness isDensityOperator_maximallyMixedState hA
    have hnn := unsharpnessState_nonneg isDensityOperator_maximallyMixedState hA
    rw [← unsharpnessAvg_def] at hle hnn; linarith
  · rw [unsharpnessAvg_eq_re_trace] at h
    have hd_pos : (0 : ℝ) < Module.finrank ℂ H := Nat.cast_pos.mpr Module.finrank_pos
    have hre : (LinearMap.trace ℂ H (1 - xMatrix A)).re = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hd_pos.ne'
    have htr : LinearMap.trace ℂ H (1 - xMatrix A) = 0 := by
      rw [trace_eq_re_of_isPositive (xMatrix_le_one hA), hre, Complex.ofReal_zero]
    rw [unsharpness_def, (xMatrix_le_one hA).eq_zero_iff_trace_eq_zero.mpr htr]; simp

/-- If a POVM with nonzero effects satisfies $\mathcal{E}(\mathcal{A}) = 0$, then every effect has
unit operator norm $\|A_i\| = 1$. -/
theorem opNorm_eq_one_of_unsharpness_eq_zero {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A)
    (hne : ∀ i, A i ≠ 0) (hz : unsharpness A = 0) :
    ∀ i, ‖(A i).toContinuousLinearMap‖ = 1 := by
  have hsub0 : (1 : H →ₗ[ℂ] H) - xMatrix A = 0 := by
    rw [unsharpness_def] at hz
    exact LinearMap.ext fun x ↦ congr_arg (fun f : H →L[ℂ] H ↦ f x) (norm_eq_zero.mp hz)
  have hsum : ∑ i : ι, ((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i = 0 := by
    have h1 : ∀ i : ι, ((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i =
        A i - (‖(A i).toContinuousLinearMap‖ : ℂ) • A i := fun i ↦ by ext x; simp [sub_smul]
    simp_rw [h1, Finset.sum_sub_distrib, hA.sum_eq_one, ← xMatrix_def, hsub0]
  have hpos : ∀ i : ι, (((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i).IsPositive :=
    fun i ↦ (hA.isPositive i).smul_of_nonneg
      (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hA.opNorm_le_one i), rfl⟩)
  have htr_sum : ∑ i : ι,
      (LinearMap.trace ℂ H (((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i)).re = 0 := by
    rw [← Complex.re_sum, ← map_sum, hsum, map_zero, Complex.zero_re]
  intro i
  have htr_i : (LinearMap.trace ℂ H
      (((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      (Complex.nonneg_iff.mp (hpos j).trace_nonneg).1).mp htr_sum i (Finset.mem_univ i)
  have htr0 : LinearMap.trace ℂ H (((1 - ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • A i) = 0 := by
    rw [trace_eq_re_of_isPositive (hpos i), htr_i, Complex.ofReal_zero]
  rcases smul_eq_zero.mp ((hpos i).eq_zero_iff_trace_eq_zero.mpr htr0) with hc | hAi
  · linarith [Complex.ofReal_eq_zero.mp hc]
  · exact absurd hAi (hne i)

/-- If every effect of a POVM satisfies $\|A_i\| = 1$, there exist orthonormal unit eigenvectors
$v_i$ with $A_i v_i = v_i$ and $A_j v_i = 0$ for all $j \ne i$. -/
theorem exists_orthonormal_eigenvectors_of_opNorm_eq_one [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (hnorm : ∀ i, ‖(A i).toContinuousLinearMap‖ = 1) :
    ∃ v : ι → H, Orthonormal ℂ v ∧ (∀ i, A i (v i) = v i) ∧
      (∀ i j, j ≠ i → A j (v i) = 0) := by
  classical
  let v : ι → H := fun i ↦ (hA.isPositive i).exists_unit_eigenvector_opNorm.choose
  have hv_norm : ∀ i, ‖v i‖ = 1 :=
    fun i ↦ (hA.isPositive i).exists_unit_eigenvector_opNorm.choose_spec.1
  have hv_eig : ∀ i, A i (v i) = v i := fun i ↦ by
    have h := (hA.isPositive i).exists_unit_eigenvector_opNorm.choose_spec.2.1
    change A i (v i) = (‖(A i).toContinuousLinearMap‖ : ℂ) • v i at h
    rwa [hnorm i, Complex.ofReal_one, one_smul] at h
  have hv_off : ∀ i j, j ≠ i → A j (v i) = 0 := fun i j hji ↦ by
    have hsum : (∑ k : ι, (⟪v i, A k (v i)⟫_ℂ).re) = 1 := by
      have hid : (1 : H →ₗ[ℂ] H) (v i) = v i := rfl
      have h1 : (∑ k : ι, ⟪v i, A k (v i)⟫_ℂ) = 1 := by
        rw [← inner_sum, ← LinearMap.sum_apply, hA.sum_eq_one, hid,
          inner_self_eq_norm_sq_to_K, hv_norm i]; simp
      simpa using congr_arg Complex.re h1
    have hii : (⟪v i, A i (v i)⟫_ℂ).re = 1 := by
      rw [hv_eig i, ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), hv_norm i, one_pow]
    have hrest : (∑ k ∈ Finset.univ.erase i, (⟪v i, A k (v i)⟫_ℂ).re) = 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ (⟪v i, A k (v i)⟫_ℂ).re)
        (Finset.mem_univ i), hii] at hsum; linarith
    have hj_zero : (⟪v i, A j (v i)⟫_ℂ).re = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        (hA.isPositive k).re_inner_nonneg_right (v i)).mp hrest j
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hS : ‖(hA.isPositive j).sqrt (v i)‖ ^ 2 = 0 := by
      rw [(hA.isPositive j).norm_sqrt_apply_sq, RCLike.re_to_complex,
        hA.isSymmetric j (v i) (v i), hj_zero]
    rw [← (hA.isPositive j).sqrt_sq, LinearMap.comp_apply,
      norm_eq_zero.mp (sq_eq_zero_iff.mp hS), map_zero]
  refine ⟨v, ⟨hv_norm, fun {i j} hij ↦ ?_⟩, hv_eig, hv_off⟩
  dsimp only; rw [← hv_eig i, hA.isSymmetric i (v i) (v j), hv_off j i hij, inner_zero_right]

/-- If a nonzero-effect POVM satisfies $\mathcal{E}(\mathcal{A}) = 0$, then
$n_{\mathcal{A}} \le d$. -/
theorem card_le_finrank_of_unsharpness_eq_zero [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) (hne : ∀ i, A i ≠ 0) (hz : unsharpness A = 0) :
    Fintype.card ι ≤ Module.finrank ℂ H := by
  obtain ⟨_, horth, _⟩ := exists_orthonormal_eigenvectors_of_opNorm_eq_one hA
    (opNorm_eq_one_of_unsharpness_eq_zero hA hne hz)
  exact horth.linearIndependent.fintype_card_le_finrank

/-- Faithfulness of $\mathcal{E}$ for nonzero-effect POVMs with $n_{\mathcal{A}} \ge d$:
$\mathcal{E}(\mathcal{A}) = 0$ implies $\mathcal{A}$ is a rank-$1$ sharp observable (PVM). -/
theorem isSharpPOVM_of_unsharpness_eq_zero_of_finrank_le_card [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (hne : ∀ i, A i ≠ 0) (hz : unsharpness A = 0)
    (hcard : Module.finrank ℂ H ≤ Fintype.card ι) :
    IsSharpPOVM A ∧ ∃ v : ι → H, Orthonormal ℂ v ∧
      ∀ i, A i = (InnerProductSpace.rankOne ℂ (v i) (v i) : H →ₗ[ℂ] H) := by
  obtain ⟨v, horth, hv_eig, hv_off⟩ := exists_orthonormal_eigenvectors_of_opNorm_eq_one hA
    (opNorm_eq_one_of_unsharpness_eq_zero hA hne hz)
  have hcard_eq : Fintype.card ι = Module.finrank ℂ H :=
    le_antisymm horth.linearIndependent.fintype_card_le_finrank hcard
  have : Nonempty ι := hA.nonempty_of_nontrivial
  let b := basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent hcard_eq
  have hrank : ∀ i, A i = (InnerProductSpace.rankOne ℂ (v i) (v i) : H →ₗ[ℂ] H) := fun i ↦ by
    refine b.ext fun k ↦ ?_
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]
    by_cases hki : k = i
    · subst hki; rw [hv_eig k, inner_self_eq_norm_sq_to_K, horth.1 k]; simp
    · rw [hv_off k i (Ne.symm hki), horth.2 (Ne.symm hki), zero_smul]
  refine ⟨⟨hA, fun i ↦ ?_⟩, v, horth, hrank⟩
  rw [hrank i]; ext x
  simp [mul_apply_eq_comp, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, horth.1 i]

/-- Faithfulness of $\mathcal{E}'$ for nonzero-effect POVMs with $n_{\mathcal{A}} \ge d$:
$\mathcal{E}'(\mathcal{A}) = 0$ implies $\mathcal{A}$ is a rank-$1$ sharp observable (PVM). -/
theorem isSharpPOVM_of_unsharpnessAvg_eq_zero_of_finrank_le_card [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (hne : ∀ i, A i ≠ 0) (hz : unsharpnessAvg A = 0)
    (hcard : Module.finrank ℂ H ≤ Fintype.card ι) :
    IsSharpPOVM A ∧ ∃ v : ι → H, Orthonormal ℂ v ∧
      ∀ i, A i = (InnerProductSpace.rankOne ℂ (v i) (v i) : H →ₗ[ℂ] H) :=
  isSharpPOVM_of_unsharpness_eq_zero_of_finrank_le_card hA hne
    ((unsharpness_eq_zero_iff_unsharpnessAvg_eq_zero hA).mpr hz) hcard

/-- Unconditional faithfulness of $\mathcal{E}$ on all qubit observables ($\dim H = 2$), with no
restriction on outcome count or nonzero effects. -/
theorem unsharpness_eq_zero_iff_isSharpPOVM_fin_two (hd : Module.finrank ℂ H = 2)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : unsharpness A = 0 ↔ IsSharpPOVM A := by
  classical
  have hpos_d : 0 < Module.finrank ℂ H := by omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hpos_d
  refine ⟨fun hz ↦ ?_, unsharpness_eq_zero_of_isSharpPOVM⟩
  let s : Finset ι := Finset.univ.filter fun i ↦ A i ≠ 0
  let ιpos := {i : ι // i ∈ s}
  let Apos : ιpos → (H →ₗ[ℂ] H) := fun i ↦ A i.1
  have hsum_pos : ∑ i : ιpos, Apos i = 1 := by
    rw [show (∑ i : ιpos, Apos i) = ∑ i ∈ s, A i from
        (Finset.sum_subtype s (fun _ ↦ Iff.rfl) A).symm, ← hA.sum_eq_one]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simpa [s] using hi
  have hApos : IsOperatorPOVM Apos := ⟨fun i ↦ hA.isPositive i.1, hsum_pos⟩
  have hne : ∀ i : ιpos, Apos i ≠ 0 := fun i ↦ (Finset.mem_filter.mp i.2).2
  have hxpos : xMatrix Apos = xMatrix A := by
    rw [xMatrix_def, xMatrix_def,
      show (∑ i : ιpos, (‖(Apos i).toContinuousLinearMap‖ : ℂ) • Apos i) =
        ∑ i ∈ s, (‖(A i).toContinuousLinearMap‖ : ℂ) • A i from
        (Finset.sum_subtype s (fun _ ↦ Iff.rfl)
          (fun i ↦ (‖(A i).toContinuousLinearMap‖ : ℂ) • A i)).symm]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi; simp [hi]
  have hzpos : unsharpness Apos = 0 := by rwa [unsharpness_def, hxpos, ← unsharpness_def]
  have hle2 : Fintype.card ιpos ≤ 2 := hd ▸ card_le_finrank_of_unsharpness_eq_zero hApos hne hzpos
  have hpos_card : 0 < Fintype.card ιpos := hApos.card_pos_of_nontrivial
  have hsharppos : IsSharpPOVM Apos := by
    by_cases hcard2 : 2 ≤ Fintype.card ιpos
    · exact (isSharpPOVM_of_unsharpness_eq_zero_of_finrank_le_card hApos hne hzpos
        (hd ▸ hcard2)).1
    · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp (by omega : Fintype.card ιpos = 1)
      have hAi0 : Apos i₀ = 1 := by
        rw [← hApos.sum_eq_one]
        exact (Finset.sum_eq_single i₀ (fun j _ hj ↦ absurd (hi₀ j) hj)
          (fun hi ↦ absurd (Finset.mem_univ i₀) hi)).symm
      exact ⟨hApos, fun j ↦ by rw [hi₀ j, hAi0, mul_one]⟩
  refine ⟨hA, fun i ↦ ?_⟩
  by_cases hi : A i = 0
  · simp [hi]
  · exact hsharppos.sq_eq_self ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

/-- Unconditional faithfulness of $\mathcal{E}'$ on all qubit observables ($\dim H = 2$), with no
restriction on outcome count or nonzero effects. -/
theorem unsharpnessAvg_eq_zero_iff_isSharpPOVM_fin_two (hd : Module.finrank ℂ H = 2)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : unsharpnessAvg A = 0 ↔ IsSharpPOVM A := by
  have hpos_d : 0 < Module.finrank ℂ H := by omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hpos_d
  rw [← unsharpness_eq_zero_iff_unsharpnessAvg_eq_zero hA]
  exact unsharpness_eq_zero_iff_isSharpPOVM_fin_two hd hA

/-- Qutrit unsharp witness on $\mathbb{C}^3$ with two nonzero effects:
$A'_0 = \mathrm{diag}(1, \frac{1}{2}, 0)$ and $A'_1 = \mathrm{diag}(0, \frac{1}{2}, 1)$. -/
noncomputable def exRemark2Qutrit :
    Fin 2 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  fun i ↦ if i = 0 then diagOp ![1, 1 / 2, 0] else diagOp ![0, 1 / 2, 1]

/-- Definitional expansion of `exRemark2Qutrit`. -/
lemma exRemark2Qutrit_def :
    exRemark2Qutrit =
      fun i ↦ if i = 0 then diagOp ![1, 1 / 2, 0] else diagOp ![0, 1 / 2, 1] := by rfl

/-- Outcome-wise evaluation of `exRemark2Qutrit`. -/
@[simp]
lemma exRemark2Qutrit_apply (i : Fin 2) :
    exRemark2Qutrit i =
      if i = 0 then diagOp ![1, 1 / 2, 0] else diagOp ![0, 1 / 2, 1] := by rfl

/-- The qutrit witness `exRemark2Qutrit` is a valid POVM. -/
theorem isPOVM_exRemark2Qutrit : IsOperatorPOVM exRemark2Qutrit := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [exRemark2Qutrit_apply]
    split_ifs <;> rw [diagOp_isPositive_iff] <;> intro k <;> fin_cases k <;> norm_num
  · ext x k; rw [LinearMap.sum_apply, Fin.sum_univ_two]; fin_cases k <;> simp; ring

/-- The unsharp qutrit witness `exRemark2Qutrit` has $\mathcal{E} = 0$. -/
theorem unsharpness_exRemark2Qutrit : unsharpness exRemark2Qutrit = 0 := by
  have h0 : exRemark2Qutrit 0 = diagOp ![1, 1 / 2, 0] := by simp [exRemark2Qutrit_apply]
  have h1 : exRemark2Qutrit 1 = diagOp ![0, 1 / 2, 1] := by simp [exRemark2Qutrit_apply]
  have hn0 : ‖(exRemark2Qutrit 0).toContinuousLinearMap‖ = 1 := by
    rw [h0]; exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 0
      (fun k ↦ by fin_cases k <;> norm_num)
  have hn1 : ‖(exRemark2Qutrit 1).toContinuousLinearMap‖ = 1 := by
    rw [h1]; exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 2
      (fun k ↦ by fin_cases k <;> norm_num)
  have hx : xMatrix exRemark2Qutrit = 1 := by
    rw [xMatrix_def, Fin.sum_univ_two, hn0, hn1, Complex.ofReal_one, one_smul, one_smul]
    simpa [Fin.sum_univ_two] using isPOVM_exRemark2Qutrit.sum_eq_one
  rw [unsharpness_def, hx, sub_self]; simp

/-- The unsharp qutrit witness `exRemark2Qutrit` has $\mathcal{E}' = 0$. -/
theorem unsharpnessAvg_exRemark2Qutrit : unsharpnessAvg exRemark2Qutrit = 0 :=
  (unsharpness_eq_zero_iff_unsharpnessAvg_eq_zero isPOVM_exRemark2Qutrit).mp
    unsharpness_exRemark2Qutrit

/-- The qutrit witness `exRemark2Qutrit` is not sharp (`¬ IsSharpPOVM exRemark2Qutrit`). -/
theorem not_isSharpPOVM_exRemark2Qutrit : ¬ IsSharpPOVM exRemark2Qutrit := by
  intro h
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 1)
    (LinearMap.congr_fun (h.sq_eq_self 0) (EuclideanSpace.single 1 1))
  simp only [mul_apply_eq_comp, exRemark2Qutrit_apply, ↓reduceIte, diagOp_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.single_eq_same] at hcoord
  norm_num at hcoord

/-- Three-outcome qutrit witness on $\mathbb{C}^3$ with one zero effect
($n_{\mathcal{A}} = d = 3$): $A_0 = \mathrm{diag}(1, \frac{1}{2}, 0)$,
$A_1 = \mathrm{diag}(0, \frac{1}{2}, 1)$, $A_2 = 0$. -/
noncomputable def exRemark2QutritZero :
    Fin 3 → (EuclideanSpace ℂ (Fin 3) →ₗ[ℂ] EuclideanSpace ℂ (Fin 3)) :=
  fun i ↦ if i = 0 then diagOp ![1, 1 / 2, 0] else if i = 1 then diagOp ![0, 1 / 2, 1] else 0

/-- Definitional expansion of `exRemark2QutritZero`. -/
lemma exRemark2QutritZero_def :
    exRemark2QutritZero =
      fun i ↦ if i = 0 then diagOp ![1, 1 / 2, 0]
        else if i = 1 then diagOp ![0, 1 / 2, 1] else 0 := by rfl

/-- Outcome-wise evaluation of `exRemark2QutritZero`. -/
@[simp]
lemma exRemark2QutritZero_apply (i : Fin 3) :
    exRemark2QutritZero i =
      if i = 0 then diagOp ![1, 1 / 2, 0]
      else if i = 1 then diagOp ![0, 1 / 2, 1] else 0 := by rfl

/-- The 3-outcome qutrit witness `exRemark2QutritZero` is a valid POVM. -/
theorem isPOVM_exRemark2QutritZero : IsOperatorPOVM exRemark2QutritZero := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [exRemark2QutritZero_apply]; split_ifs
    · rw [diagOp_isPositive_iff]; intro k; fin_cases k <;> norm_num
    · rw [diagOp_isPositive_iff]; intro k; fin_cases k <;> norm_num
    · exact LinearMap.isPositive_zero
  · ext x k; rw [LinearMap.sum_apply, Fin.sum_univ_three]; fin_cases k <;> simp; ring

/-- The 3-outcome qutrit witness `exRemark2QutritZero` satisfies $\mathcal{E} = 0$. -/
theorem unsharpness_exRemark2QutritZero : unsharpness exRemark2QutritZero = 0 := by
  have h0 : exRemark2QutritZero 0 = diagOp ![1, 1 / 2, 0] := by simp [exRemark2QutritZero_apply]
  have h1 : exRemark2QutritZero 1 = diagOp ![0, 1 / 2, 1] := by simp [exRemark2QutritZero_apply]
  have h2 : exRemark2QutritZero 2 = 0 := by simp [exRemark2QutritZero_apply]
  have hn0 : ‖(exRemark2QutritZero 0).toContinuousLinearMap‖ = 1 := by
    rw [h0]; exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 0
      (fun k ↦ by fin_cases k <;> norm_num)
  have hn1 : ‖(exRemark2QutritZero 1).toContinuousLinearMap‖ = 1 := by
    rw [h1]; exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 2
      (fun k ↦ by fin_cases k <;> norm_num)
  have hx : xMatrix exRemark2QutritZero = 1 := by
    rw [xMatrix_def, Fin.sum_univ_three, hn0, hn1, Complex.ofReal_one, one_smul, one_smul, h2,
      smul_zero, add_zero]
    simpa [Fin.sum_univ_three, h2] using isPOVM_exRemark2QutritZero.sum_eq_one
  rw [unsharpness_def, hx, sub_self]; simp

/-- The 3-outcome qutrit witness `exRemark2QutritZero` satisfies $\mathcal{E}' = 0$. -/
theorem unsharpnessAvg_exRemark2QutritZero : unsharpnessAvg exRemark2QutritZero = 0 :=
  (unsharpness_eq_zero_iff_unsharpnessAvg_eq_zero isPOVM_exRemark2QutritZero).mp
    unsharpness_exRemark2QutritZero

/-- Even with $n_{\mathcal{A}} = d = 3$, `exRemark2QutritZero` is not sharp (`¬ IsSharpPOVM`). -/
theorem not_isSharpPOVM_exRemark2QutritZero : ¬ IsSharpPOVM exRemark2QutritZero := by
  intro h
  have hcoord := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 1)
    (LinearMap.congr_fun (h.sq_eq_self 0) (EuclideanSpace.single 1 1))
  simp only [mul_apply_eq_comp, exRemark2QutritZero_apply, ↓reduceIte, diagOp_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.single_eq_same] at hcoord
  norm_num at hcoord

end Remark2_Faithfulness

section Lemmas3And4_UpperBounds

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Comparison $\mathcal{E}(\mathcal{A}) \le \mathcal{E}^L(\mathcal{A})$ between
instrument-independent and Lüders unsharpness. -/
theorem unsharpness_le_ludersUnsharpness {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpness A ≤ ludersUnsharpness A := by
  rw [unsharpness_def, ludersUnsharpness_def]
  have hle : (1 : H →ₗ[ℂ] H) - xMatrix A ≤ 1 - eMatrix A := by
    rw [LinearMap.le_def, show (1 : H →ₗ[ℂ] H) - eMatrix A - (1 - xMatrix A) =
      xMatrix A - eMatrix A by abel]
    exact eMatrix_le_xMatrix hA
  exact (xMatrix_le_one hA).opNorm_le_of_le hle

/-- Lower bound $1 / n_{\mathcal{A}} \le x^{\mathcal{A}}_{\min}$ on the lowest eigenvalue of the
$X$-matrix. -/
theorem inv_card_le_xMin [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    1 / (Fintype.card ι : ℝ) ≤ xMin hA := by
  obtain ⟨v, hv_norm, _, hv_inner⟩ :=
    (xMatrix_isPositive hA).isSymmetric.exists_unit_eigenvector_minEigenvalue
  let x : ι → ℝ := fun i ↦ (⟪v, A i v⟫_ℂ).re
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ (hA.isPositive i).re_inner_nonneg_right v
  have hx_sum : ∑ i : ι, x i = 1 := by
    have hid : (1 : H →ₗ[ℂ] H) v = v := rfl
    have h1 : (∑ i : ι, ⟪v, A i v⟫_ℂ) = 1 := by
      rw [← inner_sum, ← LinearMap.sum_apply, hA.sum_eq_one, hid,
        inner_self_eq_norm_sq_to_K, hv_norm]; simp
    simpa [x, Complex.re_sum] using congr_arg Complex.re h1
  have hx_le_norm : ∀ i, x i ≤ ‖(A i).toContinuousLinearMap‖ := fun i ↦ by
    calc x i ≤ ‖⟪v, A i v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖A i v‖ := norm_inner_le_norm v (A i v)
      _ ≤ ‖v‖ * (‖(A i).toContinuousLinearMap‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left ((A i).toContinuousLinearMap.le_opNorm v) (norm_nonneg v)
      _ = ‖(A i).toContinuousLinearMap‖ := by rw [hv_norm]; ring
  have hxmin_ge : ∑ i : ι, x i ^ 2 ≤ xMin hA := by
    rw [← xMin_def hA] at hv_inner
    have hx_inner : xMin hA = ∑ i : ι, ‖(A i).toContinuousLinearMap‖ * x i := by
      rw [← hv_inner, xMatrix_def, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, inner_sum, inner_smul_right, RCLike.re_to_complex,
        Complex.re_sum, Complex.re_ofReal_mul]; rfl
    rw [hx_inner]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (hx_le_norm i) (hx_nonneg i)
  have hcs := sq_sum_le_card_mul_sum_sq Finset.univ x
  rw [Finset.card_univ, hx_sum, one_pow] at hcs
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hA.card_pos_of_nontrivial
  exact ((div_le_iff₀ hn_pos).mpr (by linarith)).trans hxmin_ge

/-- Lemma 3 (, Section 4.1): upper bound
$\mathcal{E}(\mathcal{A}) \le 1 - \frac{1}{n_{\mathcal{A}}}$. -/
theorem unsharpness_le_one_sub_inv_card [Nontrivial H] {A : ι →
    (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpness A ≤ 1 - 1 / (Fintype.card ι : ℝ) := by
  rw [unsharpness_eq_one_sub_xMin hA]; linarith [inv_card_le_xMin hA]

private lemma xMatrix_uniformPOVM [Nontrivial H] {n : ℕ} (hn : 0 < n) :
    xMatrix (uniformPOVM H n) = ((n : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) := by
  have hnorm : ∀ i : Fin n, ‖(uniformPOVM H n i).toContinuousLinearMap‖ = (n : ℝ)⁻¹ := fun i ↦ by
    have hclm : (uniformPOVM H n i).toContinuousLinearMap =
        ((n : ℂ)⁻¹) • (1 : H →L[ℂ] H) := by ext x; simp [uniformPOVM_apply]
    rw [hclm, norm_smul, norm_inv, Complex.norm_natCast, norm_one, mul_one]
  rw [xMatrix_def]
  simp_rw [hnorm, uniformPOVM_apply, smul_smul, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ n, smul_smul]
  congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Tightness of the upper bound: $\mathcal{E}(\mathcal{T}^n) = 1 - \frac{1}{n}$ for $n > 0$. -/
theorem unsharpness_uniformPOVM [Nontrivial H] {n : ℕ} (hn : 0 < n) :
    unsharpness (uniformPOVM H n) = 1 - 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hclm : ((1 : H →ₗ[ℂ] H) - xMatrix (uniformPOVM H n)).toContinuousLinearMap =
      (((1 - 1 / (n : ℝ) : ℝ) : ℂ) • (1 : H →L[ℂ] H)) := by
    rw [xMatrix_uniformPOVM hn]; ext x; simp [sub_smul, one_div]
  have hnn : 0 ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.mpr ((div_le_one hn_pos).mpr (by exact_mod_cast hn))
  rw [unsharpness_def, hclm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn,
    norm_one, mul_one]

/-- Comparison $\mathcal{E}'(\mathcal{A}) \le \mathcal{E}'^L(\mathcal{A})$ between
state-averaged instrument-independent and Lüders unsharpness. -/
theorem unsharpnessAvg_le_ludersUnsharpnessAvg [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : unsharpnessAvg A ≤ ludersUnsharpnessAvg A := by
  rw [unsharpnessAvg_eq_one_sub, ludersUnsharpnessAvg_eq_one_sub]
  have hd_pos : (0 : ℝ) < Module.finrank ℂ H := Nat.cast_pos.mpr Module.finrank_pos
  have hdiff : 0 ≤ (LinearMap.trace ℂ H (xMatrix A - eMatrix A)).re :=
    (Complex.nonneg_iff.mp (eMatrix_le_xMatrix hA).trace_nonneg).1
  rw [map_sub, Complex.sub_re, sub_nonneg] at hdiff; gcongr

/-- Comparison $\mathcal{E}'(\mathcal{A}) \le \mathcal{E}(\mathcal{A})$. -/
theorem unsharpnessAvg_le_unsharpness [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpnessAvg A ≤ unsharpness A := by
  rw [unsharpnessAvg_def]
  exact unsharpnessState_le_unsharpness isDensityOperator_maximallyMixedState hA

/-- Lemma 4 (, Section 4.1): upper bound
$\mathcal{E}'(\mathcal{A}) \le 1 - \frac{1}{n_{\mathcal{A}}}$. -/
theorem unsharpnessAvg_le_one_sub_inv_card [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) : unsharpnessAvg A ≤ 1 - 1 / (Fintype.card ι : ℝ) :=
  (unsharpnessAvg_le_unsharpness hA).trans (unsharpness_le_one_sub_inv_card hA)

/-- Tightness of the upper bound: $\mathcal{E}'(\mathcal{T}^n) = 1 - \frac{1}{n}$ for
$n > 0$. -/
theorem unsharpnessAvg_uniformPOVM [Nontrivial H] {n : ℕ} (hn : 0 < n) :
    unsharpnessAvg (uniformPOVM H n) = 1 - 1 / (n : ℝ) := by
  have hd_ne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [unsharpnessAvg_eq_one_sub, xMatrix_uniformPOVM hn, map_smul, LinearMap.trace_one,
    smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re, one_div]
  congr 1; field_simp [hd_ne]

end Lemmas3And4_UpperBounds

section Section4_2_Theorems3And4_Propositions1And2

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

/-- Operator norm of white-noise fuzzified POVM effects
$\|\lambda A_i + \frac{1-\lambda}{n_{\mathcal{A}}}\mathbb{I}\| =
\lambda \|A_i\| + \frac{1-\lambda}{n_{\mathcal{A}}}$ for $\lambda \in [0, 1]$. -/
theorem opNorm_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) (i : ι) :
    ‖(whiteNoisePOVM lam A i).toContinuousLinearMap‖ =
      lam * ‖(A i).toContinuousLinearMap‖ + (1 - lam) / (Fintype.card ι : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr hA.card_pos_of_nontrivial
  rw [whiteNoisePOVM_apply]
  exact (hA.isPositive i).opNorm_smul_add_smul_one_eq hlam0
    (div_nonneg (sub_nonneg.mpr hlam1) hcard_pos.le)

/-- Exact $X$-matrix formula for the white-noise fuzzified observable $\mathcal{A}^\lambda$. -/
theorem xMatrix_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    xMatrix (whiteNoisePOVM lam A) =
      (lam ^ 2 : ℂ) • xMatrix A +
        (((1 - lam) * (lam * (∑ i, ‖(A i).toContinuousLinearMap‖) + 1) /
          (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
  have hn_c : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
  rw [xMatrix_def]
  have hterm : ∀ i : ι,
      (‖(whiteNoisePOVM lam A i).toContinuousLinearMap‖ : ℂ) • whiteNoisePOVM lam A i =
        (lam ^ 2 : ℂ) • ((‖(A i).toContinuousLinearMap‖ : ℂ) • A i) +
          (((lam * (1 - lam) / (Fintype.card ι : ℝ) : ℝ) : ℂ) •
            ((‖(A i).toContinuousLinearMap‖ : ℂ) • (1 : H →ₗ[ℂ] H) + A i) +
          ((((1 - lam) / (Fintype.card ι : ℝ)) ^ 2 : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H)) := fun i ↦ by
    rw [opNorm_whiteNoisePOVM hlam0 hlam1 hA i, whiteNoisePOVM_apply]
    ext x
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, smul_add, smul_smul]
    push_cast; module
  simp only [hterm, Finset.sum_add_distrib, ← Finset.smul_sum, hA.sum_eq_one, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ (Fintype.card ι)]
  rw [← xMatrix_def]; congr 1
  have hsum1 : ∑ i : ι, (‖(A i).toContinuousLinearMap‖ : ℂ) • (1 : H →ₗ[ℂ] H) =
      ((∑ i, ‖(A i).toContinuousLinearMap‖ : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
    rw [← Finset.sum_smul, Complex.ofReal_sum]
  rw [hsum1]; ext x
  simp only [LinearMap.smul_apply, one_apply_eq_self, smul_add, smul_smul, ← add_smul]
  congr 1; push_cast; field_simp [hn_c]; ring

/-- Defect operator formula $1 - \mathcal{X}^{\mathcal{A}^\lambda} =
\lambda^2 (1 - \mathcal{X}^{\mathcal{A}}) + \gamma(\mathcal{A}, \lambda)\,\mathbb{I}$. -/
theorem one_sub_xMatrix_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (1 : H →ₗ[ℂ] H) - xMatrix (whiteNoisePOVM lam A) =
      (lam ^ 2 : ℂ) • ((1 : H →ₗ[ℂ] H) - xMatrix A) +
        (((1 - lam) * ((Fintype.card ι : ℝ) - 1 +
          lam * ((Fintype.card ι : ℝ) - ∑ i, ‖(A i).toContinuousLinearMap‖)) /
          (Fintype.card ι : ℝ) : ℝ) : ℂ) • (1 : H →ₗ[ℂ] H) := by
  have hn_c : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
  rw [xMatrix_whiteNoisePOVM hlam0 hlam1 hA]; ext x
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    one_apply_eq_self, smul_sub]
  let c₁ : ℂ := (((1 - lam) * (lam * (∑ i, ‖(A i).toContinuousLinearMap‖) + 1) /
    (Fintype.card ι : ℝ) : ℝ) : ℂ)
  let c₂ : ℂ := (((1 - lam) * ((Fintype.card ι : ℝ) - 1 +
    lam * ((Fintype.card ι : ℝ) - ∑ i, ‖(A i).toContinuousLinearMap‖)) /
    (Fintype.card ι : ℝ) : ℝ) : ℂ)
  have hcoeff : (1 : ℂ) - c₁ = (lam ^ 2 : ℂ) + c₂ := by
    dsimp [c₁, c₂]; push_cast; field_simp [hn_c]; ring
  calc x - ((lam ^ 2 : ℂ) • xMatrix A x + c₁ • x)
      = ((1 : ℂ) - c₁) • x - (lam ^ 2 : ℂ) • xMatrix A x := by rw [sub_smul, one_smul]; abel
    _ = ((lam ^ 2 : ℂ) + c₂) • x - (lam ^ 2 : ℂ) • xMatrix A x := by rw [hcoeff]
    _ = (lam ^ 2 : ℂ) • x - (lam ^ 2 : ℂ) • xMatrix A x + c₂ • x := by rw [add_smul]; abel

/-- Exact formula for $\mathcal{E}(\mathcal{A}^\lambda)$ when $\lambda \in [0, 1]$. -/
theorem unsharpness_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpness (whiteNoisePOVM lam A) =
      lam ^ 2 * unsharpness A +
        (1 - lam) * ((Fintype.card ι : ℝ) - 1 +
          lam * ((Fintype.card ι : ℝ) - ∑ i, ‖(A i).toContinuousLinearMap‖)) /
          (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr hA.card_pos_of_nontrivial
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hA.card_pos_of_nontrivial
  have hsum_le : ∑ i : ι, ‖(A i).toContinuousLinearMap‖ ≤ (Fintype.card ι : ℝ) := by
    calc ∑ i : ι, ‖(A i).toContinuousLinearMap‖ ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hA.opNorm_le_one i
      _ = (Fintype.card ι : ℝ) := by simp
  have hgamma :
      0 ≤ (1 - lam) * ((Fintype.card ι : ℝ) - 1 +
        lam * ((Fintype.card ι : ℝ) - ∑ i, ‖(A i).toContinuousLinearMap‖)) /
        (Fintype.card ι : ℝ) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr hlam1)
      (add_nonneg (sub_nonneg.mpr hn1) (mul_nonneg hlam0 (sub_nonneg.mpr hsum_le))))
      hn_pos.le
  rw [unsharpness_def, one_sub_xMatrix_whiteNoisePOVM hlam0 hlam1 hA, ← Complex.ofReal_pow]
  have hop := LinearMap.IsPositive.opNorm_one_sub_smul_add_smul_eq (xMatrix_le_one hA)
    (sq_nonneg lam) hgamma
  rw [unsharpness_def]; convert hop

/-- Difference formula $\mathcal{E}(\mathcal{A}^\lambda) - \mathcal{E}(\mathcal{A}) =
(1 - \lambda)(\Sigma^{\mathcal{A}}_1 - \lambda \Sigma^{\mathcal{A}}_2)$. -/
theorem unsharpness_whiteNoisePOVM_sub [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpness (whiteNoisePOVM lam A) - unsharpness A =
      (1 - lam) * (sigma1 hA - lam * sigma2 hA) := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
  rw [unsharpness_whiteNoisePOVM hlam0 hlam1 hA, unsharpness_eq_one_sub_xMin hA, sigma1_def,
    sigma2_def]
  field_simp [hn_ne]; ring

/-- Nonnegativity $\Sigma^{\mathcal{A}}_1 \ge 0$ for every POVM on a nontrivial space. -/
theorem sigma1_nonneg [Nontrivial H] {A : ι →
    (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : 0 ≤ sigma1 hA := by
  rw [sigma1_def, sub_nonneg]; exact inv_card_le_xMin hA

/-- Theorem 3 (, Section 4.2): characterization of white-noise
monotonicity of $\mathcal{E}$:
$\mathcal{E}(\mathcal{A}^\lambda) \ge \mathcal{E}(\mathcal{A})$ for all $\lambda \in [0, 1]$ if
and only if $\Sigma^{\mathcal{A}}_2 \le \Sigma^{\mathcal{A}}_1$. -/
theorem unsharpness_whiteNoisePOVM_iff_sigma2_le_sigma1 [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → unsharpness A ≤ unsharpness (whiteNoisePOVM lam A)) ↔
      sigma2 hA ≤ sigma1 hA := by
  have hiff := affine_monotone_iff (sigma1_nonneg hA) (b := sigma2 hA)
  refine ⟨fun h ↦ hiff.mp fun lam h0 h1 ↦ ?_, fun h lam h0 h1 ↦ ?_⟩
  · rw [← unsharpness_whiteNoisePOVM_sub h0 h1 hA, sub_nonneg]; exact h lam h0 h1
  · rw [← sub_nonneg, unsharpness_whiteNoisePOVM_sub h0 h1 hA]; exact hiff.mpr h lam h0 h1

/-- Exact formula for $\mathcal{E}'(\mathcal{A}^\lambda)$ when $\lambda \in [0, 1]$. -/
theorem unsharpnessAvg_whiteNoisePOVM [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpnessAvg (whiteNoisePOVM lam A) =
      lam ^ 2 * unsharpnessAvg A +
        (1 - lam) * ((Fintype.card ι : ℝ) - 1 +
          lam * ((Fintype.card ι : ℝ) - ∑ i, ‖(A i).toContinuousLinearMap‖)) /
          (Fintype.card ι : ℝ) := by
  have hd_ne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [unsharpnessAvg_eq_re_trace, one_sub_xMatrix_whiteNoisePOVM hlam0 hlam1 hA, map_add,
    map_smul, map_smul, LinearMap.trace_one, smul_eq_mul, smul_eq_mul, Complex.add_re,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re, unsharpnessAvg_eq_re_trace]
  field_simp [hd_ne]

/-- Difference formula $\mathcal{E}'(\mathcal{A}^\lambda) - \mathcal{E}'(\mathcal{A}) =
(1 - \lambda)(\Sigma'^{\mathcal{A}}_1 - \lambda \Sigma'^{\mathcal{A}}_2)$. -/
theorem unsharpnessAvg_whiteNoisePOVM_sub [Nontrivial H] {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    unsharpnessAvg (whiteNoisePOVM lam A) - unsharpnessAvg A =
      (1 - lam) * (sigmaPrime1 A - lam * sigmaPrime2 A) := by
  have hn_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
  rw [unsharpnessAvg_whiteNoisePOVM hlam0 hlam1 hA, unsharpnessAvg_eq_one_sub, sigmaPrime1_def,
    sigmaPrime2_def]
  field_simp [hn_ne]; ring

/-- Nonnegativity $\Sigma'^{\mathcal{A}}_1 \ge 0$ for every POVM on a nontrivial space. -/
theorem sigmaPrime1_nonneg [Nontrivial H] {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    0 ≤ sigmaPrime1 A := by
  have h := unsharpnessAvg_le_one_sub_inv_card hA
  rw [unsharpnessAvg_eq_one_sub] at h; rw [sigmaPrime1_def]; linarith

/-- Theorem 4 (, Section 4.2): characterization of white-noise
monotonicity of $\mathcal{E}'$:
$\mathcal{E}'(\mathcal{A}^\lambda) \ge \mathcal{E}'(\mathcal{A})$ for all $\lambda \in [0, 1]$
if and only if $\Sigma'^{\mathcal{A}}_2 \le \Sigma'^{\mathcal{A}}_1$. -/
theorem unsharpnessAvg_whiteNoisePOVM_iff_sigmaPrime2_le_sigmaPrime1 [Nontrivial H]
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
        unsharpnessAvg A ≤ unsharpnessAvg (whiteNoisePOVM lam A)) ↔
      sigmaPrime2 A ≤ sigmaPrime1 A := by
  have hiff := affine_monotone_iff (sigmaPrime1_nonneg hA) (b := sigmaPrime2 A)
  refine ⟨fun h ↦ hiff.mp fun lam h0 h1 ↦ ?_, fun h lam h0 h1 ↦ ?_⟩
  · rw [← unsharpnessAvg_whiteNoisePOVM_sub h0 h1 hA, sub_nonneg]; exact h lam h0 h1
  · rw [← sub_nonneg, unsharpnessAvg_whiteNoisePOVM_sub h0 h1 hA]; exact hiff.mpr h lam h0 h1

private lemma dichotomic_qubit_spectral_data (hd : Module.finrank ℂ H = 2)
    (hn : Fintype.card ι = 2) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ∃ (i₀ i₁ : ι) (b : OrthonormalBasis (Fin 2) ℂ H) (ω₁ ω₂ : ℝ),
      (∀ f : ι → ℝ, ∑ i, f i = f i₀ + f i₁) ∧ 0 ≤ ω₂ ∧ ω₂ ≤ ω₁ ∧ ω₁ ≤ 1 ∧
      ‖(A i₀).toContinuousLinearMap‖ = ω₁ ∧ ‖(A i₁).toContinuousLinearMap‖ = 1 - ω₂ ∧
      xMatrix A (b 0) = ((ω₁ ^ 2 + (1 - ω₁) * (1 - ω₂) : ℝ) : ℂ) • b 0 ∧
      xMatrix A (b 1) = ((ω₁ * ω₂ + (1 - ω₂) ^ 2 : ℝ) : ℂ) • b 1 := by
  let e : Fin 2 ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  let i₀ : ι := e 0; let i₁ : ι := e 1
  have hsum_fn : ∀ f : ι → ℝ, ∑ i, f i = f i₀ + f i₁ := fun f ↦ by
    rw [← Equiv.sum_comp e f, Fin.sum_univ_two]
  have hsum_op : A i₀ + A i₁ = 1 := by
    rw [← hA.sum_eq_one, ← Equiv.sum_comp e A, Fin.sum_univ_two]
  let b : OrthonormalBasis (Fin 2) ℂ H := (hA.isPositive i₀).isSymmetric.eigenvectorBasis hd
  let μ : Fin 2 → ℝ := (hA.isPositive i₀).isSymmetric.eigenvalues hd
  let ω₁ : ℝ := μ 0; let ω₂ : ℝ := μ 1
  have hω2_nn : 0 ≤ ω₂ := (hA.isPositive i₀).nonneg_eigenvalues hd 1
  have hω2_le : ω₂ ≤ ω₁ := (hA.isPositive i₀).isSymmetric.eigenvalues_antitone hd (by decide)
  have hpos_d : 0 < Module.finrank ℂ H := by omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hpos_d
  have hnorm0 : ‖(A i₀).toContinuousLinearMap‖ = ω₁ :=
    (hA.isPositive i₀).opNorm_eq_eigenvalue_zero hd
  have hω1_le : ω₁ ≤ 1 := hnorm0 ▸ hA.opNorm_le_one i₀
  have hAi0_0 : A i₀ (b 0) = (ω₁ : ℂ) • b 0 :=
    (hA.isPositive i₀).isSymmetric.apply_eigenvectorBasis hd 0
  have hAi0_1 : A i₀ (b 1) = (ω₂ : ℂ) • b 1 :=
    (hA.isPositive i₀).isSymmetric.apply_eigenvectorBasis hd 1
  have hAi1_eq : A i₁ = 1 - A i₀ := eq_sub_of_add_eq' hsum_op
  have hAi1_0 : A i₁ (b 0) = ((1 - ω₁ : ℝ) : ℂ) • b 0 := by
    rw [hAi1_eq, LinearMap.sub_apply, one_apply_eq_self, hAi0_0, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul]
  have hAi1_1 : A i₁ (b 1) = ((1 - ω₂ : ℝ) : ℂ) • b 1 := by
    rw [hAi1_eq, LinearMap.sub_apply, one_apply_eq_self, hAi0_1, Complex.ofReal_sub,
      Complex.ofReal_one, sub_smul, one_smul]
  have hnorm1 : ‖(A i₁).toContinuousLinearMap‖ = 1 - ω₂ := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun x ↦ ?_
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by linarith) (norm_nonneg x)) ?_
      rw [mul_pow, ← b.sum_sq_norm_inner_right, ← b.sum_sq_norm_inner_right, Finset.mul_sum,
        Fin.sum_univ_two, Fin.sum_univ_two]
      have hc0 : ‖⟪b 0, (A i₁).toContinuousLinearMap x⟫_ℂ‖ = (1 - ω₁) * ‖⟪b 0, x⟫_ℂ‖ := by
        change ‖⟪b 0, A i₁ x⟫_ℂ‖ = _
        rw [← hA.isSymmetric i₁, hAi1_0, inner_smul_left, norm_mul, Complex.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have hc1 : ‖⟪b 1, (A i₁).toContinuousLinearMap x⟫_ℂ‖ = (1 - ω₂) * ‖⟪b 1, x⟫_ℂ‖ := by
        change ‖⟪b 1, A i₁ x⟫_ℂ‖ = _
        rw [← hA.isSymmetric i₁, hAi1_1, inner_smul_left, norm_mul, Complex.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      rw [hc0, hc1, mul_pow, mul_pow]
      have hsq0 : (1 - ω₁) ^ 2 ≤ (1 - ω₂) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [sq_nonneg ‖⟪b 0, x⟫_ℂ‖, sq_nonneg ‖⟪b 1, x⟫_ℂ‖]
    · have hle := (A i₁).toContinuousLinearMap.le_opNorm (b 1)
      have happ : ‖(A i₁).toContinuousLinearMap (b 1)‖ = 1 - ω₂ := by
        change ‖A i₁ (b 1)‖ = 1 - ω₂
        rw [hAi1_1, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          b.norm_eq_one 1, mul_one]
      rwa [happ, b.norm_eq_one 1, mul_one] at hle
  have hx0 : xMatrix A (b 0) = ((ω₁ ^ 2 + (1 - ω₁) * (1 - ω₂) : ℝ) : ℂ) • b 0 := by
    rw [xMatrix_def, LinearMap.sum_apply, ← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [LinearMap.smul_apply, i₀, i₁] at *
    rw [hnorm0, hnorm1, hAi0_0, hAi1_0, smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  have hx1 : xMatrix A (b 1) = ((ω₁ * ω₂ + (1 - ω₂) ^ 2 : ℝ) : ℂ) • b 1 := by
    rw [xMatrix_def, LinearMap.sum_apply, ← Equiv.sum_comp e, Fin.sum_univ_two]
    simp only [LinearMap.smul_apply, i₀, i₁] at *
    rw [hnorm0, hnorm1, hAi0_1, hAi1_1, smul_smul, smul_smul, ← add_smul]
    congr 1; push_cast; ring
  exact ⟨i₀, i₁, b, ω₁, ω₂, hsum_fn, hω2_nn, hω2_le, hω1_le, hnorm0, hnorm1, hx0, hx1⟩

/-- Proposition 1 (, Section 4.2): for any dichotomic qubit
observable, $\Sigma^{\mathcal{A}}_2 \le \Sigma^{\mathcal{A}}_1$. -/
theorem qubit_dichotomic_sigma2_le_sigma1 [Nontrivial H] (hd : Module.finrank ℂ H = 2)
    (hn : Fintype.card ι = 2) {A : ι →
      (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : sigma2 hA ≤ sigma1 hA := by
  obtain ⟨_, _, b, ω₁, ω₂, hsum_fn, hω2_nn, hω2_le, hω1_le, hn0, hn1, hx0, hx1⟩ :=
    dichotomic_qubit_spectral_data hd hn hA
  let ω₁' : ℝ := ω₁ ^ 2 + (1 - ω₁) * (1 - ω₂); let ω₂' : ℝ := ω₁ * ω₂ + (1 - ω₂) ^ 2
  have hxmin_ge : min ω₁' ω₂' ≤ xMin hA := by
    obtain ⟨v, hv_norm, _, hv_inner⟩ :=
      (xMatrix_isPositive hA).isSymmetric.exists_unit_eigenvector_minEigenvalue
    rw [← xMin_def hA] at hv_inner
    let c₀ : ℂ := ⟪b 0, v⟫_ℂ; let c₁ : ℂ := ⟪b 1, v⟫_ℂ
    have hv_sum : v = c₀ • b 0 + c₁ • b 1 := by
      simpa [c₀, c₁, b.repr_apply_apply, Fin.sum_univ_two] using (b.sum_repr v).symm
    have hx_apply : xMatrix A v = ((ω₁' : ℂ) * c₀) • b 0 + ((ω₂' : ℂ) * c₁) • b 1 := by
      conv_lhs => rw [hv_sum, map_add, map_smul, map_smul, hx0, hx1]
      simp only [smul_smul, mul_comm (ω₁' : ℂ), mul_comm (ω₂' : ℂ), ω₁', ω₂']
    have hb00 : ⟪b 0, b 0⟫_ℂ = 1 := by simp [b.orthonormal.1 0]
    have hb11 : ⟪b 1, b 1⟫_ℂ = 1 := by simp [b.orthonormal.1 1]
    have hb01 : ⟪b 0, b 1⟫_ℂ = 0 := b.orthonormal.2 (by decide)
    have hb10 : ⟪b 1, b 0⟫_ℂ = 0 := b.orthonormal.2 (by decide)
    have hterm : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z * starRingEnd ℂ z).re = r * ‖z‖ ^ 2 :=
      fun r z ↦ by
      rw [show (r : ℂ) * z * starRingEnd ℂ z = (r : ℂ) * (starRingEnd ℂ z * z) by ring,
        ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    have hdecomp : RCLike.re ⟪v, xMatrix A v⟫_ℂ = ω₁' * ‖c₀‖ ^ 2 + ω₂' * ‖c₁‖ ^ 2 := by
      rw [RCLike.re_to_complex, hx_apply, hv_sum]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hb00, hb11,
        hb01, hb10, mul_zero, mul_one, add_zero, zero_add]
      rw [Complex.add_re, hterm, hterm]
    have hnorm_sum : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 = 1 := by
      have hsq := b.sum_sq_norm_inner_right v
      rw [Fin.sum_univ_two, hv_norm, one_pow] at hsq; exact hsq
    rw [← hv_inner, hdecomp]
    calc min ω₁' ω₂' = min ω₁' ω₂' * (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by rw [hnorm_sum, mul_one]
      _ ≤ ω₁' * ‖c₀‖ ^ 2 + ω₂' * ‖c₁‖ ^ 2 := by
          nlinarith [min_le_left ω₁' ω₂', min_le_right ω₁' ω₂', sq_nonneg ‖c₀‖, sq_nonneg ‖c₁‖]
  have hdiff_ge : 2 * min ω₁' ω₂' - 1 / 2 - (ω₁ + (1 - ω₂)) / 2 ≤ sigma1 hA - sigma2 hA := by
    rw [sigma1_def, sigma2_def, hn, hsum_fn _, hn0, hn1]; norm_num; linarith
  have halg : 0 ≤ 2 * min ω₁' ω₂' - 1 / 2 - (ω₁ + (1 - ω₂)) / 2 := by
    by_cases hsum1 : 1 ≤ ω₁ + ω₂
    · have hle : ω₂' ≤ ω₁' := by
        have hsub : ω₁' - ω₂' = (ω₁ - ω₂) * (ω₁ + ω₂ - 1) := by dsimp [ω₁', ω₂']; ring
        nlinarith
      rw [min_eq_right hle]
      have hid : 2 * (2 * ω₂' - 1 / 2 - (ω₁ + (1 - ω₂)) / 2) =
          (4 * ω₂ - 1) * ω₁ + (4 * ω₂ ^ 2 - 7 * ω₂ + 2) := by dsimp [ω₂']; ring
      have hpos2 : 0 ≤ (4 * ω₂ - 1) * ω₁ + (4 * ω₂ ^ 2 - 7 * ω₂ + 2) := by
        by_cases h4 : 0 ≤ 4 * ω₂ - 1
        · by_cases hhalf : 1 / 2 ≤ ω₂
          · nlinarith [sq_nonneg (2 * ω₂ - 1)]
          · push Not at hhalf; nlinarith
        · push Not at h4; nlinarith [sq_nonneg (2 * ω₂ - 3 / 4)]
      linarith
    · push Not at hsum1
      have hle : ω₁' ≤ ω₂' := by
        have hsub : ω₂' - ω₁' = (ω₁ - ω₂) * (1 - (ω₁ + ω₂)) := by dsimp [ω₁', ω₂']; ring
        nlinarith
      rw [min_eq_left hle]
      have hid : 2 * (2 * ω₁' - 1 / 2 - (ω₁ + (1 - ω₂)) / 2) =
          (4 * ω₁ - 3) * ω₂ + (4 * ω₁ ^ 2 - 5 * ω₁ + 2) := by dsimp [ω₁']; ring
      have hpos2 : 0 ≤ (4 * ω₁ - 3) * ω₂ + (4 * ω₁ ^ 2 - 5 * ω₁ + 2) := by
        by_cases h4 : 0 ≤ 4 * ω₁ - 3
        · nlinarith [sq_nonneg (2 * ω₁ - 5 / 4)]
        · push Not at h4
          by_cases hhalf : ω₁ ≤ 1 / 2
          · nlinarith [sq_nonneg (2 * ω₁ - 1)]
          · push Not at hhalf; nlinarith
      linarith
  linarith

/-- White-noise monotonicity of $\mathcal{E}$ for any dichotomic qubit observable. -/
theorem qubit_dichotomic_unsharpness_le_whiteNoisePOVM [Nontrivial H]
    (hd : Module.finrank ℂ H = 2) (hn : Fintype.card ι = 2) {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → unsharpness A ≤ unsharpness (whiteNoisePOVM lam A) :=
  (unsharpness_whiteNoisePOVM_iff_sigma2_le_sigma1 hA).mpr
    (qubit_dichotomic_sigma2_le_sigma1 hd hn hA)

/-- Proposition 2 (, Section 4.2): for any dichotomic qubit
observable, $\Sigma'^{\mathcal{A}}_2 \le \Sigma'^{\mathcal{A}}_1$. -/
theorem qubit_dichotomic_sigmaPrime2_le_sigmaPrime1 (hd : Module.finrank ℂ H = 2)
    (hn : Fintype.card ι = 2) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    sigmaPrime2 A ≤ sigmaPrime1 A := by
  obtain ⟨_, _, b, ω₁, ω₂, hsum_fn, _, hω2_le, _, hn0, hn1, hx0, hx1⟩ :=
    dichotomic_qubit_spectral_data hd hn hA
  have htr : (LinearMap.trace ℂ H (xMatrix A)).re =
      (ω₁ ^ 2 + (1 - ω₁) * (1 - ω₂)) + (ω₁ * ω₂ + (1 - ω₂) ^ 2) := by
    have hb0 : ⟪b 0, b 0⟫_ℂ = 1 := by simp [b.norm_eq_one 0]
    have hb1 : ⟪b 1, b 1⟫_ℂ = 1 := by simp [b.norm_eq_one 1]
    rw [LinearMap.trace_eq_sum_inner (xMatrix A) b, Fin.sum_univ_two, hx0, hx1,
      inner_smul_right, inner_smul_right, hb0, hb1, mul_one, mul_one,
      Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  have hdiff : 2 * (sigmaPrime1 A - sigmaPrime2 A) = 2 * (ω₁ + ω₂ - 1) ^ 2 + (ω₁ - ω₂) := by
    rw [sigmaPrime1_def, sigmaPrime2_def, hd, hn, htr, hsum_fn _, hn0, hn1]; norm_num; ring
  nlinarith [sq_nonneg (ω₁ + ω₂ - 1)]

/-- White-noise monotonicity of $\mathcal{E}'$ for any dichotomic qubit observable. -/
theorem qubit_dichotomic_unsharpnessAvg_le_whiteNoisePOVM [Nontrivial H]
    (hd : Module.finrank ℂ H = 2) (hn : Fintype.card ι = 2) {A : ι → (H →ₗ[ℂ] H)}
    (hA : IsOperatorPOVM A) :
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → unsharpnessAvg A ≤ unsharpnessAvg (whiteNoisePOVM lam A) :=
  (unsharpnessAvg_whiteNoisePOVM_iff_sigmaPrime2_le_sigmaPrime1 hA).mpr
    (qubit_dichotomic_sigmaPrime2_le_sigmaPrime1 hd hn hA)

end Section4_2_Theorems3And4_Propositions1And2

section Conjecture1Resolution

/-- Counterexample refuting the $\mathcal{E}$ / $(\Sigma_1 \ge \Sigma_2)$ half of Conjecture 1:
a 4-outcome nonzero-effect qubit POVM on $\mathbb{C}^2$ with
$A_0 = \mathrm{diag}(1, 0)$ and $A_1 = A_2 = A_3 = \frac{1}{3}\,\mathrm{diag}(0, 1)$. -/
noncomputable def conjecture1Counterexample :
    Fin 4 → (EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  fun i ↦ if i = 0 then diagOp ![1, 0] else (1 / 3 : ℝ) • diagOp ![0, 1]

/-- Definitional expansion of `conjecture1Counterexample`. -/
lemma conjecture1Counterexample_def :
    conjecture1Counterexample =
      fun i ↦ if i = 0 then diagOp ![1, 0] else (1 / 3 : ℝ) • diagOp ![0, 1] := by rfl

/-- Outcome-wise evaluation of `conjecture1Counterexample`. -/
@[simp]
lemma conjecture1Counterexample_apply (i : Fin 4) :
    conjecture1Counterexample i = if i = 0 then diagOp ![1, 0] else diagOp ![0, 1 / 3] := by
  by_cases hi : i = 0
  · simp [conjecture1Counterexample, hi]
  · simp only [conjecture1Counterexample, hi, ↓reduceIte, diagOp_smul]
    congr 1; ext k; fin_cases k <;> norm_num

/-- The counterexample `conjecture1Counterexample` is a valid qubit POVM. -/
theorem isPOVM_conjecture1Counterexample : IsOperatorPOVM conjecture1Counterexample := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [conjecture1Counterexample_apply]
    split_ifs <;> rw [diagOp_isPositive_iff] <;> intro k <;> fin_cases k <;> norm_num
  · ext x k; rw [LinearMap.sum_apply, Fin.sum_univ_four]; fin_cases k <;> simp; ring

/-- Every effect of `conjecture1Counterexample` is nonzero. -/
theorem conjecture1Counterexample_ne_zero : ∀ i : Fin 4, conjecture1Counterexample i ≠ 0 := by
  intro i h0; fin_cases i
  · have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 0)
      (LinearMap.congr_fun h0 (EuclideanSpace.single 0 1))
    simp [conjecture1Counterexample_apply] at h
  all_goals
    have h := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v.ofLp 1)
      (LinearMap.congr_fun h0 (EuclideanSpace.single 1 1))
    simp [conjecture1Counterexample_apply] at h

private lemma opNorm_conjecture1Counterexample_zero :
    ‖(conjecture1Counterexample 0).toContinuousLinearMap‖ = 1 := by
  have h0 : conjecture1Counterexample 0 = diagOp ![1, 0] := by
    simp [conjecture1Counterexample_apply]
  rw [h0]
  exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 0
    (fun k ↦ by fin_cases k <;> norm_num)

private lemma opNorm_conjecture1Counterexample_succ {i : Fin 4} (hi : i ≠ 0) :
    ‖(conjecture1Counterexample i).toContinuousLinearMap‖ = 1 / 3 := by
  have hi_eq : conjecture1Counterexample i = diagOp ![0, 1 / 3] := by
    simp [conjecture1Counterexample_apply, hi]
  rw [hi_eq]
  exact opNorm_diagOp_eq_of_nonneg (fun k ↦ by fin_cases k <;> norm_num) 1
    (fun k ↦ by fin_cases k <;> norm_num)

/-- Exact $X$-matrix of `conjecture1Counterexample`: $\mathrm{diag}(1, \frac{1}{3})$. -/
theorem xMatrix_conjecture1Counterexample :
    xMatrix conjecture1Counterexample = diagOp ![1, 1 / 3] := by
  rw [xMatrix_def, Fin.sum_univ_four, opNorm_conjecture1Counterexample_zero,
    opNorm_conjecture1Counterexample_succ (by decide),
    opNorm_conjecture1Counterexample_succ (by decide),
    opNorm_conjecture1Counterexample_succ (by decide)]
  ext x k; fin_cases k <;> simp; ring

/-- Lowest eigenvalue $x^{\mathcal{A}}_{\min} = \frac{1}{3}$ for `conjecture1Counterexample`. -/
theorem xMin_conjecture1Counterexample : xMin isPOVM_conjecture1Counterexample = 1 / 3 := by
  rw [xMin_def]
  have hw : ∀ k : Fin 2, 0 ≤ ![1, (1 / 3 : ℝ)] k := fun k ↦ by fin_cases k <;> norm_num
  have hw1 : ∀ k : Fin 2, ![1, (1 / 3 : ℝ)] k ≤ 1 := fun k ↦ by fin_cases k <;> norm_num
  have hmin : ∀ k : Fin 2, ![1, (1 / 3 : ℝ)] 1 ≤ ![1, (1 / 3 : ℝ)] k := fun k ↦ by
    fin_cases k <;> norm_num
  rw [minEigenvalue_eq_of_eq xMatrix_conjecture1Counterexample
    (xMatrix_isPositive isPOVM_conjecture1Counterexample).isSymmetric
    ((diagOp_isPositive_iff _).mpr hw).isSymmetric]
  simpa using minEigenvalue_diagOp_eq_of_nonneg hw hw1 1 hmin

/-- Value $\Sigma_1 = \frac{1}{12}$ for `conjecture1Counterexample`. -/
theorem sigma1_conjecture1Counterexample : sigma1 isPOVM_conjecture1Counterexample = 1 / 12 := by
  rw [sigma1_def, xMin_conjecture1Counterexample, Fintype.card_fin]; norm_num

/-- Value $\Sigma_2 = \frac{1}{6}$ for `conjecture1Counterexample`. -/
theorem sigma2_conjecture1Counterexample : sigma2 isPOVM_conjecture1Counterexample = 1 / 6 := by
  rw [sigma2_def, xMin_conjecture1Counterexample, Fin.sum_univ_four,
    opNorm_conjecture1Counterexample_zero, opNorm_conjecture1Counterexample_succ (by decide),
    opNorm_conjecture1Counterexample_succ (by decide),
    opNorm_conjecture1Counterexample_succ (by decide), Fintype.card_fin]
  norm_num

/-- Unsharpness $\mathcal{E} = \frac{2}{3}$ for `conjecture1Counterexample`. -/
theorem unsharpness_conjecture1Counterexample :
    unsharpness conjecture1Counterexample = 2 / 3 := by
  rw [unsharpness_eq_one_sub_xMin isPOVM_conjecture1Counterexample,
    xMin_conjecture1Counterexample]; norm_num

/-- At $\lambda = \frac{3}{4}$, the white-noise fuzzification of `conjecture1Counterexample` has
strictly smaller unsharpness $\frac{21}{32} < \frac{2}{3}$. -/
theorem unsharpness_whiteNoisePOVM_conjecture1Counterexample :
    unsharpness (whiteNoisePOVM (3 / 4) conjecture1Counterexample) = 21 / 32 := by
  rw [unsharpness_whiteNoisePOVM (by norm_num) (by norm_num) isPOVM_conjecture1Counterexample,
    unsharpness_conjecture1Counterexample, Fin.sum_univ_four,
    opNorm_conjecture1Counterexample_zero, opNorm_conjecture1Counterexample_succ (by decide),
    opNorm_conjecture1Counterexample_succ (by decide),
    opNorm_conjecture1Counterexample_succ (by decide), Fintype.card_fin]
  norm_num

/-- Formal standard-Lean-axioms disproof of the $\Sigma_1 \ge \Sigma_2$ half of Conjecture 1
under all standing hypotheses. -/
theorem not_conjecture1_sigma :
    ¬ (∀ (ι : Type) [Fintype ι] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H],
      Module.finrank ℂ H = 2 →
      ∀ (A : ι → (H →ₗ[ℂ] H)) (hA : IsOperatorPOVM A), sigma2 hA ≤ sigma1 hA) := by
  intro h
  have hle := h (Fin 4) (EuclideanSpace ℂ (Fin 2)) finrank_euclideanSpace_fin
    conjecture1Counterexample isPOVM_conjecture1Counterexample
  rw [sigma1_conjecture1Counterexample, sigma2_conjecture1Counterexample] at hle; norm_num at hle

/-- Formal standard-Lean-axioms disproof of the white-noise monotonicity half
$\mathcal{E}(\mathcal{A}^\lambda) \ge \mathcal{E}(\mathcal{A})$ of Conjecture 1 under all
standing hypotheses. -/
theorem not_conjecture1_unsharpness :
    ¬ (∀ (ι : Type) [Fintype ι] (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H],
      Module.finrank ℂ H = 2 → ∀ (A : ι → (H →ₗ[ℂ] H)), IsOperatorPOVM A →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → unsharpness A ≤ unsharpness (whiteNoisePOVM lam A)) := by
  intro h
  have hle := h (Fin 4) (EuclideanSpace ℂ (Fin 2)) finrank_euclideanSpace_fin
    conjecture1Counterexample isPOVM_conjecture1Counterexample (3 / 4) (by norm_num) (by norm_num)
  rw [unsharpness_conjecture1Counterexample,
    unsharpness_whiteNoisePOVM_conjecture1Counterexample] at hle
  norm_num at hle

/-- Public non-vacuity witness showing the hypotheses of Conjecture 1 are jointly satisfiable on a
nonzero-effect qubit POVM. -/
theorem conjecture1_hypotheses_nonempty :
    ∃ (ι : Type) (_ : Fintype ι) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H) (_ : Nontrivial H)
      (A : ι → (H →ₗ[ℂ] H)), Module.finrank ℂ H = 2 ∧ IsOperatorPOVM A ∧ (∀ i, A i ≠ 0) :=
  ⟨Fin 4, inferInstance, EuclideanSpace ℂ (Fin 2), inferInstance, inferInstance, inferInstance,
    inferInstance, conjecture1Counterexample, finrank_euclideanSpace_fin,
    isPOVM_conjecture1Counterexample, conjecture1Counterexample_ne_zero⟩

private lemma qubit_effect_trace_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (hd : Module.finrank ℂ H = 2)
    {T : H →ₗ[ℂ] H} (hT : T.IsPositive) :
    let t := (LinearMap.trace ℂ H T).re / 2
    0 ≤ t ∧ t ≤ ‖T.toContinuousLinearMap‖ ∧ ‖T.toContinuousLinearMap‖ ≤ 2 * t := by
  have hpos_d : 0 < Module.finrank ℂ H := by omega
  have : Nontrivial H := Module.nontrivial_of_finrank_pos hpos_d
  let b := hT.isSymmetric.eigenvectorBasis hd; let μ := hT.isSymmetric.eigenvalues hd
  have hnorm : ‖T.toContinuousLinearMap‖ = μ 0 := hT.opNorm_eq_eigenvalue_zero hd
  have h0_nn : 0 ≤ μ 0 := hT.nonneg_eigenvalues hd 0
  have h1_nn : 0 ≤ μ 1 := hT.nonneg_eigenvalues hd 1
  have h1_le_0 : μ 1 ≤ μ 0 := hT.isSymmetric.eigenvalues_antitone hd (by decide)
  have htr : (LinearMap.trace ℂ H T).re = μ 0 + μ 1 := by
    rw [LinearMap.trace_eq_sum_inner T b, Fin.sum_univ_two]
    have h0 : ⟪b 0, T (b 0)⟫_ℂ = (μ 0 : ℂ) := by
      rw [hT.isSymmetric.apply_eigenvectorBasis hd 0, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.norm_eq_one 0]; simp [μ]
    have h1 : ⟪b 1, T (b 1)⟫_ℂ = (μ 1 : ℂ) := by
      rw [hT.isSymmetric.apply_eigenvectorBasis hd 1, inner_smul_right,
        inner_self_eq_norm_sq_to_K, b.norm_eq_one 1]; simp [μ]
    rw [h0, h1, ← Complex.ofReal_add, Complex.ofReal_re]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Conjecture 1 (, Section 4.2, valid $\mathcal{E}'$ half): unconditional proof
of $\Sigma'^{\mathcal{A}}_2 \le \Sigma'^{\mathcal{A}}_1$ for all finite qubit observables ($\dim H =
  2$). -/
theorem qubit_sigmaPrime2_le_sigmaPrime1 {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H] (hd : Module.finrank ℂ H = 2)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) : sigmaPrime2 A ≤ sigmaPrime1 A := by
  classical
  have : Nonempty ι := hA.nonempty_of_nontrivial
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr hA.card_pos_of_nontrivial
  let t : ι → ℝ := fun i ↦ (LinearMap.trace ℂ H (A i)).re / 2
  let m : ι → ℝ := fun i ↦ ‖(A i).toContinuousLinearMap‖
  have ht_le_m : ∀ i, t i ≤ m i := fun i ↦ (qubit_effect_trace_bounds hd (hA.isPositive i)).2.1
  have hm_le_2t : ∀ i, m i ≤ 2 * t i :=
    fun i ↦ (qubit_effect_trace_bounds hd (hA.isPositive i)).2.2
  have ht_sum : ∑ i : ι, t i = 1 := by
    have hsum_tr : ∑ i : ι, (LinearMap.trace ℂ H (A i)).re = 2 := by
      rw [← Complex.re_sum, ← map_sum, hA.sum_eq_one, LinearMap.trace_one, hd]; norm_num
    simp_rw [t, ← Finset.sum_div, hsum_tr]; norm_num
  have hx_tr : (LinearMap.trace ℂ H (xMatrix A)).re = 2 * ∑ i : ι, m i * t i := by
    rw [xMatrix_def, map_sum, Complex.re_sum]
    simp_rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul, m, t]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hdiff_eq : sigmaPrime1 A - sigmaPrime2 A = ∑ i : ι, m i * (2 * t i - 1 / n) - 1 / n := by
    rw [sigmaPrime1_def, sigmaPrime2_def, hd, hx_tr]; simp only [m, n, Nat.cast_ofNat]
    have hid : ∑ i : ι, m i * (2 * t i - 1 / n) =
        2 * ∑ i : ι, m i * t i - (∑ i : ι, m i) / n := by
      calc ∑ i : ι, m i * (2 * t i - 1 / n)
          = ∑ i : ι, (2 * (m i * t i) - m i * (1 / n)) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 2 * ∑ i : ι, m i * t i - (∑ i : ι, m i) / n := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
    rw [hid]; ring
  let Iminus : Finset ι := Finset.univ.filter fun i ↦ 2 * t i < 1 / n
  let Iplus : Finset ι := Finset.univ.filter fun i ↦ ¬ (2 * t i < 1 / n)
  have hsplit : ∑ i : ι, m i * (2 * t i - 1 / n) =
      ∑ i ∈ Iminus, m i * (2 * t i - 1 / n) + ∑ i ∈ Iplus, m i * (2 * t i - 1 / n) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 2 * t i < 1 / n)
      (fun i ↦ m i * (2 * t i - 1 / n))).symm
  have hlow_minus :
      ∑ i ∈ Iminus, 2 * t i * (2 * t i - 1 / n) ≤ ∑ i ∈ Iminus, m i * (2 * t i - 1 / n) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hlt : 2 * t i - 1 / n < 0 := sub_neg.mpr (Finset.mem_filter.mp hi).2
    nlinarith [hm_le_2t i]
  have hlow_plus :
      ∑ i ∈ Iplus, t i * (2 * t i - 1 / n) ≤ ∑ i ∈ Iplus, m i * (2 * t i - 1 / n) :=
    Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (ht_le_m i)
      (sub_nonneg.mpr (not_lt.mp (Finset.mem_filter.mp hi).2))
  let k : ℕ := Iminus.card
  have hcard_sum : Iminus.card + Iplus.card = Fintype.card ι :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ 2 * t i < 1 / n)
  have hk_lt : k < Fintype.card ι := by
    by_contra hge
    have hI_univ : Iminus = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_filter_le _ _) (not_lt.mp hge))
    have hsum_lt : ∑ i : ι, 2 * t i < ∑ _i : ι, (1 / n) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
        have hi : i ∈ Iminus := by rw [hI_univ]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
    rw [← Finset.mul_sum, ht_sum, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one_div_cancel hn_pos.ne'] at hsum_lt; linarith
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hI_empty : Iminus = ∅ := Finset.card_eq_zero.mp hk0
    have hIplus_univ : Iplus = Finset.univ := Finset.eq_univ_of_card _ (by omega)
    have hge_all : ∑ i : ι, t i * (2 * t i - 1 / n) ≤ ∑ i : ι, m i * (2 * t i - 1 / n) := by
      rw [hsplit, hI_empty, Finset.sum_empty, zero_add]
      calc ∑ i : ι, t i * (2 * t i - 1 / n) = ∑ i ∈ Iplus, t i * (2 * t i - 1 / n) := by
            rw [hIplus_univ]
        _ ≤ ∑ i ∈ Iplus, m i * (2 * t i - 1 / n) := hlow_plus
    have hsum_rew : ∑ i : ι, t i * (2 * t i - 1 / n) - 1 / n = 2 * ∑ i : ι, t i ^ 2 - 2 / n := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht_sum, one_mul]
      have hsq : ∑ i : ι, t i * (2 * t i) = 2 * ∑ i : ι, t i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq]; ring
    have hcs := sq_sum_le_card_mul_sum_sq Finset.univ t
    rw [Finset.card_univ, ht_sum, one_pow] at hcs
    have hge_zero : 0 ≤ 2 * ∑ i : ι, t i ^ 2 - 2 / n := by
      rw [← mul_le_mul_iff_right₀ hn_pos]; nlinarith [mul_div_cancel₀ (2 : ℝ) hn_pos.ne']
    linarith
  · let x : ℝ := ∑ i ∈ Iminus, t i
    have hS_plus : ∑ i ∈ Iplus, t i = 1 - x := by
      have hS := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 2 * t i < 1 / n) t
      rw [ht_sum] at hS; change x + ∑ i ∈ Iplus, t i = 1 at hS; linarith
    have hx_le : x ≤ (k : ℝ) / (2 * n) := by
      have h2x : 2 * x < (k : ℝ) / n := by
        calc 2 * x = ∑ i ∈ Iminus, 2 * t i := Finset.mul_sum ..
          _ < ∑ _i ∈ Iminus, (1 / n) := Finset.sum_lt_sum_of_nonempty
              (Finset.card_pos.mp hk_pos) fun i hi ↦ (Finset.mem_filter.mp hi).2
          _ = (k : ℝ) / n := by simp [k, div_eq_mul_inv]
      have hx_lt : x < (k : ℝ) / n / 2 := by linarith
      rw [div_div, mul_comm n 2] at hx_lt; exact hx_lt.le
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hnk_pos_r : (0 : ℝ) < n - (k : ℝ) := by
      have : (k : ℝ) < n := by dsimp [n]; exact_mod_cast hk_lt
      linarith
    have hcs_minus : x ^ 2 ≤ (k : ℝ) * ∑ i ∈ Iminus, t i ^ 2 := sq_sum_le_card_mul_sum_sq Iminus t
    have hcs_plus : (1 - x) ^ 2 ≤ (n - (k : ℝ)) * ∑ i ∈ Iplus, t i ^ 2 := by
      have hcard_p : (Iplus.card : ℝ) = n - (k : ℝ) := by
        have h1 : (Iminus.card : ℝ) + (Iplus.card : ℝ) = n := by
          dsimp [n]; exact_mod_cast hcard_sum
        linarith
      rw [← hS_plus, ← hcard_p]; exact sq_sum_le_card_mul_sum_sq Iplus t
    have hlow_minus_val :
        4 * x ^ 2 / (k : ℝ) - (2 / n) * x ≤ ∑ i ∈ Iminus, 2 * t i * (2 * t i - 1 / n) := by
      have hid : ∑ i ∈ Iminus, 2 * t i * (2 * t i - 1 / n) =
          4 * ∑ i ∈ Iminus, t i ^ 2 - (2 / n) * x := by
        have ht : ∀ i : ι, 2 * t i * (2 * t i - 1 / n) = 4 * t i ^ 2 - (2 / n) * t i :=
          fun i ↦ by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      rw [hid]
      have h4 : 4 * x ^ 2 / (k : ℝ) ≤ 4 * ∑ i ∈ Iminus, t i ^ 2 := by
        rw [div_le_iff₀ hk_pos_r]; linarith
      linarith
    have hlow_plus_val :
        2 * (1 - x) ^ 2 / (n - (k : ℝ)) - (1 / n) * (1 - x) ≤
          ∑ i ∈ Iplus, t i * (2 * t i - 1 / n) := by
      have hid : ∑ i ∈ Iplus, t i * (2 * t i - 1 / n) =
          2 * ∑ i ∈ Iplus, t i ^ 2 - (1 / n) * (1 - x) := by
        have ht : ∀ i : ι, t i * (2 * t i - 1 / n) = 2 * t i ^ 2 - (1 / n) * t i :=
          fun i ↦ by ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hS_plus]
      rw [hid]
      have h2 : 2 * (1 - x) ^ 2 / (n - (k : ℝ)) ≤ 2 * ∑ i ∈ Iplus, t i ^ 2 := by
        rw [div_le_iff₀ hnk_pos_r]; linarith
      linarith
    have hpoly_nonneg :
        0 ≤ 4 * n * (n - (k : ℝ)) * x ^ 2 + 2 * (k : ℝ) * n * (1 - x) ^ 2 -
          (k : ℝ) * (n - (k : ℝ)) * (2 + x) := by
      have hid :
          4 * n * (n - (k : ℝ)) * x ^ 2 + 2 * (k : ℝ) * n * (1 - x) ^ 2 -
            (k : ℝ) * (n - (k : ℝ)) * (2 + x) =
            (k : ℝ) ^ 2 / 2 + (k : ℝ) * (n + (k : ℝ)) * ((k : ℝ) / (2 * n) - x) +
              2 * n * (2 * n - (k : ℝ)) * ((k : ℝ) / (2 * n) - x) ^ 2 := by
        field_simp [hn_pos.ne']; ring
      rw [hid]; have hd_nn : 0 ≤ (k : ℝ) / (2 * n) - x := sub_nonneg.mpr hx_le
      have h2nk : 0 ≤ 2 * n - (k : ℝ) := by linarith
      positivity
    have hcomb :
        4 * x ^ 2 / (k : ℝ) + 2 * (1 - x) ^ 2 / (n - (k : ℝ)) - (2 + x) / n ≤
          sigmaPrime1 A - sigmaPrime2 A := by
      have h1 : 4 * x ^ 2 / (k : ℝ) + 2 * (1 - x) ^ 2 / (n - (k : ℝ)) - (2 + x) / n =
          (4 * x ^ 2 / (k : ℝ) - (2 / n) * x) +
            (2 * (1 - x) ^ 2 / (n - (k : ℝ)) - (1 / n) * (1 - x)) - 1 / n := by ring
      rw [h1, hdiff_eq, hsplit]
      linarith [hlow_minus_val.trans hlow_minus, hlow_plus_val.trans hlow_plus]
    have hmul_eq :
        n * (k : ℝ) * (n - (k : ℝ)) *
          (4 * x ^ 2 / (k : ℝ) + 2 * (1 - x) ^ 2 / (n - (k : ℝ)) - (2 + x) / n) =
          4 * n * (n - (k : ℝ)) * x ^ 2 + 2 * (k : ℝ) * n * (1 - x) ^ 2 -
            (k : ℝ) * (n - (k : ℝ)) * (2 + x) := by
      field_simp [hn_pos.ne', hk_pos_r.ne', hnk_pos_r.ne']
    have hlow_rat : 0 ≤ 4 * x ^ 2 / (k : ℝ) + 2 * (1 - x) ^ 2 / (n - (k : ℝ)) - (2 + x) / n :=
      nonneg_of_mul_nonneg_right (hmul_eq ▸ hpoly_nonneg)
        (mul_pos (mul_pos hn_pos hk_pos_r) hnk_pos_r)
    linarith

/-- White-noise monotonicity of $\mathcal{E}'$ for all finite qubit observables ($\dim H = 2$). -/
theorem qubit_unsharpnessAvg_le_whiteNoisePOVM {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H] (hd : Module.finrank ℂ H = 2)
    {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → unsharpnessAvg A ≤ unsharpnessAvg (whiteNoisePOVM lam A) :=
  (unsharpnessAvg_whiteNoisePOVM_iff_sigmaPrime2_le_sigmaPrime1 hA).mpr
    (qubit_sigmaPrime2_le_sigmaPrime1 hd hA)

/-- Section 4.2 unnumbered corollary (immediately following Conjecture 1): antitonicity of
$\lambda \mapsto \mathcal{E}'(\mathcal{A}^\lambda)$ on $[0, 1]$ for all
finite qubit observables ($\dim H = 2$): adding more white noise ($\lambda_2 \le \lambda_1$)
never decreases $\mathcal{E}'$. -/
theorem qubit_unsharpnessAvg_whiteNoisePOVM_antitone {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    (hd : Module.finrank ℂ H = 2) {A : ι → (H →ₗ[ℂ] H)} (hA : IsOperatorPOVM A) :
    ∀ lam₁ lam₂ : ℝ, 0 ≤ lam₂ → lam₂ ≤ lam₁ → lam₁ ≤ 1 →
      unsharpnessAvg (whiteNoisePOVM lam₁ A) ≤ unsharpnessAvg (whiteNoisePOVM lam₂ A) := by
  intro lam₁ lam₂ h20 h21 h11
  by_cases h10 : lam₁ = 0
  · rw [h10, le_antisymm (h10 ▸ h21) h20]
  · have h1_pos : 0 < lam₁ := lt_of_le_of_ne (h20.trans h21) (Ne.symm h10)
    let γ : ℝ := lam₂ / lam₁
    have hcomp : whiteNoisePOVM γ (whiteNoisePOVM lam₁ A) = whiteNoisePOVM lam₂ A := by
      ext i x
      simp only [whiteNoisePOVM_apply, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, smul_add, smul_smul]
      have hc1 : (γ : ℂ) * (lam₁ : ℂ) = (lam₂ : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_cancel₀ lam₂ h1_pos.ne']
      have hc2 :
          (γ : ℂ) * (((1 - lam₁) / (Fintype.card ι : ℝ) : ℝ) : ℂ) +
              (((1 - γ) / (Fintype.card ι : ℝ) : ℝ) : ℂ) =
            (((1 - lam₂) / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
        have hn_ne : (Fintype.card ι : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hA.card_pos_of_nontrivial.ne'
        have h1c : (lam₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1_pos.ne'
        dsimp [γ]; push_cast; field_simp [hn_ne, h1c]; ring
      rw [hc1, add_assoc, ← add_smul, hc2]
    rw [← hcomp]
    exact qubit_unsharpnessAvg_le_whiteNoisePOVM hd (isPOVM_whiteNoisePOVM (h20.trans h21) h11 hA)
      γ (div_nonneg h20 h1_pos.le) ((div_le_one h1_pos).mpr h21)

end Conjecture1Resolution

end Papers.arxiv_2201_02578
