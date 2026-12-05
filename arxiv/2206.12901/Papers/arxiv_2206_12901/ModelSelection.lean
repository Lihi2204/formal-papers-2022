module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v2, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12901.SparseIdentification

/-!
# Preselector Agreement and BIC Model Selection (nPIML Step 2)

Formalization of the second half of Step (2) of the noise-aware Physics-Informed Machine Learning
(nPIML) framework (`arXiv:2206.12901`, `method.tex` lines 82–97, `result.tex`
lines 97–100 and 139, `tables/lambdas_{burgers,kdv,ks,nls}.tex`):

1. **Preselector–STRidge Agreement (Definition 1, `def:agreement`)**: `thresholdPassingSet`,
   `InAgreement`, characterizations via `MvPolynomial.supported`, variable sets, and
   `stridgeSupport`, monotonicity/antitonicity, threshold-initialization and all-passing
   corollaries, and six concrete table separation/agreement witnesses for Burgers, NLS, KdV, and
   Kuramoto–Sivashinsky.
2. **BIC Model Selection (`eq:bic`) and `Real.bicCriterion` Bridge**: complex residual sum of
   squares `modelRSS`, Statsmodels maximized Gaussian log-likelihood `maxLogLikelihood`,
   `npimlBic`, exact offset identity `npimlBic_eq_bicCriterion_add`, monotonicity in RSS and
   degrees of freedom, totalized zero-RSS guard, simultaneous rescaling shift
   `npimlBic_solverRescale_shift`, and Pareto marginal-BIC slope `bicSlope`.
-/

public section

namespace Papers.arxiv_2206_12901

open scoped Matrix

/-! ### 1. Definition 1 (`def:agreement`, `method.tex` lines 84–86) and Table Corollaries -/

section Agreement

/-- Basis candidate indices passing the preselector threshold `I j > 1 / C`
(`method.tex` lines 84–86). -/
def thresholdPassingSet {C : ℕ} (I : Fin C → ℝ) : Set (Fin C) := { j | (C : ℝ)⁻¹ < I j }

lemma thresholdPassingSet_def {C : ℕ} (I : Fin C → ℝ) :
    thresholdPassingSet I = { j | (C : ℝ)⁻¹ < I j } := by rfl

@[simp, grind =] lemma mem_thresholdPassingSet {C : ℕ} (I : Fin C → ℝ) (j : Fin C) :
    j ∈ thresholdPassingSet I ↔ (C : ℝ)⁻¹ < I j := by exact Iff.rfl

/-- Preselector–STRidge agreement (`def:agreement`, `method.tex` lines 84–86): every active term
`P k` (`ξ k ≠ 0`) is supported on `thresholdPassingSet I = { j | I j > 1 / C }`. -/
def InAgreement {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) : Prop :=
  ∀ k : Fin K, ξ k ≠ 0 → P k ∈ MvPolynomial.supported R (thresholdPassingSet I)

lemma inAgreement_def {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    InAgreement I P ξ =
      ∀ k : Fin K, ξ k ≠ 0 → P k ∈ MvPolynomial.supported R (thresholdPassingSet I) := by rfl

@[grind =] lemma inAgreement_iff {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    InAgreement I P ξ ↔
      ∀ k : Fin K, ξ k ≠ 0 → P k ∈ MvPolynomial.supported R (thresholdPassingSet I) := by
  exact Iff.rfl

/-- Variable-subset characterization of `InAgreement` via `MvPolynomial.mem_supported`. -/
theorem inAgreement_iff_vars_subset {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    InAgreement I P ξ ↔
      ∀ k : Fin K, ξ k ≠ 0 → ((P k).vars : Set (Fin C)) ⊆ thresholdPassingSet I := by
  simp only [inAgreement_iff, MvPolynomial.mem_supported]

/-- Pointwise variable-threshold characterization of `InAgreement`. -/
theorem inAgreement_iff_forall_mem_vars {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    InAgreement I P ξ ↔ ∀ k : Fin K, ξ k ≠ 0 → ∀ j ∈ (P k).vars, (C : ℝ)⁻¹ < I j := by
  simp only [inAgreement_iff_vars_subset, Set.subset_def, Finset.mem_coe, mem_thresholdPassingSet]

/-- Active-support characterization of `InAgreement` in terms of `stridgeSupport ξ`. -/
theorem inAgreement_iff_stridgeSupport {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    InAgreement I P ξ ↔ ∀ k ∈ stridgeSupport ξ,
      P k ∈ MvPolynomial.supported R (thresholdPassingSet I) := by
  simp only [inAgreement_iff, mem_stridgeSupport]

/-- Real-coefficient specialization of `InAgreement`. -/
theorem inAgreement_ofReal_iff {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℝ) :
    InAgreement I P (fun k ↦ (ξ k : ℂ)) ↔ ∀ k : Fin K, ξ k ≠ 0 →
      P k ∈ MvPolynomial.supported R (thresholdPassingSet I) := by
  simp only [inAgreement_iff, Complex.ofReal_ne_zero]

/-- The zero coefficient vector is trivially in agreement. -/
theorem inAgreement_zero {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) : InAgreement I P 0 := by
  intro _ hk; exact absurd rfl hk

/-- Monotonicity in importance scores: increasing `I` preserves `InAgreement`. -/
theorem inAgreement_mono {C K : ℕ} {R : Type*} [CommRing R] {I₁ I₂ : Fin C → ℝ}
    (hI : ∀ j : Fin C, I₁ j ≤ I₂ j) {P : Fin K → MvPolynomial (Fin C) R} {ξ : Fin K → ℂ}
    (h : InAgreement I₁ P ξ) : InAgreement I₂ P ξ := by
  intro k hk
  exact MvPolynomial.supported_mono (fun j hj ↦ lt_of_lt_of_le hj (hI j)) (h k hk)

/-- Antitonicity in model support: sparsifying `ξ₂` to `ξ₁` preserves `InAgreement`. -/
theorem inAgreement_support_antitone {C K : ℕ} {R : Type*} [CommRing R] (I : Fin C → ℝ)
    (P : Fin K → MvPolynomial (Fin C) R) {ξ₁ ξ₂ : Fin K → ℂ}
    (hsupp : ∀ k : Fin K, ξ₁ k ≠ 0 → ξ₂ k ≠ 0) (h : InAgreement I P ξ₂) :
    InAgreement I P ξ₁ := by
  intro k hk; exact h k (hsupp k hk)

/-- `λ₁ = 0` supplement corollary (`result.tex` line 99): whenever every basis candidate passes
`1 / C < I j`, every PDE model `ξ` is in agreement with `I`. -/
theorem inAgreement_of_forall_mem {C K : ℕ} {R : Type*} [CommRing R] {I : Fin C → ℝ}
    (hI : ∀ j : Fin C, (C : ℝ)⁻¹ < I j) (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    InAgreement I P ξ := by
  have huniv : thresholdPassingSet I = Set.univ := by ext j; simp [hI j]
  intro k _; rw [huniv, MvPolynomial.supported_univ]; trivial

/-- Initialization corollary: under `T = initThreshold hC κ A` (`0 < N`, `0 < C`, `κ < 1`,
`∀ x, 0 < σ x`), every candidate passes `1 / C` in `algFeatureImportance`, so every model `ξ` is
initially in agreement. -/
theorem inAgreement_initThreshold {N C K : ℕ} {R : Type*} [CommRing R]
    (hN : 0 < N) (hC : 0 < C) {κ : ℝ} (hκ : κ < 1) {σ : ℝ → ℝ} (hσ : ∀ x, 0 < σ x)
    (Z : Matrix (Fin N) (Fin C) ℝ) (P : Fin K → MvPolynomial (Fin C) R) (ξ : Fin K → ℂ) :
    let A := candImportance σ Z; let T := initThreshold hC κ A
    InAgreement (algFeatureImportance A T) P ξ :=
  inAgreement_of_forall_mem
    (fun j ↦ inv_card_lt_algFeatureImportance_initThreshold hN hC hκ hσ Z j) P ξ

private lemma interPoly2Monomials_four_indices (R : Type*) [CommRing R] :
    (interPoly2Monomials 4 R 2 = MvPolynomial.X 2) ∧
    (interPoly2Monomials 4 R 4 = MvPolynomial.X 0 * MvPolynomial.X 1) ∧
    (interPoly2Monomials 4 R 6 = MvPolynomial.X 0 * MvPolynomial.X 3) := by
  have hp0 : (interPairEquiv 4 0).1 = (0, 1) := by rw [interPairEquiv_def]; rfl
  have hp2 : (interPairEquiv 4 2).1 = (0, 3) := by rw [interPairEquiv_def]; rfl
  refine ⟨interPoly2Monomials_castAdd 4 R 2, ?_, ?_⟩
  · rw [show (4 : Fin 10) = Fin.natAdd 4 (0 : Fin 6) from rfl, interPoly2Monomials_natAdd, hp0]
  · rw [show (6 : Fin 10) = Fin.natAdd 4 (2 : Fin 6) from rfl, interPoly2Monomials_natAdd, hp2]

/-- Burgers `tables/lambdas_burgers.tex` (lines 8–9) & `fig:feature_importance_burgers`
(`λ₁ = 0.99`, `result.tex` line 97): `u` fails the `1 / 4` threshold (`I 0 ≤ 1 / 4`), so any
nonzero models supported on `[u u_x]`, `[u_{xx}, u u_x]`, or
`[u_{xx}, u u_x, u u_{xxx}, u_x u_{xx}]` all fail `InAgreement`. -/
theorem burgers_table_lambda1_high_disagreement {I : Fin 4 → ℝ}
    (h0 : I 0 ≤ (4 : ℝ)⁻¹) {ξ₁ ξ₂ ξ₄ : Fin 10 → ℂ}
    (h1 : ξ₁ 4 ≠ 0) (h2 : ξ₂ 4 ≠ 0) (h4 : ξ₄ 4 ≠ 0) :
    let P := interPoly2Monomials 4 ℝ
    ¬ InAgreement I P ξ₁ ∧ ¬ InAgreement I P ξ₂ ∧ ¬ InAgreement I P ξ₄ := by
  intro P
  have hP4 : P 4 = MvPolynomial.X 0 * MvPolynomial.X 1 := (interPoly2Monomials_four_indices ℝ).2.1
  have hfail : ∀ ξ : Fin 10 → ℂ, ξ 4 ≠ 0 → ¬ InAgreement I P ξ := fun ξ hne hagg ↦ by
    have hmem : MvPolynomial.X 0 * MvPolynomial.X 1 ∈
        MvPolynomial.supported ℝ (thresholdPassingSet I) := hP4 ▸ hagg 4 hne
    rw [MvPolynomial.mem_supported, vars_X_mul_X] at hmem
    exact not_lt.mpr h0 (hmem (by simp))
  exact ⟨hfail ξ₁ h1, hfail ξ₂ h2, hfail ξ₄ h4⟩

/-- Burgers `tables/lambdas_burgers.tex` (lines 11–15) & `fig:feature_importance_burgers`
(`λ₁ = 10⁻¹, 10⁻²`, `result.tex` line 99): when `u, u_x, u_{xx}` exceed `1 / 4` and `u_{xxx}`
fails (`I 3 ≤ 1 / 4`), the sparse models `[u u_x]` (with any nonzero coefficient `c₁`) and the
compiled initial guess `u_t = 0.003063 u_{xx} - 0.986174 u u_x` (`result.tex` line 99) agree,
whereas any 4-term model containing `u u_{xxx}` (`c₆ ≠ 0`) fails `InAgreement`. -/
theorem burgers_table_lambda1_mid_separation {I : Fin 4 → ℝ}
    (h0 : (4 : ℝ)⁻¹ < I 0) (h1 : (4 : ℝ)⁻¹ < I 1) (h2 : (4 : ℝ)⁻¹ < I 2) (h3 : I 3 ≤ (4 : ℝ)⁻¹)
    {c₁ c₆ : ℂ} (hc₆ : c₆ ≠ 0) :
    let P := interPoly2Monomials 4 ℝ
    let ξ₁ : Fin 10 → ℂ := ![0, 0, 0, 0, c₁, 0, 0, 0, 0, 0]
    let ξ₂ : Fin 10 → ℂ := ![0, 0, (0.003063 : ℂ), 0, (-0.986174 : ℂ), 0, 0, 0, 0, 0]
    let ξ₄ : Fin 10 → ℂ := ![0, 0, (0.003063 : ℂ), 0, (-0.986174 : ℂ), 0, c₆, 0, 0, 0]
    InAgreement I P ξ₁ ∧ InAgreement I P ξ₂ ∧ ¬ InAgreement I P ξ₄ := by
  intro P ξ₁ ξ₂ ξ₄
  have hP := interPoly2Monomials_four_indices ℝ
  have h4_mem : P 4 ∈ MvPolynomial.supported ℝ (thresholdPassingSet I) := by
    dsimp only [P]; rw [hP.2.1]; exact (MvPolynomial.supported ℝ (thresholdPassingSet I)).mul_mem
      (MvPolynomial.X_mem_supported.mpr h0) (MvPolynomial.X_mem_supported.mpr h1)
  have h2_mem : P 2 ∈ MvPolynomial.supported ℝ (thresholdPassingSet I) := by
    dsimp only [P]; rw [hP.1]; exact MvPolynomial.X_mem_supported.mpr h2
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun hagg ↦ ?_⟩
  · by_cases hk4 : k = 4
    · subst hk4; exact h4_mem
    · exfalso; apply hk; fin_cases k <;> simp_all [ξ₁]
  · by_cases hk2 : k = 2
    · subst hk2; exact h2_mem
    · by_cases hk4 : k = 4
      · subst hk4; exact h4_mem
      · exfalso; apply hk; fin_cases k <;> simp_all [ξ₂]
  · have h6 : MvPolynomial.X 0 * MvPolynomial.X 3 ∈
        MvPolynomial.supported ℝ (thresholdPassingSet I) :=
          hP.2.2 ▸ hagg 6 (by simpa [ξ₄] using hc₆)
    rw [MvPolynomial.mem_supported, vars_X_mul_X] at h6
    exact not_lt.mpr h3 (h6 (by simp))

/-- Burgers `tables/lambdas_burgers.tex` (lines 18–19) & `fig:feature_importance_burgers`
supplement (`λ₁ = 0`, `result.tex` line 99): when all four basis candidates `[u, u_x, u_{xx},
u_{xxx}]` exceed the `1 / 4` threshold, every `ξ : Fin 10 → ℂ` agrees. -/
theorem burgers_table_lambda1_zero_agreement {I : Fin 4 → ℝ}
    (hI : ∀ j : Fin 4, (4 : ℝ)⁻¹ < I j) (ξ : Fin 10 → ℂ) :
    InAgreement I (interPoly2Monomials 4 ℝ) ξ :=
  inAgreement_of_forall_mem hI (interPoly2Monomials 4 ℝ) ξ

/-- NLS `tables/lambdas_nls.tex` (lines 9–16, 22) & `fig:feature_importance_nls` separation
witness using `fullPoly2Monomials 5 ℂ` (`Fin 20`) for the five atomic candidates
`[u, ‖u‖₂², u_x, u_{xx}, u_{xxx}]` with threshold `1 / 5`: when `u, ‖u‖₂², u_{xx}` exceed `1 / 5`
and `u_x, u_{xxx}` fail (`I 2 ≤ 1 / 5`, `I 4 ≤ 1 / 5`), the NLS model `[u_{xx}, u ‖u‖₂²]` agrees
while adding `u_x` or `u_{xxx}` fails `InAgreement`. -/
theorem nls_table_fullPoly2_agreement_separation {I : Fin 5 → ℝ}
    (h0 : (5 : ℝ)⁻¹ < I 0) (h1 : (5 : ℝ)⁻¹ < I 1) (h2 : I 2 ≤ (5 : ℝ)⁻¹)
    (h3 : (5 : ℝ)⁻¹ < I 3) (h4 : I 4 ≤ (5 : ℝ)⁻¹) :
    let P := fullPoly2Monomials 5 ℂ
    let ξNls : Fin 20 → ℂ := fun k ↦
      if k = 3 then (0.5 : ℂ) * Complex.I else if k = 6 then Complex.I else 0
    let ξWithUx : Fin 20 → ℂ := fun k ↦ if k = 2 then (1 : ℂ) else ξNls k
    let ξWithUxxx : Fin 20 → ℂ := fun k ↦
      if k = 4 then ((0.000294 : ℂ) - (0.000829 : ℂ) * Complex.I) else ξNls k
    InAgreement I P ξNls ∧ ¬ InAgreement I P ξWithUx ∧ ¬ InAgreement I P ξWithUxxx := by
  intro P ξNls ξWithUx ξWithUxxx
  have hP6 : P 6 = MvPolynomial.X 0 * MvPolynomial.X 1 := by
    have hp : (fullPairEquiv 5 1).1 = (0, 1) := by rw [fullPairEquiv_def]; rfl
    dsimp only [P]
    rw [show (6 : Fin 20) = Fin.natAdd 5 (1 : Fin 15) from rfl, fullPoly2Monomials_natAdd, hp]
  refine ⟨fun k hk ↦ ?_, fun hagg ↦ ?_, fun hagg ↦ ?_⟩
  · by_cases hk3 : k = 3
    · subst hk3; rw [show P 3 = MvPolynomial.X 3 from fullPoly2Monomials_castAdd 5 ℂ 3]
      exact MvPolynomial.X_mem_supported.mpr h3
    · by_cases hk6 : k = 6
      · subst hk6; rw [hP6]; exact (MvPolynomial.supported ℂ (thresholdPassingSet I)).mul_mem
          (MvPolynomial.X_mem_supported.mpr h0) (MvPolynomial.X_mem_supported.mpr h1)
      · exact absurd (by simp [ξNls, hk3, hk6]) hk
  · have h2mem : MvPolynomial.X 2 ∈ MvPolynomial.supported ℂ (thresholdPassingSet I) :=
      fullPoly2Monomials_castAdd 5 ℂ 2 ▸ hagg 2 (by simp [ξWithUx])
    rw [MvPolynomial.X_mem_supported, mem_thresholdPassingSet] at h2mem; linarith
  · have h4ne : ξWithUxxx 4 ≠ 0 := by
      simp only [ξWithUxxx, ↓reduceIte]
      intro h0eq
      have hre := congrArg Complex.re h0eq
      norm_num at hre
    have h4mem : MvPolynomial.X 4 ∈ MvPolynomial.supported ℂ (thresholdPassingSet I) :=
      fullPoly2Monomials_castAdd 5 ℂ 4 ▸ hagg 4 h4ne
    rw [MvPolynomial.X_mem_supported, mem_thresholdPassingSet] at h4mem; linarith

/-- KdV `tables/lambdas_kdv.tex` (lines 8–9) & `fig:feature_importance_kdv` separation witness
(`λ₁ = 2(10⁻⁴)`, `result.tex` lines 112, 114): when `u_x` passes `1 / 4` (`(4 : ℝ)⁻¹ < I 1`) and
`u_{xxx}` fails (`I 3 ≤ 1 / 4`), any single-term `[u_x]` model agrees whereas the compiled KdV
initial guess `u_t = -0.989065 u_{xxx} - 5.961087 u u_x` (`result.tex` line 114) fails
`InAgreement`. -/
theorem kdv_table_interPoly2_agreement_separation {I : Fin 4 → ℝ}
    (h1 : (4 : ℝ)⁻¹ < I 1) (h3 : I 3 ≤ (4 : ℝ)⁻¹) (c₁ : ℂ) :
    let P := interPoly2Monomials 4 ℝ
    let ξUx : Fin 10 → ℂ := ![0, c₁, 0, 0, 0, 0, 0, 0, 0, 0]
    let ξKdv : Fin 10 → ℂ := ![0, 0, 0, (-0.989065 : ℂ), (-5.961087 : ℂ), 0, 0, 0, 0, 0]
    InAgreement I P ξUx ∧ ¬ InAgreement I P ξKdv := by
  intro P ξUx ξKdv
  refine ⟨fun k hk ↦ ?_, fun hagg ↦ ?_⟩
  · by_cases hk1 : k = 1
    · subst hk1; rw [show P 1 = MvPolynomial.X 1 from interPoly2Monomials_castAdd 4 ℝ 1]
      exact MvPolynomial.X_mem_supported.mpr h1
    · exfalso; apply hk; fin_cases k <;> simp_all [ξUx]
  · have h3mem : MvPolynomial.X 3 ∈ MvPolynomial.supported ℝ (thresholdPassingSet I) :=
      interPoly2Monomials_castAdd 4 ℝ 3 ▸ hagg 3 (by norm_num [ξKdv])
    rw [MvPolynomial.X_mem_supported, mem_thresholdPassingSet] at h3mem
    exact not_lt.mpr h3 h3mem

/-- KS `tables/lambdas_ks.tex` (lines 13–14) & `fig:feature_importance_ks` separation witness
(`λ₁ = 2(10⁻³)`, `result.tex` line 139): when `u, u_x, u_{xx}, u_{xxxx}` pass `1 / 6` while
`u_{xxx}` fails (`I 3 ≤ 1 / 6`), the compiled KS initial guess
`u_t = -0.989305 u_{xx} - 0.970189 u_{xxxx} - 0.978123 u u_x` agrees while adding `u u_{xxx}`
(`c₈ ≠ 0`) fails `InAgreement`. -/
theorem ks_table_interPoly2_agreement_separation {I : Fin 6 → ℝ}
    (h0 : (6 : ℝ)⁻¹ < I 0) (h1 : (6 : ℝ)⁻¹ < I 1) (h2 : (6 : ℝ)⁻¹ < I 2)
    (h3 : I 3 ≤ (6 : ℝ)⁻¹) (h4 : (6 : ℝ)⁻¹ < I 4) {c₈ : ℂ} (hc₈ : c₈ ≠ 0) :
    let P := interPoly2Monomials 6 ℝ
    let ξKs : Fin 21 → ℂ := fun k ↦
      if k = 2 then (-0.989305 : ℂ) else if k = 4 then (-0.970189 : ℂ)
      else if k = 6 then (-0.978123 : ℂ) else 0
    let ξOver : Fin 21 → ℂ := fun k ↦ if k = 8 then c₈ else ξKs k
    InAgreement I P ξKs ∧ ¬ InAgreement I P ξOver := by
  intro P ξKs ξOver
  have hp0 : (interPairEquiv 6 0).1 = (0, 1) := by rw [interPairEquiv_def]; rfl
  have hp2 : (interPairEquiv 6 2).1 = (0, 3) := by rw [interPairEquiv_def]; rfl
  refine ⟨fun k hk ↦ ?_, fun hagg ↦ ?_⟩
  · by_cases hk2 : k = 2
    · subst hk2; rw [show P 2 = MvPolynomial.X 2 from interPoly2Monomials_castAdd 6 ℝ 2]
      exact MvPolynomial.X_mem_supported.mpr h2
    · by_cases hk4 : k = 4
      · subst hk4; rw [show P 4 = MvPolynomial.X 4 from interPoly2Monomials_castAdd 6 ℝ 4]
        exact MvPolynomial.X_mem_supported.mpr h4
      · by_cases hk6 : k = 6
        · subst hk6; dsimp only [P]
          rw [show (6 : Fin 21) = Fin.natAdd 6 (0 : Fin 15) from rfl, interPoly2Monomials_natAdd,
            hp0]
          exact (MvPolynomial.supported ℝ (thresholdPassingSet I)).mul_mem
            (MvPolynomial.X_mem_supported.mpr h0) (MvPolynomial.X_mem_supported.mpr h1)
        · exact absurd (by simp [ξKs, hk2, hk4, hk6]) hk
  · have hP8 : P 8 = MvPolynomial.X 0 * MvPolynomial.X 3 := by
      dsimp only [P]
      rw [show (8 : Fin 21) = Fin.natAdd 6 (2 : Fin 15) from rfl, interPoly2Monomials_natAdd, hp2]
    have h8 : MvPolynomial.X 0 * MvPolynomial.X 3 ∈
        MvPolynomial.supported ℝ (thresholdPassingSet I) :=
          hP8 ▸ hagg 8 (by simpa [ξOver] using hc₈)
    rw [MvPolynomial.mem_supported, vars_X_mul_X] at h8
    exact not_lt.mpr h3 (h8 (by simp))

end Agreement

/-! ### 2. BIC Model Selection (`eq:bic`, lines 89–97) and `Real.bicCriterion` Bridge -/

section BicSelection

/-- Real-valued residual sum of squares for (possibly complex-valued) PDE residuals (`eq:bic`,
line 95): $\mathrm{RSS} = \sum_{i=1}^N \| (u_t)_i - (P \xi)_i \|^2$. -/
noncomputable def modelRSS {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ)
    (ξ : Fin K → ℂ) : ℝ := ∑ i : Fin N, ‖u_t i - (P *ᵥ ξ) i‖ ^ 2

lemma modelRSS_def {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ)
    (ξ : Fin K → ℂ) : modelRSS P u_t ξ = ∑ i : Fin N, ‖u_t i - (P *ᵥ ξ) i‖ ^ 2 := by rfl

@[simp, grind =] lemma modelRSS_apply {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ)
    (ξ : Fin K → ℂ) : modelRSS P u_t ξ = ∑ i : Fin N, ‖u_t i - (P *ᵥ ξ) i‖ ^ 2 := by rfl

/-- `modelRSS` is always nonnegative. -/
theorem modelRSS_nonneg {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ) (ξ : Fin K → ℂ) :
    0 ≤ modelRSS P u_t ξ := by rw [modelRSS_def]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Complex squared-norm form of `modelRSS` in terms of `Complex.normSq`. -/
theorem modelRSS_eq_sum_normSq {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ)
    (ξ : Fin K → ℂ) : modelRSS P u_t ξ = ∑ i : Fin N, Complex.normSq (u_t i - (P *ᵥ ξ) i) := by
  rw [modelRSS_def]; exact Finset.sum_congr rfl fun i _ ↦ (Complex.normSq_eq_norm_sq _).symm

/-- Exact vanishing criterion: `modelRSS P u_t ξ = 0` iff `u_t = P *ᵥ ξ`. -/
theorem modelRSS_eq_zero_iff {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ)
    (ξ : Fin K → ℂ) : modelRSS P u_t ξ = 0 ↔ u_t = P *ᵥ ξ := by
  rw [modelRSS_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero, funext_iff]

/-- Real-valued specialization of `modelRSS`. -/
theorem modelRSS_ofReal {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℝ) (u_t : Fin N → ℝ) (ξ : Fin K → ℝ) :
    modelRSS (P.map Complex.ofReal) (fun i ↦ (u_t i : ℂ)) (fun k ↦ (ξ k : ℂ)) =
      ∑ i : Fin N, (u_t i - (P *ᵥ ξ) i) ^ 2 := by
  rw [modelRSS_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ((P.map Complex.ofReal) *ᵥ (fun k ↦ (ξ k : ℂ))) i = ((P *ᵥ ξ) i : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Homogeneity of `modelRSS` under simultaneous real rescaling of `P` and `u_t`. -/
theorem modelRSS_smul {N K : ℕ} (c : ℝ) (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ)
    (ξ : Fin K → ℂ) : modelRSS ((c : ℂ) • P) ((c : ℂ) • u_t) ξ = c ^ 2 * modelRSS P u_t ξ := by
  rw [modelRSS_def, modelRSS_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Maximized Gaussian log-likelihood in Statsmodels convention (`eq:bic`, line 93):
$\log \hat{L} = -\frac{N}{2} \left(1 + \log(2\pi) + \log\frac{\mathrm{RSS}}{N}\right)$. -/
noncomputable def maxLogLikelihood (rss : ℝ) (N : ℕ) : ℝ :=
  (-(N : ℝ) / 2) * (1 + Real.log (2 * Real.pi) + Real.log (rss / (N : ℝ)))

lemma maxLogLikelihood_def (rss : ℝ) (N : ℕ) :
    maxLogLikelihood rss N =
      (-(N : ℝ) / 2) * (1 + Real.log (2 * Real.pi) + Real.log (rss / (N : ℝ))) := by rfl

/-- Totalized-log guard for `maxLogLikelihood` at `rss = 0`. -/
theorem maxLogLikelihood_zero_rss_guard (N : ℕ) :
    maxLogLikelihood 0 N = (-(N : ℝ) / 2) * (1 + Real.log (2 * Real.pi)) := by
  rw [maxLogLikelihood_def, zero_div, Real.log_zero, add_zero]

/-- Statsmodels-convention BIC (`eq:bic`, line 91):
$\mathrm{BIC} = \mathrm{df} \log N - 2 \log \hat{L}$. -/
noncomputable def npimlBic (rss : ℝ) (df N : ℕ) : ℝ :=
  (df : ℝ) * Real.log (N : ℝ) - 2 * maxLogLikelihood rss N

lemma npimlBic_def (rss : ℝ) (df N : ℕ) :
    npimlBic rss df N = (df : ℝ) * Real.log (N : ℝ) - 2 * maxLogLikelihood rss N := by rfl

/-- Exact bridge relating `npimlBic` to `Real.bicCriterion`: Statsmodels adds
$N (1 + \log(2\pi))$. -/
theorem npimlBic_eq_bicCriterion_add (rss : ℝ) (df N : ℕ) :
    npimlBic rss df N =
      Real.bicCriterion rss (df : ℝ) (N : ℝ) + (N : ℝ) * (1 + Real.log (2 * Real.pi)) := by
  rw [npimlBic_def, maxLogLikelihood_def, Real.bicCriterion_def]; ring

/-- Bridge evaluating `npimlBic` at `rss = modelRSS P u_t ξ` and `df = l0Norm ξ`. -/
theorem npimlBic_modelRSS_eq_bicCriterion_add {N K : ℕ} (P : Matrix (Fin N) (Fin K) ℂ)
    (u_t : Fin N → ℂ) (ξ : Fin K → ℂ) :
    npimlBic (modelRSS P u_t ξ) (l0Norm ξ) N =
      Real.bicCriterion (modelRSS P u_t ξ) (l0Norm ξ : ℝ) (N : ℝ) +
        (N : ℝ) * (1 + Real.log (2 * Real.pi)) :=
  npimlBic_eq_bicCriterion_add (modelRSS P u_t ξ) (l0Norm ξ) N

/-- Model-comparison equivalence: for fixed `N`, `npimlBic` orders models identically to
`Real.bicCriterion`. -/
theorem npimlBic_le_iff_bicCriterion_le (rss₁ rss₂ : ℝ) (df₁ df₂ N : ℕ) :
    npimlBic rss₁ df₁ N ≤ npimlBic rss₂ df₂ N ↔
      Real.bicCriterion rss₁ (df₁ : ℝ) (N : ℝ) ≤ Real.bicCriterion rss₂ (df₂ : ℝ) (N : ℝ) := by
  rw [npimlBic_eq_bicCriterion_add, npimlBic_eq_bicCriterion_add]; exact add_le_add_iff_right _

/-- Difference formula at fixed `N > 0` with `rss₁, rss₂ > 0`: $N (1 + \log(2\pi))$ cancels. -/
theorem npimlBic_sub_npimlBic {rss₁ rss₂ : ℝ} (h₁ : 0 < rss₁) (h₂ : 0 < rss₂)
    {N : ℕ} (hN : 0 < N) (df₁ df₂ : ℕ) :
    npimlBic rss₁ df₁ N - npimlBic rss₂ df₂ N =
      (N : ℝ) * Real.log (rss₁ / rss₂) + ((df₁ : ℝ) - df₂) * Real.log (N : ℝ) := by
  rw [npimlBic_eq_bicCriterion_add, npimlBic_eq_bicCriterion_add, add_sub_add_right_eq_sub]
  exact Real.bicCriterion_sub_bicCriterion h₁ h₂ (Nat.cast_pos.mpr hN)

/-- Strict monotonicity of `npimlBic` in `rss > 0` when `0 < N`. -/
theorem npimlBic_strictMono_rss {rss₁ rss₂ : ℝ} {df N : ℕ} (hN : 0 < N) (h₁ : 0 < rss₁)
    (hlt : rss₁ < rss₂) : npimlBic rss₁ df N < npimlBic rss₂ df N := by
  rw [npimlBic_eq_bicCriterion_add, npimlBic_eq_bicCriterion_add, add_lt_add_iff_right]
  exact Real.bicCriterion_strictMono_rss (Nat.cast_pos.mpr hN) h₁ hlt

/-- Strict monotonicity of `npimlBic` in degrees of freedom when `1 < N`. -/
theorem npimlBic_strictMono_df (rss : ℝ) {df₁ df₂ N : ℕ} (hN : 1 < N) (hlt : df₁ < df₂) :
    npimlBic rss df₁ N < npimlBic rss df₂ N := by
  rw [npimlBic_eq_bicCriterion_add, npimlBic_eq_bicCriterion_add, add_lt_add_iff_right]
  exact Real.bicCriterion_strictMono_df (Nat.one_lt_cast.mpr hN) (Nat.cast_lt.mpr hlt)

/-- Totalized-log guard at `rss = 0`: `npimlBic 0 df N` stays finite since `Real.log 0 = 0`. -/
theorem npimlBic_zero_rss_guard (df N : ℕ) :
    npimlBic 0 df N = (df : ℝ) * Real.log (N : ℝ) + (N : ℝ) * (1 + Real.log (2 * Real.pi)) := by
  rw [npimlBic_def, maxLogLikelihood_zero_rss_guard]; ring

/-- Scale-sensitivity theorem (`result.tex` line 99): simultaneously rescaling `u_t` and `P` by
`0 < c` shifts `npimlBic` for fixed `ξ` by `2 * N * Real.log c`. -/
theorem npimlBic_solverRescale_shift {N K : ℕ} (hN : 0 < N) {c : ℝ} (hc : 0 < c)
    (P : Matrix (Fin N) (Fin K) ℂ) (u_t : Fin N → ℂ) (ξ : Fin K → ℂ)
    (hrss : 0 < modelRSS P u_t ξ) :
    npimlBic (modelRSS ((c : ℂ) • P) ((c : ℂ) • u_t) ξ) (l0Norm ξ) N =
      npimlBic (modelRSS P u_t ξ) (l0Norm ξ) N + 2 * (N : ℝ) * Real.log c := by
  have hsub := npimlBic_sub_npimlBic (mul_pos (pow_pos hc 2) hrss) hrss hN (l0Norm ξ) (l0Norm ξ)
  rw [mul_div_cancel_right₀ _ hrss.ne', Real.log_pow, Nat.cast_ofNat, sub_self, zero_mul,
    add_zero, sub_eq_iff_eq_add, add_comm] at hsub
  rw [modelRSS_smul, hsub]; ring

/-- Pareto marginal-BIC slope $\Delta \mathrm{BIC} / \Delta \mathrm{df}$ (`result.tex` line 97).
Defaults to `0` by totalized division when `df₁ = df₂`. -/
noncomputable def bicSlope (bic₁ bic₂ : ℝ) (df₁ df₂ : ℕ) : ℝ :=
  (bic₂ - bic₁) / ((df₂ : ℝ) - (df₁ : ℝ))

lemma bicSlope_def (bic₁ bic₂ : ℝ) (df₁ df₂ : ℕ) :
    bicSlope bic₁ bic₂ df₁ df₂ = (bic₂ - bic₁) / ((df₂ : ℝ) - (df₁ : ℝ)) := by rfl

/-- Totalized division guard: when `df₁ = df₂`, `bicSlope bic₁ bic₂ df₁ df₂ = 0`. -/
theorem bicSlope_eq_zero_of_eq (bic₁ bic₂ : ℝ) {df₁ df₂ : ℕ} (h : df₁ = df₂) :
    bicSlope bic₁ bic₂ df₁ df₂ = 0 := by rw [bicSlope_def, h, sub_self, div_zero]

/-- Order invariance of `bicSlope`: swapping the two models leaves the slope unchanged. -/
theorem bicSlope_symm (bic₁ bic₂ : ℝ) (df₁ df₂ : ℕ) :
    bicSlope bic₂ bic₁ df₂ df₁ = bicSlope bic₁ bic₂ df₁ df₂ := by
  rw [bicSlope_def, bicSlope_def, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Exact marginal-BIC slope decomposition via `npimlBic_sub_npimlBic` for `df₁ ≠ df₂`, `0 < rss₁`,
`0 < rss₂`, and `0 < N`. -/
theorem bicSlope_npimlBic_eq {rss₁ rss₂ : ℝ} (h₁ : 0 < rss₁) (h₂ : 0 < rss₂)
    {N : ℕ} (hN : 0 < N) {df₁ df₂ : ℕ} (hdf : df₁ ≠ df₂) :
    bicSlope (npimlBic rss₁ df₁ N) (npimlBic rss₂ df₂ N) df₁ df₂ =
      (N : ℝ) * Real.log (rss₂ / rss₁) / ((df₂ : ℝ) - df₁) + Real.log (N : ℝ) := by
  have hne : (df₂ : ℝ) - df₁ ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hdf.symm)
  rw [bicSlope_def, npimlBic_sub_npimlBic h₂ h₁ hN df₂ df₁, add_div, mul_div_cancel_left₀ _ hne]

/-- Offset invariance: `bicSlope` on `npimlBic` equals `bicSlope` on `Real.bicCriterion`. -/
theorem bicSlope_npimlBic_eq_bicCriterion (rss₁ rss₂ : ℝ) (df₁ df₂ N : ℕ) :
    bicSlope (npimlBic rss₁ df₁ N) (npimlBic rss₂ df₂ N) df₁ df₂ =
      bicSlope (Real.bicCriterion rss₁ df₁ N) (Real.bicCriterion rss₂ df₂ N) df₁ df₂ := by
  rw [bicSlope_def, bicSlope_def, npimlBic_eq_bicCriterion_add, npimlBic_eq_bicCriterion_add,
    add_sub_add_right_eq_sub]

end BicSelection

end Papers.arxiv_2206_12901
