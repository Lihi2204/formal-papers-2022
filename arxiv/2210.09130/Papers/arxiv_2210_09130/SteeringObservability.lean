module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Vielma-Leal, Ademir Pastor,
   "Exact Controllability and Stabilization for Linear Dispersive PDE’s on the Two-Dimensional
   Torus", arXiv:2210.09130, https://arxiv.org/abs/2210.09130, DOI:
   https://doi.org/10.1137/22m1529361. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.RapidStabilization.Subspace
public import Papers.arxiv_2210_09130.ExactControllability

/-!
# Bounded Steering Operators and HUM Observability (Corollaries 4.5 and 4.7)

Bounded linear steering operators (Corollary 4.5 and Remark 4.6), minimum-`L²`-norm uniqueness
repair on equal-mean pairs, HUM observability inequalities modulo conserved spatial mean
(Corollary 4.7), arbitrary-horizon consequences under `γ' = ⊤` (Remark 4.8), and genuine-carrier
disproofs of the overbroad full-space and unqualified-uniqueness claims in Corollaries 4.5 and 4.7
of `arXiv:2210.09130`, proved under standard Lean axioms.

## Main declarations

* Endpoint operator & equal-mean domain:
  `Papers.arxiv_2210_09130.controllabilityEndpointCLM`,
  `Papers.arxiv_2210_09130.equalMeanSubspace`.
* Corollary 4.5 & Remark 4.6 (`\label{ope}`, `L1361–1379`):
  `Papers.arxiv_2210_09130.steeringOperator_H2`,
  `Papers.arxiv_2210_09130.steeringOperator_H3`.
* Corollary 4.5 errata disproofs & minimum-norm uniqueness repair:
  `Papers.arxiv_2210_09130.not_exists_fullSpace_steeringOperator`,
  `Papers.arxiv_2210_09130.not_unique_steeringOperator`,
  `Papers.arxiv_2210_09130.existsUnique_minNorm_steeringOperator_H2`,
  `Papers.arxiv_2210_09130.existsUnique_minNorm_steeringOperator_H3`.
* Corollary 4.7 & errata disproof (`\label{Observabi}`, `L1382–1392`):
  `Papers.arxiv_2210_09130.observability_zeroMean_H2`,
  `Papers.arxiv_2210_09130.observability_zeroMean_H3`,
  `Papers.arxiv_2210_09130.observability_modConst_H2`,
  `Papers.arxiv_2210_09130.observability_modConst_H3`,
  `Papers.arxiv_2210_09130.not_observability_fullSpace`.
* Remark 4.8 (`L1396–1398`):
  `Papers.arxiv_2210_09130.two_pi_div_lt_of_infinite_gap`,
  `Papers.arxiv_2210_09130.steering_and_observability_of_infinite_gap_H2`,
  `Papers.arxiv_2210_09130.steering_and_observability_of_infinite_gap_H3`.

## Source correspondence

* `Control_Stab_2D_BO2022_submitted.tex`: Section 4 Corollary 4.5
  (`\label{ope}`, `L1361–1374`), Remark 4.6 (`L1376–1379`), Corollary 4.7 (`\label{Observabi}`,
  `L1382–1392`), and Remark 4.8 (`L1396–1398`).

## Formalization Notes

* **Corollary 4.5 (`\label{ope}`, `L1361–1374` of `arXiv:2210.09130`)**: The stated operator
  `Φ : H_p^s(𝕋²) × H_p^s(𝕋²) → L²([0, T]; H_p^s(𝕋²))` omits the conserved-mean compatibility
  `u₀.coeff (0, 0) = u₁.coeff (0, 0)` from Theorems 1.1–1.2
  (`not_exists_fullSpace_steeringOperator`, witnessed at `(0, constSobolev s 1)`) and claims
  unqualified uniqueness of `Φ` even though `h ↦ ∫₀^T U(T - τ) G(h(τ)) dτ` has a nontrivial kernel
  containing spatially constant controls (`not_unique_steeringOperator`). Restricting the domain to
  `equalMeanSubspace s` and the range to `(ker controllabilityEndpointCLM)ᗮ` yields existence,
  uniqueness, and minimum-`L²`-norm optimality (`existsUnique_minNorm_steeringOperator_H2`,
  `existsUnique_minNorm_steeringOperator_H3`).
* **Corollary 4.7 (`\label{Observabi}`, `L1382–1389` of `arXiv:2210.09130`)**: Full-space
  observability `\eqref{obserineq}` for all `φ ∈ H_p^s(𝕋²)` fails because nonzero constants
  `constSobolev s 1` are fixed by `U(-t)*` and annihilated by `G*` (`not_observability_fullSpace`).
  HUM duality yields exact observability on `zeroMeanSubspace s` (`observability_zeroMean_H2`,
  `observability_zeroMean_H3`) and modulo constants on `H_p^s(𝕋²)` (`observability_modConst_H2`,
  `observability_modConst_H3`).
-/

public section
noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace Papers.arxiv_2210_09130

open Semigroups.RapidStabilization Semigroups.StronglyContinuousGroup.Subspace

/-! ### 1. Controllability Endpoint Operator and Equal-Mean Subspace -/

private theorem controlledEvolution_congr_ae_end {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (u₀ : TorusSobolev2 s) {h₁ h₂ : ℝ → TorusSobolev2 s}
    (hae : h₁ =ᵐ[volume.restrict (Set.Icc 0 T)] h₂) :
    controlledEvolution hg₁ hg₂ b s u₀ h₁ T = controlledEvolution hg₁ hg₂ b s u₀ h₂ T := by
  rw [controlledEvolution_def, controlledEvolution_def, Semigroups.mildEvolution_apply,
    Semigroups.mildEvolution_apply]; congr 1
  rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  exact integral_congr_ae (hae.mono fun τ hτ ↦ by dsimp only; rw [hτ])

/-- Bounded complex-linear zero-initial-state endpoint map `h ↦ ∫₀^T U(T - τ) G(h(τ)) dτ` from
`L²([0, T]; H_p^s(𝕋²))` to `H_p^s(𝕋²)`. -/
def controllabilityEndpointCLM {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)) →L[ℂ] TorusSobolev2 s :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ controlledEvolution hg₁ hg₂ b s 0 h T
      map_add' := fun h₁ h₂ ↦ by
        rw [controlledEvolution_congr_ae_end hg₁ hg₂ b s hT 0 (Lp.coeFn_add h₁ h₂),
          controlledEvolution_def, controlledEvolution_def, controlledEvolution_def]
        conv_lhs => rw [← zero_add (0 : TorusSobolev2 s)]
        exact Semigroups.mildEvolution_add (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
          (stripOpG hg₁ hg₂ s) (Lp.memLp h₁) (Lp.memLp h₂) 0 0 ⟨hT, le_rfl⟩
      map_smul' := fun c h ↦ by
        simp only [RingHom.id_apply]
        rw [controlledEvolution_congr_ae_end hg₁ hg₂ b s hT 0 (Lp.coeFn_smul c h),
          controlledEvolution_def, controlledEvolution_def]
        conv_lhs => rw [← smul_zero c]
        exact Semigroups.mildEvolution_smul (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
          (stripOpG hg₁ hg₂ s) c 0 h T }
    (‖stripOpG hg₁ hg₂ s‖ * Real.sqrt T)
    (fun h ↦ by
      have hbnd := Semigroups.norm_mildEvolution_le (dispersiveGroup b s)
        (isUnitary_dispersiveGroup b s) (stripOpG hg₁ hg₂ s) hT 0 (Lp.memLp h) ⟨hT, le_rfl⟩
      rw [norm_zero, zero_add, ← Lp.norm_def h] at hbnd
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, controlledEvolution_def] using hbnd)
@[simp, grind =] theorem controllabilityEndpointCLM_apply {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
    controllabilityEndpointCLM hg₁ hg₂ b s hT h = controlledEvolution hg₁ hg₂ b s 0 h T := by rfl

/-- Decomposition `u(T) = U(T) u₀ + controllabilityEndpointCLM h` at terminal time `T ≥ 0`. -/
theorem controlledEvolution_eq_add_controllabilityEndpointCLM {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u₀ : TorusSobolev2 s)
    (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))) :
    controlledEvolution hg₁ hg₂ b s u₀ h T =
      unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) T u₀ +
        controllabilityEndpointCLM hg₁ hg₂ b s hT h := by
  rw [controllabilityEndpointCLM_apply, controlledEvolution_def, controlledEvolution_def,
    Semigroups.mildEvolution_eq_add_zero_init]

/-- Closed subspace `{(u₀, u₁) ∈ H_p^s(𝕋²) × H_p^s(𝕋²) | u₀̂(0, 0) = u₁̂(0, 0)}` of equal-mean
initial/terminal state pairs. -/
def equalMeanSubspace (s : ℝ) : Submodule ℂ (TorusSobolev2 s × TorusSobolev2 s) :=
  let H := TorusSobolev2 s
  LinearMap.ker (((coeffCLM s (0, 0)).comp (ContinuousLinearMap.fst ℂ H H) -
    (coeffCLM s (0, 0)).comp (ContinuousLinearMap.snd ℂ H H)).toLinearMap)
@[simp, grind =] theorem mem_equalMeanSubspace {s : ℝ} {p : TorusSobolev2 s × TorusSobolev2 s} :
    p ∈ equalMeanSubspace s ↔ p.1.coeff (0, 0) = p.2.coeff (0, 0) := by
  rw [equalMeanSubspace, LinearMap.mem_ker]; simp [sub_eq_zero]
theorem isClosed_equalMeanSubspace (s : ℝ) :
    IsClosed (equalMeanSubspace s : Set (TorusSobolev2 s × TorusSobolev2 s)) :=
  ContinuousLinearMap.isClosed_ker _
instance instCompleteSpaceEqualMeanSubspace (s : ℝ) : CompleteSpace (equalMeanSubspace s) :=
  (isClosed_equalMeanSubspace s).completeSpace_coe

/-! ### 2. Corollary 4.5 and Remark 4.6: Bounded Linear Steering Operators -/

/-- **Corollary 4.5 & Remark 4.6 (`(H2)` case)** (`\label{ope}`, `L1361–1379`): Under `(H2)`,
`γ > 0`, and `T > 2π / γ'`, there exists `ν > 0` (independent of `g₂`) such that for every strip
weight `g₂` there exists a bounded linear operator
`Φ : H_p^s(𝕋²) × H_p^s(𝕋²) →L[ℂ] L²([0, T]; H_p^s(𝕋²))` steering every equal-mean pair `(u₀, u₁)`
to `u₁` at time `T` with `‖Φ(u₀, u₁)‖ ≤ ν (‖u₀‖ + ‖u₁‖)`. -/
theorem steeringOperator_H2 {b : ℤ × ℤ → ℝ} (hH2 : HypH2 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ b s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖)) := by
  obtain ⟨hT_pos, hγ'⟩ := two_pi_div_lt_iff.1 hT
  obtain ⟨ν, hν, hnorm⟩ := exists_norm_momentSteeringOpH2_le hT_pos hγ hγ'
  refine ⟨ν, hν, fun hg₂ ↦ ⟨momentSteeringOpH2 hg₁ hT_pos hγ hγ' s, fun u₀ u₁ hmean ↦ ?_,
    hnorm hg₁ s⟩⟩
  rw [controlledEvolution_eq_mildEvolution_phaseGroup]
  exact mildEvolution_momentSteeringOpH2 hg₁ hg₂ ((hypH2_def b).1 hH2) hT_pos hγ hγ' s hs hmean

/-- **Corollary 4.5 & Remark 4.6 (`(H3)` case)** (`\label{ope}`, `L1361–1379`): Symmetric bounded
linear steering operator existence under `(H3)` with constant `ν > 0` independent of `g₁`. -/
theorem steeringOperator_H3 {b : ℤ × ℤ → ℝ} (hH3 : HypH3 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ b s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖)) := by
  obtain ⟨hT_pos, hγ'⟩ := two_pi_div_lt_iff.1 hT
  obtain ⟨ν, hν, hnorm⟩ := exists_norm_momentSteeringOpH3_le hT_pos hγ hγ'
  refine ⟨ν, hν, fun hg₁ ↦ ⟨momentSteeringOpH3 hg₂ hT_pos hγ hγ' s, fun u₀ u₁ hmean ↦ ?_,
    hnorm hg₂ s⟩⟩
  rw [controlledEvolution_eq_mildEvolution_phaseGroup]
  exact mildEvolution_momentSteeringOpH3 hg₁ hg₂ ((hypH3_def b).1 hH3) hT_pos hγ hγ' s hs hmean

/-! ### 3. Corollary 4.5 Errata Disproofs and Minimum-Norm Uniqueness Repair -/

/-- **Errata disproof 1 for Corollary 4.5**: Because `controlledEvolution` preserves the `(0, 0)`
Fourier mode, no map `Φ` on the full product space `H_p^s(𝕋²) × H_p^s(𝕋²)` can steer all pairs
`(u₀, u₁)` to `u₁` at time `T ≥ 0` (refuted at `(0, constSobolev s 1)`). -/
theorem not_exists_fullSpace_steeringOperator {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ¬ ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →
        Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      ∀ u₀ u₁ : TorusSobolev2 s, controlledEvolution hg₁ hg₂ b s u₀ (Φ (u₀, u₁)) T = u₁ := by
  rintro ⟨Φ, hΦ⟩
  have h0 := congrArg (fun u ↦ u.coeff (0, 0)) (hΦ 0 (constSobolev s 1))
  rw [controlledEvolution_coeff_zero hg₁ hg₂ b s 0 (Lp.memLp _) ⟨hT, le_rfl⟩] at h0
  simp at h0

private theorem memLp_const_constSobolev (s : ℝ) (T : ℝ) :
    MemLp (fun _ : ℝ ↦ constSobolev s 1) 2 (volume.restrict (Set.Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by simp⟩
  exact memLp_const (constSobolev s 1)

private theorem constSpaceTimeControl_ne_zero (s : ℝ) {T : ℝ} (hT : 0 < T) :
    (memLp_const_constSobolev s T).toLp (fun _ ↦ constSobolev s 1) ≠ 0 := by
  intro h0
  have hc_ne : constSobolev s 1 ≠ 0 := fun hc ↦ by
    have := congrArg (fun u ↦ u.coeff (0, 0)) hc; simp at this
  have hae : ∀ᵐ _ : ℝ ∂volume.restrict (Set.Icc 0 T), False := by
    filter_upwards [(memLp_const_constSobolev s T).coeFn_toLp,
      Lp.coeFn_zero (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))] with t ht hz
    rw [h0, hz] at ht; exact hc_ne ht.symm
  rw [ae_iff] at hae; simp [Real.volume_Icc] at hae; linarith

private theorem controllabilityEndpointCLM_constSpaceTimeControl {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    {T : ℝ} (hT : 0 < T) :
    controllabilityEndpointCLM hg₁ hg₂ b s hT.le
      ((memLp_const_constSobolev s T).toLp (fun _ ↦ constSobolev s 1)) = 0 := by
  rw [controllabilityEndpointCLM_apply,
    controlledEvolution_congr_ae_end hg₁ hg₂ b s hT.le 0
      (memLp_const_constSobolev s T).coeFn_toLp,
    controlledEvolution_def, Semigroups.mildEvolution_apply]
  simp [stripOpG_constSobolev]

/-- **Errata disproof 2 for Corollary 4.5**: For any `T > 0` and any bounded linear steering
operator `Φ₁`, adding a rank-one `ker G`-valued perturbation produces a distinct bounded linear
steering operator `Φ₂ ≠ Φ₁` that already differs from `Φ₁` on `zeroMeanSubspace s ×
zeroMeanSubspace s` while preserving exact steering and linear norm boundedness. -/
theorem not_unique_steeringOperator {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) {T : ℝ} (hT : 0 < T)
    (Φ₁ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
      Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)))
    (hΦ₁ : ∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      controlledEvolution hg₁ hg₂ b s u₀ (Φ₁ (u₀, u₁)) T = u₁) :
    ∃ Φ₂ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
        Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      Φ₂ ≠ Φ₁ ∧
      (∃ u₀ ∈ zeroMeanSubspace s, ∃ u₁ ∈ zeroMeanSubspace s, Φ₂ (u₀, u₁) ≠ Φ₁ (u₀, u₁)) ∧
      (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
        controlledEvolution hg₁ hg₂ b s u₀ (Φ₂ (u₀, u₁)) T = u₁) ∧
      ∃ ν' > 0, ∀ u₀ u₁ : TorusSobolev2 s, ‖Φ₂ (u₀, u₁)‖ ≤ ν' * (‖u₀‖ + ‖u₁‖) := by
  let H := TorusSobolev2 s
  let cLp := (memLp_const_constSobolev s T).toLp (fun _ ↦ constSobolev s 1)
  let Ψ : H × H →L[ℂ] Lp H 2 (volume.restrict (Set.Icc 0 T)) :=
    ContinuousLinearMap.smulRight ((coeffCLM s (1, 0)).comp (ContinuousLinearMap.snd ℂ H H)) cLp
  let Φ₂ := Φ₁ + Ψ
  have hdiff : Φ₂ (0, single s (1, 0) 1) ≠ Φ₁ (0, single s (1, 0) 1) := fun heq ↦ by
    have hΨ : Ψ (0, single s (1, 0) 1) = 0 := by simpa [Φ₂] using sub_eq_zero.2 heq
    have hc : Ψ (0, single s (1, 0) 1) = cLp := by simp [Ψ, ContinuousLinearMap.smulRight_apply]
    exact constSpaceTimeControl_ne_zero s hT (hc.symm.trans hΨ)
  refine ⟨Φ₂, fun h ↦ hdiff (congrFun (congrArg DFunLike.coe h) _),
    ⟨0, by simp, single s (1, 0) 1, by simp, hdiff⟩, fun u₀ u₁ hmean ↦ ?_,
    ‖Φ₂‖ + 1, by positivity, fun u₀ u₁ ↦ ?_⟩
  · have hΨ_eq : Ψ (u₀, u₁) = coeffCLM s (1, 0) u₁ • cLp := rfl
    have hΨ0 : controllabilityEndpointCLM hg₁ hg₂ b s hT.le (Ψ (u₀, u₁)) = 0 := by
      rw [hΨ_eq, map_smul, controllabilityEndpointCLM_constSpaceTimeControl hg₁ hg₂ b s hT,
        smul_zero]
    rw [controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT.le u₀
      (Φ₂ (u₀, u₁))]
    change _ + controllabilityEndpointCLM hg₁ hg₂ b s hT.le (Φ₁ (u₀, u₁) + Ψ (u₀, u₁)) = u₁
    rw [map_add, hΨ0, add_zero,
      ← controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT.le,
      hΦ₁ u₀ u₁ hmean]
  · have hprod : ‖(u₀, u₁)‖ ≤ ‖u₀‖ + ‖u₁‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg u₁))
        (le_add_of_nonneg_left (norm_nonneg u₀))
    exact (Φ₂.le_opNorm (u₀, u₁)).trans ((mul_le_mul_of_nonneg_left hprod (norm_nonneg Φ₂)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

private theorem existsUnique_minNorm_of_rawSteering {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    {T ν : ℝ} (hT : 0 ≤ T)
    (Φ₀ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
      Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)))
    (hreach : ∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
      controlledEvolution hg₁ hg₂ b s u₀ (Φ₀ (u₀, u₁)) T = u₁)
    (hnorm : ∀ u₀ u₁ : TorusSobolev2 s, ‖Φ₀ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖)) :
    let E := Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))
    let K_null := LinearMap.ker (controllabilityEndpointCLM hg₁ hg₂ b s hT).toLinearMap
    ∃! Φ : equalMeanSubspace s →L[ℂ] E,
      (∀ p, controlledEvolution hg₁ hg₂ b s p.1.1 (Φ p) T = p.1.2) ∧ (∀ p, Φ p ∈ K_nullᗮ) ∧
      (∀ p, ‖Φ p‖ ≤ ν * (‖p.1.1‖ + ‖p.1.2‖)) ∧
      (∀ (p : equalMeanSubspace s) (h : E),
        controlledEvolution hg₁ hg₂ b s p.1.1 h T = p.1.2 → ‖Φ p‖ ≤ ‖h‖) := by
  intro E K_null
  have : CompleteSpace K_null :=
    (controllabilityEndpointCLM hg₁ hg₂ b s hT).isClosed_ker.completeSpace_coe
  have : CompleteSpace K_nullᗮ := (Submodule.isClosed_orthogonal K_null).completeSpace_coe
  let Φ : equalMeanSubspace s →L[ℂ] E :=
    K_nullᗮ.starProjection.comp (Φ₀.comp (equalMeanSubspace s).subtypeL)
  have hsteer (p : equalMeanSubspace s) :
      controlledEvolution hg₁ hg₂ b s p.1.1 (Φ p) T = p.1.2 := by
    have hp_orth : Φ p = Φ₀ p.1 - K_null.starProjection (Φ₀ p.1) :=
      K_null.starProjection_orthogonal_val (Φ₀ p.1)
    have hker : controllabilityEndpointCLM hg₁ hg₂ b s hT
        (K_null.starProjection (Φ₀ p.1)) = 0 := K_null.starProjection_apply_mem (Φ₀ p.1)
    rw [controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT, hp_orth,
      map_sub, hker, sub_zero,
      ← controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT]
    exact hreach p.1.1 p.1.2 (mem_equalMeanSubspace.1 p.2)
  have horth (p : equalMeanSubspace s) : Φ p ∈ K_nullᗮ :=
    K_nullᗮ.starProjection_apply_mem (Φ₀ p.1)
  have hmin (p : equalMeanSubspace s) (h : E)
      (hh : controlledEvolution hg₁ hg₂ b s p.1.1 h T = p.1.2) : ‖Φ p‖ ≤ ‖h‖ := by
    have hdiff_ker : h - Φ p ∈ K_null := by
      change controllabilityEndpointCLM hg₁ hg₂ b s hT (h - Φ p) = 0
      have heq := hh.trans (hsteer p).symm
      rw [controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT,
        controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT,
        add_left_cancel_iff] at heq
      rw [map_sub, heq, sub_self]
    have hinner : ⟪Φ p, h - Φ p⟫_ℂ = 0 := by
      rw [← inner_conj_symm, (Submodule.mem_orthogonal K_null (Φ p)).1 (horth p) _ hdiff_ker,
        map_zero]
    have hpyth : ‖h‖ * ‖h‖ = ‖Φ p‖ * ‖Φ p‖ + ‖h - Φ p‖ * ‖h - Φ p‖ := by
      conv_lhs => rw [← add_sub_cancel (Φ p) h]
      exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Φ p) (h - Φ p) hinner
    nlinarith [norm_nonneg h, norm_nonneg (Φ p), mul_self_nonneg ‖h - Φ p‖]
  have hΦ_norm (p : equalMeanSubspace s) : ‖Φ p‖ ≤ ν * (‖p.1.1‖ + ‖p.1.2‖) :=
    (hmin p (Φ₀ p.1) (hreach p.1.1 p.1.2 (mem_equalMeanSubspace.1 p.2))).trans (hnorm p.1.1 p.1.2)
  refine ⟨Φ, ⟨hsteer, horth, hΦ_norm, hmin⟩, fun Ψ ⟨hΨ_steer, hΨ_orth, _, _⟩ ↦
    ContinuousLinearMap.ext fun p ↦ ?_⟩
  have hsub_ker : Ψ p - Φ p ∈ K_null := by
    change controllabilityEndpointCLM hg₁ hg₂ b s hT (Ψ p - Φ p) = 0
    have heq := (hΨ_steer p).trans (hsteer p).symm
    rw [controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT,
      controlledEvolution_eq_add_controllabilityEndpointCLM hg₁ hg₂ b s hT,
      add_left_cancel_iff] at heq
    rw [map_sub, heq, sub_self]
  have hbot : Ψ p - Φ p ∈ K_null ⊓ K_nullᗮ :=
    ⟨hsub_ker, Submodule.sub_mem K_nullᗮ (hΨ_orth p) (horth p)⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  exact sub_eq_zero.1 hbot

/-- **Sharp repair of Corollary 4.5 (`(H2)` case)**: On `equalMeanSubspace s`, there exists a
**unique** bounded linear steering operator taking values in
`(ker controllabilityEndpointCLM)ᗮ`; it satisfies `‖Φ p‖ ≤ ν (‖p.1.1‖ + ‖p.1.2‖)` with `ν > 0`
independent of `g₂` and achieves the minimum `L²([0, T]; H_p^s(𝕋²))` norm among all admissible
controls. -/
theorem existsUnique_minNorm_steeringOperator_H2 {b : ℤ × ℤ → ℝ} (hH2 : HypH2 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂),
      let K_null := LinearMap.ker
        (controllabilityEndpointCLM hg₁ hg₂ b s (two_pi_div_lt_iff.1 hT).1.le).toLinearMap
      ∃! Φ : equalMeanSubspace s →L[ℂ] Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ p : equalMeanSubspace s, controlledEvolution hg₁ hg₂ b s p.1.1 (Φ p) T = p.1.2) ∧
        (∀ p : equalMeanSubspace s, Φ p ∈ K_nullᗮ) ∧
        (∀ p : equalMeanSubspace s, ‖Φ p‖ ≤ ν * (‖p.1.1‖ + ‖p.1.2‖)) ∧
        (∀ (p : equalMeanSubspace s)
          (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))),
          controlledEvolution hg₁ hg₂ b s p.1.1 h T = p.1.2 → ‖Φ p‖ ≤ ‖h‖) := by
  obtain ⟨ν, hν, hΦ⟩ := steeringOperator_H2 hH2 hγ hg₁ s hs hT
  refine ⟨ν, hν, fun hg₂ ↦ ?_⟩; obtain ⟨Φ₀, hreach, hnorm⟩ := hΦ hg₂
  exact existsUnique_minNorm_of_rawSteering hg₁ hg₂ b s (two_pi_div_lt_iff.1 hT).1.le Φ₀ hreach
    hnorm

/-- **Sharp repair of Corollary 4.5 (`(H3)` case)**: Unique minimum-`L²`-norm bounded linear
steering operator on `equalMeanSubspace s` under `(H3)`, with `ν > 0` independent of `g₁`. -/
theorem existsUnique_minNorm_steeringOperator_H3 {b : ℤ × ℤ → ℝ} (hH3 : HypH3 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁),
      let K_null := LinearMap.ker
        (controllabilityEndpointCLM hg₁ hg₂ b s (two_pi_div_lt_iff.1 hT).1.le).toLinearMap
      ∃! Φ : equalMeanSubspace s →L[ℂ] Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ p : equalMeanSubspace s, controlledEvolution hg₁ hg₂ b s p.1.1 (Φ p) T = p.1.2) ∧
        (∀ p : equalMeanSubspace s, Φ p ∈ K_nullᗮ) ∧
        (∀ p : equalMeanSubspace s, ‖Φ p‖ ≤ ν * (‖p.1.1‖ + ‖p.1.2‖)) ∧
        (∀ (p : equalMeanSubspace s)
          (h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T))),
          controlledEvolution hg₁ hg₂ b s p.1.1 h T = p.1.2 → ‖Φ p‖ ≤ ‖h‖) := by
  obtain ⟨ν, hν, hΦ⟩ := steeringOperator_H3 hH3 hγ hg₂ s hs hT
  refine ⟨ν, hν, fun hg₁ ↦ ?_⟩; obtain ⟨Φ₀, hreach, hnorm⟩ := hΦ hg₁
  exact existsUnique_minNorm_of_rawSteering hg₁ hg₂ b s (two_pi_div_lt_iff.1 hT).1.le Φ₀ hreach
    hnorm

/-! ### 4. Corollary 4.7: HUM Observability Modulo Conserved Mean & Errata Disproof -/

private theorem observability_zeroMean_of_zeroInitSteering {g₁ g₂ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ)
    {T ν₀ : ℝ} (hT : 0 < T) (hν₀ : 0 < ν₀)
    (hctrl : ∀ w : TorusSobolev2 s, w.coeff (0, 0) = 0 →
      ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        Semigroups.mildEvolution (dispersiveGroup b s) (isUnitary_dispersiveGroup b s)
          (stripOpG hg₁ hg₂ s) 0 h T = w ∧ ‖h‖ ≤ ν₀ * ‖w‖)
    {φ : TorusSobolev2 s} (hφ : φ ∈ zeroMeanSubspace s) :
    (1 / ν₀) ^ 2 * ‖φ‖ ^ 2 ≤ ∫ t in (0 : ℝ)..T,
      ‖(stripOpG hg₁ hg₂ s).adjoint
        ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
        2 := by
  let U := dispersiveGroup b s; have hU := isUnitary_dispersiveGroup b s
  let B := stripOpG hg₁ hg₂ s; let H₀ := zeroMeanSubspace s
  let U₀ : StronglyContinuousGroup H₀ := restrictSubmodule U hU H₀
    (fun t _ hu ↦ dispersiveGroup_mem_zeroMeanSubspace b s t hu)
  have hU₀ : U₀.IsUnitary := isUnitary_restrictSubmodule U hU H₀ _
  let B₀ : TorusSobolev2 s →L[ℂ] H₀ := B.codRestrict H₀ (stripOpG_mem_zeroMeanSubspace hg₁ hg₂ s)
  have hctrl₀ (u₁ : H₀) : ∃ h : Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
      Semigroups.mildEvolution U₀ hU₀ B₀ 0 h T = u₁ ∧ ‖h‖ ≤ ν₀ * ‖u₁‖ := by
    obtain ⟨h, hreach, hnorm⟩ := hctrl u₁.1 (mem_zeroMeanSubspace.1 u₁.2)
    refine ⟨h, (Semigroups.mildEvolution_eq_iff_forall_inner U₀ hU₀ B₀ hT (Lp.memLp h) u₁).2
      fun ψ₀ ↦ ?_, hnorm⟩
    exact (Semigroups.mildEvolution_eq_iff_forall_inner U hU B hT (Lp.memLp h) u₁.1).1 hreach ψ₀.1
  have hB₀_adj (ψ₀ : H₀) : B₀.adjoint ψ₀ = B.adjoint ψ₀.1 := ext_inner_left ℂ fun e ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      Submodule.coe_inner]; rfl
  have hhum := Semigroups.observability_of_bounded_steering U₀ hU₀ B₀ hT hν₀ hctrl₀ ⟨φ, hφ⟩
  refine hhum.trans_eq (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [adjoint_unitaryCLM U₀, neg_neg, adjoint_unitaryCLM U, neg_neg, hB₀_adj]; rfl

private theorem obs_integrand_sub_constSobolev {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) (t : ℝ)
    (φ : TorusSobolev2 s) (c : ℂ) :
    (stripOpG hg₁ hg₂ s).adjoint ((unitaryCLM (dispersiveGroup b s)
        (isUnitary_dispersiveGroup b s) (-t)).adjoint (φ - constSobolev s c)) =
      (stripOpG hg₁ hg₂ s).adjoint ((unitaryCLM (dispersiveGroup b s)
        (isUnitary_dispersiveGroup b s) (-t)).adjoint φ) := by
  rw [adjoint_unitaryCLM (dispersiveGroup b s), neg_neg, map_sub, map_sub]
  simp only [unitaryCLM_apply, dispersiveGroup_constSobolev,
    adjoint_stripOpG_constSobolev, sub_zero]

/-- **Corollary 4.7 (`(H2)` zero-mean form)** (`\label{Observabi}`, `L1382–1392`): Under `(H2)`,
`γ > 0`, and `T > 2π / γ'`, there exists `δ > 0` (independent of `g₂`) such that every zero-mean
state `φ ∈ zeroMeanSubspace s` satisfies the HUM observability inequality `\eqref{obserineq}`. -/
theorem observability_zeroMean_H2 {b : ℤ × ℤ → ℝ} (hH2 : HypH2 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ δ > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s →
      δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2 := by
  obtain ⟨hT_pos, hγ'⟩ := two_pi_div_lt_iff.1 hT
  obtain ⟨ν₀, hν₀, hnorm⟩ := exists_norm_momentZeroInitSteeringH2_le hT_pos hγ hγ'
  refine ⟨1 / ν₀, one_div_pos.2 hν₀, fun hg₂ φ hφ ↦
    observability_zeroMean_of_zeroInitSteering hg₁ hg₂ b s hT_pos hν₀ (fun w hw ↦
      ⟨momentZeroInitSteeringH2 hg₁ hT_pos hγ hγ' s w, ?_, hnorm hg₁ s w⟩) hφ⟩
  simp only [dispersiveGroup_def]
  exact mildEvolution_momentZeroInitSteeringH2 hg₁ hg₂ ((hypH2_def b).1 hH2) hT_pos hγ hγ' s hs hw

/-- **Corollary 4.7 (`(H3)` zero-mean form)** (`\label{Observabi}`, `L1382–1392`): Symmetric HUM
observability inequality on `zeroMeanSubspace s` under `(H3)`, with `δ > 0` independent of `g₁`. -/
theorem observability_zeroMean_H3 {b : ℤ × ℤ → ℝ} (hH3 : HypH3 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ δ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s →
      δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2 := by
  obtain ⟨hT_pos, hγ'⟩ := two_pi_div_lt_iff.1 hT
  obtain ⟨ν₀, hν₀, hnorm⟩ := exists_norm_momentSteeringOpH3_le hT_pos hγ hγ'
  refine ⟨1 / ν₀, one_div_pos.2 hν₀, fun hg₁ φ hφ ↦
    observability_zeroMean_of_zeroInitSteering hg₁ hg₂ b s hT_pos hν₀ (fun w hw ↦
      ⟨momentSteeringOpH3 hg₂ hT_pos hγ hγ' s (0, w), ?_, ?_⟩) hφ⟩
  · simp only [dispersiveGroup_def]
    exact mildEvolution_momentSteeringOpH3 hg₁ hg₂ ((hypH3_def b).1 hH3) hT_pos hγ hγ' s hs
      (by simp [hw])
  · simpa using hnorm hg₂ s 0 w

/-- **Corollary 4.7 (`(H2)` full-space projected form)**: Observability modulo spatial mean
`δ² ‖φ - constSobolev s (φ̂(0, 0))‖² ≤ ∫₀^T ‖G* U(-t)* φ‖² dt` for every `φ ∈ H_p^s(𝕋²)`. -/
theorem observability_modConst_H2 {b : ℤ × ℤ → ℝ} (hH2 : HypH2 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ δ > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (φ : TorusSobolev2 s),
      δ ^ 2 * ‖φ - constSobolev s (φ.coeff (0, 0))‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2 := by
  obtain ⟨δ, hδ, hobs⟩ := observability_zeroMean_H2 hH2 hγ hg₁ s hs hT
  refine ⟨δ, hδ, fun hg₂ φ ↦ (hobs hg₂ (φ - constSobolev s (φ.coeff (0, 0))) (by simp)).trans_eq
    (intervalIntegral.integral_congr fun t _ ↦ ?_)⟩
  rw [obs_integrand_sub_constSobolev]

/-- **Corollary 4.7 (`(H3)` full-space projected form)**: Observability modulo spatial mean on all
of `H_p^s(𝕋²)` under `(H3)`, with `δ > 0` independent of `g₁`. -/
theorem observability_modConst_H3 {b : ℤ × ℤ → ℝ} (hH3 : HypH3 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b)) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ}
    (hT : ENNReal.ofReal (2 * Real.pi) / asymptoticEigenvalueGap (dispersionEigenvalue b) <
      ENNReal.ofReal T) :
    ∃ δ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (φ : TorusSobolev2 s),
      δ ^ 2 * ‖φ - constSobolev s (φ.coeff (0, 0))‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2 := by
  obtain ⟨δ, hδ, hobs⟩ := observability_zeroMean_H3 hH3 hγ hg₂ s hs hT
  refine ⟨δ, hδ, fun hg₁ φ ↦ (hobs hg₁ (φ - constSobolev s (φ.coeff (0, 0))) (by simp)).trans_eq
    (intervalIntegral.integral_congr fun t _ ↦ ?_)⟩
  rw [obs_integrand_sub_constSobolev]

/-- **Errata disproof for Corollary 4.7**: Full-space observability `\eqref{obserineq}` fails on
`H_p^s(𝕋²)` for every symbol `b`, strip weights `g₁, g₂`, `s : ℝ`, and horizon `T ∈ ℝ`, because
`constSobolev s 1 ≠ 0` lies in `(zeroMeanSubspace s)ᗮ`, is fixed by `U(t)`, and is killed by `G*`.
-/
theorem not_observability_fullSpace {g₁ g₂ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁)
    (hg₂ : IsStripWeight g₂) (b : ℤ × ℤ → ℝ) (s : ℝ) (T : ℝ) :
    ¬ ∃ δ > 0, ∀ φ : TorusSobolev2 s,
      δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2 := by
  refine Semigroups.not_observability_of_nontrivial_orthocomplement (dispersiveGroup b s)
    (isUnitary_dispersiveGroup b s) (stripOpG hg₁ hg₂ s) (zeroMeanSubspace s)
    (fun t y hy ↦ ?_) (stripOpG_mem_zeroMeanSubspace hg₁ hg₂ s)
    ⟨constSobolev s 1, constSobolev_mem_orthogonal_zeroMeanSubspace s 1, fun h ↦ by
      have := congrArg (fun u ↦ u.coeff (0, 0)) h; simp at this⟩ T
  rw [orthogonal_zeroMeanSubspace, Submodule.mem_span_singleton] at hy
  obtain ⟨c, rfl⟩ := hy
  rw [constSobolev_def, single_smul_eq, mul_one, ← constSobolev_def, dispersiveGroup_constSobolev]

/-! ### 5. Remark 4.8: Arbitrary Positive Time Horizon when `γ' = +∞` -/

/-- When `γ' = ⊤`, the horizon threshold `2π / γ' < T` holds for every `T > 0`. -/
theorem two_pi_div_lt_of_infinite_gap {γ' : ℝ≥0∞} (htop : γ' = ⊤) {T : ℝ} (hT : 0 < T) :
    ENNReal.ofReal (2 * Real.pi) / γ' < ENNReal.ofReal T := by
  rw [htop, ENNReal.div_top]; exact ENNReal.ofReal_pos.2 hT

/-- **Remark 4.8 (`(H2)` case)** (`L1396–1398`): When `asymptoticEigenvalueGap = ⊤`, both
Corollary 4.5 (bounded linear steering) and Corollary 4.7 (HUM observability) hold for every
horizon `T > 0`. -/
theorem steering_and_observability_of_infinite_gap_H2 {b : ℤ × ℤ → ℝ} (hH2 : HypH2 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b))
    (hγ' : asymptoticEigenvalueGap (dispersionEigenvalue b) = ⊤) {g₁ : Circle2Pi → ℝ}
    (hg₁ : IsStripWeight g₁) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T) :
    (∃ ν > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ b s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₂ : Circle2Pi → ℝ} (hg₂ : IsStripWeight g₂) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s →
      δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2) := by
  have hdiv := two_pi_div_lt_of_infinite_gap hγ' hT
  exact ⟨steeringOperator_H2 hH2 hγ hg₁ s hs hdiv, observability_zeroMean_H2 hH2 hγ hg₁ s hs hdiv⟩

/-- **Remark 4.8 (`(H3)` case)** (`L1396–1398`): Symmetric arbitrary-horizon (`T > 0`) steering and
HUM observability under `(H3)` when `asymptoticEigenvalueGap = ⊤`. -/
theorem steering_and_observability_of_infinite_gap_H3 {b : ℤ × ℤ → ℝ} (hH3 : HypH3 b)
    (hγ : 0 < eigenvalueGap (dispersionEigenvalue b))
    (hγ' : asymptoticEigenvalueGap (dispersionEigenvalue b) = ⊤) {g₂ : Circle2Pi → ℝ}
    (hg₂ : IsStripWeight g₂) (s : ℝ) (hs : 0 ≤ s) {T : ℝ} (hT : 0 < T) :
    (∃ ν > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁),
      ∃ Φ : TorusSobolev2 s × TorusSobolev2 s →L[ℂ]
          Lp (TorusSobolev2 s) 2 (volume.restrict (Set.Icc 0 T)),
        (∀ u₀ u₁ : TorusSobolev2 s, u₀.coeff (0, 0) = u₁.coeff (0, 0) →
          controlledEvolution hg₁ hg₂ b s u₀ (Φ (u₀, u₁)) T = u₁) ∧
        (∀ u₀ u₁ : TorusSobolev2 s, ‖Φ (u₀, u₁)‖ ≤ ν * (‖u₀‖ + ‖u₁‖))) ∧
    (∃ δ > 0, ∀ {g₁ : Circle2Pi → ℝ} (hg₁ : IsStripWeight g₁) (φ : TorusSobolev2 s),
      φ ∈ zeroMeanSubspace s →
      δ ^ 2 * ‖φ‖ ^ 2 ≤
        ∫ t in (0 : ℝ)..T,
          ‖(stripOpG hg₁ hg₂ s).adjoint
            ((unitaryCLM (dispersiveGroup b s) (isUnitary_dispersiveGroup b s) (-t)).adjoint φ)‖ ^
            2) := by
  have hdiv := two_pi_div_lt_of_infinite_gap hγ' hT
  exact ⟨steeringOperator_H3 hH3 hγ hg₂ s hs hdiv, observability_zeroMean_H3 hH3 hγ hg₂ s hs hdiv⟩

end Papers.arxiv_2210_09130
