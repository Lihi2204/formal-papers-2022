module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baichuan Mo, Haris N. Koutsopoulos, Max
   Zuo-Jun Shen, Jinhua Zhao, "Robust Path Recommendations During Public Transit Disruptions
   Under Demand Uncertainty", arXiv:2201.01437v2, https://arxiv.org/abs/2201.01437, DOI:
   https://doi.org/10.1016/j.trb.2023.02.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01437.IterativeSolution
public import Papers.arxiv_2201_01437.RobustCounterpart
public import Papers.arxiv_2201_01437.RollingAndQuantification
public import Papers.arxiv_2201_01437.SingleLineCascade

/-!
# Concrete CTA Blue Line Disruption Instance and Joint Intended-Domain Non-Vacuity

This module constructs a concrete Chicago Transit Authority (CTA) Blue Line disruption instance and
proves simultaneous joint inhabitation and non-vacuity across the optimal flow formulation,
benchmark path-share models, discrete-event FCFS transit crowding simulator, simulation-based
first-order approximation, synthetic historical demand quantification, Gaussian chance-constrained
ellipsoidal uncertainty, six-block second-order cone programming (SOCP) robust counterpart,
worst-case demand subproblem, iterative method of successive averages (MSA) solution procedure,
rolling-horizon rollout policy, and stochastic incident-duration extension from Baichuan Mo,
Haris N. Koutsopoulos, Max Zuo-Jun Shen, and Jinhua Zhao, *Robust Path Recommendations During
Public Transit Disruptions Under Demand Uncertainty* (`arXiv:2201.01437v2`).

## Main declarations

- **CTA network dimensions, risk parameters, and synthetic demand**
  (`Papers.arxiv_2201_01437`): `ctaRoutes`, `card_ctaPathIndex`, `ctaGamma`,
  `one_lt_ctaGamma`, `ctaEps`, `ctaEps_mem_Ioo`,
  `ctaRho`, `ctaRho_pos`, `ctaCholeskyFactor`, `ctaLeaveProp`, `ctaLeaveProp_mem_Icc`,
  `ctaWorkdayDemand`, `pairwise_ne_ctaWorkdayDemand`, `ctaSyntheticSamples`, `ctaNominalDemand`,
  `ctaNominalDemand_pos`, `ctaLowerDemand`, `ctaUpperDemand`,
  `ctaLowerDemand_lt_ctaNominalDemand_and_lt`, `ctaPeriodLower`, `ctaPeriodUpper`,
  `ctaPeriodLower_lt_periodSum_and_lt`, `sampleCovMatrix_ctaSyntheticSamples`,
  `ctaCholeskyFactor_mulVec_injective`, `posDef_ctaCovMatrix`, `ctaUncertaintySet`,
  `ctaStrictSlaterInterior`, `ctaMixedSlater`, `infinite_ctaUncertaintySet`.
- **Benchmark path-share models and separation** (`Papers.arxiv_2201_01437`):
  `ctaUniformShares`, `ctaRouteCap`, `ctaCapacityShares`, `ctaWaitProp`, `ctaTapInDelta`,
  `ctaStatusQuoShares`, `ctaBenchmarks_valid_and_distinct`.
- **FCFS discrete-event crowding and FOA gradient extraction** (`Papers.arxiv_2201_01437`):
  `ctaVehicleFleet`, `ctaOffloadJourney`, `ctaCorridorEvents`, `ctaPostDepartureLoading`,
  `ctaRefCost`, `ctaBoardingStations`, `ctaRouteVehicles`, `ctaOnboardStations`, `ctaIsFull`,
  `ctaHeadway`, `ctaBeta`, `ctaRefFlow`, `ctaSimulator_crowding_and_foa`.
- **Iterative MSA, rolling-horizon, and stochastic duration** (`Papers.arxiv_2201_01437`):
  `ctaSimFOA`, `ctaSolveRC`, `ctaWorstCasePerturbation`, `ctaSolveWD`, `ctaAlgOutput`,
  `ctaRollingPolicy`, `ctaScenarioDuration`, `ctaScenarioProb`, `ctaScenarioRefCost`,
  `ctaScenarioBeta`, `ctaIntendedDomain_joint_nonvacuity`.

## Source correspondence

- `main.tex`, Section 5 (Case study design, lines 704–786):
  - Lines 704–717 (CTA Blue Line suspension between Harlem and Jefferson Park toward the Loop, four
    corridor route alternatives, and total demand budget $\Gamma = 1.1$): `ctaRoutes`,
    `card_ctaPathIndex`, `ctaGamma`, `one_lt_ctaGamma`.
  - Lines 721–732 (16 January workday baselines with $10\%$–$30\%$ leaving proportions, nominal
    demand $\bar{\boldsymbol{d}}$, correlated sample covariance $\boldsymbol{\Sigma} =
    \boldsymbol{D}\boldsymbol{D}^{\mathsf{T}}$, box and period bounds, and 80th-percentile Gaussian
    risk $\varepsilon = 0.2$): `ctaEps`, `ctaRho`, `ctaRho_pos`, `ctaLeaveProp`, `ctaWorkdayDemand`,
    `pairwise_ne_ctaWorkdayDemand`, `ctaSyntheticSamples`, `ctaNominalDemand`, `ctaLowerDemand`,
    `ctaUpperDemand`, `ctaPeriodLower`, `ctaPeriodUpper`, `ctaCholeskyFactor`,
    `sampleCovMatrix_ctaSyntheticSamples`, `posDef_ctaCovMatrix`.
  - Lines 767–786 (uniform, capacity-based with zero suspended Blue Line capacity, and status-quo
    benchmarks): `ctaUniformShares`, `ctaRouteCap`, `ctaCapacityShares`, `ctaWaitProp`,
    `ctaTapInDelta`, `ctaStatusQuoShares`, `ctaBenchmarks_valid_and_distinct`.
- Cross-section joint instantiation (Sections 3.1–4.2, Proposition 1, Lemma 1, `[RC]`,
  `[WD]`, Algorithm 1, rolling horizon, and stochastic incident duration):
  `ctaSimulator_crowding_and_foa`, `ctaStrictSlaterInterior`, `ctaAlgOutput`, `ctaRollingPolicy`,
  `ctaIntendedDomain_joint_nonvacuity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_01437

open Matrix Set WithLp
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. CTA network dimensions, risk parameters, and 16-workday synthetic demand -/

/-- Feasible route fiber `Fin 4` per CTA Blue-Line-to-Loop OD pair (`0`: Blue Line wait,
`1`: parallel bus, `2`: NS bus + Green Line, `3`: WE bus + Brown Line). -/
abbrev ctaRoutes (_ : Fin 2) : Type := Fin 4

/-- The CTA two-period (`Fin 2`), two-OD (`Fin 2`), four-route (`Fin 4`) network has `16` paths. -/
theorem card_ctaPathIndex : Fintype.card (PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) = 16 := by
  rw [card_pathIndex_eq_mul_sum (H_idx := Fin 2) (K_idx := Fin 2) (R := fun _ ↦ Fin 4)]; norm_num

/-- Total demand budget factor `Γ = 11 / 10` (`1.1`, 90th percentile of total demand). -/
noncomputable def ctaGamma : ℝ := 11 / 10

/-- The CTA total demand budget factor strictly exceeds `1`. -/
theorem one_lt_ctaGamma : 1 < ctaGamma := by norm_num [ctaGamma]

/-- Gaussian chance violation tolerance `ε = 1 / 5` (`0.2`, 80th normal percentile). -/
noncomputable def ctaEps : ℝ := 1 / 5

/-- `ctaEps = 1 / 5` lies strictly inside `(0, 1 / 2)` and hence in `(0, 1 / 2]`. -/
theorem ctaEps_mem_Ioo : ctaEps ∈ Set.Ioo (0 : ℝ) (1 / 2) := by norm_num [Set.mem_Ioo, ctaEps]

/-- Ellipsoidal uncertainty radius `ρ_{1-ε} = Φ⁻¹(1 - ctaEps)` at the 80th normal percentile. -/
noncomputable def ctaRho : ℝ := ProbabilityTheory.stdNormalQuantile (1 - ctaEps)

/-- At `ctaEps = 1 / 5 < 1 / 2`, the standard normal quantile `ctaRho` is strictly positive. -/
theorem ctaRho_pos : 0 < ctaRho :=
  (ProbabilityTheory.stdNormalQuantile_one_sub_pos_iff ctaEps_mem_Ioo.1
    (ctaEps_mem_Ioo.2.trans (by norm_num))).mpr ctaEps_mem_Ioo.2

private def rademacherInt (b : Fin 2 × Fin 2) (m : Fin 16) : ℤ :=
  let bit : ℕ := match b.1, b.2 with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => 3
  if (m.1 / 2 ^ bit) % 2 = 0 then 1 else -1

private def ctaBaseNominal (hk : Fin 2 × Fin 2) : ℝ :=
  match hk.1, hk.2 with | 0, 0 => 960 | 0, 1 => 1440 | 1, 0 => 1200 | 1, 1 => 1920

/-- Lower-triangular Cholesky factor `D ∈ ℝ^{(Fin 2 × Fin 2) × (Fin 2 × Fin 2)}` of the `16`-day
empirical demand covariance matrix, with nonzero off-diagonal correlation entries `36`. -/
noncomputable def ctaCholeskyFactor : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun hk₁ hk₂ ↦
    match hk₁.1, hk₁.2, hk₂.1, hk₂.2 with
    | 0, 0, 0, 0 => 60 | 0, 1, 0, 0 => 36 | 0, 1, 0, 1 => 48
    | 1, 0, 1, 0 => 60 | 1, 1, 1, 0 => 36 | 1, 1, 1, 1 => 48
    | _, _, _, _ => 0

/-- Leaving-passenger proportions (`20%` and `25%`, inside `[10%, 30%]`) across `16` workdays. -/
noncomputable def ctaLeaveProp (m : Fin 16) (_ : Fin 2 × Fin 2) : ℝ :=
  if m.1 % 2 = 0 then 1 / 5 else 1 / 4

/-- Every synthetic historical leaving-passenger proportion lies in `[1 / 10, 3 / 10]`. -/
theorem ctaLeaveProp_mem_Icc (m : Fin 16) (hk : Fin 2 × Fin 2) :
    ctaLeaveProp m hk ∈ Set.Icc (1 / 10 : ℝ) (3 / 10) := by
  dsimp [ctaLeaveProp]; split_ifs <;> rw [Set.mem_Icc] <;> norm_num

/-- Smart-card baseline workday OD demand vectors across `16` distinct historical workdays. -/
noncomputable def ctaWorkdayDemand (m : Fin 16) (hk : Fin 2 × Fin 2) : ℝ :=
  (if m.1 % 2 = 0 then (5 / 4 : ℝ) else 4 / 3) *
    (ctaBaseNominal hk + ∑ b : Fin 2 × Fin 2, ctaCholeskyFactor hk b * (rademacherInt b m : ℝ))

/-- Synthetic incident-day historical demand samples generated via `syntheticDemandSample`. -/
noncomputable def ctaSyntheticSamples (m : Fin 16) : Fin 2 × Fin 2 → ℝ :=
  syntheticDemandSample (ctaWorkdayDemand m) (ctaLeaveProp m)

private lemma ctaSyntheticSamples_eval (m : Fin 16) (hk : Fin 2 × Fin 2) :
    ctaSyntheticSamples m hk = ctaBaseNominal hk +
      ∑ b : Fin 2 × Fin 2, ctaCholeskyFactor hk b * (rademacherInt b m : ℝ) := by
  rw [ctaSyntheticSamples, syntheticDemandSample_apply, ctaLeaveProp, ctaWorkdayDemand]
  by_cases hm : m.1 % 2 = 0 <;> simp only [hm, ↓reduceIte] <;> ring

/-- Nominal CTA Blue-Line-to-Loop OD demand `d̄ = sampleMeanDemand ctaSyntheticSamples`. -/
noncomputable def ctaNominalDemand : Fin 2 × Fin 2 → ℝ := sampleMeanDemand ctaSyntheticSamples

/-- Sample-minimum OD lower demand bound `d^L = sampleLowerBound ctaSyntheticSamples`. -/
noncomputable def ctaLowerDemand : Fin 2 × Fin 2 → ℝ := sampleLowerBound ctaSyntheticSamples

/-- Sample-maximum OD upper demand bound `d^U = sampleUpperBound ctaSyntheticSamples`. -/
noncomputable def ctaUpperDemand : Fin 2 × Fin 2 → ℝ := sampleUpperBound ctaSyntheticSamples

/-- Sample-minimum period-total lower bound `d^L_H = samplePeriodLowerBound ctaSyntheticSamples`. -/
noncomputable def ctaPeriodLower : Fin 2 → ℝ := samplePeriodLowerBound ctaSyntheticSamples

/-- Sample-maximum period-total upper bound `d^U_H = samplePeriodUpperBound ctaSyntheticSamples`. -/
noncomputable def ctaPeriodUpper : Fin 2 → ℝ := samplePeriodUpperBound ctaSyntheticSamples

/-- Combined ellipsoidal-plus-polyhedral demand perturbation uncertainty set on the CTA instance. -/
noncomputable def ctaUncertaintySet : Set (EuclideanSpace ℝ (Fin 2 × Fin 2)) :=
  combinedUncertaintySet ctaRho ctaNominalDemand ctaLowerDemand ctaUpperDemand
    ctaPeriodLower ctaPeriodUpper ctaGamma ctaCholeskyFactor

private lemma sum_rademacherInt (b : Fin 2 × Fin 2) :
    ∑ m : Fin 16, (rademacherInt b m : ℝ) = 0 := by
  rw [← Int.cast_sum]; norm_cast; rcases b with ⟨h, k⟩; fin_cases h <;> fin_cases k <;> decide

private lemma sum_rademacherInt_mul (b₁ b₂ : Fin 2 × Fin 2) :
    ∑ m : Fin 16, (rademacherInt b₁ m : ℝ) * (rademacherInt b₂ m : ℝ) =
      if b₁ = b₂ then 16 else 0 := by
  have hZ : ∑ m : Fin 16, rademacherInt b₁ m * rademacherInt b₂ m = if b₁ = b₂ then 16 else 0 := by
    rcases b₁ with ⟨h₁, k₁⟩; rcases b₂ with ⟨h₂, k₂⟩
    fin_cases h₁ <;> fin_cases k₁ <;> fin_cases h₂ <;> fin_cases k₂ <;> decide
  simpa [Int.cast_sum, Int.cast_mul] using congr_arg (Int.cast (R := ℝ)) hZ

private lemma ctaNominalDemand_eq_base (hk : Fin 2 × Fin 2) :
    ctaNominalDemand hk = ctaBaseNominal hk := by
  rw [ctaNominalDemand, sampleMeanDemand_apply]; simp_rw [ctaSyntheticSamples_eval]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hz : ∑ b : Fin 2 × Fin 2,
      ∑ m : Fin 16, ctaCholeskyFactor hk b * (rademacherInt b m : ℝ) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by rw [← Finset.mul_sum, sum_rademacherInt, mul_zero]
  rw [hz, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Every nominal OD demand entry on the CTA network is strictly positive (`960, 1440, 1200, 1920`).
-/
theorem ctaNominalDemand_pos (hk : Fin 2 × Fin 2) : 0 < ctaNominalDemand hk := by
  rcases hk with ⟨h, k⟩; rw [ctaNominalDemand_eq_base]
  fin_cases h <;> fin_cases k <;> norm_num [ctaBaseNominal]

/-- Strict two-sided box slack `ctaLowerDemand hk < ctaNominalDemand hk < ctaUpperDemand hk`. -/
theorem ctaLowerDemand_lt_ctaNominalDemand_and_lt (hk : Fin 2 × Fin 2) :
    ctaLowerDemand hk < ctaNominalDemand hk ∧ ctaNominalDemand hk < ctaUpperDemand hk := by
  rcases hk with ⟨h, k⟩
  refine sampleLowerBound_lt_sampleMeanDemand_and_lt_of_ne ctaSyntheticSamples (m₁ := 0) (m₂ := 15)
    ?_
  fin_cases h <;> fin_cases k <;> norm_num [ctaSyntheticSamples_eval, Fintype.sum_prod_type,
    Fin.sum_univ_two, ctaBaseNominal, ctaCholeskyFactor, rademacherInt]

/-- Strict period-total slack `ctaPeriodLower h < (S *ᵥ ctaNominalDemand) h < ctaPeriodUpper h`. -/
theorem ctaPeriodLower_lt_periodSum_and_lt (h : Fin 2) :
    ctaPeriodLower h < (periodSumMatrix (Fin 2) (Fin 2) *ᵥ ctaNominalDemand) h ∧
      (periodSumMatrix (Fin 2) (Fin 2) *ᵥ ctaNominalDemand) h < ctaPeriodUpper h := by
  rw [periodSumMatrix_mulVec]
  refine samplePeriodLowerBound_lt_sum_sampleMeanDemand_and_lt_of_ne ctaSyntheticSamples
    (m₁ := 0) (m₂ := 15) ?_
  fin_cases h <;> norm_num [Fin.sum_univ_two, ctaSyntheticSamples_eval, Fintype.sum_prod_type,
    ctaBaseNominal, ctaCholeskyFactor, rademacherInt]

/-- Exact covariance factorization: `sampleCovMatrix ctaSyntheticSamples` equals
`ctaCholeskyFactor * ctaCholeskyFactorᵀ`. -/
theorem sampleCovMatrix_ctaSyntheticSamples :
    sampleCovMatrix ctaSyntheticSamples = ctaCholeskyFactor * ctaCholeskyFactorᵀ := by
  ext hk₁ hk₂
  have hdev : ∀ (m : Fin 16) (hk : Fin 2 × Fin 2),
      ctaSyntheticSamples m hk - sampleMeanDemand ctaSyntheticSamples hk =
        ∑ b : Fin 2 × Fin 2, ctaCholeskyFactor hk b * (rademacherInt b m : ℝ) := fun m hk ↦ by
    rw [← ctaNominalDemand, ctaNominalDemand_eq_base, ctaSyntheticSamples_eval]; ring
  rw [sampleCovMatrix_apply, Matrix.mul_apply]; simp_rw [hdev, Finset.sum_mul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 16)))]
  have hterm : ∀ a b : Fin 2 × Fin 2,
      (∑ m : Fin 16, ctaCholeskyFactor hk₁ a * (rademacherInt a m : ℝ) *
          (ctaCholeskyFactor hk₂ b * (rademacherInt b m : ℝ))) =
        ctaCholeskyFactor hk₁ a * ctaCholeskyFactor hk₂ b * (if a = b then (16 : ℝ) else 0) :=
    fun a b ↦ by
      calc _ = ∑ m : Fin 16, (ctaCholeskyFactor hk₁ a * ctaCholeskyFactor hk₂ b) *
            ((rademacherInt a m : ℝ) * (rademacherInt b m : ℝ)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [← Finset.mul_sum, sum_rademacherInt_mul]
  simp_rw [hterm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Fintype.sum_eq_single a fun b hba ↦ by simp [Ne.symm hba], Matrix.transpose_apply]; simp; ring

/-- `ctaCholeskyFactor.mulVec` is injective (non-singular lower-triangular Cholesky factor). -/
theorem ctaCholeskyFactor_mulVec_injective : Function.Injective ctaCholeskyFactor.mulVec := by
  intro x y hxy
  have h00 := congr_fun hxy (0, 0); have h01 := congr_fun hxy (0, 1)
  have h10 := congr_fun hxy (1, 0); have h11 := congr_fun hxy (1, 1)
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    ctaCholeskyFactor, Matrix.of_apply] at h00 h01 h10 h11
  ext ⟨h, k⟩; fin_cases h <;> fin_cases k <;> dsimp <;> linarith

/-- The correlated CTA covariance matrix `Σ = ctaCholeskyFactor * ctaCholeskyFactorᵀ` is strictly
positive definite and has nonzero off-diagonal correlation `(0, 0) (0, 1) = 2160 ≠ 0`. -/
theorem posDef_ctaCovMatrix :
    (ctaCholeskyFactor * ctaCholeskyFactorᵀ).PosDef ∧
      ctaCholeskyFactor (0, 1) (0, 0) ≠ 0 ∧
      (ctaCholeskyFactor * ctaCholeskyFactorᵀ) (0, 0) (0, 1) ≠ 0 := by
  have hvec : Function.Injective ctaCholeskyFactor.vecMul := by
    intro x y hxy
    have h00 := congr_fun hxy (0, 0); have h01 := congr_fun hxy (0, 1)
    have h10 := congr_fun hxy (1, 0); have h11 := congr_fun hxy (1, 1)
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      ctaCholeskyFactor, Matrix.of_apply] at h00 h01 h10 h11
    ext ⟨h, k⟩; fin_cases h <;> fin_cases k <;> dsimp <;> linarith
  have hct : ctaCholeskyFactorᵀ = ctaCholeskyFactorᴴ := by ext; simp
  refine ⟨hct ▸ Matrix.PosDef.mul_conjTranspose_self ctaCholeskyFactor hvec,
    by norm_num [ctaCholeskyFactor], ?_⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]; norm_num [Fin.sum_univ_two, ctaCholeskyFactor]

/-- All `16` historical workday baseline demand vectors `ctaWorkdayDemand` are pairwise distinct. -/
theorem pairwise_ne_ctaWorkdayDemand :
    Pairwise (fun m₁ m₂ : Fin 16 ↦ ctaWorkdayDemand m₁ ≠ ctaWorkdayDemand m₂) := by
  intro m₁ m₂ hne heq
  have h00_eval : ∀ m : Fin 16,
      ctaWorkdayDemand m (0, 0) = if m.1 % 2 = 0 then 1275 else 1200 := fun m ↦ by
    by_cases hm : m.1 % 2 = 0 <;> simp only [ctaWorkdayDemand, ctaBaseNominal, ctaCholeskyFactor,
      Fintype.sum_prod_type, Fin.sum_univ_two, rademacherInt, Matrix.of_apply, Nat.pow_zero,
      Nat.div_one, hm, ↓reduceIte] <;> norm_num
  have hmod : (m₁.1 % 2 = 0) ↔ (m₂.1 % 2 = 0) := by
    have h00 := congr_fun heq (0, 0); rw [h00_eval m₁, h00_eval m₂] at h00
    split_ifs at h00 with h1 h2 h2
    exacts [⟨fun _ ↦ h2, fun _ ↦ h1⟩, by linarith, by linarith,
      ⟨fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩]
  have hsynth : ctaSyntheticSamples m₁ = ctaSyntheticSamples m₂ := by
    have hleave : ctaLeaveProp m₁ = ctaLeaveProp m₂ := funext fun _ ↦ by
      simp only [ctaLeaveProp, propext hmod]
    rw [ctaSyntheticSamples, ctaSyntheticSamples, heq, hleave]
  have hmul : ctaCholeskyFactor *ᵥ (fun b ↦ (rademacherInt b m₁ : ℝ)) =
      ctaCholeskyFactor *ᵥ (fun b ↦ (rademacherInt b m₂ : ℝ)) := funext fun hk ↦ by
    have hhk := congr_fun hsynth hk
    rw [ctaSyntheticSamples_eval, ctaSyntheticSamples_eval] at hhk
    simpa [Matrix.mulVec, dotProduct] using add_left_cancel hhk
  have hrad := ctaCholeskyFactor_mulVec_injective hmul
  have hiff : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      ((if P then (1 : ℝ) else -1) = if Q then 1 else -1) → (P ↔ Q) := by
    intro P Q _ _ h; split_ifs at h with hP hQ hQ
    exacts [⟨fun _ ↦ hQ, fun _ ↦ hP⟩, by linarith, by linarith,
      ⟨fun hp ↦ (hP hp).elim, fun hq ↦ (hQ hq).elim⟩]
  have hb1 := congr_fun hrad (0, 1); have hb2 := congr_fun hrad (1, 0)
  have hb3 := congr_fun hrad (1, 1)
  simp only [rademacherInt, Int.cast_ite, Int.cast_one, Int.cast_neg] at hb1 hb2 hb3
  have e1 := hiff _ _ hb1; have e2 := hiff _ _ hb2; have e3 := hiff _ _ hb3
  exact hne (Fin.ext (by omega))

private lemma zero_mem_interior_ctaUncertaintyComponents :
    (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈ interior (zEllipsoid (Fin 2) (Fin 2) ctaRho) ∧
    (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈
      interior (zPolyBox ctaNominalDemand ctaCholeskyFactor ctaLowerDemand ctaUpperDemand) ∧
    (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈
      interior (zPolyPeriod ctaNominalDemand ctaCholeskyFactor ctaPeriodLower ctaPeriodUpper) ∧
    (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈
      interior (zPolyBudget ctaNominalDemand ctaCholeskyFactor ctaGamma) := by
  have hc : ∀ hk : Fin 2 × Fin 2, Continuous (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
      perturbedDemand ctaNominalDemand ctaCholeskyFactor z hk) := fun hk ↦ by
    simp only [perturbedDemand_apply, Matrix.mulVec, dotProduct]; fun_prop
  refine ⟨zEllipsoid_def (Fin 2) (Fin 2) ctaRho ▸
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self ctaRho_pos), ?_, ?_, ?_⟩
  · refine mem_interior.mpr ⟨⋂ hk : Fin 2 × Fin 2,
      {z | ctaLowerDemand hk < perturbedDemand ctaNominalDemand ctaCholeskyFactor z hk} ∩
        {z | perturbedDemand ctaNominalDemand ctaCholeskyFactor z hk < ctaUpperDemand hk},
      fun z hz ↦ mem_zPolyBox_iff_perturbedDemand.mpr
        ⟨fun hk ↦ (Set.mem_iInter.mp hz hk).1.le, fun hk ↦ (Set.mem_iInter.mp hz hk).2.le⟩,
      isOpen_iInter_of_finite fun hk ↦ (isOpen_lt continuous_const (hc hk)).inter
        (isOpen_lt (hc hk) continuous_const), ?_⟩
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, perturbedDemand_zero]
    exact ctaLowerDemand_lt_ctaNominalDemand_and_lt
  · refine mem_interior.mpr ⟨⋂ h : Fin 2,
      {z | ctaPeriodLower h < ∑ k : Fin 2,
          perturbedDemand ctaNominalDemand ctaCholeskyFactor z (h, k)} ∩
        {z | ∑ k : Fin 2,
          perturbedDemand ctaNominalDemand ctaCholeskyFactor z (h, k) < ctaPeriodUpper h},
      fun z hz ↦ mem_zPolyPeriod_iff_sum_bounds.mpr fun h ↦
        ⟨(Set.mem_iInter.mp hz h).1.le, (Set.mem_iInter.mp hz h).2.le⟩,
      isOpen_iInter_of_finite fun h ↦ ?_, ?_⟩
    · have hcs := continuous_finsetSum Finset.univ fun k (_ : k ∈ Finset.univ) ↦ hc (h, k)
      exact (isOpen_lt continuous_const hcs).inter (isOpen_lt hcs continuous_const)
    · simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, perturbedDemand_zero]
      intro h; simpa [periodSumMatrix_mulVec] using ctaPeriodLower_lt_periodSum_and_lt h
  · have hpos := Finset.sum_pos (fun hk (_ : hk ∈ Finset.univ) ↦ ctaNominalDemand_pos hk)
      Finset.univ_nonempty
    refine mem_interior.mpr ⟨{z | ∑ hk : Fin 2 × Fin 2,
        perturbedDemand ctaNominalDemand ctaCholeskyFactor z hk <
          ctaGamma * ∑ hk : Fin 2 × Fin 2, ctaNominalDemand hk},
      fun z hz ↦ mem_zPolyBudget_iff_sum_le.mpr (le_of_lt hz),
      isOpen_lt (continuous_finsetSum Finset.univ fun hk _ ↦ hc hk) continuous_const, ?_⟩
    simp only [Set.mem_ofPred_eq, perturbedDemand_zero]; nlinarith [one_lt_ctaGamma]

/-- Strict Slater interiority on the CTA instance: `0` belongs simultaneously to the relative
interiors (`intrinsicInterior ℝ`) of `zEllipsoid`, `zPolyBox`, `zPolyPeriod`, and `zPolyBudget`. -/
theorem ctaStrictSlaterInterior :
    (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈
      intrinsicInterior ℝ (zEllipsoid (Fin 2) (Fin 2) ctaRho) ∩
      intrinsicInterior ℝ (zPolyBox ctaNominalDemand ctaCholeskyFactor
        ctaLowerDemand ctaUpperDemand) ∩
      intrinsicInterior ℝ (zPolyPeriod ctaNominalDemand ctaCholeskyFactor
        ctaPeriodLower ctaPeriodUpper) ∩
      intrinsicInterior ℝ (zPolyBudget ctaNominalDemand ctaCholeskyFactor ctaGamma) := by
  rcases zero_mem_interior_ctaUncertaintyComponents with ⟨hE, hB, hP, hBud⟩
  exact ⟨⟨⟨interior_subset_intrinsicInterior hE, interior_subset_intrinsicInterior hB⟩,
    interior_subset_intrinsicInterior hP⟩, interior_subset_intrinsicInterior hBud⟩

/-- Mixed Slater qualification holds on the CTA instance. -/
theorem ctaMixedSlater :
    (intrinsicInterior ℝ (zEllipsoid (Fin 2) (Fin 2) ctaRho) ∩
      (zPolyBox ctaNominalDemand ctaCholeskyFactor ctaLowerDemand ctaUpperDemand ∩
        zPolyPeriod ctaNominalDemand ctaCholeskyFactor ctaPeriodLower ctaPeriodUpper ∩
        zPolyBudget ctaNominalDemand ctaCholeskyFactor ctaGamma)).Nonempty := by
  rcases ctaStrictSlaterInterior with ⟨⟨⟨hE, hB⟩, hP⟩, hBud⟩
  exact ⟨0, hE, ⟨⟨intrinsicInterior_subset hB, intrinsicInterior_subset hP⟩,
    intrinsicInterior_subset hBud⟩⟩

private lemma zero_mem_interior_ctaUncertaintySet :
    (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈ interior ctaUncertaintySet := by
  rcases zero_mem_interior_ctaUncertaintyComponents with ⟨hE, hB, hP, hBud⟩
  rw [ctaUncertaintySet, combinedUncertaintySet_def, interior_inter, interior_inter, interior_inter]
  exact ⟨⟨⟨hE, hB⟩, hP⟩, hBud⟩

/-- The combined CTA demand uncertainty set is infinite. -/
theorem infinite_ctaUncertaintySet : ctaUncertaintySet.Infinite := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    (mem_interior_iff_mem_nhds.mp zero_mem_interior_ctaUncertaintySet)
  let e : EuclideanSpace ℝ (Fin 2 × Fin 2) := WithLp.toLp 2 (Pi.single (0, 0) 1)
  have he_ne : e ≠ 0 := fun h0 ↦ by
    simpa [e] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) h0
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he_ne
  refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ (δ / (((n : ℝ) + 2) * ‖e‖)) • e)
    fun m n hmn ↦ ?_).mono ?_
  · have hm_pos : (0 : ℝ) < ((m : ℝ) + 2) * ‖e‖ := by positivity
    have hn_pos : (0 : ℝ) < ((n : ℝ) + 2) * ‖e‖ := by positivity
    have heq := mul_left_cancel₀ hδ.ne'
      ((div_eq_div_iff hm_pos.ne' hn_pos.ne').mp (smul_left_injective ℝ he_ne hmn))
    have hmn_eq := mul_right_cancel₀ he_pos.ne' heq
    exact Nat.cast_injective (R := ℝ) (by linarith)
  · rintro _ ⟨n, rfl⟩; apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_eq_mul_div, mul_div_mul_right _ _ he_pos.ne']
    exact div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-! ### 2. Benchmark path-share profiles and pairwise separation -/

/-- Uniform benchmark path shares (`1 / 4` per route) on `(Fin 2, Fin 2, fun _ ↦ Fin 4)`. -/
noncomputable def ctaUniformShares : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  uniformPathShares (fun _ : Fin 2 ↦ Fin 4)

/-- Available route capacities (`0` on suspended Blue Line `0`; `100, 150, 250` on `1, 2, 3`). -/
noncomputable def ctaRouteCap (idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) : ℝ :=
  match idx.2 with | 0 => 0 | 1 => 100 | 2 => 150 | 3 => 250

/-- Capacity-based benchmark path shares on the CTA network (assigning share `0` to route `0`). -/
noncomputable def ctaCapacityShares : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  capacityPathShares ctaRouteCap

/-- Survey-derived proportion of passengers waiting for Blue Line recovery (`20%` and `30%`). -/
noncomputable def ctaWaitProp (hk : Fin 2 × Fin 2) : ℝ :=
  match hk.1 with | 0 => 1 / 5 | 1 => 3 / 10

/-- Observed incident-day tap-in demand surge on alternative bus corridors (`300`, `60`, `40`). -/
noncomputable def ctaTapInDelta (idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) : ℝ :=
  match idx.2 with | 0 => 0 | 1 => 300 | 2 => 60 | 3 => 40

/-- Status-quo inferred passenger path shares during the CTA Blue Line disruption. -/
noncomputable def ctaStatusQuoShares : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  statusQuoPathShares (fun _ : Fin 2 ↦ (0 : Fin 4)) ctaWaitProp ctaTapInDelta

/-- All three CTA benchmark profiles satisfy `ValidPathShares`, `ctaCapacityShares` assigns zero
share to the suspended Blue Line (`r = 0`), and all three profiles are pairwise distinct. -/
theorem ctaBenchmarks_valid_and_distinct :
    ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaUniformShares ∧
    ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaCapacityShares ∧
    ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaStatusQuoShares ∧
    (∀ (h : Fin 2) (k : Fin 2), ctaCapacityShares ⟨(h, k), 0⟩ = 0) ∧
    ctaUniformShares ≠ ctaCapacityShares ∧
    ctaCapacityShares ≠ ctaStatusQuoShares ∧
    ctaUniformShares ≠ ctaStatusQuoShares := by
  have hzero : ∀ (h : Fin 2) (k : Fin 2), ctaCapacityShares ⟨(h, k), 0⟩ = 0 := fun h k ↦
    capacityPathShares_eq_zero_of_zero_cap (idx := ⟨(h, k), 0⟩) rfl
  refine ⟨validPathShares_uniformPathShares fun _ ↦ inferInstance,
    validPathShares_capacityPathShares
      (fun ⟨⟨_, _⟩, r⟩ ↦ by fin_cases r <;> norm_num [ctaRouteCap])
      (fun _ _ ↦ by norm_num [Fin.sum_univ_four, ctaRouteCap]),
    validPathShares_statusQuoPathShares (fun _ ↦ (0 : Fin 4))
      (fun ⟨h, _⟩ ↦ by fin_cases h <;> norm_num [ctaWaitProp])
      (fun ⟨h, _⟩ ↦ by fin_cases h <;> norm_num [ctaWaitProp])
      (fun _ _ r _ ↦ by fin_cases r <;> norm_num [ctaTapInDelta])
      (fun _ _ ↦ ⟨1, by decide, by norm_num [ctaTapInDelta]⟩),
    hzero, fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hv := congr_fun heq ⟨(0, 0), 0⟩
    rw [ctaUniformShares, uniformPathShares_apply, hzero 0 0] at hv; norm_num at hv
  · have hv := congr_fun heq ⟨(0, 0), 0⟩
    rw [hzero 0 0, ctaStatusQuoShares, statusQuoPathShares_wait] at hv; norm_num [ctaWaitProp] at hv
  · have hv := congr_fun heq ⟨(0, 0), 0⟩
    rw [ctaUniformShares, uniformPathShares_apply, ctaStatusQuoShares,
      statusQuoPathShares_wait] at hv
    norm_num [ctaWaitProp] at hv

/-! ### 3. FCFS discrete-event crowding simulation and FOA gradient extraction -/

/-- Corridor vehicle fleet over `Fin 4`: vehicle `0` is a unit-capacity parallel bus (`line = 1`),
vehicle `99` is a blocked two-passenger Blue Line train, and other vehicles have capacity `2`. -/
def ctaVehicleFleet : ℕ → TransitVehicle (Fin 4) | 0 => ⟨1, 1⟩ | 99 => ⟨0, 2⟩ | _ => ⟨1, 2⟩

/-- Passenger journey for two offloaded Blue Line riders (`Fin 2`). -/
def ctaOffloadJourney (_ : Fin 2) : PassengerJourney (Fin 3) (Fin 4) := ⟨0, [⟨0, 2, 0, 0⟩], 2⟩

private def ctaPreDisruptionLoading : NetworkLoading (Fin 3) (Fin 4) (Fin 2) :=
  { onboard := fun veh ↦ if veh = 99 then [0, 1] else []
    queue := fun _ ↦ []
    pendingTransfers := fun _ ↦ []
    remLegs := fun _ ↦ [⟨0, 2, 0, 0⟩]
    entered := fun _ ↦ true
    platformArrivalTime := fun _ ↦ 0
    tapOutTime := fun _ ↦ 0 }

private noncomputable def ctaOffloadedLoading : NetworkLoading (Fin 3) (Fin 4) (Fin 2) :=
  offloadBlockedVehicles ctaOffloadJourney [99] (fun _ ↦ [⟨0, 2, 1, 0⟩]) 0 ctaPreDisruptionLoading

/-- Corridor departure schedule executing parallel bus `0` departing Jefferson Park (`0`) at `5`. -/
def ctaCorridorEvents : List (TransitEvent (Fin 3)) := [.departure 0 0 5]

/-- Post-departure FCFS loading obtained via `runEvents` on `ctaCorridorEvents`. -/
noncomputable def ctaPostDepartureLoading : NetworkLoading (Fin 3) (Fin 4) (Fin 2) :=
  runEvents ctaOffloadJourney ctaVehicleFleet [0, 1] ctaOffloadedLoading ctaCorridorEvents

private def ctaBaseRideTime (s : Fin 2) : ℝ := if s = 0 then 0 else 113

/-- Positive reference system travel time `Z(f̃) = 113` extracted via `systemTravelTime`. -/
noncomputable def ctaRefCost : ℝ :=
  systemTravelTime (perturbedJourney 1 ctaBaseRideTime)
    (perturbedFinalLoading 1 10 ctaBaseRideTime)

/-- Origin boarding station set `{0}` (Jefferson Park) or `{1}` (Harlem) for OD pair `k : Fin 2`. -/
def ctaBoardingStations (k : Fin 2) : Finset (Fin 3) := if k = 0 then {0} else {1}

/-- Candidate vehicles serving route `r : Fin 4` at boarding station `s : Fin 3`. -/
def ctaRouteVehicles (r : Fin 4) (_ : Fin 3) : Finset ℕ :=
  match r with | 0 => {3} | 1 => {0, 1} | 2 => {2} | 3 => {4}

/-- Downstream on-board intermediate stations `{1}` (Harlem) for `k = 0` and `∅` for `k = 1`. -/
def ctaOnboardStations (k : Fin 2) (_ : ℕ) : Finset (Fin 3) := if k = 0 then {1} else ∅

/-- Vehicle departure saturation indicator on the congested parallel bus corridor. -/
def ctaIsFull (veh : ℕ) (s : Fin 3) : Bool :=
  match veh, s with | 0, 0 => true | 0, 1 => true | 1, 1 => true | _, _ => false

/-- Corridor vehicle headway `W = 10` minutes (`τ = 10` min). -/
def ctaHeadway (_ : ℕ) (_ : Fin 3) : ℝ := 10

private def ctaAvgTravelTime (idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) : ℝ :=
  match idx.1.1, idx.1.2, idx.2 with
  | 0, 0, 0 => 65 | 0, 0, 1 => 35 | 0, 0, 2 => 42 | 0, 0, 3 => 44
  | 0, 1, 0 => 60 | 0, 1, 1 => 30 | 0, 1, 2 => 38 | 0, 1, 3 => 40
  | 1, 0, 0 => 55 | 1, 0, 1 => 35 | 1, 0, 2 => 42 | 1, 0, 3 => 44
  | 1, 1, 0 => 50 | 1, 1, 1 => 30 | 1, 1, 2 => 38 | 1, 1, 3 => 40

/-- Marginal system travel-time gradient vector `β(f̃)` computed via `marginalTravelTime`. -/
noncomputable def ctaBeta (idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) : ℝ :=
  marginalTravelTime (ctaAvgTravelTime idx) (ctaBoardingStations idx.1.2)
    (ctaRouteVehicles idx.2) (ctaOnboardStations idx.1.2) ctaIsFull ctaHeadway

/-- Reference status-quo path flow `f̃ = flowOfShares ctaNominalDemand ctaStatusQuoShares`. -/
noncomputable def ctaRefFlow : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  flowOfShares ctaNominalDemand ctaStatusQuoShares

private lemma thirty_le_ctaBeta (idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) :
    30 ≤ ctaBeta idx := by
  rcases idx with ⟨⟨h, k⟩, r⟩; rw [ctaBeta, marginalTravelTime_def]
  have havg : 30 ≤ ctaAvgTravelTime ⟨(h, k), r⟩ := by
    fin_cases h <;> fin_cases k <;> fin_cases r <;> norm_num [ctaAvgTravelTime]
  have hQn := queuingBehindCost_nonneg (ctaBoardingStations k) (ctaRouteVehicles r) ctaIsFull
    (headway := ctaHeadway) (fun _ _ ↦ by norm_num [ctaHeadway])
  have hOn := onboardStationCost_nonneg (ctaBoardingStations k) (ctaRouteVehicles r)
    (ctaOnboardStations k) ctaIsFull (headway := ctaHeadway) (fun _ _ ↦ by norm_num [ctaHeadway])
  linarith

/-- Concrete FCFS discrete-event crowding and FOA gradient verification:
`ctaPostDepartureLoading` respects vehicle capacities, exhibits a full vehicle departure leaving a
nonempty platform queue, yields `queuingBehindCost > 0` and `onboardStationCost > 0`, and produces
strictly positive `ctaBeta` and `ctaRefCost`. -/
theorem ctaSimulator_crowding_and_foa :
    RespectsVehicleCapacity ctaVehicleFleet ctaPostDepartureLoading ∧
    (ctaPostDepartureLoading.onboard 0).length = (ctaVehicleFleet 0).capacity ∧
    ctaPostDepartureLoading.queue (0, (ctaVehicleFleet 0).line) ≠ [] ∧
    0 < queuingBehindCost (ctaBoardingStations 0) (ctaRouteVehicles 1) ctaIsFull ctaHeadway ∧
    0 < onboardStationCost (ctaBoardingStations 0) (ctaRouteVehicles 1) (ctaOnboardStations 0)
      ctaIsFull ctaHeadway ∧
    (∀ idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4), 0 < ctaBeta idx) ∧
    0 < ctaRefCost := by
  have hpre_cap : RespectsVehicleCapacity ctaVehicleFleet ctaPreDisruptionLoading := by
    rw [respectsVehicleCapacity_iff]; intro veh
    by_cases h99 : veh = 99
    · subst h99; simp [ctaPreDisruptionLoading, ctaVehicleFleet]
    · by_cases h0 : veh = 0
      · subst h0; simp [ctaPreDisruptionLoading, ctaVehicleFleet]
      · simp [ctaPreDisruptionLoading, ctaVehicleFleet, h99]
  have hoff_cap : RespectsVehicleCapacity ctaVehicleFleet ctaOffloadedLoading :=
    hpre_cap.offloadBlockedVehicles ctaOffloadJourney [99] (fun _ ↦ [⟨0, 2, 1, 0⟩]) 0
  have hmem0 : (0 : Fin 2) ∈ ctaOffloadedLoading.queue (0, 1) :=
    mem_queue_offloadBlockedVehicles_of_onboard ctaOffloadJourney 0 ctaPreDisruptionLoading
      (veh := 99) (by simp) (by simp [ctaPreDisruptionLoading]) (leg := ⟨0, 2, 1, 0⟩) (rest := [])
      rfl
  have hmem1 : (1 : Fin 2) ∈ ctaOffloadedLoading.queue (0, 1) :=
    mem_queue_offloadBlockedVehicles_of_onboard ctaOffloadJourney 0 ctaPreDisruptionLoading
      (veh := 99) (by simp) (by simp [ctaPreDisruptionLoading]) (leg := ⟨0, 2, 1, 0⟩) (rest := [])
      rfl
  have hq_len : 2 ≤ (ctaOffloadedLoading.queue (0, 1)).length := by
    rcases hq : ctaOffloadedLoading.queue (0, 1) with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [hq] at hmem0
    · simp only [hq, List.mem_singleton] at hmem0 hmem1
      exact absurd (hmem0.trans hmem1.symm) (by decide)
    · simp
  have htr_nil : arrivedTransferPassengers ctaOffloadedLoading 0
      (ctaVehicleFleet 0).line 5 = [] :=
    arrivedTransferPassengers_eq_nil_of_pendingTransfers_nil 5
      (by simp [ctaOffloadedLoading, ctaPreDisruptionLoading])
  have hpre_len : 2 ≤ (preDepartureQueue ctaOffloadJourney ctaVehicleFleet [0, 1]
      ctaOffloadedLoading 0 0 5).length := by
    rw [preDepartureQueue_eq_queue_append_newTapIn_of_arrivedTransfer_nil _ _ _ _ htr_nil,
      List.length_append]
    change 2 ≤ (ctaOffloadedLoading.queue (0, 1)).length + _; omega
  have honb_le := (respectsVehicleCapacity_iff ctaVehicleFleet ctaOffloadedLoading).mp hoff_cap 0
  have hstep_eq : ctaPostDepartureLoading =
      stepDeparture ctaOffloadJourney ctaVehicleFleet [0, 1] ctaOffloadedLoading 0 0 5 := by
    rw [ctaPostDepartureLoading, ctaCorridorEvents, runEvents_cons, runEvents_nil,
      stepEvent_departure]
  refine ⟨hoff_cap.runEvents ctaOffloadJourney [0, 1] ctaCorridorEvents, ?_, ?_, ?_, ?_,
    fun idx ↦ by linarith [thirty_le_ctaBeta idx], ?_⟩
  · rw [hstep_eq, length_onboard_stepDeparture_eq_capacity_iff _ _ _ _ 0 0 5 honb_le]
    change 1 ≤ _; omega
  · rw [hstep_eq, queue_stepDeparture_ne_nil_iff _ _ _ _ 0 0 5 honb_le]
    change 1 < _; omega
  · rw [queuingBehindCost_def]
    norm_num [ctaBoardingStations, ctaRouteVehicles, ctaIsFull, ctaHeadway]
  · rw [onboardStationCost_def]
    norm_num [ctaBoardingStations, ctaRouteVehicles, ctaOnboardStations, ctaIsFull, ctaHeadway]
  · have hsub := singleLine_systemTravelTime_sub (N := 1) le_rfl 10 ctaBaseRideTime
    have hbase0 : systemTravelTime (baselineJourney 1 ctaBaseRideTime)
        (baselineFinalLoading 1 10 ctaBaseRideTime) = 0 := by
      rw [systemTravelTime_def]; exact Fin.sum_univ_zero _
    rw [ctaRefCost]; rw [hbase0, sub_zero] at hsub; rw [hsub]; norm_num [ctaBaseRideTime, Fin.last]

/-! ### 4. MSA iterative algorithm, rolling horizon, and 3-scenario stochastic duration -/

/-- FOA evaluation step on the CTA network returning `(Ẑ(d, p), ctaBeta)`. -/
noncomputable def ctaSimFOA (d : Fin 2 × Fin 2 → ℝ)
    (p : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ) :
    ℝ × (PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ) :=
  (linearizedShareTime ctaRefCost ctaRefFlow ctaBeta d p, ctaBeta)

/-- Subproblem path-share minimizer `ctaSolveRC Z β` on the compact valid path-share simplex. -/
noncomputable def ctaSolveRC (Z : ℝ) (β : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ) :
    PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  (exists_isMinOn_linearizedShareTime Z ctaRefFlow β ctaNominalDemand
    (Or.inr fun _ ↦ inferInstance)).choose

/-- Worst-case perturbation `z*(β, p) ∈ ctaUncertaintySet` solving `[WD(β, p)]`. -/
noncomputable def ctaWorstCasePerturbation
    (β p : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ) :
    EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  (exists_isMaxOn_worstCaseDemand
    ⟨0, interior_subset zero_mem_interior_ctaUncertaintySet⟩ β p).choose

/-- Worst-case OD demand solver `d*(β, p) = d̄ + D z*(β, p)` used across MSA iterations. -/
noncomputable def ctaSolveWD (β p : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ) :
    Fin 2 × Fin 2 → ℝ :=
  perturbedDemand ctaNominalDemand ctaCholeskyFactor (ctaWorstCasePerturbation β p)

/-- Best-window output path-share profile returned by `algOverallOutput` on the CTA instance. -/
noncomputable def ctaAlgOutput (T_cvg t : ℕ) : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  algOverallOutput ctaSimFOA ctaSolveRC ctaSolveWD ctaStatusQuoShares ctaNominalDemand T_cvg t

private noncomputable def ctaTailSolver (hTilde : Fin 2) :
    PathIndex (TailHorizon hTilde) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  (exists_isMinOn_linearizedShareTime ctaRefCost
    (fun idx : PathIndex (TailHorizon hTilde) (Fin 2) (fun _ ↦ Fin 4) ↦
      ctaRefFlow ⟨(idx.1.1.1, idx.1.2), idx.2⟩)
    (fun idx : PathIndex (TailHorizon hTilde) (Fin 2) (fun _ ↦ Fin 4) ↦
      ctaBeta ⟨(idx.1.1.1, idx.1.2), idx.2⟩)
    (fun hk : TailHorizon hTilde × Fin 2 ↦ ctaNominalDemand (hk.1.1, hk.2))
    (Or.inr fun _ ↦ inferInstance)).choose

/-- Assembled rolling-horizon path-share policy on `(Fin 2, Fin 2, fun _ ↦ Fin 4)`. -/
noncomputable def ctaRollingPolicy : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ :=
  rollingHorizonPolicy ctaTailSolver

/-- Three stochastic incident-duration scenarios (`30`, `40`, `50` minutes) indexed by `Fin 3`. -/
def ctaScenarioDuration : Fin 3 → ℝ | 0 => 30 | 1 => 40 | 2 => 50

/-- Scenario probabilities `(1 / 4, 1 / 2, 1 / 4)` over the three incident-duration scenarios. -/
noncomputable def ctaScenarioProb : Fin 3 → ℝ | 0 => 1 / 4 | 1 => 1 / 2 | 2 => 1 / 4

/-- Scenario-dependent reference system travel times `Z(f̃; ξ) = ctaRefCost + duration(ξ)`. -/
noncomputable def ctaScenarioRefCost (ξ : Fin 3) : ℝ := ctaRefCost + ctaScenarioDuration ξ

/-- Scenario-dependent marginal travel-time vectors `β(f̃; ξ)`. -/
noncomputable def ctaScenarioBeta (ξ : Fin 3)
    (idx : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) : ℝ :=
  if idx.2 = 0 then ctaBeta idx + ctaScenarioDuration ξ else ctaBeta idx

/-! ### 5. Master simultaneous joint non-vacuity theorem -/

private lemma ctaDemandCost_norm_pos {p : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ}
    (hp : ValidPathShares (fun _ : Fin 2 ↦ Fin 4) p) :
    0 < ‖WithLp.toLp 2 ((demandPathMatrix ctaBeta * ctaCholeskyFactor)ᵀ *ᵥ p)‖ := by
  rw [norm_pos_iff]; intro h0
  have hval := congr_arg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 1)) h0
  change ((demandPathMatrix ctaBeta * ctaCholeskyFactor)ᵀ *ᵥ p) (0, 1) = 0 at hval
  rw [Matrix.transpose_mul, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type] at hval
  simp only [Fin.sum_univ_two, Matrix.transpose_apply, ctaCholeskyFactor, Matrix.of_apply,
    zero_mul, add_zero, zero_add] at hval
  have htr := transpose_demandPathMatrix_mulVec (R := fun _ : Fin 2 ↦ Fin 4) ctaBeta p (0, 1)
  rw [htr] at hval
  have hsum_ge : 30 ≤ ∑ r : Fin 4, ctaBeta ⟨(0, 1), r⟩ * p ⟨(0, 1), r⟩ := by
    calc (30 : ℝ) = ∑ r : Fin 4, 30 * p ⟨(0, 1), r⟩ := by
          rw [← Finset.mul_sum, hp.sum_eq_one 0 1, mul_one]
      _ ≤ ∑ r : Fin 4, ctaBeta ⟨(0, 1), r⟩ * p ⟨(0, 1), r⟩ := Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_right (thirty_le_ctaBeta ⟨(0, 1), r⟩) (hp.nonneg ⟨(0, 1), r⟩)
  linarith

private lemma dotProduct_mulVec_eq_inner_toLp
    (M : Matrix (PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4)) (Fin 2 × Fin 2) ℝ)
    (p : PathIndex (Fin 2) (Fin 2) (fun _ ↦ Fin 4) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    (M *ᵥ WithLp.ofLp z) ⬝ᵥ p = ⟪WithLp.toLp 2 (Mᵀ *ᵥ p), z⟫_ℝ := by
  rw [PiLp.inner_apply, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp [dotProduct, mul_comm]

/-- Master joint non-vacuity theorem on the shared CTA Blue Line disruption instance:
- **(a)** `ctaUniformShares`, `ctaCapacityShares` (with zero Blue Line share), and
  `ctaStatusQuoShares` all satisfy `ValidPathShares` and are pairwise distinct;
- **(b)** `0` lies in the intersection of the four `intrinsicInterior`s of `zEllipsoid`,
  `zPolyBox`, `zPolyPeriod`, and `zPolyBudget`, and `ctaUncertaintySet` contains infinitely many
  distinct perturbations `z₁ ≠ z₂`;
- **(c)** For `p = ctaCapacityShares`, the projected Gaussian demand-cost variance is strictly
  positive and `prop_demand_uncertain` holds at `ctaEps = 1 / 5`;
- **(d)** There exist a nonzero worst-case perturbation `zStar ∈ ctaUncertaintySet` (`zStar ≠ 0`,
  `perturbedDemand ... zStar ≠ ctaNominalDemand`) maximizing `[WD(p)]` and dual variables `dvStar`
  satisfying `RCDualConstraints` and attaining exact primal–dual equality
  `rcObjective ... p dvStar = linearizedShareTime ... (perturbedDemand ... zStar) p`;
- **(e)** `ctaAlgOutput`, `ctaRollingPolicy`, and the 3-scenario (`30, 40, 50` min, probabilities
  `1/4, 1/2, 1/4`) stochastic-duration SOCP robust counterpart all hold jointly on this instance. -/
theorem ctaIntendedDomain_joint_nonvacuity :
    (ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaUniformShares ∧
      ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaCapacityShares ∧
      ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaStatusQuoShares ∧
      (∀ h k, ctaCapacityShares ⟨(h, k), 0⟩ = 0) ∧
      ctaUniformShares ≠ ctaCapacityShares ∧
      ctaCapacityShares ≠ ctaStatusQuoShares ∧
      ctaUniformShares ≠ ctaStatusQuoShares) ∧
    ((0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ∈
        intrinsicInterior ℝ (zEllipsoid (Fin 2) (Fin 2) ctaRho) ∩
        intrinsicInterior ℝ (zPolyBox ctaNominalDemand ctaCholeskyFactor
          ctaLowerDemand ctaUpperDemand) ∩
        intrinsicInterior ℝ (zPolyPeriod ctaNominalDemand ctaCholeskyFactor
          ctaPeriodLower ctaPeriodUpper) ∩
        intrinsicInterior ℝ (zPolyBudget ctaNominalDemand ctaCholeskyFactor ctaGamma) ∧
      ctaUncertaintySet.Infinite ∧
      ∃ z₁ ∈ ctaUncertaintySet, ∃ z₂ ∈ ctaUncertaintySet, z₁ ≠ z₂) ∧
    (0 < ctaCapacityShares ⬝ᵥ
        (demandPathMatrix ctaBeta * (ctaCholeskyFactor * ctaCholeskyFactorᵀ) *
          (demandPathMatrix ctaBeta)ᵀ) *ᵥ ctaCapacityShares ∧
      ∀ b : ℝ,
        (1 - ctaEps ≤ (ProbabilityTheory.multivariateGaussian
            (WithLp.toLp 2 ctaNominalDemand) (ctaCholeskyFactor * ctaCholeskyFactorᵀ)).real
          {d | (demandPathMatrix ctaBeta *ᵥ WithLp.ofLp d) ⬝ᵥ ctaCapacityShares ≤ b}) ↔
        ∀ z ∈ zEllipsoid (Fin 2) (Fin 2) ctaRho,
          (demandPathMatrix ctaBeta *ᵥ ctaNominalDemand +
            (demandPathMatrix ctaBeta * ctaCholeskyFactor) *ᵥ WithLp.ofLp z) ⬝ᵥ
              ctaCapacityShares ≤ b) ∧
    (∃ zStar ∈ ctaUncertaintySet,
      zStar ≠ 0 ∧
      perturbedDemand ctaNominalDemand ctaCholeskyFactor zStar ≠ ctaNominalDemand ∧
      IsMaxOn (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦
          ((demandPathMatrix ctaBeta * ctaCholeskyFactor) *ᵥ WithLp.ofLp z) ⬝ᵥ ctaCapacityShares)
        ctaUncertaintySet zStar ∧
      ∃ dvStar : RobustCounterpartDual (Fin 2) (Fin 2),
        RCDualConstraints ctaCholeskyFactor ctaBeta ctaCapacityShares dvStar ∧
        rcObjective ctaRefCost ctaRefFlow ctaBeta ctaRho ctaNominalDemand
            ctaLowerDemand ctaUpperDemand ctaPeriodLower ctaPeriodUpper ctaGamma
            ctaCapacityShares dvStar =
          linearizedShareTime ctaRefCost ctaRefFlow ctaBeta
            (perturbedDemand ctaNominalDemand ctaCholeskyFactor zStar) ctaCapacityShares) ∧
    ((∀ T_cvg t : ℕ, ValidPathShares (fun _ : Fin 2 ↦ Fin 4) (ctaAlgOutput T_cvg t)) ∧
      ValidPathShares (fun _ : Fin 2 ↦ Fin 4) ctaRollingPolicy ∧
      (∀ ξ : Fin 3, 0 < ctaScenarioProb ξ) ∧
      ∑ ξ : Fin 3, ctaScenarioProb ξ = 1 ∧
      ∀ t : ℝ,
        (∀ z ∈ ctaUncertaintySet,
          ∑ ξ : Fin 3, ctaScenarioProb ξ *
            linearizedShareTime (ctaScenarioRefCost ξ) ctaRefFlow (ctaScenarioBeta ξ)
              (perturbedDemand ctaNominalDemand ctaCholeskyFactor z) ctaCapacityShares ≤ t) ↔
        ∃ dv : RobustCounterpartDual (Fin 2) (Fin 2),
          RCDualConstraints ctaCholeskyFactor
            (expectedMarginalTime ctaScenarioProb ctaScenarioBeta) ctaCapacityShares dv ∧
          rcObjective (expectedRefCost ctaScenarioProb ctaScenarioRefCost) ctaRefFlow
            (expectedMarginalTime ctaScenarioProb ctaScenarioBeta) ctaRho ctaNominalDemand
            ctaLowerDemand ctaUpperDemand ctaPeriodLower ctaPeriodUpper ctaGamma
            ctaCapacityShares dv ≤ t) := by
  have hbench := ctaBenchmarks_valid_and_distinct
  have hnorm_pos := ctaDemandCost_norm_pos hbench.2.1
  obtain ⟨z₁, hz₁, z₂, hz₂, hne₁₂⟩ := infinite_ctaUncertaintySet.nontrivial
  have hvar_pos : 0 < ctaCapacityShares ⬝ᵥ
      (demandPathMatrix ctaBeta * (ctaCholeskyFactor * ctaCholeskyFactorᵀ) *
        (demandPathMatrix ctaBeta)ᵀ) *ᵥ ctaCapacityShares := by
    rw [demandCost_variance_eq_norm_sq ctaCholeskyFactor ctaBeta ctaCapacityShares]
    exact sq_pos_of_pos hnorm_pos
  obtain ⟨zStar, hzStar_mem, hzStar_max⟩ := exists_isMaxOn_worstCaseDemand
    ⟨0, interior_subset zero_mem_interior_ctaUncertaintySet⟩ ctaBeta ctaCapacityShares
  have hzStar_ne : zStar ≠ 0 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp zero_mem_interior_ctaUncertaintySet)
    let w : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
      WithLp.toLp 2 ((demandPathMatrix ctaBeta * ctaCholeskyFactor)ᵀ *ᵥ ctaCapacityShares)
    have hw_pos : 0 < ‖w‖ := hnorm_pos
    let zTest : EuclideanSpace ℝ (Fin 2 × Fin 2) := ((δ / 2) / ‖w‖) • w
    have hzTest_mem : zTest ∈ ctaUncertaintySet := hball <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (half_pos hδ) hw_pos), div_mul_cancel₀ _ hw_pos.ne']
      linarith
    have hval_pos : 0 <
        ((demandPathMatrix ctaBeta * ctaCholeskyFactor) *ᵥ WithLp.ofLp zTest) ⬝ᵥ
          ctaCapacityShares := by
      rw [dotProduct_mulVec_eq_inner_toLp, inner_smul_right, real_inner_self_eq_norm_sq]; positivity
    have hmax_pos := hval_pos.trans_le (isMaxOn_iff.mp hzStar_max zTest hzTest_mem)
    intro hz0; rw [hz0] at hmax_pos; simp at hmax_pos
  have hdStar_ne :
      perturbedDemand ctaNominalDemand ctaCholeskyFactor zStar ≠ ctaNominalDemand := by
    intro hd_eq; apply hzStar_ne; ext hk
    have hmul : ctaCholeskyFactor *ᵥ WithLp.ofLp zStar = ctaCholeskyFactor *ᵥ 0 :=
      funext fun hk' ↦ by
        have hval := congr_fun hd_eq hk'; rw [perturbedDemand_apply] at hval
        rw [Matrix.mulVec_zero, Pi.zero_apply]; linarith
    exact congr_fun (ctaCholeskyFactor_mulVec_injective hmul) hk
  obtain ⟨dvStar, hdvStar_c, hdvStar_eq⟩ :=
    (isLeast_rcObjective_worstCase ctaRho_pos.le ctaMixedSlater ctaRefCost ctaRefFlow
      ctaBeta ctaCapacityShares hzStar_mem hzStar_max).1
  exact ⟨hbench, ⟨ctaStrictSlaterInterior, infinite_ctaUncertaintySet, ⟨z₁, hz₁, z₂, hz₂, hne₁₂⟩⟩,
    ⟨hvar_pos, fun b ↦ prop_demand_uncertain ctaEps_mem_Ioo.1 ctaEps_mem_Ioo.2.le
      ctaNominalDemand ctaCholeskyFactor ctaBeta ctaCapacityShares b⟩,
    ⟨zStar, hzStar_mem, hzStar_ne, hdStar_ne, hzStar_max, ⟨dvStar, hdvStar_c, hdvStar_eq⟩⟩,
    ⟨fun T_cvg t ↦ validPathShares_algOverallOutput ctaSimFOA ctaSolveWD ctaNominalDemand
        hbench.2.2.1 (fun Z β ↦ (exists_isMinOn_linearizedShareTime Z ctaRefFlow β ctaNominalDemand
          (Or.inr fun _ ↦ inferInstance)).choose_spec.1) T_cvg t,
      validPathShares_rollingHorizonPolicy fun hTilde ↦
        (exists_isMinOn_linearizedShareTime ctaRefCost
          (fun idx : PathIndex (TailHorizon hTilde) (Fin 2) (fun _ ↦ Fin 4) ↦
            ctaRefFlow ⟨(idx.1.1.1, idx.1.2), idx.2⟩)
          (fun idx : PathIndex (TailHorizon hTilde) (Fin 2) (fun _ ↦ Fin 4) ↦
            ctaBeta ⟨(idx.1.1.1, idx.1.2), idx.2⟩)
          (fun hk : TailHorizon hTilde × Fin 2 ↦ ctaNominalDemand (hk.1.1, hk.2))
          (Or.inr fun _ ↦ inferInstance)).choose_spec.1,
      fun ξ ↦ by fin_cases ξ <;> norm_num [ctaScenarioProb],
      by norm_num [Fin.sum_univ_three, ctaScenarioProb],
      fun t ↦ stochastic_robust_combined_iff_exists_rcDualVars ctaRho_pos.le ctaMixedSlater
        ctaScenarioProb ctaScenarioRefCost ctaRefFlow ctaScenarioBeta ctaCapacityShares t⟩⟩

end Papers.arxiv_2201_01437
