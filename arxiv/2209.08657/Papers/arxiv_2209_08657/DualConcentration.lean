module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.OLPLocalConvexity

/-!
# First- and Second-Order Concentration for Regenerative Online Linear Programming

Standing Assumptions 1*–3* (`IsRegenerativeOLP`), first-order subgradient concentration
(Proposition Q3), and pointwise and cell-oscillation concentration on active logarithmic-grid
cells (Propositions L1353 and 4.10) for Owen Shen, *Online Regenerative Learning*
(`arXiv:2209.08657v1`), under standard Lean axioms. Uniform quadratic lower bounds, Matrix
Chernoff specialization, non-vacuity, and verbatim counterexamples appear in
`DualConcentrationUniform.lean`.

## Main declarations
- Standing assumptions & API: `IsRegenerativeOLP`, `IsRegenerativeOLP.pStar_mem_omegaP`,
  `IsRegenerativeOLP.prop_Q2_sandwich_of_isRegen`, `IsRegenerativeOLP.lamMin_le_abar_sq`,
  `IsRegenerativeOLP.lamDens_le_muDens`, `IsRegenerativeOLP.secondOrderKernel_cycleMean_ge`,
  `IsRegenerativeOLP.cellOsc_cycleMean_le`.
- First-order concentration: `prop_Q3_subgrad_conc`, `prop_Q3_subgrad_conc_threshold`.
- Active cells & second-order concentration: `activeBox`, `prop_L1353_secondOrder_conc`,
  `prop_410_cellOsc_conc`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2209.08657v1`):
- Assumptions 1*–3* (L450–473): `IsRegenerativeOLP`.
- Proposition `\ref{Q3}` / `\label{4.7}` (L526–535, L1299–1324): `prop_Q3_subgrad_conc`,
  `prop_Q3_subgrad_conc_threshold`.
- Propositions L1353 & `\ref{4.10}` (L1345–1414): `activeBox`, `prop_L1353_secondOrder_conc`,
  `prop_410_cellOsc_conc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Standing Assumptions 1*–3* and Derived API -/

/-- Standing Assumptions 1*–3* for regenerative Online Linear Programming on a discrete-time
non-delayed regenerative process `P` taking values in `EuclideanSpace ℝ (Fin m) × ℝ`. -/
structure IsRegenerativeOLP {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d pStar : EuclideanSpace ℝ (Fin m))
    (d_under d_bar rbar abar lamMin lamDens muDens : ℝ) : Prop where
  hd_under_pos : 0 < d_under
  hd_bounds : ∀ i : Fin m, d_under < d i ∧ d i ≤ d_bar
  hrbar_pos : 0 < rbar
  habar_pos : 0 < abar
  hlamMin_pos : 0 < lamMin
  hlamDens_pos : 0 < lamDens
  hmuDens_pos : 0 < muDens
  hfst_iIndep : iIndepFun (fun s ω ↦ (P.cycleVal 0 ω s).1) μ
  hfst_ident : ∀ s, IdentDistrib (fun ω ↦ (P.cycleVal 0 ω s).1)
    (fun ω ↦ (P.cycleVal 0 ω 0).1) μ μ
  hfst_indep_len : IndepFun (P.cycleLen 0) (fun ω s ↦ (P.cycleVal 0 ω s).1) μ
  ha_bdd : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, ‖(P.cycleVal 0 ω s).1‖ ≤ abar
  hr_bdd : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, |(P.cycleVal 0 ω s).2| ≤ rbar
  hM_lambdaMin : lamMin ≤ (∫ ω, outerProd (P.cycleVal 0 ω 0).1 ∂μ).lambdaMin
  hdens : ∀ i ∈ Finset.Icc 1 T, μ {ω | i ≤ P.cycleLen 0 ω} ≠ 0 →
    ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map fun ω ↦ (P.cycleVal 0 ω (i - 1)).1),
      lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
        |((condDistrib (fun ω ↦ (P.cycleVal 0 ω (i - 1)).2)
            (fun ω ↦ (P.cycleVal 0 ω (i - 1)).1) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.cycleVal 0 ω (i - 1)).2)
            (fun ω ↦ (P.cycleVal 0 ω (i - 1)).1) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
      |((condDistrib (fun ω ↦ (P.cycleVal 0 ω (i - 1)).2)
            (fun ω ↦ (P.cycleVal 0 ω (i - 1)).1) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.cycleVal 0 ω (i - 1)).2)
            (fun ω ↦ (P.cycleVal 0 ω (i - 1)).1) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|
  hpStar_nn : ∀ i : Fin m, 0 ≤ pStar i
  hpStar_min : ∀ p : EuclideanSpace ℝ (Fin m), (∀ i, 0 ≤ p i) →
    cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar ≤
    cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ p
  hstrict_comp : ∀ i : Fin m, pStar i = 0 ↔
    0 < cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar i

namespace IsRegenerativeOLP

section CycHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m T : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
  {d : EuclideanSpace ℝ (Fin m)}

private def cycA (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T) :
    ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1

private def cycR (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T) :
    ℕ → Ω → ℝ := fun i ω ↦ if i ≤ P.cycleLen 0 ω then (P.cycleVal 0 ω (i - 1)).2 else 0

private lemma measurable_cycA (i : ℕ) : Measurable (cycA P i) :=
  measurable_fst.comp ((measurable_pi_apply (i - 1)).comp (P.measurable_cycleVal 0))

private lemma measurable_cycR (i : ℕ) : Measurable (cycR P i) :=
  Measurable.ite (measurableSet_le measurable_const (P.measurable_cycleLen 0))
    (measurable_snd.comp ((measurable_pi_apply (i - 1)).comp (P.measurable_cycleVal 0)))
    measurable_const

private lemma cycleDualObj_cycR_eq (p : EuclideanSpace ℝ (Fin m)) :
    cycleDualObj d (cycA P) (cycR P) (P.cycleLen 0) μ p =
      cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
        (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ p := by
  simp only [cycleDualObj_def]; congr 1
  exact integral_congr_ae (ae_of_all μ fun ω ↦ Finset.sum_congr rfl fun i hi ↦ by
    simp [cycA, cycR, (Finset.mem_Icc.mp hi).2])

private lemma cycleDualSubgrad_cycR_eq (p : EuclideanSpace ℝ (Fin m)) :
    cycleDualSubgrad d (cycA P) (cycR P) (P.cycleLen 0) μ p =
      cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
        (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ p := by
  simp only [cycleDualSubgrad_def]; congr 1
  exact integral_congr_ae (ae_of_all μ fun ω ↦ Finset.sum_congr rfl fun i hi ↦ by
    simp [cycA, cycR, (Finset.mem_Icc.mp hi).2])

private lemma sum_Icc_cyc_eq_cycleSum (g : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 (P.cycleLen 0 ω), g (P.cycleVal 0 ω (i - 1)) = P.cycleSum g 0 ω := by
  rw [P.cycleSum_def,
    show Finset.Icc 1 (P.cycleLen 0 ω) = Finset.Ico 1 (P.cycleLen 0 ω + 1) from rfl,
    Finset.sum_Ico_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_comm]

end CycHelpers

section DerivedAPI

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m T : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
  {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}

theorem T_pos (_hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    1 ≤ T := by
  obtain ⟨ω₀, _⟩ := (ae_of_all μ fun _ ↦ trivial : ∀ᵐ _ ∂μ, True).exists
  exact (P.cycleLen_pos 0 ω₀).trans (P.cycleLen_le 0 ω₀)

theorem cycleLen0_integral_pos
    (_hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    0 < ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
  have hτ_int := integrable_tau_of_le T (P.measurable_cycleLen 0) (ae_of_all μ (P.cycleLen_le 0))
  have hge : 1 ≤ ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by
    simpa using integral_mono (integrable_const (1 : ℝ)) hτ_int
      fun ω ↦ (by exact_mod_cast P.cycleLen_pos 0 ω : (1 : ℝ) ≤ (P.cycleLen 0 ω : ℝ))
  linarith

theorem fst_cycle0_ae_bdd
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (s : ℕ) :
    ∀ᵐ ω ∂μ, ‖(P.cycleVal 0 ω s).1‖ ≤ abar :=
  ((hOLP.hfst_ident s).symm.ae_snd (isClosed_le continuous_norm continuous_const).measurableSet
    (hOLP.ha_bdd.mono fun ω hω ↦ hω 0 (P.cycleLen_pos 0 ω))).mono fun _ hω ↦ hω

private lemma cycR_ae_bdd
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {i : ℕ} (hi : 1 ≤ i) : ∀ᵐ ω ∂μ, |cycR P i ω| ≤ rbar :=
  hOLP.hr_bdd.mono fun ω hω ↦ by
    dsimp only [cycR]; split_ifs with hle
    · exact hω (i - 1) (by omega)
    · simpa only [abs_zero] using hOLP.hrbar_pos.le

private lemma integrable_cycA
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (i : ℕ) :
    Integrable (cycA P i) μ :=
  Integrable.of_bound (measurable_cycA i).aestronglyMeasurable abar (hOLP.fst_cycle0_ae_bdd (i - 1))

private lemma integrable_cycR
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {i : ℕ} (hi : 1 ≤ i) : Integrable (cycR P i) μ :=
  Integrable.of_bound (measurable_cycR i).aestronglyMeasurable rbar (hOLP.cycR_ae_bdd hi)

private lemma outerProd_cycA_integral_eq
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (i : ℕ) :
    ∫ ω, outerProd (cycA P i ω) ∂μ = ∫ ω, outerProd (P.cycleVal 0 ω 0).1 ∂μ :=
  ((hOLP.hfst_ident (i - 1)).comp continuous_outerProd.measurable).integral_eq

private lemma cycA_indep_cycleLen
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (i : ℕ) :
    IndepFun (P.cycleLen 0) (cycA P i) μ :=
  (P.fst_cycle_indep hOLP.hfst_ident hOLP.hfst_indep_len).1 0 (i - 1)

private lemma hdens_cycR
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {i : ℕ} (hi : i ∈ Finset.Icc 1 T) (hSi : μ {ω | i ≤ P.cycleLen 0 ω} ≠ 0) :
    ∀ q ∈ omegaP d_under rbar, ∀ᵐ x ∂(μ.map (cycA P i)),
      lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤
        |((condDistrib (cycR P i) (cycA P i) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (cycR P i) (cycA P i) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ∧
      |((condDistrib (cycR P i) (cycA P i) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (cycR P i) (cycA P i) μ[|{ω | i ≤ P.cycleLen 0 ω}] x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| := by
  let S : Set Ω := {ω | i ≤ P.cycleLen 0 ω}
  have hS : MeasurableSet S := measurableSet_le measurable_const (P.measurable_cycleLen 0)
  have hnull : μ[|S] Sᶜ = 0 := by
    rw [cond_apply hS, show S ∩ Sᶜ = ∅ by ext; simp, measure_empty, mul_zero]
  have hsub : {ω | cycR P i ω ≠ (P.cycleVal 0 ω (i - 1)).2} ⊆ Sᶜ := fun ω hω hle ↦
    hω (by simp [cycR, show i ≤ P.cycleLen 0 ω from hle])
  rw [condDistrib_congr_left (measure_mono_null hsub hnull)]; exact hOLP.hdens i hi hSi

theorem pStar_sum_lt
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    ∑ i : Fin m, pStar i < rbar / d_under := by
  have hτ_le := ae_of_all μ (P.cycleLen_le 0)
  have hτ_pos := hOLP.cycleLen0_integral_pos
  have hinv_nn : 0 ≤ 1 / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ := by positivity
  have h0 : cycleDualObj d (cycA P) (cycR P) (P.cycleLen 0) μ 0 ≤ rbar := by
    have hpt : (fun ω ↦ ∑ i ∈ Finset.Icc 1 (P.cycleLen 0 ω),
        olpH d 0 (cycA P i ω) (cycR P i ω)) ≤ᵐ[μ] fun ω ↦ rbar * (P.cycleLen 0 ω : ℝ) := by
      filter_upwards [hOLP.hr_bdd] with ω hω
      rw [show rbar * (P.cycleLen 0 ω : ℝ) = ∑ _ ∈ Finset.Icc 1 (P.cycleLen 0 ω), rbar by
        simp [nsmul_eq_mul, mul_comm]]
      exact Finset.sum_le_sum fun i hi ↦ by
        have him := Finset.mem_Icc.mp hi
        simpa [olpH_def, cycR, him.2] using
          ⟨(le_abs_self _).trans (hω (i - 1) (by omega)), hOLP.hrbar_pos.le⟩
    have hm := (integral_mono_ae (integrable_cycleSum T (P.measurable_cycleLen 0).aemeasurable hτ_le
      _ fun i hi ↦ integrable_olpH d 0 (hOLP.integrable_cycA i)
        (hOLP.integrable_cycR (Finset.mem_Icc.mp hi).1))
      ((integrable_tau_of_le T (P.measurable_cycleLen 0) hτ_le).const_mul rbar) hpt).trans_eq
      (integral_const_mul rbar _)
    rw [cycleDualObj_def]
    calc _ ≤ (1 / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * (rbar * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) :=
          mul_le_mul_of_nonneg_left hm hinv_nn
      _ = rbar := by field_simp [hτ_pos.ne']
  have hinner : ⟪d, pStar⟫_ℝ ≤ cycleDualObj d (cycA P) (cycR P) (P.cycleLen 0) μ pStar := by
    have hpt (ω) : ⟪d, pStar⟫_ℝ * (P.cycleLen 0 ω : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 (P.cycleLen 0 ω), olpH d pStar (cycA P i ω) (cycR P i ω) := by
      rw [show ⟪d, pStar⟫_ℝ * (P.cycleLen 0 ω : ℝ) = ∑ _ ∈ Finset.Icc 1 (P.cycleLen 0 ω),
        ⟪d, pStar⟫_ℝ by simp [nsmul_eq_mul, mul_comm]]
      exact Finset.sum_le_sum fun _ _ ↦ by
        rw [olpH_def]; exact le_add_of_nonneg_right (le_max_right _ _)
    have hm := (integral_mono ((integrable_tau_of_le T (P.measurable_cycleLen 0) hτ_le).const_mul _)
      (integrable_cycleSum T (P.measurable_cycleLen 0).aemeasurable hτ_le _ fun i hi ↦
        integrable_olpH d pStar (hOLP.integrable_cycA i)
          (hOLP.integrable_cycR (Finset.mem_Icc.mp hi).1)) hpt).trans_eq' (integral_const_mul _ _)
    rw [cycleDualObj_def]
    calc ⟪d, pStar⟫_ℝ = (1 / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) *
          (⟪d, pStar⟫_ℝ * ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) := by field_simp [hτ_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hinv_nn
  have hp_min0 := hOLP.hpStar_min 0 fun _ ↦ le_rfl
  rw [← cycleDualObj_cycR_eq, ← cycleDualObj_cycR_eq] at hp_min0
  exact sum_lt_div_of_inner_le hOLP.hpStar_nn (fun i ↦ (hOLP.hd_bounds i).1)
    hOLP.hd_under_pos hOLP.hrbar_pos (hinner.trans (hp_min0.trans h0))

theorem pStar_mem_omegaP
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    pStar ∈ omegaP d_under rbar := mem_omegaP_iff.mpr ⟨hOLP.hpStar_nn, hOLP.pStar_sum_lt.le⟩

theorem prop_Q2_sandwich_of_isRegen
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ omegaP d_under rbar) :
    (lamDens * lamMin / 2) * ‖p - pStar‖ ^ 2 ≤
        cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
            (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ p -
          cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
            (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar -
          ⟪cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
            (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar, p - pStar⟫_ℝ ∧
      cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
          (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ p -
        cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
          (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar -
        ⟪cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
          (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar, p - pStar⟫_ℝ ≤
        (muDens * abar ^ 2 / 2) * ‖p - pStar‖ ^ 2 := by
  have hsand := prop_Q2_quadratic_sandwich d (cycA P) (cycR P) (P.cycleLen 0) T
    (P.measurable_cycleLen 0) (ae_of_all μ (P.cycleLen_le 0)) hOLP.cycleLen0_integral_pos
    (fun i _ ↦ hOLP.integrable_cycA i) (fun i hi ↦ hOLP.integrable_cycR (Finset.mem_Icc.mp hi).1)
    (fun i _ ↦ hOLP.cycA_indep_cycleLen i) hOLP.hlamDens_pos.le hOLP.hmuDens_pos.le
    (fun i _ ↦ hOLP.fst_cycle0_ae_bdd (i - 1))
    (fun i _ ↦ (hOLP.outerProd_cycA_integral_eq i).symm ▸ hOLP.hM_lambdaMin)
    hp hOLP.pStar_mem_omegaP (fun i hi hSi ↦ hOLP.hdens_cycR hi hSi)
  rwa [cycleDualObj_cycR_eq, cycleDualObj_cycR_eq, cycleDualSubgrad_cycR_eq] at hsand

theorem norm_pStar_le
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    ‖pStar‖ ≤ rbar / d_under := by
  refine le_of_sq_le_sq ?_ (div_nonneg hOLP.hrbar_pos.le hOLP.hd_under_pos.le)
  rw [EuclideanSpace.real_norm_sq_eq]
  exact (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hOLP.hpStar_nn i).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ hOLP.hpStar_nn i) hOLP.pStar_sum_lt.le 2)

theorem subgrad_nonneg
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    ∀ i : Fin m, 0 ≤ cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar i := by
  have hq2 := prop_Q2_unique_opt d (cycA P) (cycR P) (P.cycleLen 0) T (P.measurable_cycleLen 0)
    (ae_of_all μ (P.cycleLen_le 0)) hOLP.cycleLen0_integral_pos
    (fun i _ ↦ hOLP.integrable_cycA i) (fun i hi ↦ hOLP.integrable_cycR (Finset.mem_Icc.mp hi).1)
    (fun i _ ↦ hOLP.cycA_indep_cycleLen i) hOLP.hd_under_pos (fun i ↦ (hOLP.hd_bounds i).1)
    hOLP.hrbar_pos (fun i hi ↦ hOLP.cycR_ae_bdd (Finset.mem_Icc.mp hi).1)
    (mul_pos hOLP.hlamDens_pos hOLP.hlamMin_pos) hOLP.hlamDens_pos.le
    (mul_pos hOLP.hmuDens_pos (sq_pos_of_pos hOLP.habar_pos)) hOLP.hmuDens_pos.le
    (fun i _ ↦ hOLP.fst_cycle0_ae_bdd (i - 1))
    (fun i _ ↦ (hOLP.outerProd_cycA_integral_eq i).symm ▸ hOLP.hM_lambdaMin) hOLP.hpStar_nn
    (fun p hp ↦ by rw [cycleDualObj_cycR_eq, cycleDualObj_cycR_eq]; exact hOLP.hpStar_min p hp)
    (fun i hi hSi ↦ hOLP.hdens_cycR hi hSi)
  simpa only [cycleDualSubgrad_cycR_eq] using hq2.1

theorem subgrad_comp
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    ∀ i : Fin m, pStar i * cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
      (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar i = 0 := fun i ↦ by
  by_cases hi : pStar i = 0
  · simp [hi]
  · simp [le_antisymm (not_lt.mp fun hpos ↦ hi ((hOLP.hstrict_comp i).mpr hpos))
      (hOLP.subgrad_nonneg i)]

private lemma integral_inner_sq_ge_lamMin
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (v : EuclideanSpace ℝ (Fin m)) :
    lamMin * ‖v‖ ^ 2 ≤ ∫ ω, ⟪(P.cycleVal 0 ω 0).1, v⟫_ℝ ^ 2 ∂μ := by
  have hint : Integrable (fun ω ↦ outerProd (P.cycleVal 0 ω 0).1) μ :=
    integrable_outerProd (measurable_cycA 1).aemeasurable (hOLP.fst_cycle0_ae_bdd 0)
  let Q : Matrix (Fin m) (Fin m) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ⟨⟨fun M ↦ M.mulVec v.ofLp ⬝ᵥ v.ofLp,
      fun _ _ ↦ by simp only [Matrix.add_mulVec, add_dotProduct]⟩,
      fun _ _ ↦ by simp only [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul, RingHom.id_apply]⟩
  have hQ_eq : Q (∫ ω, outerProd (P.cycleVal 0 ω 0).1 ∂μ) =
      ∫ ω, ⟪(P.cycleVal 0 ω 0).1, v⟫_ℝ ^ 2 ∂μ := by
    rw [← Q.integral_comp_comm hint]
    exact integral_congr_ae (ae_of_all μ fun ω ↦ outerProd_mulVec_dotProduct _ _)
  exact ((mul_le_mul_of_nonneg_right hOLP.hM_lambdaMin (sq_nonneg _)).trans
    (lambdaMin_le_quadForm (integral_outerProd_isSymm hint) v)).trans_eq hQ_eq

theorem lamMin_le_abar_sq
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hm : 1 ≤ m) : lamMin ≤ abar ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hle : ∀ᵐ ω ∂μ, ⟪(P.cycleVal 0 ω 0).1, e₀⟫_ℝ ^ 2 ≤ abar ^ 2 :=
    (hOLP.fst_cycle0_ae_bdd 0).mono fun ω hω ↦ by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_real_inner_le_norm _ _).trans (by rw [he0_norm, mul_one]; exact hω)) 2
  have hint_sq : Integrable (fun ω ↦ ⟪(P.cycleVal 0 ω 0).1, e₀⟫_ℝ ^ 2) μ :=
    Integrable.of_bound
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).pow 2 |>.measurable.comp
        (measurable_cycA 1)).aestronglyMeasurable (abar ^ 2)
      (hle.mono fun _ h ↦ by rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have hquad := hOLP.integral_inner_sq_ge_lamMin e₀
  rw [he0_norm, one_pow, mul_one] at hquad
  exact hquad.trans ((integral_mono_ae hint_sq (integrable_const _) hle).trans_eq (by simp))

theorem lamDens_le_muDens
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (hm : 1 ≤ m) : lamDens ≤ muDens := by
  let i₀ : Fin m := ⟨0, hm⟩
  let δ : ℝ := (rbar / d_under - ∑ i, pStar i) / 2
  have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hOLP.pStar_sum_lt)
  let q : EuclideanSpace ℝ (Fin m) := pStar + δ • EuclideanSpace.single i₀ 1
  have hq_mem : q ∈ omegaP d_under rbar := mem_omegaP_iff.mpr ⟨fun j ↦ by
    simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    split_ifs <;> linarith [hOLP.hpStar_nn j], by
    simp only [q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_one]
    dsimp only [δ]; linarith [hOLP.pStar_sum_lt]⟩
  have hS1 : {ω : Ω | 1 ≤ P.cycleLen 0 ω} = Set.univ :=
    Set.eq_univ_iff_forall.mpr (P.cycleLen_pos 0)
  have hdens1 := hOLP.hdens 1 (Finset.mem_Icc.mpr ⟨le_rfl, hOLP.T_pos⟩)
    (by rw [hS1, measure_univ]; exact one_ne_zero) q hq_mem
  have hnot0 : ¬ ∀ᵐ x ∂(μ.map fun ω ↦ (P.cycleVal 0 ω 0).1), ⟪x, q - pStar⟫_ℝ = 0 := by
    intro h0
    have hae0 : ∀ᵐ ω ∂μ, ⟪(P.cycleVal 0 ω 0).1, q - pStar⟫_ℝ = 0 :=
      (ae_map_iff (measurable_cycA 1).aemeasurable (isClosed_eq (continuous_inner.comp
        (continuous_id.prodMk continuous_const)) continuous_const).measurableSet).mp h0
    have hint0 : ∫ ω, ⟪(P.cycleVal 0 ω 0).1, q - pStar⟫_ℝ ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae (hae0.mono fun ω h ↦ by dsimp only; rw [h, zero_pow two_ne_zero]; rfl)
    have hnorm_pos : 0 < ‖q - pStar‖ := by
      rw [show q - pStar = δ • EuclideanSpace.single i₀ (1 : ℝ) by dsimp [q]; module,
        norm_smul, Real.norm_of_nonneg hδ_pos.le, PiLp.norm_single, norm_one, mul_one]
      exact hδ_pos
    linarith [hOLP.integral_inner_sq_ge_lamMin (q - pStar),
      mul_pos hOLP.hlamMin_pos (sq_pos_of_pos hnorm_pos)]
  have hex : ∃ x, ⟪x, q - pStar⟫_ℝ ≠ 0 ∧
      lamDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| ≤ muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| := by
    by_contra! hc; apply hnot0
    filter_upwards [hdens1] with x hx
    by_contra hne; exact absurd (hx.1.trans hx.2) (not_le_of_gt (hc x hne))
  obtain ⟨x, hne, hle⟩ := hex
  exact le_of_mul_le_mul_right hle (by rw [← inner_sub_right]; exact abs_pos.mpr hne)

theorem value_ae_bounded
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖(P.value t ω).1‖ ≤ abar ∧ |(P.value t ω).2| ≤ rbar := by
  have hk_mem (k : ℕ) : ∀ᵐ ω ∂μ,
      ∀ s < P.cycleLen k ω, ‖(P.cycleVal k ω s).1‖ ≤ abar ∧ |(P.cycleVal k ω s).2| ≤ rbar := by
    have hset : MeasurableSet {p : ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) |
        ∀ s < p.1, ‖(p.2 s).1‖ ≤ abar ∧ |(p.2 s).2| ≤ rbar} := by
      rw [show {p : ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) |
          ∀ s < p.1, ‖(p.2 s).1‖ ≤ abar ∧ |(p.2 s).2| ≤ rbar} =
          ⋂ s : ℕ, ({p : ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ) | p.1 ≤ s} ∪
            ({p | ‖(p.2 s).1‖ ≤ abar} ∩ {p | |(p.2 s).2| ≤ rbar})) from by
        ext p; simp [imp_iff_not_or, not_lt]]
      exact MeasurableSet.iInter fun s ↦ (measurableSet_le measurable_fst measurable_const).union
        ((measurableSet_le (continuous_norm.measurable.comp
          (measurable_fst.comp ((measurable_pi_apply s).comp measurable_snd)))
          measurable_const).inter
          (measurableSet_le (continuous_abs.measurable.comp
            (measurable_snd.comp ((measurable_pi_apply s).comp measurable_snd)))
            measurable_const))
    exact ((P.identDistrib_cycle k).symm.ae_snd hset (hOLP.ha_bdd.and hOLP.hr_bdd |>.mono
      fun _ ⟨ha, hr⟩ s hs ↦ ⟨ha s hs, hr s hs⟩)).mono fun _ hω ↦ hω
  filter_upwards [(ae_ball_iff (Finset.countable_toSet (Finset.range (t + 1)))).mpr
    fun k _ ↦ hk_mem k] with ω hω
  have hrc := P.renewalCount_le t ω
  have hbd := P.arrivalTime_renewalCount_succ_bounds t ω
  rw [P.arrivalTime_succ] at hbd; rw [P.value_def]
  exact hω (P.renewalCount t ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hrc))
    (t - P.arrivalTime (P.renewalCount t ω) ω) (by omega)

theorem value_fst_iid
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) :
    iIndepFun (fun t : ℕ ↦ fun ω ↦ (P.value t ω).1) μ ∧
      (∀ t : ℕ, IdentDistrib (fun ω ↦ (P.value t ω).1)
        (fun ω ↦ (P.cycleVal 0 ω 0).1) μ μ) :=
  let h := P.fst_iid_and_indep_cycleLen hOLP.hfst_iIndep hOLP.hfst_ident hOLP.hfst_indep_len
  ⟨h.1, h.2.1⟩

theorem cycleDualObj_sub_eq_propQ1
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (p : EuclideanSpace ℝ (Fin m)) :
    cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
        (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ p -
      cycleDualObj d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
        (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar =
      ⟪cycleDualSubgrad d (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).1)
        (fun i ω ↦ (P.cycleVal 0 ω (i - 1)).2) (P.cycleLen 0) μ pStar, p - pStar⟫_ℝ +
        (1 / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) * ∫ ω, ∑ i ∈ Finset.Icc 1 (P.cycleLen 0 ω),
          secondOrderKernel (P.cycleVal 0 ω (i - 1)).1 p pStar (P.cycleVal 0 ω (i - 1)).2 ∂μ := by
  have hq1 := prop_Q1_cycle_decomp d p pStar (cycA P) (cycR P) (P.cycleLen 0) T
    (P.measurable_cycleLen 0).aemeasurable (ae_of_all μ (P.cycleLen_le 0))
    (fun i _ ↦ hOLP.integrable_cycA i) (fun i hi ↦ hOLP.integrable_cycR (Finset.mem_Icc.mp hi).1)
  rw [cycleDualObj_cycR_eq, cycleDualObj_cycR_eq, cycleDualSubgrad_cycR_eq] at hq1
  rw [hq1]; congr 2
  exact integral_congr_ae (ae_of_all μ fun ω ↦ Finset.sum_congr rfl fun i hi ↦ by
    simp [cycA, cycR, (Finset.mem_Icc.mp hi).2])

theorem cycleDualSubgrad_apply_eq_cycleMean
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (p : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    cycleDualSubgrad d (fun j ω ↦ (P.cycleVal 0 ω (j - 1)).1)
        (fun j ω ↦ (P.cycleVal 0 ω (j - 1)).2) (P.cycleLen 0) μ p i =
      P.cycleMean (fun x ↦ olpSubgrad d p x.1 x.2 i) := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := (innerSL ℝ).flip (EuclideanSpace.single i 1)
  have hL (v : EuclideanSpace ℝ (Fin m)) : L v = v i := by
    change ⟪v, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = v i
    rw [PiLp.inner_apply]; simp [PiLp.single_apply]
  have hsg_int : Integrable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (P.cycleLen 0 ω),
      olpSubgrad d p (cycA P j ω) (cycR P j ω)) μ :=
    integrable_cycleSum T (P.measurable_cycleLen 0).aemeasurable (ae_of_all μ (P.cycleLen_le 0))
      _ fun j _ ↦ by
      have hind_m : Measurable (fun ω ↦ if ⟪cycA P j ω, p⟫_ℝ < cycR P j ω then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt ((continuous_inner.comp (continuous_id.prodMk
          continuous_const)).measurable.comp (measurable_cycA j)) (measurable_cycR j))
          measurable_const measurable_const
      refine Integrable.mono' ((integrable_const ‖d‖).add (hOLP.integrable_cycA j).norm)
        ((measurable_const.sub (hind_m.smul (measurable_cycA j))).aestronglyMeasurable.congr
          (ae_of_all μ fun _ ↦ (olpSubgrad_eq_sub_smul _ _ _ _).symm)) (ae_of_all μ fun ω ↦ ?_)
      rw [olpSubgrad_eq_sub_smul]; refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs]; split_ifs <;> simp
  rw [← cycleDualSubgrad_cycR_eq, cycleDualSubgrad_def, PiLp.smul_apply, smul_eq_mul, ← hL,
    ← L.integral_comp_comm hsg_int, P.cycleMean_def, one_div_mul_eq_div]
  congr 1; refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only; rw [map_sum, ← sum_Icc_cyc_eq_cycleSum]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hL]; simp [cycA, cycR, (Finset.mem_Icc.mp hj).2]

theorem secondOrderKernel_cycleMean_ge
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ omegaP d_under rbar) :
    (lamDens * lamMin / 2) * ‖p - pStar‖ ^ 2 ≤
      P.cycleMean (fun x ↦ secondOrderKernel x.1 p pStar x.2) := by
  have hq1 := hOLP.cycleDualObj_sub_eq_propQ1 p
  have hq2 := (hOLP.prop_Q2_sandwich_of_isRegen hp).1
  have hdiv : P.cycleMean (fun x ↦ secondOrderKernel x.1 p pStar x.2) =
      (1 / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) *
        ∫ ω, ∑ i ∈ Finset.Icc 1 (P.cycleLen 0 ω),
          secondOrderKernel (P.cycleVal 0 ω (i - 1)).1 p pStar (P.cycleVal 0 ω (i - 1)).2 ∂μ := by
    rw [P.cycleMean_def, one_div_mul_eq_div]
    congr 1; exact integral_congr_ae (ae_of_all μ fun ω ↦
      (sum_Icc_cyc_eq_cycleSum (fun x ↦ secondOrderKernel x.1 p pStar x.2) ω).symm)
  rw [hdiv]; linarith

theorem cellOsc_cycleMean_le
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK_ne : K.Nonempty) (hK_cpt : IsCompact K)
    (hK_sub : K ⊆ omegaP d_under rbar) {p_rep : EuclideanSpace ℝ (Fin m)} (hp_rep : p_rep ∈ K)
    {ρ : ℝ} (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) :
    P.cycleMean (fun x ↦ cellOsc K p_rep pStar x.1 x.2) ≤
      muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ := by
  have hc := cellOsc_cycle_upper (cycA P) (cycR P) (P.cycleLen 0) T (P.measurable_cycleLen 0)
    (ae_of_all μ (P.cycleLen_le 0)) hOLP.cycleLen0_integral_pos
    (fun i _ ↦ (measurable_cycA i).aemeasurable) (fun i _ ↦ (measurable_cycR i).aemeasurable)
    (fun i _ ↦ hOLP.cycA_indep_cycleLen i) hK_ne hK_cpt hK_sub hp_rep hρ hOLP.hmuDens_pos.le
    (fun i _ ↦ hOLP.fst_cycle0_ae_bdd (i - 1))
    (fun i hi hSi q hq ↦ (hOLP.hdens_cycR hi hSi q hq).mono fun _ h ↦ h.2)
  have hdiv : P.cycleMean (fun x ↦ cellOsc K p_rep pStar x.1 x.2) =
      (1 / ∫ ω, (P.cycleLen 0 ω : ℝ) ∂μ) *
        ∫ ω, ∑ i ∈ Finset.Icc 1 (P.cycleLen 0 ω),
          cellOsc K p_rep pStar (cycA P i ω) (cycR P i ω) ∂μ := by
    rw [P.cycleMean_def, one_div_mul_eq_div]
    congr 1; refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    rw [← sum_Icc_cyc_eq_cycleSum (fun x ↦ cellOsc K p_rep pStar x.1 x.2) ω]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [cycA, cycR, (Finset.mem_Icc.mp hi).2]
  rwa [hdiv]

end DerivedAPI

end IsRegenerativeOLP

/-! ### 2. Proposition Q3: First-Order Subgradient Concentration -/

section PropQ3

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m T : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
  {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}

private lemma measurable_olpSubgrad_coord (d pStar : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    Measurable (fun x : EuclideanSpace ℝ (Fin m) × ℝ ↦ olpSubgrad d pStar x.1 x.2 i) := by
  simp only [olpSubgrad_apply]
  exact measurable_const.sub (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
    measurable_fst).mul (Measurable.ite (measurableSet_lt ((continuous_inner.comp
      (continuous_id.prodMk continuous_const)).measurable.comp measurable_fst) measurable_snd)
      measurable_const measurable_const))

private lemma olpSubgrad_coord_ae_mem_Icc
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (i : Fin m) :
    ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω,
      olpSubgrad d pStar (P.cycleVal 0 ω s).1 (P.cycleVal 0 ω s).2 i ∈
        Set.Icc (d i - abar) (d i + abar) :=
  hOLP.ha_bdd.mono fun ω hω s hs ↦ by
    have hxi : |(P.cycleVal 0 ω s).1 i| ≤ abar := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (P.cycleVal 0 ω s).1 i).trans (hω s hs)
    rw [olpSubgrad_apply, Set.mem_Icc]
    split_ifs <;> constructor <;> linarith [(abs_le.mp hxi).1, (abs_le.mp hxi).2, hOLP.habar_pos.le]

private lemma norm_ge_subset_iUnion_coord {v : EuclideanSpace ℝ (Fin m)} {ε : ℝ} (hm : 1 ≤ m)
    (hv : ε ≤ ‖v‖) : ∃ i : Fin m, ε / Real.sqrt m ≤ |v i| := by
  by_contra! hlt
  have hε : 0 ≤ ε / Real.sqrt m := ((abs_nonneg (v ⟨0, hm⟩)).trans_lt (hlt ⟨0, hm⟩)).le
  have hlt_sq : ‖v‖ ^ 2 < (ε / Real.sqrt m) ^ 2 * (m : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset (Fin m))) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      fun i _ ↦ (sq_abs (v i)).symm.trans_lt (pow_lt_pow_left₀ (hlt i) (abs_nonneg _) (by norm_num))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsq : (ε / Real.sqrt m) ^ 2 * (m : ℝ) = ε ^ 2 := by
    rw [div_pow, Real.sq_sqrt hm_pos.le]; field_simp [hm_pos.ne']
  have hε0 : 0 ≤ ε :=
    (mul_nonneg hε (Real.sqrt_nonneg m)).trans_eq (div_mul_cancel₀ ε (Real.sqrt_pos.mpr hm_pos).ne')
  nlinarith [sq_le_sq' (by linarith [norm_nonneg v]) hv]

private lemma subgrad_coord_diff_eq (n : ℕ) (hn : 1 ≤ n)
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    (i : Fin m) (ω : Ω) :
    ((1 / (n : ℝ)) • ∑ t ∈ Finset.range n, olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 -
        cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
          (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar) i =
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
        (olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 i -
          P.cycleMean (fun x ↦ olpSubgrad d pStar x.1 x.2 i)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
    hOLP.cycleDualSubgrad_apply_eq_cycleMean pStar i, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_sub]
  congr 1; field_simp [hn0]

private lemma subgrad_norm_tail_le
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ε B : ℝ}
    (hcoord : ∀ i : Fin m, μ.real {ω | ε / Real.sqrt m ≤ |(1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
      (olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 i -
        P.cycleMean (fun x ↦ olpSubgrad d pStar x.1 x.2 i))|} ≤ B) :
    μ.real {ω | ε ≤ ‖(1 / (n : ℝ)) • ∑ t ∈ Finset.range n,
        olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 -
        cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
          (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar‖} ≤
      (m : ℝ) * B := by
  have hsub : {ω | ε ≤ ‖(1 / (n : ℝ)) • ∑ t ∈ Finset.range n,
        olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 -
        cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
          (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar‖} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), {ω | ε / Real.sqrt m ≤
        |(1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          (olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 i -
            P.cycleMean (fun x ↦ olpSubgrad d pStar x.1 x.2 i))|} := by
    intro ω hω; obtain ⟨i, hi⟩ := norm_ge_subset_iUnion_coord hm hω
    rw [subgrad_coord_diff_eq n hn hOLP i ω] at hi
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
  calc μ.real {ω | ε ≤ _} ≤ μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), _) :=
        measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), _ := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (m : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **Repaired Proposition Q3 (unconditional sub-Gaussian first-order concentration)**:
for `1 ≤ m`, `1 ≤ n`, and `ε > 0`,
`ℙ(‖(1/n) ∑_{t<n} φ(p*, u_t) - ∇f(p*)‖₂ ≥ ε) ≤ 2 m e² exp(-n ε² / (4 m ā² T²))`. -/
theorem prop_Q3_subgrad_conc
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ ‖(1 / (n : ℝ)) • ∑ t ∈ Finset.range n,
        olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 -
        cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
          (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar‖} ≤
      2 * (m : ℝ) * Real.exp 2 *
        Real.exp (-(n : ℝ) * ε ^ 2 / (4 * (m : ℝ) * abar ^ 2 * (T : ℝ) ^ 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine (subgrad_norm_tail_le (B := 2 * Real.exp 2 *
      Real.exp (-(n : ℝ) * ε ^ 2 / (4 * (m : ℝ) * abar ^ 2 * (T : ℝ) ^ 2)))
    hOLP hm hn fun i ↦ ?_).trans_eq (by ring)
  refine (P.regen_hoeffding_discrete_uncond (measurable_olpSubgrad_coord d pStar i)
    (olpSubgrad_coord_ae_mem_Icc hOLP i) hn (div_pos hε (Real.sqrt_pos.mpr hm_pos))
    (by linarith [hOLP.habar_pos])).trans_eq ?_
  congr 2; rw [show (d i + abar) - (d i - abar) = 2 * abar by ring, div_pow, Real.sq_sqrt hm_pos.le]
  field_simp [hm_pos.ne', hOLP.habar_pos.ne']; ring

/-- **Thresholded Proposition Q3**: sharp incomplete-cycle Hoeffding bound when
`2 * abar * √m * T < n * ε`. -/
theorem prop_Q3_subgrad_conc_threshold
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {ε : ℝ}
    (hthresh : 2 * abar * Real.sqrt m * (T : ℝ) < (n : ℝ) * ε) :
    μ.real {ω | ε ≤ ‖(1 / (n : ℝ)) • ∑ t ∈ Finset.range n,
        olpSubgrad d pStar (P.value t ω).1 (P.value t ω).2 -
        cycleDualSubgrad d (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).1)
          (fun j ω' ↦ (P.cycleVal 0 ω' (j - 1)).2) (P.cycleLen 0) μ pStar‖} ≤
      2 * (m : ℝ) * Real.exp (-2 * ((n : ℝ) * (ε / Real.sqrt m) - 2 * abar * (T : ℝ)) ^ 2 /
        ((n : ℝ) * (2 * abar) ^ 2 * (T : ℝ) ^ 2)) := by
  have hsm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  refine (subgrad_norm_tail_le (B := 2 * Real.exp (-2 * ((n : ℝ) * (ε / Real.sqrt m) -
      2 * abar * (T : ℝ)) ^ 2 / ((n : ℝ) * (2 * abar) ^ 2 * (T : ℝ) ^ 2)))
    hOLP hm hn fun i ↦ ?_).trans_eq (by ring)
  have hth_i : (d i + abar - (d i - abar)) * (T : ℝ) < (n : ℝ) * (ε / Real.sqrt m) := by
    rw [show d i + abar - (d i - abar) = 2 * abar by ring, ← mul_div_assoc, lt_div_iff₀ hsm_pos]
    linarith [show 2 * abar * (T : ℝ) * Real.sqrt m = 2 * abar * Real.sqrt m * (T : ℝ) by ring]
  simpa only [show d i + abar - (d i - abar) = 2 * abar by ring] using
    P.regen_hoeffding_discrete (measurable_olpSubgrad_coord d pStar i)
      (olpSubgrad_coord_ae_mem_Icc hOLP i) hn hth_i

end PropQ3

/-! ### 3. Active Cells and Second-Order / Oscillation Concentration (Propositions L1353 & 4.10) -/

section SecondOrderAndOscillation

/-- Active cell obtained by intersecting a logarithmic-grid box with `omegaP d_under rbar`. -/
def activeBox {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) (d_under rbar : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  logGridBox pStar R q N idx ∩ omegaP d_under rbar

theorem activeBox_def {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) (d_under rbar : ℝ) :
    activeBox pStar R q N idx d_under rbar = logGridBox pStar R q N idx ∩ omegaP d_under rbar := by
  rfl

@[simp, grind =]
theorem mem_activeBox {m : ℕ} {p pStar : EuclideanSpace ℝ (Fin m)} {R q : ℝ} {N : ℕ}
    {idx : Fin m → Bool × Fin N} {d_under rbar : ℝ} :
    p ∈ activeBox pStar R q N idx d_under rbar ↔
      p ∈ logGridBox pStar R q N idx ∧ p ∈ omegaP d_under rbar := by
  rfl

theorem isCompact_activeBox {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) (d_under rbar : ℝ) :
    IsCompact (activeBox pStar R q N idx d_under rbar) := by
  rw [activeBox_def]
  exact (isCompact_logGridBox pStar R q N idx).inter_right (isCompact_omegaP d_under rbar).isClosed

theorem activeBox_subset_omegaP {m : ℕ} (pStar : EuclideanSpace ℝ (Fin m)) (R q : ℝ) (N : ℕ)
    (idx : Fin m → Bool × Fin N) (d_under rbar : ℝ) :
    activeBox pStar R q N idx d_under rbar ⊆ omegaP d_under rbar := by
  rw [activeBox_def]; exact Set.inter_subset_right

theorem norm_sub_le_two_logGridRadius_of_mem_activeBox {m : ℕ}
    {p p_rep pStar : EuclideanSpace ℝ (Fin m)} {R q : ℝ} {N : ℕ} {idx : Fin m → Bool × Fin N}
    {d_under rbar : ℝ} (hp : p ∈ activeBox pStar R q N idx d_under rbar)
    (hp_rep : p_rep ∈ activeBox pStar R q N idx d_under rbar) :
    ‖p - p_rep‖ ≤ 2 * logGridRadius R q N idx := by
  rw [mem_activeBox] at hp hp_rep
  have h1 := norm_sub_logGridCenter_le_radius hp.1
  have h2 := norm_sub_logGridCenter_le_radius hp_rep.1
  have htri : ‖p - p_rep‖ ≤
      ‖p - logGridCenter pStar R q N idx‖ + ‖p_rep - logGridCenter pStar R q N idx‖ := by
    rw [← norm_sub_rev (logGridCenter pStar R q N idx) p_rep]
    simpa [sub_add_sub_cancel] using
      norm_add_le (p - logGridCenter pStar R q N idx) (logGridCenter pStar R q N idx - p_rep)
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m T : ℕ} {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
  {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}

omit [IsProbabilityMeasure μ] in
private lemma cycleMean_sub_avg_eq {n : ℕ} (hn : 1 ≤ n)
    (g : EuclideanSpace ℝ (Fin m) × ℝ → ℝ) (ω : Ω) :
    (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g) =
      (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, g (P.value t ω) - P.cycleMean g := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
  congr 1; field_simp [hn0]

/-- **Repaired Proposition L1353**: pointwise lower-tail concentration for the sample
second-order kernel at any `p_rep ∈ omegaP d_under rbar` (strict `<` event). -/
theorem prop_L1353_secondOrder_conc
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hn : 1 ≤ n) {p_rep : EuclideanSpace ℝ (Fin m)} (hp_rep : p_rep ∈ omegaP d_under rbar)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
        secondOrderKernel (P.value t ω).1 p_rep pStar (P.value t ω).2 <
        (lamDens * lamMin / 4) * ‖pStar - p_rep‖ ^ 2 - ε * abar * ‖pStar - p_rep‖} ≤
      Real.exp 2 * Real.exp (-(n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) := by
  by_cases hrep : p_rep = pStar
  · have hemp : {ω : Ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
        secondOrderKernel (P.value t ω).1 p_rep pStar (P.value t ω).2 <
        (lamDens * lamMin / 4) * ‖pStar - p_rep‖ ^ 2 - ε * abar * ‖pStar - p_rep‖} = ∅ := by
      ext ω; simp [hrep, secondOrderIntegral_def]
    rw [hemp, measureReal_empty]; positivity
  · have hnorm_pos : 0 < ‖pStar - p_rep‖ := norm_sub_pos_iff.mpr (Ne.symm hrep)
    let g : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun x ↦ secondOrderKernel x.1 p_rep pStar x.2
    have hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω,
        g (P.cycleVal 0 ω s) ∈ Set.Icc 0 (abar * ‖pStar - p_rep‖) :=
      hOLP.ha_bdd.mono fun ω hω s hs ↦ ⟨secondOrderKernel_nonneg _ _ _ _, by
        refine (secondOrderKernel_le_abs_inner_sub _ _ _ _).trans ?_
        rw [← inner_sub_right, norm_sub_rev pStar p_rep]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hω s hs) (norm_nonneg _))⟩
    have hmean : (lamDens * lamMin / 2) * ‖pStar - p_rep‖ ^ 2 ≤ P.cycleMean g := by
      rw [norm_sub_rev]; exact hOLP.secondOrderKernel_cycleMean_ge hp_rep
    have hsub : {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, g (P.value t ω) <
          (lamDens * lamMin / 4) * ‖pStar - p_rep‖ ^ 2 - ε * abar * ‖pStar - p_rep‖} ⊆
        {ω | (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g) ≤
          -(ε * abar * ‖pStar - p_rep‖)} := fun ω hω ↦ by
      have havg := cycleMean_sub_avg_eq (P := P) hn g ω
      have hquad_nn : 0 ≤ (lamDens * lamMin / 4) * ‖pStar - p_rep‖ ^ 2 :=
        mul_nonneg (div_nonneg (mul_pos hOLP.hlamDens_pos hOLP.hlamMin_pos).le (by norm_num))
          (sq_nonneg _)
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hb := P.regen_hoeffding_discrete_uncond_le (measurable_secondOrderKernel p_rep pStar)
      hg_mem hn (mul_pos (mul_pos hε hOLP.habar_pos) hnorm_pos) (mul_pos hOLP.habar_pos hnorm_pos)
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans (hb.trans_eq ?_)
    congr 2; rw [sub_zero]; field_simp [hOLP.habar_pos.ne', hnorm_pos.ne']

/-- **Repaired Proposition 4.10**: upper-tail concentration for cell oscillation `cellOsc` on any
nonempty compact cell `K ⊆ omegaP d_under rbar` (strict `<` event). -/
theorem prop_410_cellOsc_conc
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens)
    {n : ℕ} (hn : 1 ≤ n) {K : Set (EuclideanSpace ℝ (Fin m))} (hK_ne : K.Nonempty)
    (hK_cpt : IsCompact K) (hK_sub : K ⊆ omegaP d_under rbar)
    {p_rep : EuclideanSpace ℝ (Fin m)} (hp_rep : p_rep ∈ K)
    {ρ : ℝ} (hρ : ∀ q ∈ K, ‖q - p_rep‖ ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ + 2 * ε * abar * ρ <
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          cellOsc K p_rep pStar (P.value t ω).1 (P.value t ω).2} ≤
      Real.exp 2 * Real.exp (-4 * (n : ℝ) * ε ^ 2 / (T : ℝ) ^ 2) := by
  rcases eq_or_lt_of_le ((norm_nonneg (p_rep - p_rep)).trans (hρ p_rep hp_rep)) with hρ0 | hρ_pos
  · have hemp : {ω : Ω | muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ + 2 * ε * abar * ρ <
        (1 / (n : ℝ)) * ∑ t ∈ Finset.range n,
          cellOsc K p_rep pStar (P.value t ω).1 (P.value t ω).2} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, ← hρ0,
        mul_zero, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (Nat.cast_nonneg n))
        (Finset.sum_nonpos fun t _ ↦ by
          simpa only [← hρ0, mul_zero] using cellOsc_le (a := (P.value t ω).1) hp_rep hρ le_rfl)
    rw [hemp, measureReal_empty]; positivity
  · let g : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun x ↦ cellOsc K p_rep pStar x.1 x.2
    have hg_mem : ∀ᵐ ω ∂μ, ∀ s < P.cycleLen 0 ω, g (P.cycleVal 0 ω s) ∈ Set.Icc 0 (abar * ρ) :=
      hOLP.ha_bdd.mono fun ω hω s hs ↦ ⟨cellOsc_nonneg hp_rep hρ, cellOsc_le hp_rep hρ (hω s hs)⟩
    have hmean := hOLP.cellOsc_cycleMean_le hK_ne hK_cpt hK_sub hp_rep hρ
    have hsub : {ω | muDens * abar ^ 2 * ‖p_rep - pStar‖ * ρ + 2 * ε * abar * ρ <
          (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, g (P.value t ω)} ⊆
        {ω | 2 * ε * abar * ρ ≤
          (1 / (n : ℝ)) * ∑ t ∈ Finset.range n, (g (P.value t ω) - P.cycleMean g)} := fun ω hω ↦ by
      have havg := cycleMean_sub_avg_eq (P := P) hn g ω
      simp only [Set.mem_ofPred_eq] at hω ⊢; linarith
    have hb := P.regen_hoeffding_discrete_uncond_ge (measurable_cellOsc hK_ne hK_cpt p_rep pStar)
      hg_mem hn (mul_pos (mul_pos (mul_pos two_pos hε) hOLP.habar_pos) hρ_pos)
      (mul_pos hOLP.habar_pos hρ_pos)
    refine (measureReal_mono hsub (measure_ne_top μ _)).trans (hb.trans_eq ?_)
    congr 2; rw [sub_zero]; field_simp [hOLP.habar_pos.ne', hρ_pos.ne']; ring

end SecondOrderAndOscillation

end Papers.arxiv_2209_08657

end
end
