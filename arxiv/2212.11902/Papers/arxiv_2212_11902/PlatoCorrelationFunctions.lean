module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Di Persio, Yuri Kondratiev, Viktorya
   Vardanyan, "Classical gases with singular densities", arXiv:2212.11902 (v3),
   https://arxiv.org/abs/2212.11902. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11902.PlatoMinlos
public import Papers.arxiv_2212_11902.PlatoCorrelation
public import Papers.arxiv_2212_11902.PoissonMeasures

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Order.Disjointed
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Local Projections, Correlation Functions, and Bogoliubov Functional on `Π_0`

This module formalizes Section 3.3 of *Classical gases with singular densities*
(`arXiv:2212.11902v3`), establishing local absolute continuity with respect to the Poisson measure,
Radon–Nikodym correlation functions on `Π_0(ℝ^d_0 × ℝ^d)`, symmetric `n`-point correlation
functions, the Poisson correlation-measure benchmark, and the Bogoliubov generating-functional
expansion, proved under standard Lean axioms.

## Main declarations

- `platoProjectionMeasure`, `IsLocallyACPi`: local window projections `μ^Λ = μ ∘ p_Λ⁻¹` and local
  absolute continuity `μ^Λ ≪ π_σ^Λ` (Definition 3.21).
- `lintegral_platoCorrMeasure_set_eq`, `platoCorrMeasure_absolutelyContinuous_lebesguePoisson`,
  `platoCorrelationFun`, `withDensity_platoCorrelationFun_eq_platoCorrMeasure`,
  `rnDeriv_platoCorrMeasure_ae_eq_lintegral`, `platoCorrelationFun_ae_eq_integral`:
  Radon–Nikodym density `k_μ = dρ_μ / dℒ_σ` and its integral representation on `Π_0(Λ)`
  (Proposition 3.22).
- `platoCorrMeasure_platoPoissonMeasure`, `platoCorrelationFun_platoPoissonMeasure_ae_eq_one`:
  Poisson correlation-measure benchmark `ρ_{π_σ} = ℒ_σ` and `k_{π_σ} = 1` `ℒ_σ`-a.e.
- `platoNPointCorrelationFun`, `platoNPointCorrelationFun_comp_perm`,
  `measurable_platoNPointCorrelationFun`: symmetric `n`-point correlation functions `k_μ^{(n)}`
  (Definition 3.23).
- `bogoliubovIntegrandPi`, `HasBogoliubovFunctionalPi`, `bogoliubovFunctionalPi`,
  `kTransformPi_lebesguePoissonExp_eq_bogoliubov`, `summable_bogoliubovFunctionalPi_series`,
  `bogoliubovFunctionalPi_eq_tsum`: Bogoliubov functional `L_μ^Π(φ)` and its generating-functional
  series expansion (Definition 3.24, Proposition 3.25).

## Source correspondence

- `main.tex` (`arXiv:2212.11902v3`, Section 3.3, lines 710–754):
  - Definition 3.21 (lines 713–715): `platoProjectionMeasure`, `IsLocallyACPi`.
  - Proposition 3.22 (`\label{density_on_pi}`, lines 717–722):
    `platoCorrMeasure_absolutelyContinuous_lebesguePoisson`, `platoCorrelationFun`,
    `rnDeriv_platoCorrMeasure_ae_eq_lintegral`, `platoCorrelationFun_ae_eq_integral`.
  - Definition 3.23 (`\label{def_corrfn_pi}`, lines 723–734): `platoNPointCorrelationFun`.
  - Definition 3.24 (lines 737–743): `bogoliubovIntegrandPi`, `HasBogoliubovFunctionalPi`,
    `bogoliubovFunctionalPi`.
  - Proposition 3.25 (`\label{prop_bogo_pi}`, lines 747–754):
    `summable_bogoliubovFunctionalPi_series`, `bogoliubovFunctionalPi_eq_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2212_11902

/-! ### Private compact exhaustion and helper lemmas -/

private def phaseCompactBall (d k : ℕ) : Set (PhaseSpace d) :=
  {v : PuncturedEuclidean d | ((k + 1 : ℝ)⁻¹) ≤ ‖v.val‖ ∧ ‖v.val‖ ≤ k + 1} ×ˢ
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) k

private lemma isCompact_phaseCompactBall (d k : ℕ) : IsCompact (phaseCompactBall d k) :=
  (PuncturedEuclidean.isCompact_annulus (by positivity)).prod (isCompact_closedBall 0 k)

private lemma measurableSet_phaseCompactBall (d k : ℕ) :
    MeasurableSet (phaseCompactBall d k) :=
  (isCompact_phaseCompactBall d k).isClosed.measurableSet

private lemma monotone_phaseCompactBall (d : ℕ) : Monotone (phaseCompactBall d) :=
  fun j k hjk ⟨_, _⟩ ⟨⟨hv1, hv2⟩, hx⟩ ↦
    ⟨⟨(inv_anti₀ (by positivity) (by gcongr)).trans hv1, hv2.trans (by gcongr)⟩,
      Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hjk) hx⟩

private lemma iUnion_phaseCompactBall (d : ℕ) : (⋃ k : ℕ, phaseCompactBall d k) = univ := by
  ext ⟨v, x⟩; simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt v.norm_pos
  obtain ⟨k₂, hk₂⟩ := exists_nat_ge ‖v.val‖
  obtain ⟨k₃, hk₃⟩ := exists_nat_ge ‖x‖
  let m := max k₁ (max k₂ k₃)
  have hk₁' : (k₁ : ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _)
  have hk₂' : (k₂ : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hk₃' : (k₃ : ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨m, ⟨(inv_anti₀ (Nat.cast_add_one_pos k₁) (by linarith)).trans
      (by simpa [one_div] using hk₁.le), hk₂.trans (by linarith)⟩,
    by simpa [Metric.mem_closedBall, dist_zero_right] using hk₃.trans hk₃'⟩

private lemma iUnion_platoSupportedIn_phaseCompactBall (d : ℕ) :
    (⋃ k : ℕ, platoSupportedIn d (phaseCompactBall d k)) = univ := by
  ext γ
  simp only [mem_iUnion, mem_univ, iff_true]
  choose f hf using fun p : γ.toFinset ↦ show ∃ k : ℕ, p.1 ∈ phaseCompactBall d k by
    simpa [← iUnion_phaseCompactBall d] using mem_univ p.1
  classical
  refine ⟨γ.toFinset.attach.sup f, mem_platoSupportedIn.mpr fun p hp ↦ ?_⟩
  have hp' := FinitePlatoSpace.mem_toFinset.mpr hp
  exact monotone_phaseCompactBall d (Finset.le_sup (Finset.mem_attach _ ⟨p, hp'⟩)) (hf ⟨p, hp'⟩)

private lemma plato_isPinpointed {d : ℕ} (γ : PlatoSpace d) ⦃p₁⦄ (h₁ : p₁ ∈ γ.pts) ⦃p₂⦄
    (h₂ : p₂ ∈ γ.pts) (hx : p₁.2 = p₂.2) : p₁.1 = p₂.1 :=
  isPinpointed_iff.mp γ.isPinpointed (PlatoSpace.pts_def γ ▸ h₁) (PlatoSpace.pts_def γ ▸ h₂) hx

/-! ### 1. Local projections and local absolute continuity (Definition 3.21) -/

section LocalProjections

/-- Local window projection `μ^Λ = μ ∘ p_Λ⁻¹` of a measure `μ` on `Π(ℝ^d_0 × ℝ^d)`. -/
def platoProjectionMeasure {d : ℕ} (μ : Measure (PlatoSpace d)) (Λ : Set (PhaseSpace d)) :
    Measure (PlatoSpace d) :=
  μ.map (PlatoSpace.window Λ)

/-- Defining equation for `platoProjectionMeasure`. -/
theorem platoProjectionMeasure_def {d : ℕ} (μ : Measure (PlatoSpace d))
    (Λ : Set (PhaseSpace d)) :
    platoProjectionMeasure μ Λ = μ.map (PlatoSpace.window Λ) :=
  (rfl)

/-- The local window projection of the Plato Poisson measure `π_σ` is `π_σ^Λ`. -/
@[simp]
theorem platoProjectionMeasure_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] (Λ : Set (PhaseSpace d)) :
    platoProjectionMeasure (platoPoissonMeasure lam m) Λ = platoWindowPoissonMeasure lam m Λ := by
  rw [platoProjectionMeasure_def, platoWindowPoissonMeasure_def]

/-- Every local window projection `μ^Λ` of a probability measure `μ` onto a Borel set `Λ` is a
probability measure. -/
theorem isProbabilityMeasure_platoProjectionMeasure {d : ℕ} (μ : Measure (PlatoSpace d))
    [IsProbabilityMeasure μ] {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    IsProbabilityMeasure (platoProjectionMeasure μ Λ) :=
  ⟨by rw [platoProjectionMeasure_def, Measure.map_apply (PlatoSpace.measurable_window hΛ)
        MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- The windowed Plato Poisson measure `π_σ^Λ` on a Borel set `Λ` is a probability measure. -/
theorem isProbabilityMeasure_platoWindowPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    IsProbabilityMeasure (platoWindowPoissonMeasure lam m Λ) :=
  have := isProbabilityMeasure_platoPoissonMeasure lam m hvel
  platoProjectionMeasure_platoPoissonMeasure lam m Λ ▸
    isProbabilityMeasure_platoProjectionMeasure _ hΛ

/-- Local absolute continuity `μ ≪_loc π_σ`: for every compact window `Λ ⊆ ℝ^d_0 × ℝ^d`,
`μ^Λ ≪ π_σ^Λ` (Definition 3.21). -/
def IsLocallyACPi {d : ℕ} (μ : Measure (PlatoSpace d))
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] : Prop :=
  ∀ Λ : Set (PhaseSpace d), IsCompact Λ →
    platoProjectionMeasure μ Λ ≪ platoWindowPoissonMeasure lam m Λ

/-- Characterization of `IsLocallyACPi`. -/
@[simp, grind =]
theorem isLocallyACPi_iff {d : ℕ} {μ : Measure (PlatoSpace d)}
    {lam : Measure (PuncturedEuclidean d)} {m : Measure (EuclideanSpace ℝ (Fin d))}
    [SigmaFinite lam] [SigmaFinite m] :
    IsLocallyACPi μ lam m ↔
      ∀ Λ : Set (PhaseSpace d), IsCompact Λ →
        platoProjectionMeasure μ Λ ≪ platoWindowPoissonMeasure lam m Λ :=
  Iff.rfl

/-- The Plato Poisson measure `π_σ` is locally absolutely continuous with respect to itself. -/
theorem isLocallyACPi_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] :
    IsLocallyACPi (platoPoissonMeasure lam m) lam m := by
  intro Λ _; rw [platoProjectionMeasure_platoPoissonMeasure]

/-- Local absolute continuity extends from compact windows to all relatively compact Borel
windows `Λ ∈ ℬ_c(ℝ^d_0 × ℝ^d)`. -/
theorem IsLocallyACPi.absolutelyContinuous_of_isCompact_closure {d : ℕ}
    {μ : Measure (PlatoSpace d)} {lam : Measure (PuncturedEuclidean d)}
    {m : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite lam] [SigmaFinite m]
    (hAC : IsLocallyACPi μ lam m) {Λ : Set (PhaseSpace d)}
    (hΛm : MeasurableSet Λ) (hΛc : IsCompact (closure Λ)) :
    platoProjectionMeasure μ Λ ≪ platoWindowPoissonMeasure lam m Λ := by
  have hcomp : PlatoSpace.window Λ = PlatoSpace.window Λ ∘ PlatoSpace.window (closure Λ) :=
    funext fun γ ↦ PlatoSpace.ext_pts (by
      ext p
      simp only [Function.comp_apply, PlatoSpace.pts_window, mem_inter_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, subset_closure h2⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩)
  have hm := PlatoSpace.measurable_window hΛm
  have hmc := PlatoSpace.measurable_window hΛc.isClosed.measurableSet
  rw [platoProjectionMeasure_def, platoWindowPoissonMeasure_def, hcomp,
    ← Measure.map_map hm hmc, ← Measure.map_map hm hmc,
    ← platoProjectionMeasure_def, ← platoWindowPoissonMeasure_def]
  exact (hAC (closure Λ) hΛc).map hm

end LocalProjections

/-! ### 2. Radon–Nikodym density, correlation function, and Poisson benchmark (Prop. 3.22) -/

section CorrelationFunctions

private lemma kTransformPiENN_indicator_eq_window {d : ℕ} {Λ : Set (PhaseSpace d)}
    {A : Set (FinitePlatoSpace d)} (hAsub : A ⊆ platoSupportedIn d Λ) (γ : PlatoSpace d) :
    kTransformPiENN (A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞)) γ =
      kTransformPiENN (A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞)) (γ.window Λ) := by
  rw [kTransformPiENN_def, kTransformPiENN_def]
  let S₁ : Set (FinSub γ) := {ξ | ξ.1 ∈ A}
  let S₂ : Set (FinSub (γ.window Λ)) := {ξ | ξ.1 ∈ A}
  let e : S₁ ≃ S₂ :=
    { toFun := fun ξ ↦ ⟨⟨ξ.1.1, (PlatoSpace.pts_window (γ := γ) (Λ := Λ)).symm ▸
        subset_inter ξ.1.2 (mem_platoSupportedIn.mp (hAsub ξ.2))⟩, ξ.2⟩
      invFun := fun ξ ↦ ⟨⟨ξ.1.1, ξ.1.2.trans
        (PlatoSpace.pts_window (γ := γ) (Λ := Λ) ▸ inter_subset_left)⟩, ξ.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hind (γ' : PlatoSpace d) :
      (fun ξ : FinSub γ' ↦ A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞) ξ.1) =
        {ξ : FinSub γ' | ξ.1 ∈ A}.indicator (fun _ ↦ 1) :=
    funext fun ξ ↦ by by_cases h : ξ.1 ∈ A <;> simp [h]
  rw [hind γ, hind (γ.window Λ), ← tsum_subtype {ξ : FinSub γ | ξ.1 ∈ A},
    ← tsum_subtype {ξ : FinSub (γ.window Λ) | ξ.1 ∈ A}]
  exact Equiv.tsum_eq e (fun _ ↦ 1)

private lemma kTransformPiENN_toPlato_eq_sum_powerset {d : ℕ}
    (F : FinitePlatoSpace d → ℝ≥0∞) (η : FinitePlatoSpace d) :
    kTransformPiENN F η.toPlato =
      ∑ s ∈ η.toFinset.powerset, F (η.window (s : Set (PhaseSpace d))) := by
  classical
  have hfin : Finite (FinSub η.toPlato) := by
    have hset : {ξ : FinSub η.toPlato | ξ.1.pts ⊆ η.pts} = univ :=
      eq_univ_iff_forall.mpr fun ξ ↦ (FinitePlatoSpace.pts_def η).symm ▸ ξ.2
    exact Set.finite_univ_iff.mp
      (hset ▸ finite_finSub_inter_of_isBounded η.toPlato (η.pts_def ▸ η.finite_pts).isBounded)
  let _ : Fintype (FinSub η.toPlato) := Fintype.ofFinite _
  rw [kTransformPiENN_def, tsum_fintype]
  refine Finset.sum_bij (fun ξ _ ↦ ξ.1.toFinset)
    (fun ξ _ ↦ Finset.mem_powerset.mpr fun p hp ↦ FinitePlatoSpace.mem_toFinset.mpr
      ((FinitePlatoSpace.pts_def η).symm ▸ ξ.2 (FinitePlatoSpace.mem_toFinset.mp hp)))
    (fun _ _ _ _ h ↦ Subtype.ext (FinitePlatoSpace.toFinset_injective h))
    (fun s hs ↦ ⟨⟨η.window (s : Set _), by
      rw [← FinitePlatoSpace.pts_def, FinitePlatoSpace.pts_window]; exact inter_subset_left⟩,
      Finset.mem_univ _, FinitePlatoSpace.toFinset_window_of_subset (Finset.mem_powerset.mp hs)⟩)
    (fun ξ _ ↦ congrArg F (FinitePlatoSpace.ext_pts (by
      rw [FinitePlatoSpace.pts_window, FinitePlatoSpace.coe_toFinset]
      ext p; exact ⟨fun hp ↦ ⟨(FinitePlatoSpace.pts_def η).symm ▸ ξ.2 hp, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩)))

private lemma lintegral_platoCorrMeasure_set_eq_of_withDensity {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure lam]
    [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    {Λ : Set (PhaseSpace d)} (hΛ : IsCompact Λ)
    {D : PlatoSpace d → ℝ≥0∞} (hDm : Measurable D)
    (hD : platoProjectionMeasure μ Λ = (platoWindowPoissonMeasure lam m Λ).withDensity D)
    {A : Set (FinitePlatoSpace d)} (hAm : MeasurableSet A) (hAsub : A ⊆ platoSupportedIn d Λ) :
    platoCorrMeasure μ A =
      ∫⁻ γ in A, ∫⁻ ξ, D (PlatoSpace.unionLeft γ ξ)
        ∂(platoWindowPoissonMeasure lam m Λ)
        ∂(lebesguePoissonMeasurePi0 (intensityMeasure lam m)) := by
  let σ := intensityMeasure lam m
  let ℒ := lebesguePoissonMeasurePi0 σ
  let πΛ := platoWindowPoissonMeasure lam m Λ
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(σ Λ).toReal))
  have hΛm : MeasurableSet Λ := hΛ.isClosed.measurableSet
  have hmSupp : MeasurableSet (platoSupportedIn d Λ) := measurableSet_platoSupportedIn hΛm
  have hmK : Measurable (fun γ : PlatoSpace d ↦ platoKernel γ A) :=
    Kernel.measurable_coe platoKernel hAm
  have hLHS : platoCorrMeasure μ A = ∫⁻ γ, D γ * platoKernel γ A ∂πΛ := by
    rw [platoCorrMeasure_apply μ hAm, show (fun γ : PlatoSpace d ↦ platoKernel γ A) =
        fun γ ↦ platoKernel (γ.window Λ) A from funext fun γ ↦ by
      rw [platoKernel_apply γ hAm, platoKernel_apply (γ.window Λ) hAm,
        kTransformPiENN_indicator_eq_window hAsub γ],
      ← lintegral_map hmK (PlatoSpace.measurable_window hΛm), ← platoProjectionMeasure_def, hD,
      lintegral_withDensity_eq_lintegral_mul _ hDm hmK]
    rfl
  have hπΛ : πΛ = c • (ℒ.restrict (platoSupportedIn d Λ)).map FinitePlatoSpace.toPlato :=
    platoWindowPoissonMeasure_eq_map_lebesguePoisson lam m hvel hΛ.isBounded hΛm
  let G : FinitePlatoSpace d → ℝ≥0∞ := (platoSupportedIn d Λ).indicator fun ζ ↦ D ζ.toPlato
  let H : FinitePlatoSpace d × FinitePlatoSpace d → ℝ≥0∞ := fun p ↦
    A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞) p.1 *
      (platoSupportedIn d Λ).indicator (1 : FinitePlatoSpace d → ℝ≥0∞) p.2
  have hGm : Measurable G := (hDm.comp FinitePlatoSpace.measurable_toPlato).indicator hmSupp
  have hHm : Measurable H := ((measurable_one.indicator hAm).comp measurable_fst).mul
    ((measurable_one.indicator hmSupp).comp measurable_snd)
  have hMinlos := lintegral_lebesguePoissonMeasurePi0_mul_union lam m hGm hHm
  have hMinlos_R : (∫⁻ γ, G γ * ∑ s ∈ γ.toFinset.powerset,
        H (γ.window (s : Set _), γ.window ((s : Set _)ᶜ)) ∂ℒ) =
      ∫⁻ γ in platoSupportedIn d Λ, D γ.toPlato * platoKernel γ.toPlato A ∂ℒ := by
    rw [← lintegral_indicator hmSupp]
    refine lintegral_congr fun γ ↦ ?_
    by_cases hγ : γ ∈ platoSupportedIn d Λ
    · have hterm : ∀ s ∈ γ.toFinset.powerset,
          H (γ.window (s : Set _), γ.window ((s : Set _)ᶜ)) =
            A.indicator (1 : FinitePlatoSpace d → ℝ≥0∞) (γ.window (s : Set _)) := fun s _ ↦ by
        have hmem : γ.window ((s : Set _)ᶜ) ∈ platoSupportedIn d Λ := by
          rw [mem_platoSupportedIn, FinitePlatoSpace.pts_window]
          exact inter_subset_left.trans (mem_platoSupportedIn.mp hγ)
        simp [H, hmem]
      rw [indicator_of_mem hγ, Finset.sum_congr rfl hterm,
        ← kTransformPiENN_toPlato_eq_sum_powerset, ← platoKernel_apply γ.toPlato hAm]
      simp [G, hγ]
    · simp [G, hγ]
  have hMinlos_L : (∫⁻ ξ₁, ∫⁻ ξ₂, G (ξ₁.unionLeft ξ₂) * H (ξ₁, ξ₂) ∂ℒ ∂ℒ) =
      ∫⁻ ξ₁ in A, ∫⁻ ξ₂ in platoSupportedIn d Λ, D (PlatoSpace.unionLeft ξ₁ ξ₂.toPlato) ∂ℒ
        ∂ℒ := by
    rw [← lintegral_indicator hAm]
    refine lintegral_congr fun ξ₁ ↦ ?_
    by_cases hξ₁ : ξ₁ ∈ A
    · rw [indicator_of_mem hξ₁, ← lintegral_indicator hmSupp]
      refine lintegral_congr fun ξ₂ ↦ ?_
      by_cases hξ₂ : ξ₂ ∈ platoSupportedIn d Λ
      · have hu : ξ₁.unionLeft ξ₂ ∈ platoSupportedIn d Λ := by
          rw [mem_platoSupportedIn, FinitePlatoSpace.pts_unionLeft]
          exact union_subset (mem_platoSupportedIn.mp (hAsub hξ₁))
            ((sep_subset _ _).trans (mem_platoSupportedIn.mp hξ₂))
        simp [G, H, hξ₁, hξ₂, hu, PlatoSpace.toPlato_unionLeft]
      · simp [H, hξ₂]
    · simp [H, hξ₁]
  have hinner (γ : FinitePlatoSpace d) : (∫⁻ ξ, D (PlatoSpace.unionLeft γ ξ) ∂πΛ) =
      c * ∫⁻ ξ in platoSupportedIn d Λ, D (PlatoSpace.unionLeft γ ξ.toPlato) ∂ℒ := by
    rw [hπΛ, lintegral_smul_measure, smul_eq_mul,
      lintegral_map (f := fun ξ : PlatoSpace d ↦ D (PlatoSpace.unionLeft γ ξ))
        (hDm.comp (measurable_unionLeft_plato.comp (measurable_const.prodMk measurable_id)))
        FinitePlatoSpace.measurable_toPlato]
  have hRhs_c : (∫⁻ γ in A, ∫⁻ ξ, D (PlatoSpace.unionLeft γ ξ) ∂πΛ ∂ℒ) =
      c * ∫⁻ γ in A, ∫⁻ ξ in platoSupportedIn d Λ, D (PlatoSpace.unionLeft γ ξ.toPlato) ∂ℒ
        ∂ℒ := by
    simp_rw [hinner]
    exact lintegral_const_mul _ ((hDm.comp (measurable_unionLeft_plato.comp
      (measurable_id.prodMap FinitePlatoSpace.measurable_toPlato))).lintegral_prod_right')
  rw [hLHS, hπΛ, lintegral_smul_measure, smul_eq_mul,
    lintegral_map (f := fun γ : PlatoSpace d ↦ D γ * platoKernel γ A) (hDm.mul hmK)
      FinitePlatoSpace.measurable_toPlato, ← hMinlos_R, ← hMinlos, hMinlos_L, ← hRhs_c]

/-- Integral representation of `ρ_μ(A)` for measurable `A ⊆ Π_0(Λ)` when `μ ≪_loc π_σ`
(Proposition 3.22). -/
theorem lintegral_platoCorrMeasure_set_eq {d : ℕ} (μ : Measure (PlatoSpace d))
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hAC : IsLocallyACPi μ lam m) {Λ : Set (PhaseSpace d)} (hΛ : IsCompact Λ)
    {A : Set (FinitePlatoSpace d)} (hAm : MeasurableSet A)
    (hAsub : A ⊆ platoSupportedIn d Λ) :
    platoCorrMeasure μ A =
      ∫⁻ γ in A, ∫⁻ ξ, (platoProjectionMeasure μ Λ).rnDeriv
          (platoWindowPoissonMeasure lam m Λ) (PlatoSpace.unionLeft γ ξ)
        ∂(platoWindowPoissonMeasure lam m Λ)
        ∂(lebesguePoissonMeasurePi0 (intensityMeasure lam m)) := by
  have hΛm := hΛ.isClosed.measurableSet
  have := isProbabilityMeasure_platoProjectionMeasure μ hΛm
  have := isProbabilityMeasure_platoWindowPoissonMeasure lam m hvel hΛm
  exact lintegral_platoCorrMeasure_set_eq_of_withDensity μ lam m hvel hΛ
    (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ (hAC Λ hΛ)).symm hAm hAsub

/-- If `μ ≪_loc π_σ`, then `ρ_μ ≪ ℒ_σ` (Proposition 3.22). -/
theorem platoCorrMeasure_absolutelyContinuous_lebesguePoisson {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hAC : IsLocallyACPi μ lam m) :
    platoCorrMeasure μ ≪ lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  intro N hN0
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN0
  refine measure_mono_null hNN' ?_
  have hcov : N' = ⋃ k : ℕ, N' ∩ platoSupportedIn d (phaseCompactBall d k) := by
    rw [← inter_iUnion, iUnion_platoSupportedIn_phaseCompactBall, inter_univ]
  rw [hcov]
  refine measure_iUnion_null fun k ↦ ?_
  have hKm : MeasurableSet (N' ∩ platoSupportedIn d (phaseCompactBall d k)) :=
    hN'm.inter (measurableSet_platoSupportedIn (measurableSet_phaseCompactBall d k))
  have hK0 : lebesguePoissonMeasurePi0 (intensityMeasure lam m)
      (N' ∩ platoSupportedIn d (phaseCompactBall d k)) = 0 :=
    measure_mono_null inter_subset_left hN'0
  rw [lintegral_platoCorrMeasure_set_eq μ lam m hvel hAC (isCompact_phaseCompactBall d k)
    hKm inter_subset_right, setLIntegral_measure_zero _ _ hK0]

/-- Correlation function `k_μ = dρ_μ / dℒ_σ` on `Π_0(ℝ^d_0 × ℝ^d)` (Proposition 3.22). -/
def platoCorrelationFun {d : ℕ} (μ : Measure (PlatoSpace d)) (σ : Measure (PhaseSpace d))
    (γ : FinitePlatoSpace d) : ℝ :=
  ((platoCorrMeasure μ).rnDeriv (lebesguePoissonMeasurePi0 σ) γ).toReal

/-- Defining equation for `platoCorrelationFun`. -/
theorem platoCorrelationFun_def {d : ℕ} (μ : Measure (PlatoSpace d)) (σ : Measure (PhaseSpace d))
    (γ : FinitePlatoSpace d) :
    platoCorrelationFun μ σ γ =
      ((platoCorrMeasure μ).rnDeriv (lebesguePoissonMeasurePi0 σ) γ).toReal :=
  (rfl)

/-- `platoCorrelationFun μ σ` is Borel measurable on `Π_0(ℝ^d_0 × ℝ^d)`. -/
@[fun_prop]
theorem measurable_platoCorrelationFun {d : ℕ} (μ : Measure (PlatoSpace d))
    (σ : Measure (PhaseSpace d)) : Measurable (platoCorrelationFun μ σ) :=
  ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _)

/-- `platoCorrelationFun μ σ` is pointwise nonnegative. -/
theorem platoCorrelationFun_nonneg {d : ℕ} (μ : Measure (PlatoSpace d))
    (σ : Measure (PhaseSpace d)) (γ : FinitePlatoSpace d) :
    0 ≤ platoCorrelationFun μ σ γ :=
  ENNReal.toReal_nonneg

/-- Measures in `ℳ^1_fm(Π)` have locally finite correlation measure `ρ_μ ∈ ℳ_lf(Π_0)`. -/
theorem HasFiniteLocalMomentsPi.isLocallyFiniteMeasurePi0_platoCorrMeasure {d : ℕ}
    {μ : Measure (PlatoSpace d)} (hfm : HasFiniteLocalMomentsPi μ) :
    IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ) :=
  have := (hasFiniteLocalMomentsPi_iff.mp hfm).1
  (isLocallyFiniteMeasurePi0_platoCorrMeasure_iff μ).mpr (hasFiniteLocalMomentsPi_iff.mp hfm).2

/-- `k_μ` is the Radon–Nikodym density of `ρ_μ` with respect to `ℒ_σ` whenever `ρ_μ ∈ ℳ_lf(Π_0)`
and `ρ_μ ≪ ℒ_σ`. -/
theorem withDensity_platoCorrelationFun_eq_platoCorrMeasure_of_ac {d : ℕ}
    (μ : Measure (PlatoSpace d)) (σ : Measure (PhaseSpace d)) [IsLocallyFiniteMeasure σ]
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ))
    (hac : platoCorrMeasure μ ≪ lebesguePoissonMeasurePi0 σ) :
    (lebesguePoissonMeasurePi0 σ).withDensity
        (fun γ ↦ ENNReal.ofReal (platoCorrelationFun μ σ γ)) =
      platoCorrMeasure μ := by
  have := hfm.sigmaFinite
  have hae : (fun γ ↦ ENNReal.ofReal (platoCorrelationFun μ σ γ)) =ᵐ[lebesguePoissonMeasurePi0 σ]
      (platoCorrMeasure μ).rnDeriv (lebesguePoissonMeasurePi0 σ) := by
    filter_upwards [Measure.rnDeriv_lt_top (platoCorrMeasure μ) (lebesguePoissonMeasurePi0 σ)]
      with γ hγ
    rw [platoCorrelationFun_def, ENNReal.ofReal_toReal hγ.ne]
  rw [withDensity_congr_ae hae, Measure.withDensity_rnDeriv_eq _ _ hac]

/-- `k_μ` is the Radon–Nikodym density of `ρ_μ` with respect to `ℒ_σ` whenever `μ` is locally
absolutely continuous with respect to `π_σ` and `ρ_μ ∈ ℳ_lf(Π_0)`. -/
theorem withDensity_platoCorrelationFun_eq_platoCorrMeasure {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m) :
    (lebesguePoissonMeasurePi0 (intensityMeasure lam m)).withDensity
        (fun γ ↦ ENNReal.ofReal (platoCorrelationFun μ (intensityMeasure lam m) γ)) =
      platoCorrMeasure μ :=
  withDensity_platoCorrelationFun_eq_platoCorrMeasure_of_ac μ (intensityMeasure lam m) hfm
    (platoCorrMeasure_absolutelyContinuous_lebesguePoisson μ lam m hvel hAC)

/-- `ℝ≥0∞`-valued Radon–Nikodym representation of `dρ_μ / dℒ_σ` on `Π_0(Λ)` for compact `Λ`
(Proposition 3.22). -/
theorem rnDeriv_platoCorrMeasure_ae_eq_lintegral {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m)
    {Λ : Set (PhaseSpace d)} (hΛ : IsCompact Λ) :
    ∀ᵐ γ ∂((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
        (platoSupportedIn d Λ)),
      (platoCorrMeasure μ).rnDeriv (lebesguePoissonMeasurePi0 (intensityMeasure lam m)) γ =
        ∫⁻ ξ, (platoProjectionMeasure μ Λ).rnDeriv
            (platoWindowPoissonMeasure lam m Λ) (PlatoSpace.unionLeft γ ξ)
          ∂(platoWindowPoissonMeasure lam m Λ) := by
  have := hfm.sigmaFinite
  have := isProbabilityMeasure_platoWindowPoissonMeasure lam m hvel hΛ.isClosed.measurableSet
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    (((Measure.measurable_rnDeriv _ _).comp measurable_unionLeft_plato).lintegral_prod_right') ?_
  intro s hs _
  have hAm := hs.inter (measurableSet_platoSupportedIn hΛ.isClosed.measurableSet)
  rw [Measure.restrict_restrict hs,
    Measure.setLIntegral_rnDeriv
      (platoCorrMeasure_absolutelyContinuous_lebesguePoisson μ lam m hvel hAC) _,
    lintegral_platoCorrMeasure_set_eq μ lam m hvel hAC hΛ hAm inter_subset_right]

/-- **Proposition 3.22**: for compact `Λ` and `ℒ_σ`-almost every
`γ ∈ Π_0(Λ)`, `k_μ(γ) = ∫_{Π(Λ)} (dμ^Λ / dπ_σ^Λ)(γ ∪ ξ) π_σ^Λ(dξ)`. -/
theorem platoCorrelationFun_ae_eq_integral {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m)
    {Λ : Set (PhaseSpace d)} (hΛ : IsCompact Λ) :
    ∀ᵐ γ ∂((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
        (platoSupportedIn d Λ)),
      Integrable (fun ξ ↦ ((platoProjectionMeasure μ Λ).rnDeriv
          (platoWindowPoissonMeasure lam m Λ) (PlatoSpace.unionLeft γ ξ)).toReal)
          (platoWindowPoissonMeasure lam m Λ) ∧
        platoCorrelationFun μ (intensityMeasure lam m) γ =
          ∫ ξ, ((platoProjectionMeasure μ Λ).rnDeriv
              (platoWindowPoissonMeasure lam m Λ) (PlatoSpace.unionLeft γ ξ)).toReal
            ∂(platoWindowPoissonMeasure lam m Λ) := by
  let ℒ := lebesguePoissonMeasurePi0 (intensityMeasure lam m)
  let πΛ := platoWindowPoissonMeasure lam m Λ
  let D := (platoProjectionMeasure μ Λ).rnDeriv πΛ
  have := hfm.sigmaFinite
  filter_upwards [rnDeriv_platoCorrMeasure_ae_eq_lintegral μ lam m hvel hfm hAC hΛ,
    ae_restrict_of_ae (Measure.rnDeriv_lt_top (platoCorrMeasure μ) ℒ)] with γ hγ_eq hγ_lt
  have hD_meas : Measurable fun ξ : PlatoSpace d ↦ D (PlatoSpace.unionLeft γ ξ) :=
    (Measure.measurable_rnDeriv _ _).comp
      (measurable_unionLeft_plato.comp (measurable_const.prodMk measurable_id))
  have hlint_lt : ∫⁻ ξ, D (PlatoSpace.unionLeft γ ξ) ∂πΛ < ⊤ := hγ_eq ▸ hγ_lt
  have hg_int : Integrable (fun ξ ↦ (D (PlatoSpace.unionLeft γ ξ)).toReal) πΛ :=
    ⟨(ENNReal.measurable_toReal.comp hD_meas).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      exact (lintegral_mono fun ξ ↦ by
        dsimp only; rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le).trans_lt hlint_lt⟩
  refine ⟨hg_int, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    hg_int.aestronglyMeasurable, platoCorrelationFun_def, hγ_eq]
  exact congrArg ENNReal.toReal <| lintegral_congr_ae <|
    (ae_lt_top hD_meas hlint_lt.ne).mono fun ξ hξ ↦ (ENNReal.ofReal_toReal hξ.ne).symm

/-- Under `π_σ^Λ`, almost every `ξ` has spatial support disjoint from `γ`, so
`(PlatoSpace.unionLeft γ ξ).pts = γ.pts ∪ ξ.pts`. -/
theorem ae_disjoint_spatialSupport_pts_unionLeft {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (γ : FinitePlatoSpace d) {Λ : Set (PhaseSpace d)} (hΛ : MeasurableSet Λ) :
    ∀ᵐ ξ ∂(platoWindowPoissonMeasure lam m Λ),
      Disjoint γ.toPlato.spatialSupport ξ.spatialSupport ∧
        (PlatoSpace.unionLeft γ ξ).pts = γ.pts ∪ ξ.pts :=
  (ae_disjoint_spatialSupport_platoWindowPoissonMeasure lam m γ Λ hΛ).mono fun _ h ↦
    ⟨h, PlatoSpace.pts_unionLeft_of_disjoint h⟩

/-- Corollary of Proposition 3.22: in `platoCorrelationFun_ae_eq_integral`, `PlatoSpace.unionLeft`
may be replaced by any union operation agreeing with `γ.pts ∪ ξ.pts` on spatially disjoint
configurations. -/
theorem platoCorrelationFun_ae_eq_integral_of_pts_union {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m)
    {Λ : Set (PhaseSpace d)} (hΛ : IsCompact Λ)
    {U : FinitePlatoSpace d → PlatoSpace d → PlatoSpace d}
    (hU : ∀ γ ξ, Disjoint γ.toPlato.spatialSupport ξ.spatialSupport →
      (U γ ξ).pts = γ.pts ∪ ξ.pts) :
    ∀ᵐ γ ∂((lebesguePoissonMeasurePi0 (intensityMeasure lam m)).restrict
        (platoSupportedIn d Λ)),
      platoCorrelationFun μ (intensityMeasure lam m) γ =
        ∫ ξ, ((platoProjectionMeasure μ Λ).rnDeriv
            (platoWindowPoissonMeasure lam m Λ) (U γ ξ)).toReal
          ∂(platoWindowPoissonMeasure lam m Λ) := by
  filter_upwards [platoCorrelationFun_ae_eq_integral μ lam m hvel hfm hAC hΛ] with γ hγ
  rw [hγ.2]
  exact integral_congr_ae
    ((ae_disjoint_spatialSupport_pts_unionLeft lam m γ hΛ.isClosed.measurableSet).mono
      fun ξ ⟨hdisj, hpts⟩ ↦ by dsimp only; rw [PlatoSpace.ext_pts (hpts.trans (hU γ ξ hdisj).symm)])

/-- **Poisson correlation-measure benchmark**: the correlation measure of the Plato Poisson measure
`π_σ` is the Lebesgue–Poisson measure `ℒ_σ`. -/
theorem platoCorrMeasure_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    platoCorrMeasure (platoPoissonMeasure lam m) =
      lebesguePoissonMeasurePi0 (intensityMeasure lam m) := by
  let Dset := disjointed (fun k ↦ platoSupportedIn d (phaseCompactBall d k))
  have hD_meas : ∀ k, MeasurableSet (Dset k) := MeasurableSet.disjointed fun j ↦
    measurableSet_platoSupportedIn (measurableSet_phaseCompactBall d j)
  ext B hBm
  have hBD_meas (k : ℕ) : MeasurableSet (B ∩ Dset k) := hBm.inter (hD_meas k)
  rw [show B = ⋃ k : ℕ, B ∩ Dset k by
      rw [← inter_iUnion, iUnion_disjointed, iUnion_platoSupportedIn_phaseCompactBall, inter_univ],
    measure_iUnion (fun _ _ hij ↦ (disjoint_disjointed _ hij).mono
      inter_subset_right inter_subset_right) hBD_meas,
    measure_iUnion (fun _ _ hij ↦ (disjoint_disjointed _ hij).mono
      inter_subset_right inter_subset_right) hBD_meas]
  refine tsum_congr fun k ↦ ?_
  have hwith : platoProjectionMeasure (platoPoissonMeasure lam m) (phaseCompactBall d k) =
      (platoWindowPoissonMeasure lam m (phaseCompactBall d k)).withDensity 1 := by
    rw [platoProjectionMeasure_platoPoissonMeasure, withDensity_one]
  rw [lintegral_platoCorrMeasure_set_eq_of_withDensity (platoPoissonMeasure lam m) lam m hvel
    (isCompact_phaseCompactBall d k) measurable_const hwith
    (hBD_meas k) (inter_subset_right.trans (disjointed_subset _ k))]
  have := isProbabilityMeasure_platoWindowPoissonMeasure lam m hvel
    (measurableSet_phaseCompactBall d k)
  simp [Dset]

/-- The correlation function of the Plato Poisson measure `π_σ` equals `1` `ℒ_σ`-almost
everywhere. -/
theorem platoCorrelationFun_platoPoissonMeasure_ae_eq_one {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    ∀ᵐ γ ∂(lebesguePoissonMeasurePi0 (intensityMeasure lam m)),
      platoCorrelationFun (platoPoissonMeasure lam m) (intensityMeasure lam m) γ = 1 := by
  filter_upwards [Measure.rnDeriv_self (lebesguePoissonMeasurePi0 (intensityMeasure lam m))]
    with γ hγ
  rw [platoCorrelationFun_def, platoCorrMeasure_platoPoissonMeasure lam m hvel, hγ]; simp

/-- The Plato Poisson measure `π_σ` has finite local moments of all orders (`π_σ ∈ ℳ^1_fm(Π)`). -/
theorem hasFiniteLocalMomentsPi_platoPoissonMeasure {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m] [NullSingletonClass m]
    (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam) :
    HasFiniteLocalMomentsPi (platoPoissonMeasure lam m) := by
  have := isProbabilityMeasure_platoPoissonMeasure lam m hvel
  refine hasFiniteLocalMomentsPi_iff.mpr
    ⟨this, (isLocallyFiniteMeasurePi0_platoCorrMeasure_iff _).mp ?_⟩
  rw [platoCorrMeasure_platoPoissonMeasure lam m hvel]
  exact isLocallyFiniteMeasurePi0_lebesguePoissonMeasurePi0 (intensityMeasure lam m)

end CorrelationFunctions

/-! ### 3. `n`-point correlation functions (Definition 3.23) -/

section NPointCorrelationFunctions

/-- The `n`-point correlation function `k^{(n)} : (ℝ^d_0 × ℝ^d)^n → ℝ` induced by `k : Π_0 → ℝ`,
defined by `k({(v_1, x_1), ..., (v_n, x_n)})` when the `n` spatial positions are pairwise distinct
(so the configuration lies in `Π_0^{(n)}`) and `0` otherwise (Definition 3.23). -/
def platoNPointCorrelationFun {d : ℕ} (k : FinitePlatoSpace d → ℝ) (n : ℕ)
    (p : Fin n → PhaseSpace d) : ℝ := by
  classical
  exact if hp : Injective (fun i ↦ (p i).2) then k (tupleToFinitePlato n ⟨p, hp⟩) else 0

/-- Defining equation for `platoNPointCorrelationFun`. -/
theorem platoNPointCorrelationFun_def {d : ℕ} (k : FinitePlatoSpace d → ℝ) (n : ℕ)
    (p : Fin n → PhaseSpace d) :
    platoNPointCorrelationFun k n p = by
      classical
      exact if hp : Injective (fun i ↦ (p i).2) then k (tupleToFinitePlato n ⟨p, hp⟩) else 0 :=
  (rfl)

/-- On any pinpointed tuple (which has cardinality `n` by `card_tupleToFinitePlato`),
`platoNPointCorrelationFun k n p` evaluates to `k (tupleToFinitePlato n ⟨p, hp⟩)`. -/
@[simp]
theorem platoNPointCorrelationFun_of_injective {d : ℕ} (k : FinitePlatoSpace d → ℝ) {n : ℕ}
    {p : Fin n → PhaseSpace d} (hp : Injective (fun i ↦ (p i).2)) :
    platoNPointCorrelationFun k n p = k (tupleToFinitePlato n ⟨p, hp⟩) := by
  classical
  simp [platoNPointCorrelationFun_def, hp]

/-- Every pinpointed `n`-tuple embeds into the `n`-point configuration slice `Π_0^{(n)}`. -/
theorem tupleToFinitePlato_mem_platoNPoint {d n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : Injective (fun i ↦ (p i).2)) :
    tupleToFinitePlato n ⟨p, hp⟩ ∈ platoNPoint d n :=
  mem_platoNPoint.mpr (card_tupleToFinitePlato ⟨p, hp⟩)

/-- `platoNPointCorrelationFun k n p` vanishes whenever the spatial positions fail to be
injective. -/
theorem platoNPointCorrelationFun_eq_zero_of_not_injective {d : ℕ}
    (k : FinitePlatoSpace d → ℝ) {n : ℕ} {p : Fin n → PhaseSpace d}
    (hp : ¬ Injective (fun i ↦ (p i).2)) :
    platoNPointCorrelationFun k n p = 0 := by
  classical
  simp [platoNPointCorrelationFun_def, hp]

/-- `platoNPointCorrelationFun k n` is symmetric under coordinate permutations
`Equiv.Perm (Fin n)`. -/
theorem platoNPointCorrelationFun_comp_perm {d : ℕ} (k : FinitePlatoSpace d → ℝ) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (p : Fin n → PhaseSpace d) :
    platoNPointCorrelationFun k n (p ∘ σ) = platoNPointCorrelationFun k n p := by
  by_cases hp : Injective (fun i ↦ (p i).2)
  · have hpσ : Injective (fun i ↦ ((p ∘ σ) i).2) := hp.comp σ.injective
    rw [platoNPointCorrelationFun_of_injective k hpσ, platoNPointCorrelationFun_of_injective k hp]
    exact congrArg k (FinitePlatoSpace.ext_pts (by simp [σ.surjective.range_comp]))
  · have hpσ : ¬ Injective (fun i ↦ ((p ∘ σ) i).2) := fun h ↦ hp <| by
      simpa only [Function.comp_def, Equiv.apply_symm_apply] using h.comp σ.symm.injective
    rw [platoNPointCorrelationFun_eq_zero_of_not_injective k hpσ,
      platoNPointCorrelationFun_eq_zero_of_not_injective k hp]

private lemma measurableSet_injective_snd_pi (d n : ℕ) :
    MeasurableSet {p : Fin n → PhaseSpace d | Injective (fun i ↦ (p i).2)} := by
  rw [show {p : Fin n → PhaseSpace d | Injective (fun i ↦ (p i).2)} =
      ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), {p : Fin n → PhaseSpace d | (p i).2 ≠ (p j).2} by
    ext p; simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h i j hij e ↦ hij (h e), fun h i j e ↦ by_contra fun hij ↦ h i j hij e⟩]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (isOpen_ne_fun (continuous_snd.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply j))).measurableSet

/-- If `k : Π_0 → ℝ` is measurable, then `platoNPointCorrelationFun k n` is Borel measurable on
`(ℝ^d_0 × ℝ^d)^n`. -/
@[fun_prop]
theorem measurable_platoNPointCorrelationFun {d : ℕ} {k : FinitePlatoSpace d → ℝ}
    (hk : Measurable k) (n : ℕ) :
    Measurable (platoNPointCorrelationFun k n) := by
  classical
  have hmU := measurableSet_injective_snd_pi d n
  have hg := hk.comp (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable
  intro s hs
  rw [show platoNPointCorrelationFun k n ⁻¹' s =
      (Subtype.val '' ((fun u : PinpointedTuple d n ↦ k (tupleToFinitePlato n u)) ⁻¹' s)) ∪
        (if (0 : ℝ) ∈ s then
          {p : Fin n → PhaseSpace d | Injective (fun i ↦ (p i).2)}ᶜ else ∅) by
    ext p
    by_cases hp : Injective (fun i ↦ (p i).2) <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [platoNPointCorrelationFun_def, hp, h0]]
  refine ((MeasurableEmbedding.subtype_coe hmU).measurableSet_image.mpr (hg hs)).union ?_
  split_ifs <;> [exact hmU.compl; exact MeasurableSet.empty]

/-- At `n = 0`, `platoNPointCorrelationFun k 0 p` evaluates to `k ∅`. -/
@[simp]
theorem platoNPointCorrelationFun_zero {d : ℕ} (k : FinitePlatoSpace d → ℝ)
    (p : Fin 0 → PhaseSpace d) :
    platoNPointCorrelationFun k 0 p = k FinitePlatoSpace.empty := by
  have hp : Injective (fun i : Fin 0 ↦ (p i).2) := fun i ↦ Fin.elim0 i
  rw [platoNPointCorrelationFun_of_injective k hp,
    FinitePlatoSpace.card_eq_zero_iff.mp (card_tupleToFinitePlato ⟨p, hp⟩)]

end NPointCorrelationFunctions

/-! ### 4. Bogoliubov functional and generating functional identity (Def. 3.24, Prop. 3.25) -/

section BogoliubovFunctional

/-- Integrand `∏_{p ∈ γ} (1 + φ(p))` of the Bogoliubov functional on `Π(ℝ^d_0 × ℝ^d)`. -/
def bogoliubovIntegrandPi {d : ℕ} (φ : PhaseSpace d → ℝ) (γ : PlatoSpace d) : ℝ :=
  ∏' p : γ.pts, (1 + φ p.1)

/-- Defining equation for `bogoliubovIntegrandPi`. -/
theorem bogoliubovIntegrandPi_def {d : ℕ} (φ : PhaseSpace d → ℝ) (γ : PlatoSpace d) :
    bogoliubovIntegrandPi φ γ = ∏' p : γ.pts, (1 + φ p.1) :=
  (rfl)

private def finProdOsc {d : ℕ} (g : PhaseSpace d → ℝ) (K₀ : Set (PhaseSpace d))
    (η : FinitePlatoSpace d) : ℝ := by
  classical
  exact η.toFinset.powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ fun q ↦
    |∏ p ∈ (q ∪ (η.window K₀).toFinset), g p - ∏ p ∈ (η.window K₀).toFinset, g p|

private lemma measurable_finProdOsc {d : ℕ} {g : PhaseSpace d → ℝ} (hg : Measurable g)
    {K₀ : Set (PhaseSpace d)} (hK₀ : MeasurableSet K₀) : Measurable (finProdOsc g K₀) := by
  classical
  rw [FinitePlatoSpace.measurable_iff_comp_tuple]
  intro r
  let term (t : Finset (Fin r)) (u : PinpointedTuple d r) : ℝ :=
    ∏ i : Fin r, if i ∈ t ∨ u.1 i ∈ K₀ then g (u.1 i) else 1
  have hterm_meas (t : Finset (Fin r)) : Measurable (term t) :=
    Finset.measurable_prod _ fun i _ ↦ by
      have hui : Measurable fun u : PinpointedTuple d r ↦ u.1 i :=
        ((continuous_apply i).comp continuous_subtype_val).measurable
      refine Measurable.ite ?_ (hg.comp hui) measurable_const
      by_cases hit : i ∈ t
      · simp [hit]
      · exact (hui hK₀).congr (by ext u; simp [hit])
  have heq : finProdOsc g K₀ ∘ tupleToFinitePlato r =
      Finset.univ.sup' Finset.univ_nonempty fun t u ↦ |term t u - term ∅ u| := by
    funext u
    rw [Finset.sup'_apply (Finset.univ_nonempty (α := Finset (Fin r)))
      (fun t u ↦ |term t u - term ∅ u|) u]
    dsimp only [Function.comp_apply, finProdOsc]
    let γ := tupleToFinitePlato r u
    have himg_eq : γ.toFinset.powerset = Finset.univ.image (Finset.image u.1) := by
      ext s; simp [γ, toFinset_tupleToFinitePlato, Finset.powerset_image]
    have hwin_eq : (γ.window K₀).toFinset = (Finset.univ.filter fun i ↦ u.1 i ∈ K₀).image u.1 := by
      ext p
      simp only [FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_window,
        pts_tupleToFinitePlato, mem_inter_iff, mem_range, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, γ]
      exact ⟨fun ⟨⟨i, hi⟩, hK⟩ ↦ ⟨i, hi ▸ hK, hi⟩, fun ⟨i, hK, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hK⟩⟩
    have hprod_eq (t : Finset (Fin r)) :
        (∏ p ∈ (t.image u.1 ∪ (γ.window K₀).toFinset), g p) = term t u := by
      rw [hwin_eq, ← Finset.image_union, Finset.prod_image fun _ _ _ _ h ↦ u.injective h]
      dsimp only [term]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext i; simp
    have hbase : (∏ p ∈ (γ.window K₀).toFinset, g p) = term ∅ u := by simpa using hprod_eq ∅
    refine (Finset.sup'_congr ⟨∅, Finset.empty_mem_powerset _⟩ himg_eq
      fun _ _ ↦ rfl).trans ?_
    rw [Finset.sup'_image]
    exact Finset.sup'_congr _ rfl fun t _ ↦ by
      dsimp only [Function.comp_apply]; rw [hprod_eq t, hbase]
  rw [heq]
  exact Finset.measurable_sup' Finset.univ_nonempty
    fun t _ ↦ continuous_abs.measurable.comp ((hterm_meas t).sub (hterm_meas ∅))

private lemma abs_sub_prod_le_finProdOsc {d : ℕ} (g : PhaseSpace d → ℝ) (γ : PlatoSpace d)
    {n m : ℕ} (hnm : n ≤ m) {s s₀ : Finset γ.pts}
    (hsm : ∀ p ∈ s, p.1 ∈ phaseCompactBall d m)
    (hsn : ∀ p : γ.pts, p.1 ∈ phaseCompactBall d n → p ∈ s)
    (hs₀ : ∀ p : γ.pts, p ∈ s₀ ↔ p.1 ∈ phaseCompactBall d n) :
    |∏ p ∈ s, g p.1 - ∏ p ∈ s₀, g p.1| ≤
      finProdOsc g (phaseCompactBall d n)
        (FinitePlatoSpace.windowToFinite (phaseCompactBall d m)
          (isCompact_phaseCompactBall d m).isBounded γ) := by
  classical
  let ηm := FinitePlatoSpace.windowToFinite (phaseCompactBall d m)
    (isCompact_phaseCompactBall d m).isBounded γ
  let base := (ηm.window (phaseCompactBall d n)).toFinset
  have hbase : base = s₀.image Subtype.val := by
    ext p
    simp only [base, ηm, FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_window,
      FinitePlatoSpace.pts_windowToFinite, Finset.mem_image, Subtype.exists, hs₀]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨p, h1, h2, rfl⟩,
      fun ⟨_, h1, h2, h3⟩ ↦ h3 ▸ ⟨⟨h1, monotone_phaseCompactBall d hnm h2⟩, h2⟩⟩
  have hmem : s.image Subtype.val ∈ ηm.toFinset.powerset :=
    Finset.mem_powerset.mpr fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rw [FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_windowToFinite]
      exact ⟨q.2, hsm q hq⟩
  have hu : s.image Subtype.val ∪ base = s.image Subtype.val :=
    Finset.union_eq_left.mpr fun p hp ↦ by
      rcases Finset.mem_image.mp (hbase ▸ hp) with ⟨q, hq, rfl⟩
      exact Finset.mem_image.mpr ⟨q, hsn q ((hs₀ q).mp hq), rfl⟩
  have hp (t : Finset γ.pts) : ∏ p ∈ t.image Subtype.val, g p = ∏ p ∈ t, g p.1 :=
    Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
  rw [finProdOsc, ← hp s, ← hp s₀, ← hbase, ← hu]
  exact Finset.le_sup' (fun q : Finset (PhaseSpace d) ↦
    |∏ p ∈ q ∪ base, g p - ∏ p ∈ base, g p|) hmem

private lemma finProdOsc_le_of_forall {d : ℕ} (g : PhaseSpace d → ℝ) (γ : PlatoSpace d)
    {n m : ℕ} (hnm : n ≤ m) {r : ℝ}
    (h : ∀ s₁ s₂ : Finset γ.pts,
      (∀ p : γ.pts, p.1 ∈ phaseCompactBall d n → p ∈ s₁) →
      (∀ p : γ.pts, p.1 ∈ phaseCompactBall d n → p ∈ s₂) →
      |∏ p ∈ s₁, g p.1 - ∏ p ∈ s₂, g p.1| ≤ r) :
    finProdOsc g (phaseCompactBall d n)
      (FinitePlatoSpace.windowToFinite (phaseCompactBall d m)
        (isCompact_phaseCompactBall d m).isBounded γ) ≤ r := by
  classical
  let ηm := FinitePlatoSpace.windowToFinite (phaseCompactBall d m)
    (isCompact_phaseCompactBall d m).isBounded γ
  let base := (ηm.window (phaseCompactBall d n)).toFinset
  have hbase_mem : ∀ p ∈ base, p ∈ γ.pts := fun p hp ↦ by
    simp only [base, ηm, FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_window,
      FinitePlatoSpace.pts_windowToFinite] at hp
    exact hp.1.1
  have hpre (A : Finset (PhaseSpace d)) (hA : ∀ p ∈ A, p ∈ γ.pts) (hsub : base ⊆ A) :
      ∃ s : Finset γ.pts, (∀ p : γ.pts, p.1 ∈ phaseCompactBall d n → p ∈ s) ∧
        ∏ p ∈ A, g p = ∏ p ∈ s, g p.1 := by
    let s : Finset γ.pts := A.preimage Subtype.val Subtype.val_injective.injOn
    have himg : s.image Subtype.val = A := by
      ext p; simp only [Finset.mem_image, Finset.mem_preimage, Subtype.exists, s]
      exact ⟨by rintro ⟨_, _, hp, rfl⟩; exact hp, fun hp ↦ ⟨p, hA p hp, hp, rfl⟩⟩
    refine ⟨s, fun p hp ↦ Finset.mem_preimage.mpr (hsub ?_), by
      rw [← himg, Finset.prod_image fun _ _ _ _ e ↦ Subtype.ext e]⟩
    simp only [base, ηm, FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_window,
      FinitePlatoSpace.pts_windowToFinite]
    exact ⟨⟨p.2, monotone_phaseCompactBall d hnm hp⟩, hp⟩
  obtain ⟨s₂, hs₂, hp₂⟩ := hpre base hbase_mem Subset.rfl
  rw [finProdOsc]
  refine Finset.sup'_le _ _ fun q hq ↦ ?_
  have hq_mem : ∀ p ∈ q ∪ base, p ∈ γ.pts := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpq | hpb
    · have hpm := FinitePlatoSpace.mem_toFinset.mp (Finset.mem_powerset.mp hq hpq)
      rw [FinitePlatoSpace.pts_windowToFinite] at hpm
      exact hpm.1
    · exact hbase_mem p hpb
  obtain ⟨s₁, hs₁, hp₁⟩ := hpre (q ∪ base) hq_mem Finset.subset_union_right
  rw [hp₁, hp₂]; exact h s₁ s₂ hs₁ hs₂

/-- The Bogoliubov integrand `γ ↦ ∏_{p ∈ γ} (1 + φ(p))` is Borel measurable on `Π(ℝ^d_0 × ℝ^d)`
for every Borel measurable `φ : ℝ^d_0 × ℝ^d → ℝ`. -/
@[fun_prop]
theorem measurable_bogoliubovIntegrandPi {d : ℕ} {φ : PhaseSpace d → ℝ} (hφ : Measurable φ) :
    Measurable (bogoliubovIntegrandPi φ) := by
  classical
  let g : PhaseSpace d → ℝ := fun p ↦ 1 + φ p
  have hg : Measurable g := measurable_const.add hφ
  let K n := phaseCompactBall d n
  let W n : PlatoSpace d → FinitePlatoSpace d :=
    FinitePlatoSpace.windowToFinite (K n) (isCompact_phaseCompactBall d n).isBounded
  have hWm (n : ℕ) : Measurable (W n) :=
    FinitePlatoSpace.measurable_windowToFinite (isCompact_phaseCompactBall d n).isBounded
      (measurableSet_phaseCompactBall d n)
  let M : Set (PlatoSpace d) :=
    ⋂ k : ℕ, ⋃ n : ℕ, ⋂ m : ℕ, ⋂ (_ : n ≤ m),
      {γ : PlatoSpace d | finProdOsc g (K n) (W m γ) ≤ ((k + 1 : ℝ))⁻¹}
  have hmM : MeasurableSet M := MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le ((measurable_finProdOsc hg (measurableSet_phaseCompactBall d n)).comp
        (hWm m)) measurable_const
  let sfin (γ : PlatoSpace d) (n : ℕ) : Finset γ.pts :=
    (W n γ).toFinset.preimage Subtype.val Subtype.val_injective.injOn
  have hsfin_mem (γ : PlatoSpace d) (n : ℕ) (p : γ.pts) : p ∈ sfin γ n ↔ p.1 ∈ K n := by
    simp [sfin, W, FinitePlatoSpace.pts_windowToFinite, p.2]
  have hex_cov (γ : PlatoSpace d) (s : Finset γ.pts) : ∃ n : ℕ, s ⊆ sfin γ n := by
    choose f hf using fun p : s ↦ show ∃ n : ℕ, p.1.1 ∈ K n by
      simpa [← iUnion_phaseCompactBall d] using mem_univ p.1.1
    exact ⟨s.attach.sup f, fun p hp ↦ (hsfin_mem γ _ p).mpr
      (monotone_phaseCompactBall d (Finset.le_sup (Finset.mem_attach _ ⟨p, hp⟩)) (hf ⟨p, hp⟩))⟩
  have h2 (k : ℕ) : (2 * (k + 1 : ℝ))⁻¹ + (2 * (k + 1 : ℝ))⁻¹ = ((k + 1 : ℝ))⁻¹ := by
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have hM_iff (γ : PlatoSpace d) : γ ∈ M ↔ Multipliable (fun p : γ.pts ↦ g p.1) := by
    constructor
    · intro hγM
      refine CompleteSpace.complete (Metric.cauchy_iff.mpr ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hk_inv : ((k + 1 : ℝ))⁻¹ < ε := by simpa [one_div] using hk
      simp only [M, mem_iInter, mem_iUnion, mem_ofPred_eq] at hγM
      obtain ⟨n, hn⟩ := hγM (2 * k + 1)
      refine ⟨(fun s : Finset γ.pts ↦ ∏ p ∈ s, g p.1) '' Set.Ici (sfin γ n),
        Filter.mem_map.mpr (Filter.mem_atTop_sets.mpr ⟨sfin γ n, fun s hs ↦ ⟨s, hs, rfl⟩⟩), ?_⟩
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
      obtain ⟨m₁, hm₁⟩ := hex_cov γ (s₁ ∪ s₂)
      have hosc (s : Finset γ.pts) (hsn : sfin γ n ⊆ s) (hsm₁ : s ⊆ sfin γ m₁) :
          |∏ p ∈ s, g p.1 - ∏ p ∈ sfin γ n, g p.1| ≤ (2 * (k + 1 : ℝ))⁻¹ := by
        have hbd := (abs_sub_prod_le_finProdOsc g γ (le_max_left n m₁)
          (fun p hp ↦ monotone_phaseCompactBall d (le_max_right n m₁)
            ((hsfin_mem γ m₁ p).mp (hsm₁ hp)))
          (fun p hp ↦ hsn ((hsfin_mem γ n p).mpr hp))
          (hsfin_mem γ n)).trans (hn (max n m₁) (le_max_left n m₁))
        exact hbd.trans_eq (by push_cast; ring)
      have hd₁ := hosc s₁ hs₁ (Finset.subset_union_left.trans hm₁)
      have hd₂ := hosc s₂ hs₂ (Finset.subset_union_right.trans hm₁)
      dsimp only; rw [Real.dist_eq]
      exact ((abs_sub_le _ (∏ p ∈ sfin γ n, g p.1) _).trans
        ((add_le_add hd₁ ((abs_sub_comm _ _).trans_le hd₂)).trans_eq (h2 k))).trans_lt hk_inv
    · rintro ⟨L, hL⟩
      simp only [M, mem_iInter, mem_iUnion, mem_ofPred_eq]
      intro k
      obtain ⟨s₀, hs₀⟩ := Filter.mem_atTop_sets.mp
        ((Metric.tendsto_nhds.mp hL) _ (by positivity : (0 : ℝ) < (2 * (k + 1 : ℝ))⁻¹))
      obtain ⟨n, hn⟩ := hex_cov γ s₀
      refine ⟨n, fun m hnm ↦ finProdOsc_le_of_forall g γ hnm fun s₁ s₂ hs₁n hs₂n ↦ ?_⟩
      have hd (s : Finset γ.pts) (hs : ∀ p : γ.pts, p.1 ∈ K n → p ∈ s) :
          |∏ p ∈ s, g p.1 - L| < (2 * (k + 1 : ℝ))⁻¹ := by
        simpa [Real.dist_eq] using hs₀ s (hn.trans fun p hp ↦ hs p ((hsfin_mem γ n p).mp hp))
      exact (abs_sub_le _ L _).trans
        ((add_le_add (hd s₁ hs₁n).le ((abs_sub_comm _ _).trans_le (hd s₂ hs₂n).le)).trans_eq (h2 k))
  let Q (m : ℕ) (γ : PlatoSpace d) : ℝ := if γ ∈ M then lebesguePoissonExp g (W m γ) else 1
  have hQm (m : ℕ) : Measurable (Q m) :=
    Measurable.ite (p := (· ∈ M)) hmM ((measurable_lebesguePoissonExp hg).comp (hWm m))
      measurable_const
  refine measurable_of_tendsto_metrizable hQm (tendsto_pi_nhds.mpr fun γ ↦ ?_)
  by_cases hγ : γ ∈ M
  · have hsfin_tend : Tendsto (sfin γ) atTop atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦ by
      obtain ⟨n, hn⟩ := hex_cov γ s
      exact ⟨n, fun m hm p hp ↦ (hsfin_mem γ m p).mpr
        (monotone_phaseCompactBall d hm ((hsfin_mem γ n p).mp (hn hp)))⟩
    have hPQ : (fun m ↦ Q m γ) = fun m ↦ ∏ p ∈ sfin γ m, g p.1 := funext fun m ↦ by
      have himg : (sfin γ m).image Subtype.val = (W m γ).toFinset := by
        ext p; simp only [Finset.mem_image, Finset.mem_preimage, Subtype.exists,
          FinitePlatoSpace.mem_toFinset, FinitePlatoSpace.pts_windowToFinite, sfin, W]
        exact ⟨by rintro ⟨_, _, hqm, rfl⟩; exact hqm, fun h ↦ ⟨p, h.1, h, rfl⟩⟩
      simp only [Q, hγ, ↓reduceIte, lebesguePoissonExp_def, ← himg]
      exact Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
    rw [hPQ, bogoliubovIntegrandPi_def]
    exact ((hM_iff γ).mp hγ).hasProd.comp hsfin_tend
  · have h1 : bogoliubovIntegrandPi φ γ = 1 := bogoliubovIntegrandPi_def φ γ ▸
      tprod_eq_one_of_not_multipliable (by simpa only [g, ← hM_iff γ] using hγ)
    simp [Q, hγ, h1]

/-- Existence condition for the Bogoliubov functional: `∫_Π ∏_{p ∈ γ} (1 + |φ(p)|) dμ < ∞`
(Definition 3.24). -/
def HasBogoliubovFunctionalPi {d : ℕ} (μ : Measure (PlatoSpace d)) (φ : PhaseSpace d → ℝ) : Prop :=
  ∫⁻ γ, ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) ∂μ < ∞

/-- Characterization of `HasBogoliubovFunctionalPi`. -/
@[simp, grind =]
theorem hasBogoliubovFunctionalPi_iff {d : ℕ} {μ : Measure (PlatoSpace d)}
    {φ : PhaseSpace d → ℝ} :
    HasBogoliubovFunctionalPi μ φ ↔
      ∫⁻ γ, ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) ∂μ < ∞ := Iff.rfl

/-- The Bogoliubov functional `L_μ^Π(φ) = ∫_Π ∏_{p ∈ γ} (1 + φ(p)) μ(dγ)` (Definition 3.24). -/
def bogoliubovFunctionalPi {d : ℕ} (μ : Measure (PlatoSpace d)) (φ : PhaseSpace d → ℝ) : ℝ :=
  ∫ γ, bogoliubovIntegrandPi φ γ ∂μ

/-- Defining equation for `bogoliubovFunctionalPi`. -/
theorem bogoliubovFunctionalPi_def {d : ℕ} (μ : Measure (PlatoSpace d)) (φ : PhaseSpace d → ℝ) :
    bogoliubovFunctionalPi μ φ = ∫ γ, bogoliubovIntegrandPi φ γ ∂μ := (rfl)

/-- Whenever `∏_{p ∈ γ} (1 + |φ(p)|) < ∞`, the coherent state `e_ℒ(φ)` is absolutely summable over
`FinSub γ` and `(K e_ℒ(φ))(γ) = ∏_{p ∈ γ} (1 + φ(p))`. -/
theorem kTransformPi_lebesguePoissonExp_eq_bogoliubov {d : ℕ} {φ : PhaseSpace d → ℝ}
    {γ : PlatoSpace d} (hfin : ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) < ∞) :
    Summable (fun ξ : FinSub γ ↦ ‖lebesguePoissonExp φ ξ.1‖) ∧
      kTransformPi (lebesguePoissonExp φ) γ = bogoliubovIntegrandPi φ γ := by
  classical
  have hkt := kTransformPiENN_lebesguePoissonExp (fun p ↦ ENNReal.ofReal |φ p|) γ
  have hprod_eq : (∏' p : γ.pts, (1 + ENNReal.ofReal |φ p.1|)) =
      ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) := tprod_congr fun p ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]
  have hterm (ξ : FinSub γ) : (∏ p ∈ ξ.1.toFinset, ENNReal.ofReal |φ p|) =
      (Real.toNNReal ‖lebesguePoissonExp φ ξ.1‖ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _), ← Finset.abs_prod,
      ← lebesguePoissonExp_def, ← Real.norm_eq_abs]; rfl
  rw [kTransformPiENN_def] at hkt; simp_rw [hterm, hprod_eq] at hkt
  have hs_norm : Summable (fun ξ : FinSub γ ↦ ‖lebesguePoissonExp φ ξ.1‖) :=
    (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
      (hkt ▸ hfin.ne))).congr fun ξ ↦ Real.coe_toNNReal _ (norm_nonneg _)
  refine ⟨hs_norm, ?_⟩
  let e : Finset γ.pts ≃ FinSub γ :=
    { toFun := fun s ↦ ⟨FinitePlatoSpace.ofFinset (s.image Subtype.val) fun _ hp₁ _ hp₂ hx ↦ by
        rcases Finset.mem_image.mp hp₁ with ⟨q₁, -, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨q₂, -, rfl⟩
        exact plato_isPinpointed γ q₁.2 q₂.2 hx,
        by rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image]; rintro _ ⟨q, -, rfl⟩; exact q.2⟩
      invFun := fun ξ ↦ ξ.1.toFinset.preimage Subtype.val Subtype.val_injective.injOn
      left_inv := fun s ↦ by
        ext p; simp [FinitePlatoSpace.toFinset_ofFinset]
      right_inv := fun ξ ↦ Subtype.ext (FinitePlatoSpace.ext_pts (by
        rw [FinitePlatoSpace.pts_ofFinset, Finset.coe_image]
        ext p; simp only [mem_image, Finset.mem_coe, Finset.mem_preimage]
        exact ⟨by rintro ⟨q, hq, rfl⟩; exact FinitePlatoSpace.mem_toFinset.mp hq,
          fun hp ↦ ⟨⟨p, ξ.2 hp⟩, FinitePlatoSpace.mem_toFinset.mpr hp, rfl⟩⟩)) }
  have he_prod (s : Finset γ.pts) : lebesguePoissonExp φ (e s).1 = ∏ p ∈ s, φ p.1 := by
    change lebesguePoissonExp φ (FinitePlatoSpace.ofFinset (s.image Subtype.val) _) = _
    rw [lebesguePoissonExp_def, FinitePlatoSpace.toFinset_ofFinset]
    exact Finset.prod_image fun _ _ _ _ h ↦ Subtype.ext h
  have hs_fin : Summable (fun s : Finset γ.pts ↦ ∏ p ∈ s, φ p.1) := Summable.of_norm
    ((e.summable_iff (f := fun ξ ↦ ‖lebesguePoissonExp φ ξ.1‖)).mpr hs_norm |>.congr fun s ↦
      by simp only [Function.comp_apply, he_prod])
  rw [bogoliubovIntegrandPi_def, tprod_one_add hs_fin, kTransformPi_def,
    ← e.tsum_eq (fun ξ : FinSub γ ↦ lebesguePoissonExp φ ξ.1)]
  exact tsum_congr he_prod

private lemma kTransformPiENN_enorm_lebesguePoissonExp {d : ℕ} (φ : PhaseSpace d → ℝ)
    (γ : PlatoSpace d) :
    kTransformPiENN (fun ξ ↦ ‖lebesguePoissonExp φ ξ‖ₑ) γ =
      ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) := by
  have heq_f : (fun ξ : FinitePlatoSpace d ↦ ‖lebesguePoissonExp φ ξ‖ₑ) =
      fun ξ ↦ ∏ p ∈ ξ.toFinset, ENNReal.ofReal |φ p| := funext fun ξ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, lebesguePoissonExp_def, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  rw [heq_f, kTransformPiENN_lebesguePoissonExp]
  exact tprod_congr fun p ↦ by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (abs_nonneg _)]

/-- `HasBogoliubovFunctionalPi μ φ` is equivalent to `e_ℒ(φ) ∈ L¹(Π_0, ρ_μ)` whenever `φ` is
measurable. -/
theorem integrable_lebesguePoissonExp_platoCorrMeasure_iff {d : ℕ}
    (μ : Measure (PlatoSpace d)) {φ : PhaseSpace d → ℝ} (hφ : Measurable φ) :
    Integrable (lebesguePoissonExp φ) (platoCorrMeasure μ) ↔ HasBogoliubovFunctionalPi μ φ := by
  have hmeas := measurable_lebesguePoissonExp hφ
  have heq : ∫⁻ ξ, ‖lebesguePoissonExp φ ξ‖ₑ ∂(platoCorrMeasure μ) =
      ∫⁻ γ, ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) ∂μ := by
    rw [lintegral_platoCorrMeasure μ hmeas.eNorm]
    exact lintegral_congr (kTransformPiENN_enorm_lebesguePoissonExp φ)
  rw [Integrable, and_iff_right hmeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm, heq,
    hasBogoliubovFunctionalPi_iff]

/-- Under `HasBogoliubovFunctionalPi μ φ`, the Bogoliubov integrand is `μ`-integrable and
`L_μ^Π(φ) = ∫ e_ℒ(φ) dρ_μ`. -/
theorem integral_lebesguePoissonExp_platoCorrMeasure_eq_bogoliubovFunctionalPi {d : ℕ}
    (μ : Measure (PlatoSpace d)) {φ : PhaseSpace d → ℝ} (hφ : Measurable φ)
    (hBogo : HasBogoliubovFunctionalPi μ φ) :
    Integrable (bogoliubovIntegrandPi φ) μ ∧
      ∫ ξ, lebesguePoissonExp φ ξ ∂(platoCorrMeasure μ) = bogoliubovFunctionalPi μ φ := by
  have hint_exp := (integrable_lebesguePoissonExp_platoCorrMeasure_iff μ hφ).mpr hBogo
  have hm_prod : Measurable fun γ : PlatoSpace d ↦ ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|) := by
    rw [show (fun γ : PlatoSpace d ↦ ∏' p : γ.pts, ENNReal.ofReal (1 + |φ p.1|)) =
        fun γ ↦ ∫⁻ ξ, ‖lebesguePoissonExp φ ξ‖ₑ ∂(platoKernel γ) from funext fun γ ↦ by
      rw [lintegral_platoKernel γ (measurable_lebesguePoissonExp hφ).eNorm,
        kTransformPiENN_enorm_lebesguePoissonExp]]
    exact (Measure.measurable_lintegral (measurable_lebesguePoissonExp hφ).eNorm).comp
      platoKernel.measurable
  have hae_eq : kTransformPi (lebesguePoissonExp φ) =ᵐ[μ] bogoliubovIntegrandPi φ :=
    (ae_lt_top hm_prod hBogo.ne).mono fun γ hγ ↦
      (kTransformPi_lebesguePoissonExp_eq_bogoliubov hγ).2
  refine ⟨(integrable_kTransformPi_of_integrable hint_exp).congr hae_eq, ?_⟩
  rw [integral_platoCorrMeasure_eq_integral_kTransformPi hint_exp, integral_congr_ae hae_eq,
    bogoliubovFunctionalPi_def]

private def platoSliceMeasure {d : ℕ} (σ : Measure (PhaseSpace d)) (n : ℕ) :
    Measure (FinitePlatoSpace d) :=
  ((n.factorial : ℝ≥0∞)⁻¹) •
    ((Measure.pi fun _ : Fin n ↦ σ).comap Subtype.val).map (tupleToFinitePlato n)

private lemma smul_platoCorr_eq_mul {d : ℕ} (μ : Measure (PlatoSpace d))
    (σ : Measure (PhaseSpace d)) (φ : PhaseSpace d → ℝ) :
    (fun ξ ↦ Real.toNNReal (platoCorrelationFun μ σ ξ) • lebesguePoissonExp φ ξ) =
      fun ξ ↦ platoCorrelationFun μ σ ξ * lebesguePoissonExp φ ξ := funext fun ξ ↦ by
  rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (platoCorrelationFun_nonneg _ _ _)]

private lemma integrable_comap_pinpointedTuple_iff_pi {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (n : ℕ)
    {f : (Fin n → PhaseSpace d) → ℝ} (hf : Measurable f) :
    Integrable (fun u : PinpointedTuple d n ↦ f u.1)
        ((Measure.pi fun _ : Fin n ↦ intensityMeasure lam m).comap Subtype.val) ↔
      Integrable f (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
  have hm₁ : AEStronglyMeasurable (fun u : PinpointedTuple d n ↦ f u.1)
      ((Measure.pi fun _ : Fin n ↦ intensityMeasure lam m).comap Subtype.val) :=
    (hf.comp continuous_subtype_val.measurable).aestronglyMeasurable
  rw [Integrable, Integrable, and_iff_right hm₁, and_iff_right hf.aestronglyMeasurable,
    hasFiniteIntegral_iff_eNorm, hasFiniteIntegral_iff_eNorm,
    lintegral_comap_pinpointedTuple_eq_pi lam m n (F := fun u ↦ ‖f u‖ₑ) hf.eNorm]

private lemma integral_comap_pinpointedTuple_eq_pi {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m] (n : ℕ)
    {f : (Fin n → PhaseSpace d) → ℝ} (hf : Measurable f)
    (hint : Integrable f (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m)) :
    (∫ u : PinpointedTuple d n, f u.1
        ∂((Measure.pi fun _ : Fin n ↦ intensityMeasure lam m).comap Subtype.val)) =
      ∫ u : Fin n → PhaseSpace d, f u ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ((integrable_comap_pinpointedTuple_iff_pi lam m n hf).mpr hint),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    lintegral_comap_pinpointedTuple_eq_pi lam m n hf.ennreal_ofReal,
    lintegral_comap_pinpointedTuple_eq_pi lam m n (F := fun u ↦ ENNReal.ofReal (-f u))
      hf.neg.ennreal_ofReal]

private lemma integrable_mul_lebesguePoissonExp {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m)
    {φ : PhaseSpace d → ℝ} (hφ : Measurable φ) (hBogo : HasBogoliubovFunctionalPi μ φ) :
    Integrable (fun ξ ↦ platoCorrelationFun μ (intensityMeasure lam m) ξ *
        lebesguePoissonExp φ ξ)
      (lebesguePoissonMeasurePi0 (intensityMeasure lam m)) := by
  have hint_exp := (integrable_lebesguePoissonExp_platoCorrMeasure_iff μ hφ).mpr hBogo
  rw [← withDensity_platoCorrelationFun_eq_platoCorrMeasure μ lam m hvel hfm hAC] at hint_exp
  exact smul_platoCorr_eq_mul μ (intensityMeasure lam m) φ ▸
    (integrable_withDensity_iff_integrable_smul
      (measurable_platoCorrelationFun μ (intensityMeasure lam m)).real_toNNReal).mp hint_exp

private lemma slice_mul_lebesguePoissonExp_eq {d : ℕ} (k : FinitePlatoSpace d → ℝ)
    (φ : PhaseSpace d → ℝ) (n : ℕ) (u : PinpointedTuple d n) :
    k (tupleToFinitePlato n u) * lebesguePoissonExp φ (tupleToFinitePlato n u) =
      (∏ i : Fin n, φ (u.1 i)) * platoNPointCorrelationFun k n u.1 := by
  classical
  rw [platoNPointCorrelationFun_of_injective k u.2, lebesguePoissonExp_def,
    toFinset_tupleToFinitePlato, Finset.prod_image fun _ _ _ _ h ↦ u.injective h, mul_comm]

private lemma slice_integrable_and_integral_eq {d : ℕ}
    (lam : Measure (PuncturedEuclidean d)) (m : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite lam] [SigmaFinite m] [NullSingletonClass m]
    {k : FinitePlatoSpace d → ℝ} (hk : Measurable k) {φ : PhaseSpace d → ℝ} (hφ : Measurable φ)
    (n : ℕ)
    (hint : Integrable (fun ξ ↦ k ξ * lebesguePoissonExp φ ξ)
      (platoSliceMeasure (intensityMeasure lam m) n)) :
    Integrable (fun p : Fin n → PhaseSpace d ↦
        (∏ i : Fin n, φ (p i)) * platoNPointCorrelationFun k n p)
      (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) ∧
    (∫ ξ, k ξ * lebesguePoissonExp φ ξ ∂(platoSliceMeasure (intensityMeasure lam m) n)) =
      ((n.factorial : ℝ)⁻¹) * ∫ p : Fin n → PhaseSpace d,
        (∏ i : Fin n, φ (p i)) * platoNPointCorrelationFun k n p
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) ∧
    (∫ ξ, ‖k ξ * lebesguePoissonExp φ ξ‖ ∂(platoSliceMeasure (intensityMeasure lam m) n)) =
      ((n.factorial : ℝ)⁻¹) * ∫ p : Fin n → PhaseSpace d,
        ‖(∏ i : Fin n, φ (p i)) * platoNPointCorrelationFun k n p‖
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
  let σ := intensityMeasure lam m
  have hk_slice_meas : Measurable fun p : Fin n → PhaseSpace d ↦
      (∏ i : Fin n, φ (p i)) * platoNPointCorrelationFun k n p :=
    (Finset.measurable_prod _ fun i _ ↦ hφ.comp (measurable_pi_apply i)).mul
      (measurable_platoNPointCorrelationFun hk n)
  have hprod_meas : Measurable fun ξ : FinitePlatoSpace d ↦ k ξ * lebesguePoissonExp φ ξ :=
    hk.mul (measurable_lebesguePoissonExp hφ)
  have hm_tuple : Measurable (tupleToFinitePlato (d := d) n) :=
    (FinitePlatoSpace.continuous_tupleToFinitePlato n).measurable
  have hm := (integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    (ENNReal.inv_lt_top.mpr (by positivity)).ne).mp hint
  have hm_map :=
    (integrable_map_measure hprod_meas.aestronglyMeasurable hm_tuple.aemeasurable).mp hm
  have hint_n := (integrable_comap_pinpointedTuple_iff_pi lam m n hk_slice_meas).mp
    (hm_map.congr (Filter.Eventually.of_forall fun u ↦ slice_mul_lebesguePoissonExp_eq k φ n u))
  have hint_eq {F : FinitePlatoSpace d → ℝ} (hFm : Measurable F)
      {G : (Fin n → PhaseSpace d) → ℝ} (hGm : Measurable G)
      (hFG : ∀ u : PinpointedTuple d n, F (tupleToFinitePlato n u) = G u.1)
      (hGint : Integrable G (Measure.pi fun _ : Fin n ↦ σ)) :
      (∫ ξ, F ξ ∂(platoSliceMeasure σ n)) =
        ((n.factorial : ℝ)⁻¹) *
          ∫ p : Fin n → PhaseSpace d, G p ∂(Measure.pi fun _ : Fin n ↦ σ) := by
    rw [platoSliceMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, integral_map hm_tuple.aemeasurable hFm.aestronglyMeasurable]
    congr 1; simp_rw [hFG]; exact integral_comap_pinpointedTuple_eq_pi lam m n hGm hGint
  exact ⟨hint_n, hint_eq hprod_meas hk_slice_meas (slice_mul_lebesguePoissonExp_eq k φ n) hint_n,
    hint_eq hprod_meas.norm hk_slice_meas.norm
      (fun u ↦ congrArg norm (slice_mul_lebesguePoissonExp_eq k φ n u)) hint_n.norm⟩

/-- **Proposition 3.25 (`\label{prop_bogo_pi}`, integrability and summability)**: under
`HasBogoliubovFunctionalPi μ φ`, each `n`-point correlation integrand is integrable against `σ^⊗n`
and the factorial series of `n`-point integrals is summable. -/
theorem summable_bogoliubovFunctionalPi_series {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m)
    {φ : PhaseSpace d → ℝ} (hφ : Measurable φ) (hBogo : HasBogoliubovFunctionalPi μ φ) :
    (∀ n : ℕ, Integrable (fun p : Fin n → PhaseSpace d ↦
        (∏ i : Fin n, φ (p i)) *
          platoNPointCorrelationFun (platoCorrelationFun μ (intensityMeasure lam m)) n p)
      (Measure.pi fun _ : Fin n ↦ intensityMeasure lam m)) ∧
    Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) *
      ∫ p : Fin n → PhaseSpace d,
        (∏ i : Fin n, φ (p i)) *
          platoNPointCorrelationFun (platoCorrelationFun μ (intensityMeasure lam m)) n p
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m) := by
  let σ := intensityMeasure lam m
  have hint_ℒ := integrable_mul_lebesguePoissonExp μ lam m hvel hfm hAC hφ hBogo
  rw [show lebesguePoissonMeasurePi0 σ = Measure.sum (platoSliceMeasure σ) from
    lebesguePoissonMeasurePi0_def σ] at hint_ℒ
  obtain ⟨hint_slices, hsum_norm⟩ := integrable_sum_measure_iff.mp hint_ℒ
  have hsl (n : ℕ) := slice_integrable_and_integral_eq lam m
    (measurable_platoCorrelationFun μ σ) hφ n (hint_slices n)
  refine ⟨fun n ↦ (hsl n).1, Summable.of_norm_bounded hsum_norm fun n ↦ ?_⟩
  have hfac_nn : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := by positivity
  refine le_trans ?_ (hsl n).2.2.symm.le
  rw [norm_mul, Real.norm_of_nonneg hfac_nn]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hfac_nn

/-- **Proposition 3.25**: the Bogoliubov functional is the generating
functional of the `n`-point correlation functions:
`L_μ^Π(φ) = ∑_{n=0}^∞ (1 / n!) ∫_{(ℝ^d_0 × ℝ^d)^n} ∏_{i=1}^n φ(p_i) k_μ^{(n)}(p) σ^⊗n(dp)`. -/
theorem bogoliubovFunctionalPi_eq_tsum {d : ℕ}
    (μ : Measure (PlatoSpace d)) (lam : Measure (PuncturedEuclidean d))
    (m : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsLocallyFiniteMeasure lam] [IsLocallyFiniteMeasure m]
    [NullSingletonClass m] (hvel : Integrable (fun v : PuncturedEuclidean d ↦ ‖v.val‖) lam)
    (hfm : IsLocallyFiniteMeasurePi0 (platoCorrMeasure μ)) (hAC : IsLocallyACPi μ lam m)
    {φ : PhaseSpace d → ℝ} (hφ : Measurable φ) (hBogo : HasBogoliubovFunctionalPi μ φ) :
    HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) *
      ∫ p : Fin n → PhaseSpace d,
        (∏ i : Fin n, φ (p i)) *
          platoNPointCorrelationFun (platoCorrelationFun μ (intensityMeasure lam m)) n p
        ∂(Measure.pi fun _ : Fin n ↦ intensityMeasure lam m))
      (bogoliubovFunctionalPi μ φ) := by
  let σ := intensityMeasure lam m
  have hk_meas := measurable_platoCorrelationFun μ σ
  have hint_ℒ := integrable_mul_lebesguePoissonExp μ lam m hvel hfm hAC hφ hBogo
  have hBogo_eq :=
    (integral_lebesguePoissonExp_platoCorrMeasure_eq_bogoliubovFunctionalPi μ hφ hBogo).2
  rw [← withDensity_platoCorrelationFun_eq_platoCorrMeasure μ lam m hvel hfm hAC] at hBogo_eq
  change ∫ ξ, lebesguePoissonExp φ ξ ∂((lebesguePoissonMeasurePi0 σ).withDensity
    fun ξ ↦ (Real.toNNReal (platoCorrelationFun μ σ ξ) : ℝ≥0∞)) = _ at hBogo_eq
  rw [integral_withDensity_eq_integral_smul hk_meas.real_toNNReal, smul_platoCorr_eq_mul]
    at hBogo_eq
  have hsum_eq : lebesguePoissonMeasurePi0 σ = Measure.sum (platoSliceMeasure σ) :=
    lebesguePoissonMeasurePi0_def σ
  rw [hsum_eq] at hint_ℒ
  have hhas := hasSum_integral_measure hint_ℒ
  rw [← hsum_eq, hBogo_eq] at hhas
  convert hhas using 1; ext n
  exact ((slice_integrable_and_integral_eq lam m hk_meas hφ n
    ((integrable_sum_measure_iff.mp hint_ℒ).1 n)).2.1).symm

end BogoliubovFunctional

end Papers.arxiv_2212_11902
