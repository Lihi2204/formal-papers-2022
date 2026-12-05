module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2210_10427.ContinuousAntisymmetry

import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Papers.arxiv_2210_10427.ContinuousWitnessSpeed
import Papers.arxiv_2210_10427.DiscreteWitness
import Papers.arxiv_2210_10427.PoissonRefreshEnv
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Continuous-Time Joint Non-Vacuity Witness

This module constructs a genuine, dynamic, everywhere right-continuous, space-time stationary, and
time-reversible continuous-time Boolean spin environment witness satisfying every hypothesis of
`continuous_antisymmetry` with `ε = 1/4` and nonzero asymptotic speeds `v(1/4) = 1/4`,
`v(-1/4) = -1/4`.

## Main declarations

- `Papers.«arxiv-2210.10427».exists_continuous_antisymmetry_witness`: non-vacuity of
  `continuous_antisymmetry` with nonzero speed on a dynamic right-continuous environment.

## Source correspondence

- `antisymmetry.tex`:
  - Theorem 1 continuous setting (L90–L102): joint non-vacuity on a genuinely dynamic,
    right-continuous, time-varying continuous-time environment
    (`exists_continuous_antisymmetry_witness`).
-/

@[expose] public section

namespace Papers.arxiv_2210_10427

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped Topology ENNReal NNReal

section ContinuousAntisymmetryWitness

private lemma poissonRefreshEnv_bernoulli34_dyn :
    let p34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let μ : Measure (ℤ → Bool) := (bernoulliMeasure true false p34).map (fun b (_ : ℤ) ↦ b)
    poissonRefreshMeasure μ {p | poissonRefreshEnv 0 p 0 ≠ poissonRefreshEnv 1 p 0} ≠ 0 := by
  intro p34 μ
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hconst : Measurable (fun (b : Bool) (_ : ℤ) ↦ b) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.map_apply hconst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let Q_r := poissonRefreshMeasure μ
  have hM_r := isPoissonRandomMeasure_poissonRefreshEnv μ
  have hbridge01 : ∀ᵐ p ∂Q_r,
      renewalCountNat (fun k w ↦ w.1 k) 0 p = 0 ∧
      renewalCountNat (fun k w ↦ w.1 k) 1 p =
        ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) p) (Set.Ioc 0 1)).toNNReal⌋₊ := by
    have hioc := ae_renewalArrivalMeasure_Ioc_eq_of_expMeasure (r := (1 : ℝ≥0))
      (iIndepFun_eval_infinitePi _)
      (fun k ↦ by simpa [NNReal.coe_one] using hasLaw_nnrealExp_coord k)
    have hiocP : ∀ᵐ p ∂Q_r, ∀ s : ℝ≥0,
        renewalArrivalMeasure (fun k (w' : ℕ → ℝ≥0) ↦ w' k) p.1 (Set.Ioc 0 s) =
          (renewalCountNat (fun k (w' : ℕ → ℝ≥0) ↦ w' k) s p.1 : ℝ≥0∞) := by
      rw [show Q_r = (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod
          (Measure.infinitePi fun _ : ℕ ↦ μ) from poissonRefreshMeasure_def μ]
      exact measurePreserving_fst.quasiMeasurePreserving.ae hioc
    filter_upwards [hiocP] with p hp
    have hcnt0 := renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 0 p
    have hcnt1 := renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 1 p
    have h0 := hp 0
    have h1 := hp 1
    simp only [Set.Ioc_self, measure_empty] at h0
    refine ⟨?_, ?_⟩
    · rw [hcnt0]; exact Nat.cast_eq_zero.mp h0.symm
    · rw [renewalArrivalMeasure_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst p, h1, hcnt1]; simp
  have hcnt1_pos :
      0 < Q_r {p | renewalCountNat (fun k w ↦ w.1 k) 0 p = 0 ∧
        renewalCountNat (fun k w ↦ w.1 k) 1 p = 1} := by
    have hhas := hM_r.hasLaw_natFloor (A := Set.Ioc 0 1) measurableSet_Ioc (by simp)
    have hae_eq : {p | renewalCountNat (fun k w ↦ w.1 k) 0 p = 0 ∧
          renewalCountNat (fun k w ↦ w.1 k) 1 p = 1} =ᵐ[Q_r]
        {p | ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) p) (Set.Ioc 0 1)).toNNReal⌋₊ = 1} := by
      filter_upwards [hbridge01] with p ⟨h0, h1⟩
      rw [h0, h1]; simp
    rw [measure_congr hae_eq]
    change 0 < poissonRefreshMeasure μ
      {p | ⌊((renewalArrivalMeasure (fun k w ↦ w.1 k) p) (Set.Ioc 0 1)).toNNReal⌋₊ = 1}
    rw [hhas.measure_eq (p := fun k : ℕ ↦ k = 1) (measurableSet_singleton 1)]
    have hvol : (nnvolume (Set.Ioc (0 : ℝ≥0) 1)).toNNReal = 1 := by simp
    rw [hvol, show {k : ℕ | k = 1} = {1} from rfl]
    exact pos_iff_ne_zero.mpr ((poissonMeasure_singleton_ne_zero_iff 1 1).mpr (Or.inl one_ne_zero))
  let E : Set ((ℕ → ℝ≥0) × (ℕ → ℤ → Bool)) :=
    {p | renewalCountNat (fun k w ↦ w.1 k) 0 p = 0 ∧
      renewalCountNat (fun k w ↦ w.1 k) 1 p = 1} ∩
      {p | p.2 0 0 = true ∧ p.2 1 0 = false}
  have hE_sub : E ⊆ {p | poissonRefreshEnv 0 p 0 ≠ poissonRefreshEnv 1 p 0} := by
    rintro p ⟨⟨h0, h1⟩, ht, hf⟩ heq
    simp only [poissonRefreshEnv_def] at heq
    rw [h0, h1, ht, hf] at heq
    exact Bool.false_ne_true heq.symm
  have hE_prod : E =
      {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
        renewalCountNat (fun k w' ↦ w' k) 1 w = 1} ×ˢ
      {ζ : ℕ → ℤ → Bool | ζ 0 0 = true ∧ ζ 1 0 = false} := by
    ext ⟨w, ζ⟩
    simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]
    rw [renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 0 (w, ζ),
      renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 1 (w, ζ)]
  have hcnt_pos' : 0 < Q_w {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
      renewalCountNat (fun k w' ↦ w' k) 1 w = 1} := by
    have hp := Measure.prod_prod (μ := Q_w) (ν := Measure.infinitePi fun _ : ℕ ↦ μ)
      {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
        renewalCountNat (fun k w' ↦ w' k) 1 w = 1} Set.univ
    rw [measure_univ, mul_one] at hp
    have heq : {p : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) |
        renewalCountNat (fun k w ↦ w.1 k) 0 p = 0 ∧
        renewalCountNat (fun k w ↦ w.1 k) 1 p = 1} =
        {w : ℕ → ℝ≥0 | renewalCountNat (fun k w' ↦ w' k) 0 w = 0 ∧
          renewalCountNat (fun k w' ↦ w' k) 1 w = 1} ×ˢ Set.univ := by
      ext ⟨w, ζ⟩
      simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true]
      rw [renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 0 (w, ζ),
        renewalCountNat_comp (fun k (w' : ℕ → ℝ≥0) ↦ w' k) Prod.fst 1 (w, ζ)]
    rw [show Q_r = poissonRefreshMeasure μ from rfl, poissonRefreshMeasure_def] at hcnt1_pos
    change 0 < (Q_w.prod (Measure.infinitePi fun _ : ℕ ↦ μ)) _ at hcnt1_pos
    rw [← hp, ← heq]
    exact hcnt1_pos
  have hζ_pos' : 0 < (Measure.infinitePi fun _ : ℕ ↦ μ)
      {ζ : ℕ → ℤ → Bool | ζ 0 0 = true ∧ ζ 1 0 = false} := by
    have hind := (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).indepFun (by decide : (0 : ℕ) ≠ 1)
      |>.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    change 0 < (Measure.infinitePi fun _ : ℕ ↦ μ)
        (((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 0)) ⁻¹' {true} ∩
         ((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 1)) ⁻¹' {false})
    rw [hind.measure_inter_preimage_eq_mul {true} {false} (measurableSet_singleton true)
      (measurableSet_singleton false)]
    have hmt : μ {ζ : ℤ → Bool | ζ 0 = true} = (unitInterval.toNNReal p34 : ℝ≥0) := by
      have hpre : {ζ : ℤ → Bool | ζ 0 = true} = (fun ζ : ℤ → Bool ↦ ζ 0) ⁻¹' {true} := rfl
      have hcomp : (fun ζ : ℤ → Bool ↦ ζ 0) ∘ (fun b (_ : ℤ) ↦ b) = id := rfl
      dsimp only [μ]
      rw [hpre, Measure.map_apply hconst
          ((measurableSet_singleton true).preimage (measurable_pi_apply 0)),
        ← Set.preimage_comp, hcomp, Set.preimage_id,
        bernoulliMeasure_apply_of_mem_of_notMem p34 (measurableSet_singleton true)
          rfl Bool.false_ne_true]
    have hmf : μ {ζ : ℤ → Bool | ζ 0 = false} =
        (unitInterval.toNNReal (unitInterval.symm p34) : ℝ≥0) := by
      have hpre : {ζ : ℤ → Bool | ζ 0 = false} = (fun ζ : ℤ → Bool ↦ ζ 0) ⁻¹' {false} := rfl
      have hcomp : (fun ζ : ℤ → Bool ↦ ζ 0) ∘ (fun b (_ : ℤ) ↦ b) = id := rfl
      dsimp only [μ]
      rw [hpre, Measure.map_apply hconst
          ((measurableSet_singleton false).preimage (measurable_pi_apply 0)),
        ← Set.preimage_comp, hcomp, Set.preimage_id,
        bernoulliMeasure_apply_of_notMem_of_mem p34 (measurableSet_singleton false)
          Bool.false_ne_true.symm rfl]
    have hm0 : (Measure.infinitePi fun _ : ℕ ↦ μ)
        (((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 0)) ⁻¹' {true}) =
        (unitInterval.toNNReal p34 : ℝ≥0) := by
      have hpre : ((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 0)) ⁻¹' {true} =
          (fun ζ : ℕ → ℤ → Bool ↦ ζ 0) ⁻¹' {ζ : ℤ → Bool | ζ 0 = true} := rfl
      have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = true} :=
        (measurableSet_singleton true).preimage (measurable_pi_apply 0)
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hset,
        Measure.infinitePi_map_eval, hmt]
    have hm1 : (Measure.infinitePi fun _ : ℕ ↦ μ)
        (((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 1)) ⁻¹' {false}) =
        (unitInterval.toNNReal (unitInterval.symm p34) : ℝ≥0) := by
      have hpre : ((fun f : ℤ → Bool ↦ f 0) ∘ (fun ζ : ℕ → ℤ → Bool ↦ ζ 1)) ⁻¹' {false} =
          (fun ζ : ℕ → ℤ → Bool ↦ ζ 1) ⁻¹' {ζ : ℤ → Bool | ζ 0 = false} := rfl
      have hset : MeasurableSet {ζ : ℤ → Bool | ζ 0 = false} :=
        (measurableSet_singleton false).preimage (measurable_pi_apply 0)
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 1) hset,
        Measure.infinitePi_map_eval, hmf]
    rw [hm0, hm1]
    refine ENNReal.mul_pos ?_ ?_
    · rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal]
      norm_num [p34]
    · rw [ne_eq, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero, unitInterval.coe_toNNReal]
      norm_num [p34, unitInterval.coe_symm_eq]
  have hE_pos : 0 < Q_r E := by
    dsimp only [Q_r]
    rw [poissonRefreshMeasure_def, hE_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hcnt_pos'.ne' hζ_pos'.ne'
  exact (lt_of_lt_of_le hE_pos (measure_mono hE_sub)).ne'

/-- **Continuous-time joint non-vacuity witness**: there exists a dynamic (non-constant in time),
everywhere right-continuous, space-time stationary, and time-reversible continuous-time Boolean spin
environment, together with an independent unit-rate Poisson clock `M` and i.i.d. uniform coin flips
`U`, satisfying every hypothesis of `continuous_antisymmetry` with `ε = 1/4` and nonzero speeds
`v(1/4) = 1/4`, `v(-1/4) = -1/4`. -/
theorem exists_continuous_antisymmetry_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (η : ℝ≥0 → Ω → ℤ → Bool) (U : ℕ → Ω → ℝ) (M : Ω → Measure ℝ≥0) (ε v₁ v₂ : ℝ),
      IsProbabilityMeasure P ∧
      (∀ t, Measurable (η t)) ∧ (∀ ω, IsRightContinuous (fun t ↦ η t ω)) ∧
      IsStationaryContEnv P η ∧ IsReversibleContEnv P η ∧
      (∀ n, Measurable (U n)) ∧ (∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P) ∧
      iIndepFun U P ∧ IsPoissonRandomMeasure P M nnvolume ∧
      IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P ∧
      IndepFun M (fun ω t ↦ η t ω) P ∧
      TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk ε η U M 0 t ω : ℝ) / (t : ℝ))
        atTop (fun _ ↦ v₁) ∧
      TendstoInMeasure P (fun (t : ℝ≥0) ω ↦ (contWalk (-ε) η U M 0 t ω : ℝ) / (t : ℝ))
        atTop (fun _ ↦ v₂) ∧
      v₁ ≠ 0 ∧ v₂ = -v₁ ∧
      P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
  let p34 : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let μ : Measure (ℤ → Bool) := (bernoulliMeasure true false p34).map (fun b (_ : ℤ) ↦ b)
  let Ω_c := (ℕ → ℝ≥0) × (ℕ → ℝ≥0)
  let Ω_z := (ℕ → ℤ → Bool) × (ℕ → unitInterval)
  let Q_w : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
  let Q_u : Measure (ℕ → unitInterval) :=
    Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
  have : IsProbabilityMeasure (nnrealExpMeasure (1 : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure zero_lt_one
  have hconst : Measurable (fun (b : Bool) (_ : ℤ) ↦ b) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_id
  have : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ]
    rw [Measure.map_apply hconst MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure Q_w := inferInstance
  have : IsProbabilityMeasure Q_u := inferInstance
  let P_c : Measure Ω_c := Q_w.prod Q_w
  let P_z : Measure Ω_z := (Measure.infinitePi fun _ : ℕ ↦ μ).prod Q_u
  let P : Measure (Ω_c × Ω_z) := P_c.prod P_z
  let η : ℝ≥0 → (Ω_c × Ω_z) → ℤ → Bool := fun t ω ↦ poissonRefreshEnv t (ω.1.1, ω.2.1)
  let M : (Ω_c × Ω_z) → Measure ℝ≥0 := fun ω ↦ renewalArrivalMeasure (fun k w ↦ w k) ω.1.2
  let U : ℕ → (Ω_c × Ω_z) → ℝ := fun n ω ↦ (ω.2.2 n : ℝ)
  let toRef : Ω_c × Ω_z → (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) := fun ω ↦ (ω.1.1, ω.2.1)
  have htoRef_meas : Measurable toRef :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have htoRef_mp : MeasurePreserving toRef P (poissonRefreshMeasure μ) := by
    refine ⟨htoRef_meas, ?_⟩
    rw [poissonRefreshMeasure_def]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    rw [Measure.map_apply htoRef_meas (hA.prod hB)]
    have hpre : toRef ⁻¹' (A ×ˢ B) = (A ×ˢ Set.univ) ×ˢ (B ×ˢ Set.univ) := by
      ext ⟨⟨w₁, w₂⟩, ⟨ζ, u⟩⟩; simp [toRef]
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ,
      measure_univ, mul_one, mul_one, Measure.prod_prod]
  have hμ_shift : ∀ x : ℤ, μ.map (shiftConfig x) = μ := fun x ↦ by
    dsimp only [μ]
    have hconst : Measurable (fun (b : Bool) (_ : ℤ) ↦ b) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_map (measurable_shiftConfig x) hconst]
    rfl
  have hη_meas : ∀ t, Measurable (η t) := fun t ↦ (measurable_poissonRefreshEnv t).comp htoRef_meas
  have hη_rc : ∀ ω, IsRightContinuous (fun t ↦ η t ω) := fun ω ↦
    isRightContinuous_poissonRefreshEnv (toRef ω)
  have hη_stat : IsStationaryContEnv P η := by
    intro t x
    have hid := (isStationaryContEnv_poissonRefreshEnv μ hμ_shift) t x
    have hm1 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦
        contEnvShift t x (fun s ↦ poissonRefreshEnv s p) :=
      (measurable_contEnvShift t x).comp (measurable_pi_iff.mpr measurable_poissonRefreshEnv)
    have hm2 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦
        fun s ↦ poissonRefreshEnv s p :=
      measurable_pi_iff.mpr measurable_poissonRefreshEnv
    refine ⟨(hm1.comp htoRef_meas).aemeasurable, (hm2.comp htoRef_meas).aemeasurable, ?_⟩
    change P.map ((fun p ↦ contEnvShift t x (fun s ↦ poissonRefreshEnv s p)) ∘ toRef) =
      P.map ((fun p s ↦ poissonRefreshEnv s p) ∘ toRef)
    rw [← Measure.map_map hm1 htoRef_meas, ← Measure.map_map hm2 htoRef_meas, htoRef_mp.map_eq,
      hid.map_eq]
  have hη_rev : IsReversibleContEnv P η := by
    intro T hT
    have hid := isReversibleContEnv_poissonRefreshEnv μ T hT
    have hm1 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦
        contEnvRev T (fun s ↦ poissonRefreshEnv s p) :=
      (measurable_contEnvRev T).comp (measurable_pi_iff.mpr measurable_poissonRefreshEnv)
    have hm2 : Measurable fun p : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) ↦
        contEnvRestrict T (fun s ↦ poissonRefreshEnv s p) :=
      (measurable_contEnvRestrict T).comp (measurable_pi_iff.mpr measurable_poissonRefreshEnv)
    refine ⟨(hm1.comp htoRef_meas).aemeasurable, (hm2.comp htoRef_meas).aemeasurable, ?_⟩
    change P.map ((fun p ↦ contEnvRev T (fun s ↦ poissonRefreshEnv s p)) ∘ toRef) =
      P.map ((fun p ↦ contEnvRestrict T (fun s ↦ poissonRefreshEnv s p)) ∘ toRef)
    rw [← Measure.map_map hm1 htoRef_meas, ← Measure.map_map hm2 htoRef_meas, htoRef_mp.map_eq,
      hid.map_eq]
  have hU_meas : ∀ n, Measurable (U n) := fun n ↦
    measurable_subtype_coe.comp ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))
  have hU_mp : MeasurePreserving (Prod.snd ∘ Prod.snd : Ω_c × Ω_z → ℕ → unitInterval) P Q_u :=
    measurePreserving_snd.comp measurePreserving_snd
  have hU_unif : ∀ n, pdf.IsUniform (U n) (Set.Icc (0 : ℝ) 1) P := fun n ↦ by
    refine ⟨(hU_meas n).aemeasurable, ?_⟩
    have hcomp : U n = ((↑) : unitInterval → ℝ) ∘ (fun u : ℕ → unitInterval ↦ u n) ∘
        (Prod.snd ∘ Prod.snd) := rfl
    rw [hcomp, ← Measure.map_map measurable_subtype_coe
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd)),
      ← Measure.map_map (measurable_pi_apply n) (measurable_snd.comp measurable_snd), hU_mp.map_eq]
    have hcomp2 : (fun u : ℕ → unitInterval ↦ (u n : ℝ)) =
        ((↑) : unitInterval → ℝ) ∘ fun u : ℕ → unitInterval ↦ u n := rfl
    have hmp := (isUniform_unitInterval_infinitePi (ι := ℕ) n).map_eq
    rw [hcomp2, ← Measure.map_map measurable_subtype_coe (measurable_pi_apply n)] at hmp
    exact hmp
  have hU_indep : iIndepFun U P := by
    have hm : ∀ n, Measurable (U n) := hU_meas
    have hi : iIndepFun (fun n (u : ℕ → unitInterval) ↦ (u n : ℝ)) Q_u :=
      iIndepFun_infinitePi fun _ ↦ measurable_subtype_coe
    have hin : ∀ n, Measurable fun u : ℕ → unitInterval ↦ (u n : ℝ) := fun n ↦
      measurable_subtype_coe.comp (measurable_pi_apply n)
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map hm]
    have hcomp : (fun ω n ↦ U n ω) = (fun (u : ℕ → unitInterval) n ↦ (u n : ℝ)) ∘
        (Prod.snd ∘ Prod.snd) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hin)
        (measurable_snd.comp measurable_snd), hU_mp.map_eq,
      (iIndepFun_iff_map_fun_eq_infinitePi_map hin).mp hi]
    congr 1
    funext n
    have hn_eq : U n = (fun u : ℕ → unitInterval ↦ (u n : ℝ)) ∘ (Prod.snd ∘ Prod.snd) := rfl
    rw [hn_eq, ← Measure.map_map (hin n) (measurable_snd.comp measurable_snd), hU_mp.map_eq]
  have hM_meas : Measurable M :=
    (measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k).comp
      (measurable_snd.comp measurable_fst)
  have hM : IsPoissonRandomMeasure P M nnvolume := by
    have hM₀ : Measurable (renewalArrivalMeasure fun k (v : ℕ → ℝ≥0) ↦ v k) :=
      measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k
    have hid : IdentDistrib (renewalArrivalMeasure fun k (v : ℕ → ℝ≥0) ↦ v k) M Q_w P := by
      refine ⟨hM₀.aemeasurable, hM_meas.aemeasurable, ?_⟩
      have hcomp : M = (renewalArrivalMeasure fun k (v : ℕ → ℝ≥0) ↦ v k) ∘
          (Prod.snd ∘ Prod.fst) := rfl
      have hmp : MeasurePreserving (Prod.snd ∘ Prod.fst : Ω_c × Ω_z → ℕ → ℝ≥0) P Q_w :=
        measurePreserving_snd.comp measurePreserving_fst
      rw [hcomp, ← Measure.map_map hM₀ (measurable_snd.comp measurable_fst), hmp.map_eq]
    exact isPoissonRandomMeasure_nnrealExp_pi.of_identDistrib hM_meas hid
  have hUMη_indep : IndepFun (fun ω n ↦ U n ω) (fun ω ↦ (M ω, fun t ↦ η t ω)) P := by
    have hpair := indepFun_prod_pair (f₁ := fun _ : Ω_c ↦ ()) (g₁ := (id : Ω_c → Ω_c))
      (f₂ := (Prod.snd : Ω_z → ℕ → unitInterval)) (g₂ := (Prod.fst : Ω_z → ℕ → ℤ → Bool))
      measurable_const measurable_id measurable_snd measurable_fst
      (indepFun_const_left (μ := P_c) () id)
      (indepFun_prod (μ := Measure.infinitePi fun _ : ℕ ↦ μ) (ν := Q_u)
        (measurable_id : Measurable (id : (ℕ → ℤ → Bool) → ℕ → ℤ → Bool))
        (measurable_id : Measurable (id : (ℕ → unitInterval) → ℕ → unitInterval))).symm
    let pL : Unit × (ℕ → unitInterval) → (ℕ → ℝ) := fun q n ↦ (q.2 n : ℝ)
    let pR : Ω_c × (ℕ → ℤ → Bool) → Measure ℝ≥0 × (ℝ≥0 → ℤ → Bool) := fun q ↦
      (renewalArrivalMeasure (fun k w ↦ w k) q.1.2, fun t ↦ poissonRefreshEnv t (q.1.1, q.2))
    have hpL : Measurable pL :=
      measurable_pi_iff.mpr fun n ↦ measurable_subtype_coe.comp
        ((measurable_pi_apply n).comp measurable_snd)
    have hpR : Measurable pR :=
      ((measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k).comp
        (measurable_snd.comp measurable_fst)).prodMk
        (measurable_pi_iff.mpr fun t ↦ (measurable_poissonRefreshEnv t).comp
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hpair.comp hpL hpR
  have hMη_indep : IndepFun M (fun ω t ↦ η t ω) P := by
    have hpair := indepFun_prod_pair (f₁ := (Prod.snd : Ω_c → ℕ → ℝ≥0))
      (g₁ := (Prod.fst : Ω_c → ℕ → ℝ≥0))
      (f₂ := fun _ : Ω_z ↦ ()) (g₂ := (Prod.fst : Ω_z → ℕ → ℤ → Bool))
      measurable_snd measurable_fst measurable_const measurable_fst
      (indepFun_prod (μ := Q_w) (ν := Q_w)
        (measurable_id : Measurable (id : (ℕ → ℝ≥0) → ℕ → ℝ≥0))
        (measurable_id : Measurable (id : (ℕ → ℝ≥0) → ℕ → ℝ≥0))).symm
      (indepFun_const_left (μ := P_z) () (Prod.fst : Ω_z → ℕ → ℤ → Bool))
    let pL : (ℕ → ℝ≥0) × Unit → Measure ℝ≥0 := fun q ↦
      renewalArrivalMeasure (fun k w ↦ w k) q.1
    let pR : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) → (ℝ≥0 → ℤ → Bool) := fun q t ↦ poissonRefreshEnv t q
    have hpL : Measurable pL :=
      (measurable_renewalArrivalMeasure fun k ↦ measurable_pi_apply k).comp measurable_fst
    have hpR : Measurable pR := measurable_pi_iff.mpr measurable_poissonRefreshEnv
    exact hpair.comp hpL hpR
  have hv₁ := tendstoInMeasure_contWalk_witness (1 / 4) (by norm_num) (by norm_num)
  have hv₂ := tendstoInMeasure_contWalk_witness (-(1 / 4)) (by norm_num) (by norm_num)
  have hdyn : P {ω | η 0 ω 0 ≠ η 1 ω 0} ≠ 0 := by
    have hpre : {ω : Ω_c × Ω_z | η 0 ω 0 ≠ η 1 ω 0} =
        toRef ⁻¹' {p | poissonRefreshEnv 0 p 0 ≠ poissonRefreshEnv 1 p 0} := rfl
    have hm_set : MeasurableSet {p : (ℕ → ℝ≥0) × (ℕ → ℤ → Bool) |
        poissonRefreshEnv 0 p 0 ≠ poissonRefreshEnv 1 p 0} :=
      (measurableSet_eq_fun ((measurable_pi_apply 0).comp (measurable_poissonRefreshEnv 0))
        ((measurable_pi_apply 0).comp (measurable_poissonRefreshEnv 1))).compl
    rw [hpre, ← Measure.map_apply htoRef_meas hm_set, htoRef_mp.map_eq]
    exact poissonRefreshEnv_bernoulli34_dyn
  refine ⟨Ω_c × Ω_z, inferInstance, P, η, U, M, 1 / 4, 1 / 4, -(1 / 4), inferInstance,
    hη_meas, hη_rc, hη_stat, hη_rev, hU_meas, hU_unif, hU_indep, hM, hUMη_indep, hMη_indep,
    hv₁, hv₂, by norm_num, rfl, hdyn⟩

end ContinuousAntisymmetryWitness

end Papers.arxiv_2210_10427
