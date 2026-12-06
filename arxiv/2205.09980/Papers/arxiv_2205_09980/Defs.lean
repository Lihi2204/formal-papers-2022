module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dennis Nieman, Michel Mandjes, Liron
   Ravner, "Input estimation from discrete workload observations in a L\'evy-driven storage
   system", arXiv:2205.09980, https://arxiv.org/abs/2205.09980, DOI:
   https://doi.org/10.1016/j.spl.2024.110250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.StorageWorkload

import PaperLib.Probability.LevyProcess.CanonicalScaleFunction
import PaperLib.Probability.LevyProcess.SkorokhodDifferential
import Mathlib.MeasureTheory.Function.Floor

/-!
# Definitions and Basic API for Discrete Storage-Workload Input Estimation

Core mathematical definitions and pathwise/measurability API for Nieman, Mandjes, and Ravner's
estimation of the storage Laplace exponent $\varphi(\alpha)$ from equidistant workload
observations. All declarations lie in `namespace Papers.«arxiv-2205.09980»` under standard Lean
axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_09980

/-! ### Storage Laplace Exponent, Inverse, and Workload -/

section ExponentAndWorkload

/-- Storage Laplace exponent `φ(α) = α - ∫_{x > 0} (1 - exp (-α * x)) dQ` of `t - J t`. -/
def levyExponent (Q : Measure ℝ) (α : ℝ) : ℝ :=
  ProbabilityTheory.subordinatorStorageExponent Q α
theorem levyExponent_def (Q : Measure ℝ) :
    levyExponent Q = ProbabilityTheory.subordinatorStorageExponent Q := by ext α; rw [levyExponent]
@[simp] theorem levyExponent_apply (Q : Measure ℝ) (α : ℝ) :
    levyExponent Q α = ProbabilityTheory.subordinatorStorageExponent Q α := by rw [levyExponent]
theorem levyExponent_zero (Q : Measure ℝ) : levyExponent Q 0 = 0 := by simp

/-- Right inverse `ψ(ξ)` of the storage Laplace exponent `levyExponent Q`. -/
def levyExponentInv (Q : Measure ℝ) (ξ : ℝ) : ℝ :=
  ProbabilityTheory.laplaceRightInverse (levyExponent Q) ξ
theorem levyExponentInv_def (Q : Measure ℝ) :
    levyExponentInv Q = ProbabilityTheory.laplaceRightInverse (levyExponent Q) := by
  ext ξ; rw [levyExponentInv]
@[simp] theorem levyExponentInv_apply (Q : Measure ℝ) (ξ : ℝ) :
    levyExponentInv Q ξ = ProbabilityTheory.laplaceRightInverse (levyExponent Q) ξ := by
  rw [levyExponentInv]
theorem levyExponentInv_eq_laplaceRightInverse (Q : Measure ℝ) (ξ : ℝ) :
    levyExponentInv Q ξ = ProbabilityTheory.laplaceRightInverse
      (ProbabilityTheory.subordinatorStorageExponent Q) ξ := by
  rw [levyExponentInv_apply, levyExponent_def]

/-- Storage workload process `V(t)` with initial content `v₀` and cumulative input `J`. -/
def workload {Ω : Type*} (v₀ : ℝ) (J : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.storageWorkload v₀ J t ω
theorem workload_def {Ω : Type*} (v₀ : ℝ) (J : ℝ → Ω → ℝ) :
    workload v₀ J = ProbabilityTheory.storageWorkload v₀ J := by ext t ω; rw [workload]
theorem workload_apply {Ω : Type*} (v₀ : ℝ) (J : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    workload v₀ J t ω = ProbabilityTheory.storageWorkload v₀ J t ω := by rw [workload]
theorem workload_zero {Ω : Type*} {v₀ : ℝ} {J : ℝ → Ω → ℝ} {ω : Ω}
    (hv₀ : 0 ≤ v₀) (hJ0 : J 0 ω = 0) : workload v₀ J 0 ω = v₀ := by
  rw [workload_apply]; exact ProbabilityTheory.storageWorkload_zero hv₀ hJ0
theorem workload_nonneg {Ω : Type*} {v₀ : ℝ} {J : ℝ → Ω → ℝ} {t : ℝ} {ω : Ω}
    (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) ω)) (ht : 0 ≤ t) : 0 ≤ workload v₀ J t ω := by
  rw [workload_apply]; exact ProbabilityTheory.storageWorkload_nonneg hJ ht

/-- Joint measurability of `(x, ω, t) ↦ workload x J (max t 0) ω` for a càdlàg Lévy process. -/
theorem measurable_workload_uncurry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {J : ℝ → Ω → ℝ} (hJ : ProbabilityTheory.IsLevyProcess P J) :
    Measurable (fun p : ℝ × Ω × ℝ ↦ workload p.1 J (max p.2.2 0) p.2.1) := by
  have hsnd : Measurable (fun p : ℝ × Ω × ℝ ↦ p.2) := measurable_snd
  have hmY := (ProbabilityTheory.isLevyProcess_sub_id hJ).measurable_uncurry.comp hsnd
  have hmS := (ProbabilityTheory.isLevyProcess_sub_id hJ).measurable_sInf_uncurry.comp hsnd
  rw [show (fun p : ℝ × Ω × ℝ ↦ workload p.1 J (max p.2.2 0) p.2.1) =
      fun p : ℝ × Ω × ℝ ↦ max (p.1 + (J (max p.2.2 0) p.2.1 - max p.2.2 0))
        ((J (max p.2.2 0) p.2.1 - max p.2.2 0) -
          sInf ((fun s ↦ J s p.2.1 - s) '' Icc 0 (max p.2.2 0))) from funext fun ⟨x, ω, t⟩ ↦ by
    rw [workload_apply, ProbabilityTheory.storageWorkload_apply,
      ProbabilityTheory.skorokhodReflect_eq_max_sub_sInf]]
  exact (measurable_fst.add hmY).max (hmY.sub hmS)

end ExponentAndWorkload

/-! ### Probing Times and Nearest-Grid Rounding -/

section ProbeTimes

/-- Cumulative probing time `S_n = ∑_{j < n} max (T_j) 0` formed from inter-probe times `T`. -/
def probeTime {ΩT : Type*} (T : ℕ → ΩT → ℝ) (n : ℕ) (ωT : ΩT) : ℝ :=
  ∑ j ∈ Finset.range n, max (T j ωT) 0
theorem probeTime_def {ΩT : Type*} (T : ℕ → ΩT → ℝ) :
    probeTime T = fun n ωT ↦ ∑ j ∈ Finset.range n, max (T j ωT) 0 := by ext n ωT; rw [probeTime]
theorem probeTime_apply {ΩT : Type*} (T : ℕ → ΩT → ℝ) (n : ℕ) (ωT : ΩT) :
    probeTime T n ωT = ∑ j ∈ Finset.range n, max (T j ωT) 0 := by rw [probeTime]
@[simp] theorem probeTime_zero {ΩT : Type*} (T : ℕ → ΩT → ℝ) (ωT : ΩT) :
    probeTime T 0 ωT = 0 := by simp [probeTime_apply]
@[simp] theorem probeTime_succ {ΩT : Type*} (T : ℕ → ΩT → ℝ) (n : ℕ) (ωT : ΩT) :
    probeTime T (n + 1) ωT = probeTime T n ωT + max (T n ωT) 0 := by
  simp [probeTime_apply, Finset.sum_range_succ]
theorem probeTime_nonneg {ΩT : Type*} (T : ℕ → ΩT → ℝ) (n : ℕ) (ωT : ΩT) :
    0 ≤ probeTime T n ωT := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
theorem probeTime_eq_sum_of_nonneg {ΩT : Type*} {T : ℕ → ΩT → ℝ} {n : ℕ} {ωT : ΩT}
    (hT : ∀ j < n, 0 ≤ T j ωT) : probeTime T n ωT = ∑ j ∈ Finset.range n, T j ωT := by
  rw [probeTime_apply]; exact Finset.sum_congr rfl fun j hj ↦
    max_eq_left (hT j (Finset.mem_range.mp hj))
theorem monotone_probeTime {ΩT : Type*} (T : ℕ → ΩT → ℝ) (ωT : ΩT) :
    Monotone (fun n ↦ probeTime T n ωT) := monotone_nat_of_le_succ fun n ↦ by
  rw [probeTime_succ]; exact le_add_of_nonneg_right (le_max_right _ _)
@[fun_prop] theorem measurable_probeTime {ΩT : Type*} [MeasurableSpace ΩT]
    {T : ℕ → ΩT → ℝ} (hT : ∀ j, Measurable (T j)) (n : ℕ) : Measurable (probeTime T n) := by
  simp_rw [probeTime_def]; exact Finset.measurable_sum _ fun j _ ↦ (hT j).max measurable_const

/-- Nearest-grid index `⌊t / Δ + 1 / 2⌋₊` clamped to `ℕ`. -/
def roundedProbeIndex (Δ t : ℝ) : ℕ := Int.toNat ⌊t / Δ + 1 / 2⌋
theorem roundedProbeIndex_def (Δ : ℝ) :
    roundedProbeIndex Δ = fun t ↦ Int.toNat ⌊t / Δ + 1 / 2⌋ := by ext t; rw [roundedProbeIndex]
theorem roundedProbeIndex_apply (Δ t : ℝ) :
    roundedProbeIndex Δ t = Int.toNat ⌊t / Δ + 1 / 2⌋ := by rw [roundedProbeIndex]
@[simp] theorem roundedProbeIndex_zero (Δ : ℝ) : roundedProbeIndex Δ 0 = 0 := by
  rw [roundedProbeIndex_apply, zero_div, zero_add, Int.floor_eq_iff.mpr (by norm_num :
    ((0 : ℤ) : ℝ) ≤ 1 / 2 ∧ 1 / 2 < ((0 : ℤ) : ℝ) + 1)]; rfl
theorem monotone_roundedProbeIndex {Δ : ℝ} (hΔ : 0 ≤ Δ) : Monotone (roundedProbeIndex Δ) :=
  fun _ _ h ↦ by
    simp only [roundedProbeIndex_apply]
    exact Int.toNat_le_toNat (Int.floor_mono (by linarith [div_le_div_of_nonneg_right h hΔ]))
theorem monotoneOn_roundedProbeIndex {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    MonotoneOn (roundedProbeIndex Δ) (Ici 0) := (monotone_roundedProbeIndex hΔ).monotoneOn _
@[fun_prop] theorem measurable_roundedProbeIndex (Δ : ℝ) :
    Measurable (roundedProbeIndex Δ) := by
  simp_rw [roundedProbeIndex_def]
  exact (measurable_of_countable (Int.toNat : ℤ → ℕ)).comp
    (Int.measurable_floor.comp ((measurable_id.div_const Δ).add_const (1 / 2 : ℝ)))

/-- Nearest grid time `Δ * roundedProbeIndex Δ t` to `t`. -/
def roundedProbeTime (Δ t : ℝ) : ℝ := Δ * (roundedProbeIndex Δ t : ℝ)
theorem roundedProbeTime_def (Δ : ℝ) :
    roundedProbeTime Δ = fun t ↦ Δ * (roundedProbeIndex Δ t : ℝ) := by ext t; rw [roundedProbeTime]
theorem roundedProbeTime_apply (Δ t : ℝ) :
    roundedProbeTime Δ t = Δ * (roundedProbeIndex Δ t : ℝ) := by rw [roundedProbeTime]
@[simp] theorem roundedProbeTime_zero (Δ : ℝ) : roundedProbeTime Δ 0 = 0 := by
  simp [roundedProbeTime_apply]
theorem roundedProbeTime_eq_nat_mul (Δ t : ℝ) :
    roundedProbeTime Δ t = (Int.toNat ⌊t / Δ + 1 / 2⌋ : ℝ) * Δ := by
  rw [roundedProbeTime_apply, roundedProbeIndex_apply, mul_comm]
theorem roundedProbeTime_nonneg (Δ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ roundedProbeTime Δ t := by
  rw [roundedProbeTime_apply]
  rcases le_or_gt 0 Δ with hΔ | hΔ
  · exact mul_nonneg hΔ (Nat.cast_nonneg _)
  · have hlt1 : t / Δ + 1 / 2 < ((0 + 1 : ℤ) : ℝ) := by
      have := div_nonpos_of_nonneg_of_nonpos ht hΔ.le; norm_num; linarith
    have hidx : roundedProbeIndex Δ t = 0 := by
      rw [roundedProbeIndex_apply,
        Int.toNat_of_nonpos (Int.lt_add_one_iff.mp (Int.floor_lt.mpr hlt1))]
    simp [hidx]

/-- Nearest-grid rounding error bound: `|roundedProbeTime Δ t - t| ≤ Δ / 2` for `0 < Δ`, `0 ≤ t`.
-/
theorem abs_roundedProbeTime_sub_le {Δ t : ℝ} (hΔ : 0 < Δ) (ht : 0 ≤ t) :
    |roundedProbeTime Δ t - t| ≤ Δ / 2 := by
  have hcast : (roundedProbeIndex Δ t : ℝ) = (⌊t / Δ + 1 / 2⌋ : ℝ) := by
    rw [roundedProbeIndex_apply, ← Int.cast_natCast,
      Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))]
  have hdiff : |(roundedProbeIndex Δ t : ℝ) - t / Δ| ≤ 1 / 2 := by
    rw [hcast]
    exact abs_le.mpr
      ⟨by linarith [Int.lt_floor_add_one (t / Δ + 1 / 2)],
       by linarith [Int.floor_le (t / Δ + 1 / 2)]⟩
  calc |roundedProbeTime Δ t - t|
      = |Δ * ((roundedProbeIndex Δ t : ℝ) - t / Δ)| := by
        rw [roundedProbeTime_apply]; congr 1; field_simp [hΔ.ne']
    _ = Δ * |(roundedProbeIndex Δ t : ℝ) - t / Δ| := by rw [abs_mul, abs_of_pos hΔ]
    _ ≤ Δ * (1 / 2) := mul_le_mul_of_nonneg_left hdiff hΔ.le
    _ = Δ / 2 := by ring
theorem monotone_roundedProbeTime {Δ : ℝ} (hΔ : 0 ≤ Δ) : Monotone (roundedProbeTime Δ) :=
  fun _ _ h ↦ by
    simp only [roundedProbeTime_apply]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (monotone_roundedProbeIndex hΔ h)) hΔ
theorem monotoneOn_roundedProbeTime {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    MonotoneOn (roundedProbeTime Δ) (Ici 0) := (monotone_roundedProbeTime hΔ).monotoneOn _
@[fun_prop] theorem measurable_roundedProbeTime (Δ : ℝ) : Measurable (roundedProbeTime Δ) := by
  simp_rw [roundedProbeTime_def]
  exact measurable_const.mul ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
    (measurable_roundedProbeIndex Δ))

end ProbeTimes

/-! ### Poisson-Probed and Grid-Rounded Workloads -/

section SampledWorkloads

variable {Ω₀ ΩJ ΩT : Type*}

/-- Workload sampled at Poisson probing times: `V_i = V(S_i)`. -/
def poissonWorkload (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : ℝ := workload (v₀ p.1.1) J (probeTime T i p.2) p.1.2
theorem poissonWorkload_def (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (i : ℕ) :
    poissonWorkload v₀ J T i = fun p ↦ workload (v₀ p.1.1) J (probeTime T i p.2) p.1.2 := by
  ext p; rw [poissonWorkload]
theorem poissonWorkload_apply (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (i : ℕ)
    (p : (Ω₀ × ΩJ) × ΩT) :
    poissonWorkload v₀ J T i p = workload (v₀ p.1.1) J (probeTime T i p.2) p.1.2 := by
  rw [poissonWorkload]
theorem poissonWorkload_zero {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} (T : ℕ → ΩT → ℝ)
    {p : (Ω₀ × ΩJ) × ΩT} (hv₀ : 0 ≤ v₀ p.1.1) (hJ0 : J 0 p.1.2 = 0) :
    poissonWorkload v₀ J T 0 p = v₀ p.1.1 := by
  rw [poissonWorkload_apply, probeTime_zero, workload_zero hv₀ hJ0]
theorem poissonWorkload_nonneg (v₀ : Ω₀ → ℝ) {J : ℝ → ΩJ → ℝ} (T : ℕ → ΩT → ℝ) (i : ℕ)
    {p : (Ω₀ × ΩJ) × ΩT} (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) p.1.2)) :
    0 ≤ poissonWorkload v₀ J T i p := by
  rw [poissonWorkload_apply]; exact workload_nonneg hJ (probeTime_nonneg T i p.2)
@[fun_prop] theorem measurable_poissonWorkload [MeasurableSpace Ω₀] [MeasurableSpace ΩJ]
    [MeasurableSpace ΩT] {P_J : Measure ΩJ} {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} {T : ℕ → ΩT → ℝ}
    (hJ : ProbabilityTheory.IsLevyProcess P_J J) (hv₀ : Measurable v₀)
    (hT : ∀ j, Measurable (T j)) (i : ℕ) : Measurable (poissonWorkload v₀ J T i) := by
  rw [show poissonWorkload v₀ J T i = fun p : (Ω₀ × ΩJ) × ΩT ↦
      workload (v₀ p.1.1) J (max (probeTime T i p.2) 0) p.1.2 from funext fun p ↦ by
    rw [poissonWorkload_apply, max_eq_left (probeTime_nonneg T i p.2)]]
  exact (measurable_workload_uncurry hJ).comp ((hv₀.comp measurable_fst.fst).prodMk
    (measurable_fst.snd.prodMk ((measurable_probeTime hT i).comp measurable_snd)))

/-- Workload sampled at grid-rounded probing times: `V_i^Δ = V(S_i^Δ)`. -/
def gridWorkload (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ : ℝ) (i : ℕ)
    (p : (Ω₀ × ΩJ) × ΩT) : ℝ :=
  workload (v₀ p.1.1) J (roundedProbeTime Δ (probeTime T i p.2)) p.1.2
theorem gridWorkload_def (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ : ℝ) (i : ℕ) :
    gridWorkload v₀ J T Δ i = fun p ↦
      workload (v₀ p.1.1) J (roundedProbeTime Δ (probeTime T i p.2)) p.1.2 := by
  ext p; rw [gridWorkload]
theorem gridWorkload_apply (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ : ℝ) (i : ℕ)
    (p : (Ω₀ × ΩJ) × ΩT) : gridWorkload v₀ J T Δ i p =
      workload (v₀ p.1.1) J (roundedProbeTime Δ (probeTime T i p.2)) p.1.2 := by
  rw [gridWorkload]
theorem gridWorkload_zero {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} (T : ℕ → ΩT → ℝ) (Δ : ℝ)
    {p : (Ω₀ × ΩJ) × ΩT} (hv₀ : 0 ≤ v₀ p.1.1) (hJ0 : J 0 p.1.2 = 0) :
    gridWorkload v₀ J T Δ 0 p = v₀ p.1.1 := by
  rw [gridWorkload_apply, probeTime_zero, roundedProbeTime_zero, workload_zero hv₀ hJ0]
theorem gridWorkload_nonneg (v₀ : Ω₀ → ℝ) {J : ℝ → ΩJ → ℝ} (T : ℕ → ΩT → ℝ) (Δ : ℝ) (i : ℕ)
    {p : (Ω₀ × ΩJ) × ΩT} (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) p.1.2)) :
    0 ≤ gridWorkload v₀ J T Δ i p := by
  rw [gridWorkload_apply]
  exact workload_nonneg hJ (roundedProbeTime_nonneg Δ (probeTime_nonneg T i p.2))
@[fun_prop] theorem measurable_gridWorkload [MeasurableSpace Ω₀] [MeasurableSpace ΩJ]
    [MeasurableSpace ΩT] {P_J : Measure ΩJ} {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} {T : ℕ → ΩT → ℝ}
    (hJ : ProbabilityTheory.IsLevyProcess P_J J) (hv₀ : Measurable v₀)
    (hT : ∀ j, Measurable (T j)) (Δ : ℝ) (i : ℕ) : Measurable (gridWorkload v₀ J T Δ i) := by
  rw [show gridWorkload v₀ J T Δ i = fun p : (Ω₀ × ΩJ) × ΩT ↦
      workload (v₀ p.1.1) J (max (roundedProbeTime Δ (probeTime T i p.2)) 0) p.1.2 from
    funext fun p ↦ by
      rw [gridWorkload_apply, max_eq_left (roundedProbeTime_nonneg Δ (probeTime_nonneg T i p.2))]]
  exact (measurable_workload_uncurry hJ).comp ((hv₀.comp measurable_fst.fst).prodMk
    (measurable_fst.snd.prodMk
      (((measurable_roundedProbeTime Δ).comp (measurable_probeTime hT i)).comp measurable_snd)))

end SampledWorkloads

/-! ### Poisson-Probed and Grid-Rounded Estimators -/

section Estimators

variable {Ω₀ ΩJ ΩT : Type*}

private theorem measurable_estCore {αT : Type*} [MeasurableSpace αT] (W : ℕ → αT → ℝ)
    (hW : ∀ i, Measurable (W i)) (ξ α : ℝ) (n : ℕ) : Measurable (fun p : αT ↦
      ((n : ℝ)⁻¹ * ξ * (Real.exp (-α * W n p) - Real.exp (-α * W 0 p)) + α * (n : ℝ)⁻¹ *
        ∑ i ∈ Finset.Icc 1 n, if W i p = 0 then (1 : ℝ) else 0) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * W i p))) := by
  have he (i : ℕ) : Measurable (fun p ↦ Real.exp (-α * W i p)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hW i))
  have hi (i : ℕ) : Measurable (fun p ↦ if W i p = 0 then (1 : ℝ) else 0) :=
    Measurable.ite ((hW i) (measurableSet_singleton 0)) measurable_const measurable_const
  exact ((measurable_const.mul ((he n).sub (he 0))).add
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hi i))).div
    (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ he i))

/-- Poisson-probed moment estimator for the storage Laplace exponent. -/
def poissonEstimator (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (ξ α : ℝ) (n : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : ℝ :=
  ((n : ℝ)⁻¹ * ξ * (Real.exp (-α * poissonWorkload v₀ J T n p) -
      Real.exp (-α * poissonWorkload v₀ J T 0 p)) + α * (n : ℝ)⁻¹ *
    ∑ i ∈ Finset.Icc 1 n, if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0) /
  ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * poissonWorkload v₀ J T i p))
theorem poissonEstimator_def (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (ξ α : ℝ) (n : ℕ) :
    poissonEstimator v₀ J T ξ α n = fun p ↦ ((n : ℝ)⁻¹ * ξ *
        (Real.exp (-α * poissonWorkload v₀ J T n p) - Real.exp (-α * poissonWorkload v₀ J T 0 p)) +
      α * (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * poissonWorkload v₀ J T i p)) := by
  ext p; rw [poissonEstimator]
theorem poissonEstimator_apply (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (ξ α : ℝ) (n : ℕ)
    (p : (Ω₀ × ΩJ) × ΩT) : poissonEstimator v₀ J T ξ α n p = ((n : ℝ)⁻¹ * ξ *
        (Real.exp (-α * poissonWorkload v₀ J T n p) - Real.exp (-α * poissonWorkload v₀ J T 0 p)) +
      α * (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * poissonWorkload v₀ J T i p)) := by
  rw [poissonEstimator]
@[simp] theorem poissonEstimator_zero_alpha (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (ξ : ℝ) (n : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : poissonEstimator v₀ J T ξ 0 n p = 0 := by
  simp [poissonEstimator_apply]
theorem poissonEstimator_denom_pos (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (α : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (p : (Ω₀ × ΩJ) × ΩT) :
    0 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * poissonWorkload v₀ J T i p) :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩)
@[fun_prop] theorem measurable_poissonEstimator [MeasurableSpace Ω₀] [MeasurableSpace ΩJ]
    [MeasurableSpace ΩT] {P_J : Measure ΩJ} {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} {T : ℕ → ΩT → ℝ}
    (hJ : ProbabilityTheory.IsLevyProcess P_J J) (hv₀ : Measurable v₀)
    (hT : ∀ j, Measurable (T j)) (ξ α : ℝ) (n : ℕ) :
    Measurable (poissonEstimator v₀ J T ξ α n) := by
  simp_rw [poissonEstimator_def]
  exact measurable_estCore _ (measurable_poissonWorkload hJ hv₀ hT) ξ α n

/-- Grid-rounded estimator using discrete workload observations on `Δℕ`. -/
def gridEstimator (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ ξ α : ℝ) (n : ℕ)
    (p : (Ω₀ × ΩJ) × ΩT) : ℝ :=
  ((n : ℝ)⁻¹ * ξ * (Real.exp (-α * gridWorkload v₀ J T Δ n p) -
      Real.exp (-α * gridWorkload v₀ J T Δ 0 p)) + α * (n : ℝ)⁻¹ *
    ∑ i ∈ Finset.Icc 1 n, if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) /
  ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * gridWorkload v₀ J T Δ i p))
theorem gridEstimator_def (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ ξ α : ℝ) (n : ℕ) :
    gridEstimator v₀ J T Δ ξ α n = fun p ↦ ((n : ℝ)⁻¹ * ξ *
        (Real.exp (-α * gridWorkload v₀ J T Δ n p) - Real.exp (-α * gridWorkload v₀ J T Δ 0 p)) +
      α * (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * gridWorkload v₀ J T Δ i p)) := by
  ext p; rw [gridEstimator]
theorem gridEstimator_apply (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ ξ α : ℝ) (n : ℕ)
    (p : (Ω₀ × ΩJ) × ΩT) : gridEstimator v₀ J T Δ ξ α n p = ((n : ℝ)⁻¹ * ξ *
        (Real.exp (-α * gridWorkload v₀ J T Δ n p) - Real.exp (-α * gridWorkload v₀ J T Δ 0 p)) +
      α * (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) /
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * gridWorkload v₀ J T Δ i p)) := by
  rw [gridEstimator]
@[simp] theorem gridEstimator_zero_alpha (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (Δ ξ : ℝ) (n : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : gridEstimator v₀ J T Δ ξ 0 n p = 0 := by
  simp [gridEstimator_apply]
theorem gridEstimator_denom_pos (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Δ α : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (p : (Ω₀ × ΩJ) × ΩT) :
    0 < (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 n, Real.exp (-α * gridWorkload v₀ J T Δ i p) :=
  mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))
    (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩)
@[fun_prop] theorem measurable_gridEstimator [MeasurableSpace Ω₀] [MeasurableSpace ΩJ]
    [MeasurableSpace ΩT] {P_J : Measure ΩJ} {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} {T : ℕ → ΩT → ℝ}
    (hJ : ProbabilityTheory.IsLevyProcess P_J J) (hv₀ : Measurable v₀)
    (hT : ∀ j, Measurable (T j)) (Δ ξ α : ℝ) (n : ℕ) :
    Measurable (gridEstimator v₀ J T Δ ξ α n) := by
  simp_rw [gridEstimator_def]
  exact measurable_estCore _ (measurable_gridWorkload hJ hv₀ hT Δ) ξ α n

end Estimators

/-! ### Martingale Difference Increments and Asymptotic Variance -/

section MartingaleAndAsympVar

variable {Ω₀ ΩJ ΩT : Type*}

private theorem measurable_diffCore {αT : Type*} [MeasurableSpace αT] (W : ℕ → αT → ℝ)
    (hW : ∀ k, Measurable (W k)) (φ ξ α : ℝ) (i : ℕ) : Measurable (fun p : αT ↦
      (ξ - φ) * Real.exp (-α * W i p) - ξ * Real.exp (-α * W (i - 1) p) +
        α * (if W i p = 0 then (1 : ℝ) else 0)) := by
  have he (k : ℕ) : Measurable (fun p ↦ Real.exp (-α * W k p)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul (hW k))
  have hi : Measurable (fun p ↦ if W i p = 0 then (1 : ℝ) else 0) :=
    Measurable.ite ((hW i) (measurableSet_singleton 0)) measurable_const measurable_const
  exact ((measurable_const.mul (he i)).sub (measurable_const.mul (he (i - 1)))).add
    (measurable_const.mul hi)

private theorem abs_diffCore_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (φ ξ : ℝ) {α : ℝ}
    (hα : 0 ≤ α) : |(ξ - φ) * Real.exp (-α * a) - ξ * Real.exp (-α * b) +
        α * (if a = 0 then (1 : ℝ) else 0)| ≤ |ξ - φ| + |ξ| + α := by
  have he1 : |Real.exp (-α * a)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  have he2 : |Real.exp (-α * b)| ≤ 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]; nlinarith
  have hi : |(if a = 0 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he1
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) he2
  · rw [abs_mul, abs_of_nonneg hα]; exact mul_le_of_le_one_right hα hi

/-- Martingale difference increment `Z_i` associated with Poisson probing times. -/
def martingaleDiff (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (Q : Measure ℝ) (ξ α : ℝ) (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : ℝ :=
  (ξ - levyExponent Q α) * Real.exp (-α * poissonWorkload v₀ J T i p) -
    ξ * Real.exp (-α * poissonWorkload v₀ J T (i - 1) p) +
    α * (if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0)
theorem martingaleDiff_def (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Q : Measure ℝ)
    (ξ α : ℝ) (i : ℕ) : martingaleDiff v₀ J T Q ξ α i = fun p ↦
      (ξ - levyExponent Q α) * Real.exp (-α * poissonWorkload v₀ J T i p) -
        ξ * Real.exp (-α * poissonWorkload v₀ J T (i - 1) p) +
        α * (if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0) := by
  ext p; rw [martingaleDiff]
theorem martingaleDiff_apply (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Q : Measure ℝ)
    (ξ α : ℝ) (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : martingaleDiff v₀ J T Q ξ α i p =
      (ξ - levyExponent Q α) * Real.exp (-α * poissonWorkload v₀ J T i p) -
        ξ * Real.exp (-α * poissonWorkload v₀ J T (i - 1) p) +
        α * (if poissonWorkload v₀ J T i p = 0 then (1 : ℝ) else 0) := by rw [martingaleDiff]
@[simp] theorem martingaleDiff_zero_alpha (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (Q : Measure ℝ) (ξ : ℝ) (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) :
    martingaleDiff v₀ J T Q ξ 0 i p = 0 := by simp [martingaleDiff_apply]
@[fun_prop] theorem measurable_martingaleDiff [MeasurableSpace Ω₀] [MeasurableSpace ΩJ]
    [MeasurableSpace ΩT] {P_J : Measure ΩJ} {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} {T : ℕ → ΩT → ℝ}
    (hJ : ProbabilityTheory.IsLevyProcess P_J J) (hv₀ : Measurable v₀)
    (hT : ∀ j, Measurable (T j)) (Q : Measure ℝ) (ξ α : ℝ) (i : ℕ) :
    Measurable (martingaleDiff v₀ J T Q ξ α i) := by
  simp_rw [martingaleDiff_def]
  exact measurable_diffCore _ (measurable_poissonWorkload hJ hv₀ hT) (levyExponent Q α) ξ α i
theorem abs_martingaleDiff_le (v₀ : Ω₀ → ℝ) {J : ℝ → ΩJ → ℝ} (T : ℕ → ΩT → ℝ) (Q : Measure ℝ)
    (ξ : ℝ) {α : ℝ} (hα : 0 ≤ α) (i : ℕ) {p : (Ω₀ × ΩJ) × ΩT}
    (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) p.1.2)) :
    |martingaleDiff v₀ J T Q ξ α i p| ≤ |ξ - levyExponent Q α| + |ξ| + α := by
  rw [martingaleDiff_apply]; exact abs_diffCore_le (poissonWorkload_nonneg v₀ T i hJ)
    (poissonWorkload_nonneg v₀ T (i - 1) hJ) _ ξ hα

/-- Discretized martingale-difference increment `Z_i^Δ` evaluated on grid-rounded workloads. -/
def gridMartingaleDiff (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (Q : Measure ℝ) (Δ ξ α : ℝ) (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) : ℝ :=
  (ξ - levyExponent Q α) * Real.exp (-α * gridWorkload v₀ J T Δ i p) -
    ξ * Real.exp (-α * gridWorkload v₀ J T Δ (i - 1) p) +
    α * (if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0)
theorem gridMartingaleDiff_def (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ) (Q : Measure ℝ)
    (Δ ξ α : ℝ) (i : ℕ) : gridMartingaleDiff v₀ J T Q Δ ξ α i = fun p ↦
      (ξ - levyExponent Q α) * Real.exp (-α * gridWorkload v₀ J T Δ i p) -
        ξ * Real.exp (-α * gridWorkload v₀ J T Δ (i - 1) p) +
        α * (if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) := by
  ext p; rw [gridMartingaleDiff]
theorem gridMartingaleDiff_apply (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (Q : Measure ℝ) (Δ ξ α : ℝ) (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) :
    gridMartingaleDiff v₀ J T Q Δ ξ α i p =
      (ξ - levyExponent Q α) * Real.exp (-α * gridWorkload v₀ J T Δ i p) -
        ξ * Real.exp (-α * gridWorkload v₀ J T Δ (i - 1) p) +
        α * (if gridWorkload v₀ J T Δ i p = 0 then (1 : ℝ) else 0) := by rw [gridMartingaleDiff]
@[simp] theorem gridMartingaleDiff_zero_alpha (v₀ : Ω₀ → ℝ) (J : ℝ → ΩJ → ℝ) (T : ℕ → ΩT → ℝ)
    (Q : Measure ℝ) (Δ ξ : ℝ) (i : ℕ) (p : (Ω₀ × ΩJ) × ΩT) :
    gridMartingaleDiff v₀ J T Q Δ ξ 0 i p = 0 := by simp [gridMartingaleDiff_apply]
@[fun_prop] theorem measurable_gridMartingaleDiff [MeasurableSpace Ω₀] [MeasurableSpace ΩJ]
    [MeasurableSpace ΩT] {P_J : Measure ΩJ} {v₀ : Ω₀ → ℝ} {J : ℝ → ΩJ → ℝ} {T : ℕ → ΩT → ℝ}
    (hJ : ProbabilityTheory.IsLevyProcess P_J J) (hv₀ : Measurable v₀)
    (hT : ∀ j, Measurable (T j)) (Q : Measure ℝ) (Δ ξ α : ℝ) (i : ℕ) :
    Measurable (gridMartingaleDiff v₀ J T Q Δ ξ α i) := by
  simp_rw [gridMartingaleDiff_def]
  exact measurable_diffCore _ (measurable_gridWorkload hJ hv₀ hT Δ) (levyExponent Q α) ξ α i
theorem abs_gridMartingaleDiff_le (v₀ : Ω₀ → ℝ) {J : ℝ → ΩJ → ℝ} (T : ℕ → ΩT → ℝ) (Q : Measure ℝ)
    (Δ ξ : ℝ) {α : ℝ} (hα : 0 ≤ α) (i : ℕ) {p : (Ω₀ × ΩJ) × ΩT}
    (hJ : IsCadlag (fun s : ℝ≥0 ↦ J (s : ℝ) p.1.2)) :
    |gridMartingaleDiff v₀ J T Q Δ ξ α i p| ≤ |ξ - levyExponent Q α| + |ξ| + α := by
  rw [gridMartingaleDiff_apply]; exact abs_diffCore_le (gridWorkload_nonneg v₀ T Δ i hJ)
    (gridWorkload_nonneg v₀ T Δ (i - 1) hJ) _ ξ hα

/-- Asymptotic variance `σ²` appearing in the central limit theorem for `gridEstimator`. -/
def asympVar (Q : Measure ℝ) (ξ α : ℝ) : ℝ :=
  if α ≤ 0 then 0 else (levyExponent Q α ^ 2 / (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) *
    (α + 2 * ξ * (1 - 2 * levyExponent Q α / levyExponent Q (2 * α)) +
      (2 * levyExponent Q α / levyExponent Q (2 * α)) * (levyExponent Q α - levyExponent Q (2 * α)))
theorem asympVar_def (Q : Measure ℝ) (ξ : ℝ) : asympVar Q ξ = fun α ↦
    if α ≤ 0 then 0 else (levyExponent Q α ^ 2 / (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) *
      (α + 2 * ξ * (1 - 2 * levyExponent Q α / levyExponent Q (2 * α)) +
        (2 * levyExponent Q α / levyExponent Q (2 * α)) *
          (levyExponent Q α - levyExponent Q (2 * α))) := by ext α; rw [asympVar]
theorem asympVar_apply (Q : Measure ℝ) (ξ α : ℝ) : asympVar Q ξ α =
    if α ≤ 0 then 0 else (levyExponent Q α ^ 2 / (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) *
      (α + 2 * ξ * (1 - 2 * levyExponent Q α / levyExponent Q (2 * α)) +
        (2 * levyExponent Q α / levyExponent Q (2 * α)) *
          (levyExponent Q α - levyExponent Q (2 * α))) := by rw [asympVar]
theorem asympVar_of_nonpos (Q : Measure ℝ) (ξ : ℝ) {α : ℝ} (hα : α ≤ 0) :
    asympVar Q ξ α = 0 := by rw [asympVar_apply, ite_eq_left_iff.mpr fun h ↦ absurd hα h]
@[simp] theorem asympVar_zero (Q : Measure ℝ) (ξ : ℝ) : asympVar Q ξ 0 = 0 :=
  asympVar_of_nonpos Q ξ le_rfl
theorem asympVar_of_pos (Q : Measure ℝ) (ξ : ℝ) {α : ℝ} (hα : 0 < α) : asympVar Q ξ α =
    (levyExponent Q α ^ 2 / (α * (1 - ∫ x in Ioi (0 : ℝ), x ∂Q))) *
      (α + 2 * ξ * (1 - 2 * levyExponent Q α / levyExponent Q (2 * α)) +
        (2 * levyExponent Q α / levyExponent Q (2 * α)) *
          (levyExponent Q α - levyExponent Q (2 * α))) := by
  rw [asympVar_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hα)]

/-- Nonnegativity of `asympVar Q ξ α` under subcritical Lévy measure `Q` and `0 ≤ ξ`. -/
theorem asympVar_nonneg {Q : Measure ℝ} (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q)
    (hmean : IntegrableOn id (Ioi (0 : ℝ)) Q) (hlt : ∫ x in Ioi (0 : ℝ), x ∂Q < 1)
    {ξ : ℝ} (hξ : 0 ≤ ξ) (α : ℝ) : 0 ≤ asympVar Q ξ α := by
  rcases le_or_gt α 0 with hα | hα
  · rw [asympVar_of_nonpos Q ξ hα]
  · rw [asympVar_of_pos Q ξ hα]
    have hint {c : ℝ} (hc : 0 ≤ c) :
        IntegrableOn (fun x : ℝ ↦ 1 - Real.exp (-c * x)) (Ioi (0 : ℝ)) Q :=
      (hmean.const_mul c).mono' (by fun_prop)
        (ae_restrict_mem measurableSet_Ioi |>.mono fun x hx ↦ by
          have h1nn : 0 ≤ 1 - Real.exp (-c * x) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))
          simp only [id_eq, Real.norm_of_nonneg h1nn]
          linarith [Real.add_one_le_exp (-c * x)])
    have h1 := hint hα.le; have h2 := hint (show 0 ≤ 2 * α by linarith)
    set L₁ := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-α * x)) ∂Q
    set L₂ := ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(2 * α) * x)) ∂Q
    have hL₁_le : L₁ ≤ α := by
      calc L₁ ≤ ∫ x in Ioi (0 : ℝ), α * x ∂Q := integral_mono_ae h1 (hmean.const_mul α)
            (ae_restrict_mem measurableSet_Ioi |>.mono fun x _ ↦
              by linarith [Real.add_one_le_exp (-α * x)])
        _ = α * ∫ x in Ioi (0 : ℝ), x ∂Q := integral_const_mul α _
        _ ≤ α := by nlinarith
    have hL₁_L₂ : L₁ ≤ L₂ := integral_mono_ae h1 h2 (ae_restrict_mem measurableSet_Ioi |>.mono
      fun x hx ↦ sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith [hx.le])) 1)
    have hL₂_le : L₂ ≤ 2 * L₁ := by
      calc L₂ ≤ ∫ x in Ioi (0 : ℝ), 2 * (1 - Real.exp (-α * x)) ∂Q :=
            integral_mono_ae h2 (h1.const_mul 2) (ae_restrict_mem measurableSet_Ioi |>.mono
              fun x hx ↦ by
                dsimp only
                have hle1 : Real.exp (-α * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hx.le])
                have he2 : Real.exp (-(2 * α) * x) = Real.exp (-α * x) * Real.exp (-α * x) := by
                  rw [← Real.exp_add]; congr 1; ring
                rw [he2]; nlinarith [Real.exp_nonneg (-α * x)])
        _ = 2 * L₁ := integral_const_mul 2 _
    set φ₁ := levyExponent Q α; set φ₂ := levyExponent Q (2 * α)
    have hφ2_pos : 0 < φ₂ := by
      dsimp only [φ₂]; rw [levyExponent_apply]
      exact ProbabilityTheory.subordinatorStorageExponent_pos_of_mean_lt_one hQ hmean hlt
        (by linarith)
    have hφ1_eq : φ₁ = α - L₁ := by
      dsimp only [φ₁]; rw [levyExponent_apply, ProbabilityTheory.subordinatorStorageExponent_def]
    have hφ2_eq : φ₂ = 2 * α - L₂ := by
      dsimp only [φ₂]; rw [levyExponent_apply, ProbabilityTheory.subordinatorStorageExponent_def]
    have hcoef_ξ : 0 ≤ 1 - 2 * φ₁ / φ₂ := by
      rw [sub_nonneg, div_le_one hφ2_pos, hφ1_eq, hφ2_eq]; linarith
    have hnum_const : 0 ≤ α * φ₂ + 2 * φ₁ * (φ₁ - φ₂) := by
      rw [show α * φ₂ + 2 * φ₁ * (φ₁ - φ₂) = α * L₂ - 2 * L₁ * (L₂ - L₁) by
        rw [hφ1_eq, hφ2_eq]; ring]
      have : 2 * L₁ * (L₂ - L₁) ≤ 2 * α * (L₂ - L₁) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hL₁_L₂)
      nlinarith
    have hconst : 0 ≤ α + (2 * φ₁ / φ₂) * (φ₁ - φ₂) := by
      rw [show α + (2 * φ₁ / φ₂) * (φ₁ - φ₂) = (α * φ₂ + 2 * φ₁ * (φ₁ - φ₂)) / φ₂ by
        field_simp [hφ2_pos.ne']]
      exact div_nonneg hnum_const hφ2_pos.le
    exact mul_nonneg (div_nonneg (sq_nonneg _) (mul_nonneg hα.le (sub_pos.mpr hlt).le))
      (by linarith [mul_nonneg (by positivity : 0 ≤ 2 * ξ) hcoef_ξ])

end MartingaleAndAsympVar

/-! ### Compound-Poisson Truncation and Resampling Estimator -/

section TruncationAndResampling

/-- Truncated jump density `ν(x) 1{x > ε}` used in compound-Poisson approximations. -/
def compoundTruncDensity (ν : ℝ → ℝ) (ε x : ℝ) : ℝ := if ε < x then ν x else 0
theorem compoundTruncDensity_def (ν : ℝ → ℝ) (ε : ℝ) :
    compoundTruncDensity ν ε = fun x ↦ if ε < x then ν x else 0 := by
  ext x; rw [compoundTruncDensity]
@[simp] theorem compoundTruncDensity_apply (ν : ℝ → ℝ) (ε x : ℝ) :
    compoundTruncDensity ν ε x = if ε < x then ν x else 0 := by rw [compoundTruncDensity]
theorem compoundTruncDensity_of_gt (ν : ℝ → ℝ) {ε x : ℝ} (hx : ε < x) :
    compoundTruncDensity ν ε x = ν x := by simp [hx]
theorem compoundTruncDensity_of_le (ν : ℝ → ℝ) {ε x : ℝ} (hx : x ≤ ε) :
    compoundTruncDensity ν ε x = 0 := by simp [not_lt.mpr hx]
@[fun_prop] theorem measurable_compoundTruncDensity {ν : ℝ → ℝ} (hν : Measurable ν) (ε : ℝ) :
    Measurable (compoundTruncDensity ν ε) := by
  simp_rw [compoundTruncDensity_def]; exact Measurable.ite measurableSet_Ioi hν measurable_const

/-- Truncated compound-Poisson jump measure `Q.restrict (Set.Ioi ε)`. -/
def compoundTruncMeasure (Q : Measure ℝ) (ε : ℝ) : Measure ℝ := Q.restrict (Ioi ε)
theorem compoundTruncMeasure_def (Q : Measure ℝ) (ε : ℝ) :
    compoundTruncMeasure Q ε = Q.restrict (Ioi ε) := by rw [compoundTruncMeasure]
@[simp] theorem compoundTruncMeasure_apply (Q : Measure ℝ) (ε : ℝ) (s : Set ℝ) :
    compoundTruncMeasure Q ε s = Q (s ∩ Ioi ε) := by
  rw [compoundTruncMeasure_def, Measure.restrict_apply' measurableSet_Ioi]
theorem isFiniteMeasure_compoundTruncMeasure {Q : Measure ℝ}
    (hQ : ProbabilityTheory.IsLevyMeasure Q) {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure (compoundTruncMeasure Q ε) := by
  refine ⟨?_⟩; rw [compoundTruncMeasure_apply, univ_inter]
  refine (measure_mono fun x (hx : x ∈ Ioi ε) ↦ ?_).trans_lt (hQ.measure_norm_ge_lt_top hε)
  change ε ≤ ‖x‖; rw [Real.norm_eq_abs, abs_of_pos (hε.trans (mem_Ioi.mp hx))]
  exact (mem_Ioi.mp hx).le
theorem isSubordinatorLevyMeasure_compoundTruncMeasure {Q : Measure ℝ}
    (hQ : ProbabilityTheory.IsSubordinatorLevyMeasure Q) {ε : ℝ} (hε : 0 ≤ ε) :
    ProbabilityTheory.IsSubordinatorLevyMeasure (compoundTruncMeasure Q ε) := by
  refine ⟨⟨⟨by simp [hε], ?_⟩, ?_⟩, ?_⟩
  · calc ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂compoundTruncMeasure Q ε
        = ∫⁻ x in Ioi ε, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q := by rw [compoundTruncMeasure_def]
      _ ≤ ∫⁻ x, ENNReal.ofReal (min (‖x‖ ^ 2) 1) ∂Q := setLIntegral_le_lintegral _ _
      _ < ∞ := hQ.1.1.2
  · rw [compoundTruncMeasure_apply, show Iic (0 : ℝ) ∩ Ioi ε = ∅ from
      eq_empty_iff_forall_notMem.mpr fun _ ⟨h0, hεx⟩ ↦ by
        linarith [mem_Iic.mp h0, mem_Ioi.mp hεx], measure_empty]
  · calc ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂compoundTruncMeasure Q ε
        = ∫⁻ x in Ioo (0 : ℝ) 1 ∩ Ioi ε, ENNReal.ofReal x ∂Q := by
          rw [compoundTruncMeasure_def, Measure.restrict_restrict measurableSet_Ioo]
      _ ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal x ∂Q := lintegral_mono_set inter_subset_left
      _ < ∞ := hQ.2

/-- Resampling estimator averaging `K` realizations of the grid estimator on a path `V`. -/
def resamplingEstimator (V : ℝ → ℝ) (T_samples : ℕ → ℕ → ℝ) (n_probes : ℕ → ℕ)
    (Δ ξ α : ℝ) (K : ℕ) : ℝ := (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
  ((n_probes k : ℝ)⁻¹ * ξ * (Real.exp (-α * V (roundedProbeTime Δ
      (probeTime (fun j _ ↦ T_samples k j) (n_probes k) ()))) - Real.exp (-α * V
      (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) 0 ())))) + α * (n_probes k : ℝ)⁻¹ *
    ∑ i ∈ Finset.Icc 1 (n_probes k),
      if V (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) i ())) = 0 then 1 else 0) /
  ((n_probes k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n_probes k),
    Real.exp (-α * V (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) i ()))))
theorem resamplingEstimator_def (V : ℝ → ℝ) (T_samples : ℕ → ℕ → ℝ) (n_probes : ℕ → ℕ)
    (Δ ξ α : ℝ) : resamplingEstimator V T_samples n_probes Δ ξ α = fun K : ℕ ↦
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((n_probes k : ℝ)⁻¹ * ξ * (Real.exp (-α * V (roundedProbeTime Δ
      (probeTime (fun j _ ↦ T_samples k j) (n_probes k) ()))) - Real.exp (-α * V
      (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) 0 ())))) + α * (n_probes k : ℝ)⁻¹ *
    ∑ i ∈ Finset.Icc 1 (n_probes k),
      if V (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) i ())) = 0 then 1 else 0) /
  ((n_probes k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n_probes k),
    Real.exp (-α * V (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) i ())))) := by
  ext K; rw [resamplingEstimator]
theorem resamplingEstimator_apply (V : ℝ → ℝ) (T_samples : ℕ → ℕ → ℝ) (n_probes : ℕ → ℕ)
    (Δ ξ α : ℝ) (K : ℕ) : resamplingEstimator V T_samples n_probes Δ ξ α K =
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ((n_probes k : ℝ)⁻¹ * ξ * (Real.exp (-α * V (roundedProbeTime Δ
      (probeTime (fun j _ ↦ T_samples k j) (n_probes k) ()))) - Real.exp (-α * V
      (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) 0 ())))) + α * (n_probes k : ℝ)⁻¹ *
    ∑ i ∈ Finset.Icc 1 (n_probes k),
      if V (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) i ())) = 0 then 1 else 0) /
  ((n_probes k : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (n_probes k),
    Real.exp (-α * V (roundedProbeTime Δ (probeTime (fun j _ ↦ T_samples k j) i ())))) := by
  rw [resamplingEstimator]
@[simp] theorem resamplingEstimator_zero (V : ℝ → ℝ) (T_samples : ℕ → ℕ → ℝ) (n_probes : ℕ → ℕ)
    (Δ ξ α : ℝ) : resamplingEstimator V T_samples n_probes Δ ξ α 0 = 0 := by
  simp [resamplingEstimator_apply]
@[simp] theorem resamplingEstimator_zero_alpha (V : ℝ → ℝ) (T_samples : ℕ → ℕ → ℝ)
    (n_probes : ℕ → ℕ) (Δ ξ : ℝ) (K : ℕ) :
    resamplingEstimator V T_samples n_probes Δ ξ 0 K = 0 := by simp [resamplingEstimator_apply]
theorem resamplingEstimator_workload_eq {Ω : Type*} (v₀ : ℝ) (J : ℝ → Ω → ℝ) (ω : Ω)
    (T_samples : ℕ → ℕ → ℝ) (n_probes : ℕ → ℕ) (Δ ξ α : ℝ) (K : ℕ) :
    resamplingEstimator (fun t ↦ workload v₀ J t ω) T_samples n_probes Δ ξ α K =
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
        gridEstimator (fun _ : Unit ↦ v₀) J (fun j u ↦ T_samples u j) Δ ξ α
          (n_probes k) (((), ω), k) := by
  rw [resamplingEstimator_apply]
  refine congrArg ((K : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hp (i : ℕ) :
      probeTime (fun j _ ↦ T_samples k j) i () = probeTime (fun j u ↦ T_samples u j) i k := by
    simp [probeTime_apply]
  simp_rw [gridEstimator_apply, gridWorkload_apply, hp]

end TruncationAndResampling

end Papers.arxiv_2205_09980
