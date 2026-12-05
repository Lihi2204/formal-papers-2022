module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.OrderCoupling

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Ergodicity Equivalence Between `E_{p,q}` and `Ê_{p,q}`

Canonical embedding of probability measures from `{0, 1}^ℤ` into `{0, ?, 1}^ℤ`, sandwiching of
arbitrary `Ê_{p,q}` trajectories between `E_{p,q}^t δ_0` and `E_{p,q}^t δ_1`, and proof that
`E_{p,q}` is ergodic if and only if `Ê_{p,q}` is ergodic (`prop_ergodic_env`).

## Main declarations

- `Papers.arxiv_2212_01753.embedPM`: pushforward embedding of probability measures from
  `{0, 1}^ℤ` into `{0, ?, 1}^ℤ`.
- `Papers.arxiv_2212_01753.isStationary_embedPM_iff`,
  `Papers.arxiv_2212_01753.tendsto_embedPM_iff`: stationarity and weak-convergence preservation
  under `embedPM`.
- `Papers.arxiv_2212_01753.prop_ergodic_env`: equivalence of ergodicity between `E_{p,q}` and
  `Ê_{p,q}` across the parameter space `𝒮`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 2.4 and Section 3):
  - `\ref{prop:ergodic_env}`: `prop_ergodic_env`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### Ergodicity Equivalence Between `E_{p,q}` and `Ê_{p,q}` -/

section EnvelopeReduction

private lemma continuous_indicator_of_isClopen {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsClopen s) (c : ℝ) : Continuous (s.indicator (fun _ ↦ c)) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x ∈ s
  · exact (continuousAt_const : ContinuousAt (fun _ ↦ c) x).congr
      (Filter.eventuallyEq_of_mem (hs.isOpen.mem_nhds hx) fun y hy ↦
        (Set.indicator_of_mem hy (fun _ ↦ c)).symm)
  · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) x).congr
      (Filter.eventuallyEq_of_mem (hs.isClosed.isOpen_compl.mem_nhds hx) fun y hy ↦
        (Set.indicator_of_notMem hy (fun _ ↦ c)).symm)

private lemma tendsto_measure_of_isClopen
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {ι : Type*} {L : Filter ι} (μs : ι → ProbabilityMeasure X) (μ : ProbabilityMeasure X)
    (h : Tendsto μs L (𝓝 μ)) {s : Set X} (hs : IsClopen s) :
    Tendsto (fun n ↦ (μs n : Measure X) s) L (𝓝 ((μ : Measure X) s)) := by
  let f : C(X, ℝ) := ⟨s.indicator (fun _ ↦ (1 : ℝ)), continuous_indicator_of_isClopen hs 1⟩
  have hint := ((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto μ).comp h
  have heval : ∀ ν : ProbabilityMeasure X,
      ∫ x, f x ∂(ν : Measure X) = ((ν : Measure X) s).toReal := fun ν ↦ by
    change ∫ x, s.indicator (1 : X → ℝ) x ∂(ν : Measure X) = ((ν : Measure X) s).toReal
    rw [integral_indicator_one hs.isOpen.measurableSet]; rfl
  simp_rw [heval] at hint
  exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ s) (measure_ne_top _ s)).1 hint

/-- Canonical pushforward of a probability measure on `{0, 1}^ℤ` to `{0, ?, 1}^ℤ` via
`embedConfig`. -/
noncomputable def embedPM (ν : ProbabilityMeasure (ℤ → Fin 2)) :
    ProbabilityMeasure (ℤ → EnvSymbol) :=
  ⟨(ν : Measure (ℤ → Fin 2)).map embedConfig,
    ⟨by
      rw [Measure.map_apply measurable_embedConfig MeasurableSet.univ, preimage_univ,
        measure_univ]⟩⟩

@[simp]
theorem coe_embedPM (ν : ProbabilityMeasure (ℤ → Fin 2)) :
    ((embedPM ν : ProbabilityMeasure (ℤ → EnvSymbol)) : Measure (ℤ → EnvSymbol)) =
      (ν : Measure (ℤ → Fin 2)).map embedConfig := rfl

theorem embedPM_kernelPush {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p + q ≤ 1) (ν : ProbabilityMeasure (ℤ → Fin 2)) :
    embedPM (kernelPush (gpcaKernel p q hp hp1 hq hq1) ν) =
      kernelPush (envKernel p q hp hq hpq) (embedPM ν) := by
  ext s _
  rw [coe_embedPM, coe_kernelPush, coe_kernelPush, coe_embedPM,
    Measure.map_bind (Kernel.aemeasurable _) measurable_embedConfig.aemeasurable,
    Measure.bind_map measurable_embedConfig.aemeasurable (Kernel.aemeasurable _)]
  congr 2; funext η; exact map_embedConfig_gpcaKernel hp hp1 hq hq1 hpq η

theorem embedPM_kernelIter {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hpq : p + q ≤ 1) (t : ℕ) (ν : ProbabilityMeasure (ℤ → Fin 2)) :
    embedPM (kernelIter (gpcaKernel p q hp hp1 hq hq1) t ν) =
      kernelIter (envKernel p q hp hq hpq) t (embedPM ν) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [kernelIter_succ, kernelIter_succ, embedPM_kernelPush hp hp1 hq hq1 hpq, ih]

theorem embedPM_injective : Function.Injective embedPM := by
  intro ν₁ ν₂ h
  have hmap : (ν₁ : Measure (ℤ → Fin 2)).map embedConfig =
      (ν₂ : Measure (ℤ → Fin 2)).map embedConfig := by
    ext s _
    exact congrArg (fun μ : ProbabilityMeasure (ℤ → EnvSymbol) ↦ (μ : Measure (ℤ → EnvSymbol)) s) h
  have hinj := measurableEmbedding_embedConfig.map_injective hmap
  ext s _; exact congrArg (fun m : Measure (ℤ → Fin 2) ↦ m s) hinj

theorem isStationary_embedPM_iff {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (hpq : p + q ≤ 1) (ν : ProbabilityMeasure (ℤ → Fin 2)) :
    IsStationary (envKernel p q hp hq hpq) (embedPM ν) ↔
      IsStationary (gpcaKernel p q hp hp1 hq hq1) ν := by
  rw [isStationary_def, isStationary_def, ← embedPM_kernelPush hp hp1 hq hq1 hpq]
  exact embedPM_injective.eq_iff

theorem embedPM_cyl_eq_zero_of_qmark (ν : ProbabilityMeasure (ℤ → Fin 2)) (i : ℤ)
    {k : ℕ} {w : Fin k → EnvSymbol} {j₀ : Fin k} (hj : w j₀ = EnvSymbol.qmark) :
    (embedPM ν : Measure (ℤ → EnvSymbol)) (cyl i w) = 0 := by
  rw [coe_embedPM, Measure.map_apply measurable_embedConfig (measurableSet_cyl i w)]
  have hempty : embedConfig ⁻¹' cyl i w = ∅ := by
    ext η; simp only [Set.mem_preimage, mem_cyl_iff, embedConfig_apply,
      Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ embedFin2_ne_qmark (η (i + j₀.1)) ((h j₀).trans hj)
  rw [hempty, measure_empty]

theorem tendsto_embedPM_iff {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (νs : ι → ProbabilityMeasure (ℤ → Fin 2)) (ν : ProbabilityMeasure (ℤ → Fin 2)) :
    Tendsto (fun n ↦ embedPM (νs n)) L (𝓝 (embedPM ν)) ↔ Tendsto νs L (𝓝 ν) := by
  classical
  rw [tendsto_envPM_iff_forall_cyl, tendsto_gpcaPM_iff_forall_cyl]
  have heval : ∀ (ρ : ProbabilityMeasure (ℤ → Fin 2)) (i : ℤ) (k : ℕ) (u : Fin k → Fin 2),
      (embedPM ρ : Measure (ℤ → EnvSymbol)) (cyl i (fun j ↦ embedFin2 (u j))) =
        (ρ : Measure (ℤ → Fin 2)) (gpcaCyl i u) := fun ρ i k u ↦ by
    rw [coe_embedPM, Measure.map_apply measurable_embedConfig (measurableSet_cyl _ _),
      preimage_embedConfig_cyl]
  constructor
  · intro h i k u; simpa only [heval _ i k u] using h i k (fun j ↦ embedFin2 (u j))
  · intro h i k w
    by_cases hq : ∃ j₀ : Fin k, w j₀ = EnvSymbol.qmark
    · obtain ⟨j₀, hj₀⟩ := hq
      simp_rw [embedPM_cyl_eq_zero_of_qmark _ i hj₀]; exact tendsto_const_nhds
    · push Not at hq
      let u : Fin k → Fin 2 := fun j ↦ if w j = EnvSymbol.zero then 0 else 1
      have hw : w = fun j ↦ embedFin2 (u j) := by funext j; cases hj : w j <;> simp_all [u]
      rw [hw]; simpa only [heval _ i k u] using h i k u

private lemma isClopen_upper_cyl_filter (i : ℤ) {k : ℕ} (P : (Fin k → EnvSymbol) → Prop)
    (hmono : ∀ u v : Fin k → EnvSymbol, u ≤ v → P u → P v) :
    IsClopen {ζ : ℤ → EnvSymbol | P fun j : Fin k ↦ ζ (i + j.1)} ∧
      IsUpperSet {ζ : ℤ → EnvSymbol | P fun j : Fin k ↦ ζ (i + j.1)} := by
  classical
  let W : Finset (Fin k → EnvSymbol) := Finset.univ.filter P
  have heq : {ζ : ℤ → EnvSymbol | P fun j : Fin k ↦ ζ (i + j.1)} = ⋃ u ∈ W, cyl i u := by
    ext ζ; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_cyl_iff, W]
    exact ⟨fun h ↦ ⟨fun j ↦ ζ (i + j.1), h, fun _ ↦ rfl⟩,
      fun ⟨u, hu, hζ⟩ ↦ (show (fun j : Fin k ↦ ζ (i + j.1)) = u from funext hζ) ▸ hu⟩
  refine ⟨?_, fun ζ₁ ζ₂ hζ h1 ↦ hmono _ _ (fun j ↦ hζ (i + j.1)) h1⟩
  rw [heq]
  exact ⟨isClosed_iUnion_of_finite fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_cyl _ _,
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_cyl _ _⟩

private lemma tendsto_sdiff_of_domLe_sandwich {ι : Type*} {L : Filter ι}
    (σ₁ σ σ₂ : ι → ProbabilityMeasure (ℤ → EnvSymbol)) (μ : ProbabilityMeasure (ℤ → EnvSymbol))
    (h1 : ∀ n, DomLe (σ₁ n : Measure (ℤ → EnvSymbol)) (σ n : Measure (ℤ → EnvSymbol)))
    (h2 : ∀ n, DomLe (σ n : Measure (ℤ → EnvSymbol)) (σ₂ n : Measure (ℤ → EnvSymbol)))
    (ht1 : Tendsto σ₁ L (𝓝 μ)) (ht2 : Tendsto σ₂ L (𝓝 μ))
    {U V : Set (ℤ → EnvSymbol)} (hsub : V ⊆ U)
    (hUc : IsClopen U) (hUu : IsUpperSet U) (hVc : IsClopen V) (hVu : IsUpperSet V) :
    Tendsto (fun n ↦ (σ n : Measure (ℤ → EnvSymbol)) (U \ V)) L
      (𝓝 ((μ : Measure (ℤ → EnvSymbol)) (U \ V))) := by
  have heq : ∀ ρ : ProbabilityMeasure (ℤ → EnvSymbol),
      ((ρ : Measure (ℤ → EnvSymbol)) (U \ V)).toReal =
        ((ρ : Measure (ℤ → EnvSymbol)) U).toReal - ((ρ : Measure (ℤ → EnvSymbol)) V).toReal :=
    fun ρ ↦ by
      rw [measure_sdiff hsub hVc.isOpen.measurableSet.nullMeasurableSet (measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top _ _)]
  have htr : ∀ (τ : ι → ProbabilityMeasure (ℤ → EnvSymbol)) (ht : Tendsto τ L (𝓝 μ))
      {W : Set (ℤ → EnvSymbol)} (hWc : IsClopen W),
      Tendsto (fun n ↦ ((τ n : Measure (ℤ → EnvSymbol)) W).toReal) L
        (𝓝 ((μ : Measure (ℤ → EnvSymbol)) W).toReal) :=
    fun τ ht W hWc ↦ (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_isClopen τ μ ht hWc)
  rw [← ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _), heq μ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ((htr σ₁ ht1 hUc).sub (htr σ₂ ht2 hVc))
    ((htr σ₂ ht2 hUc).sub (htr σ₁ ht1 hVc)) (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [heq]; exact sub_le_sub
      (ENNReal.toReal_mono (measure_ne_top _ _)
        ((h1 n).measure_upperSet_le hUc.isOpen.measurableSet hUu))
      (ENNReal.toReal_mono (measure_ne_top _ _)
        ((h2 n).measure_upperSet_le hVc.isOpen.measurableSet hVu))
  · rw [heq]; exact sub_le_sub
      (ENNReal.toReal_mono (measure_ne_top _ _)
        ((h2 n).measure_upperSet_le hUc.isOpen.measurableSet hUu))
      (ENNReal.toReal_mono (measure_ne_top _ _)
        ((h1 n).measure_upperSet_le hVc.isOpen.measurableSet hVu))

private lemma tendsto_of_domLe_sandwich {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    (σ₁ σ σ₂ : ι → ProbabilityMeasure (ℤ → EnvSymbol)) (μ : ProbabilityMeasure (ℤ → EnvSymbol))
    (h1 : ∀ n, DomLe (σ₁ n : Measure (ℤ → EnvSymbol)) (σ n : Measure (ℤ → EnvSymbol)))
    (h2 : ∀ n, DomLe (σ n : Measure (ℤ → EnvSymbol)) (σ₂ n : Measure (ℤ → EnvSymbol)))
    (ht1 : Tendsto σ₁ L (𝓝 μ)) (ht2 : Tendsto σ₂ L (𝓝 μ))
    (hq0 : ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) {ζ | ζ x = EnvSymbol.qmark} = 0) :
    Tendsto σ L (𝓝 μ) := by
  classical
  rw [tendsto_envPM_iff_forall_cyl]; intro i k w
  by_cases hq : ∃ j₀ : Fin k, w j₀ = EnvSymbol.qmark
  · obtain ⟨j₀, hj₀⟩ := hq; let x : ℤ := i + j₀.1
    obtain ⟨hUc, hUu⟩ := isClopen_upper_cyl_filter x (k := 1)
      (fun u ↦ EnvSymbol.qmark ≤ u 0) (fun _ _ huv h ↦ h.trans (huv 0))
    obtain ⟨hVc, hVu⟩ := isClopen_upper_cyl_filter x (k := 1)
      (fun u ↦ EnvSymbol.one ≤ u 0) (fun _ _ huv h ↦ h.trans (huv 0))
    let U := {ζ : ℤ → EnvSymbol | EnvSymbol.qmark ≤ (fun j : Fin 1 ↦ ζ (x + j.1)) 0}
    let V := {ζ : ℤ → EnvSymbol | EnvSymbol.one ≤ (fun j : Fin 1 ↦ ζ (x + j.1)) 0}
    have hsub : V ⊆ U := fun ζ hζ ↦ le_trans (by decide : EnvSymbol.qmark ≤ EnvSymbol.one) hζ
    have hdiff : U \ V = {ζ : ℤ → EnvSymbol | ζ x = EnvSymbol.qmark} := by
      ext ζ; simp only [Set.mem_sdiff, U, V, Set.mem_ofPred_eq]
      change (EnvSymbol.qmark ≤ ζ (x + 0) ∧ ¬ EnvSymbol.one ≤ ζ (x + 0)) ↔ ζ x = EnvSymbol.qmark
      rw [add_zero]; cases ζ x <;> decide
    have hts := tendsto_sdiff_of_domLe_sandwich σ₁ σ σ₂ μ h1 h2 ht1 ht2 hsub hUc hUu hVc hVu
    have htr : Tendsto (fun n ↦ ((σ n : Measure (ℤ → EnvSymbol))
        {ζ | ζ x = EnvSymbol.qmark}).toReal) L (𝓝 0) := by
      have htr0 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hts
      rw [hdiff, hq0 x, ENNReal.toReal_zero] at htr0; exact htr0
    have hcyl_sub : cyl i w ⊆ {ζ : ℤ → EnvSymbol | ζ x = EnvSymbol.qmark} :=
      fun ζ hζ ↦ (hζ j₀).trans hj₀
    have htr_cyl : Tendsto (fun n ↦ ((σ n : Measure (ℤ → EnvSymbol)) (cyl i w)).toReal) L (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htr
        (fun _ ↦ ENNReal.toReal_nonneg)
        (fun n ↦ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hcyl_sub))
    rw [measure_mono_null hcyl_sub (hq0 x)]
    exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (by simp)).1
      (by simpa using htr_cyl)
  · push Not at hq
    let A : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ w j = EnvSymbol.one
    let B : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ w j = EnvSymbol.zero
    let P₁ : (Fin k → EnvSymbol) → Prop := fun u ↦ ∀ j ∈ A, u j = EnvSymbol.one
    let P₂ : (Fin k → EnvSymbol) → Prop :=
      fun u ↦ (∀ j ∈ A, u j = EnvSymbol.one) ∧ (∃ j ∈ B, EnvSymbol.qmark ≤ u j)
    obtain ⟨hUc, hUu⟩ := isClopen_upper_cyl_filter i P₁
      (fun u v huv h j hj ↦ le_antisymm le_top ((h j hj) ▸ huv j))
    obtain ⟨hVc, hVu⟩ := isClopen_upper_cyl_filter i P₂
      (fun u v huv ⟨hA, j, hj, hqj⟩ ↦
        ⟨fun m hm ↦ le_antisymm le_top ((hA m hm) ▸ huv m), j, hj, hqj.trans (huv j)⟩)
    let U := {ζ : ℤ → EnvSymbol | P₁ fun j : Fin k ↦ ζ (i + j.1)}
    let V := {ζ : ℤ → EnvSymbol | P₂ fun j : Fin k ↦ ζ (i + j.1)}
    have hdiff : U \ V = cyl i w := by
      ext ζ; simp only [Set.mem_sdiff, U, V, P₁, P₂, Set.mem_ofPred_eq, mem_cyl_iff,
        Finset.mem_filter, Finset.mem_univ, true_and, A, B]
      refine ⟨fun ⟨hA, hnot⟩ j ↦ ?_, fun hζ ↦ ⟨fun j hwj ↦ (hζ j).trans hwj, fun ⟨_, j, hwj, hqj⟩ ↦
        by have h0 := (hζ j).trans hwj; rw [h0] at hqj; exact absurd hqj (by decide)⟩⟩
      cases hwj : w j
      · have hlt : ζ (i + j.1) < EnvSymbol.qmark := by
          by_contra hle; exact hnot ⟨hA, j, hwj, not_lt.1 hle⟩
        cases hζ : ζ (i + j.1)
        · rfl
        · rw [hζ] at hlt; exact absurd hlt (by decide)
        · rw [hζ] at hlt; exact absurd hlt (by decide)
      · exact absurd hwj (hq j)
      · exact hA j hwj
    have hts := tendsto_sdiff_of_domLe_sandwich σ₁ σ σ₂ μ h1 h2 ht1 ht2
      (fun ζ (hζ : ζ ∈ V) ↦ hζ.1) hUc hUu hVc hVu
    rwa [hdiff] at hts

private lemma tendsto_atTop_iff_even_odd {α : Type*} [TopologicalSpace α] (f : ℕ → α) (a : α) :
    Tendsto f atTop (𝓝 a) ↔ Tendsto (fun m : ℕ ↦ f (2 * m)) atTop (𝓝 a) ∧
      Tendsto (fun m : ℕ ↦ f (2 * m + 1)) atTop (𝓝 a) := by
  refine ⟨fun h ↦ ⟨h.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
      fun b ↦ ⟨b, by omega⟩),
    h.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega)
      fun b ↦ ⟨b, by omega⟩)⟩, ?_⟩
  rintro ⟨heven, hodd⟩; rw [tendsto_nhds] at *; intro s hs ha
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (heven s hs ha)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hodd s hs ha)
  refine eventually_atTop.2 ⟨max (2 * N₁) (2 * N₂ + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> [simpa [two_mul] using hN₁ m (by omega);
    exact hN₂ m (by omega)]

private lemma embedPM_dirac_const (c : Fin 2) :
    embedPM (diracPM (fun _ : ℤ ↦ c)) = diracPM (fun _ : ℤ ↦ embedFin2 c) := by
  ext s hs
  change (Measure.map embedConfig (Measure.dirac fun _ ↦ c)) s =
    (Measure.dirac fun _ ↦ embedFin2 c) s
  rw [Measure.map_apply measurable_embedConfig hs,
    Measure.dirac_apply' _ (measurable_embedConfig hs), Measure.dirac_apply' _ hs]; rfl

/-- Equivalence of ergodicity between `E_{p,q}` on `{0, 1}^ℤ` and `Ê_{p,q}` on `{0, ?, 1}^ℤ`. -/
theorem prop_ergodic_env {p q : ℝ} (h : InParamSpace p q) :
    IsErgodic (gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) ↔
      IsErgodic (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) := by
  let κG := gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one
  let κE := envKernel p q h.p_nonneg h.q_nonneg h.add_le_one
  change IsErgodic κG ↔ IsErgodic κE
  constructor
  · rintro ⟨⟨ν, hν_stat, _⟩, hν_tend⟩
    let μ : ProbabilityMeasure (ℤ → EnvSymbol) := embedPM ν
    have hμ_stat : IsStationary κE μ :=
      (isStationary_embedPM_iff h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one ν).2
        hν_stat
    refine isErgodic_of_exists_stationary_tendsto κE μ hμ_stat fun ρ ↦ ?_
    let δ₀ : ProbabilityMeasure (ℤ → Fin 2) := diracPM (fun _ ↦ 0)
    let δ₁ : ProbabilityMeasure (ℤ → Fin 2) := diracPM (fun _ ↦ 1)
    have hdom0 : DomLe (embedPM δ₀ : Measure (ℤ → EnvSymbol)) (ρ : Measure (ℤ → EnvSymbol)) :=
      (embedPM_dirac_const 0).symm ▸ domLe_dirac_zero ρ
    have hdom1 : DomLe (ρ : Measure (ℤ → EnvSymbol)) (embedPM δ₁ : Measure (ℤ → EnvSymbol)) :=
      (embedPM_dirac_const 1).symm ▸ domLe_dirac_one ρ
    have hq0 : ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) {ζ | ζ x = EnvSymbol.qmark} = 0 := fun x ↦ by
      have hset : {ζ : ℤ → EnvSymbol | ζ x = EnvSymbol.qmark} =
          cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by ext ζ; simp [mem_cyl_iff]
      rw [hset]; exact embedPM_cyl_eq_zero_of_qmark ν x (j₀ := 0) rfl
    have hstep2 : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hstep21 : Tendsto (fun m : ℕ ↦ 2 * m + 1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    rw [tendsto_atTop_iff_even_odd]; refine ⟨?_, ?_⟩
    · refine tendsto_of_domLe_sandwich (fun m ↦ embedPM (kernelIter κG (2 * m) δ₀))
        (fun m ↦ kernelIter κE (2 * m) ρ) (fun m ↦ embedPM (kernelIter κG (2 * m) δ₁)) μ
        (fun m ↦ by
          rw [embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
          exact domLe_kernelIter_even_envKernel h.p_nonneg h.q_nonneg h.add_le_one hdom0 m)
        (fun m ↦ by
          rw [embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
          exact domLe_kernelIter_even_envKernel h.p_nonneg h.q_nonneg h.add_le_one hdom1 m)
        (by rw [tendsto_embedPM_iff]; exact (hν_tend ν δ₀ hν_stat).comp hstep2)
        (by rw [tendsto_embedPM_iff]; exact (hν_tend ν δ₁ hν_stat).comp hstep2) hq0
    · refine tendsto_of_domLe_sandwich (fun m ↦ embedPM (kernelIter κG (2 * m + 1) δ₁))
        (fun m ↦ kernelIter κE (2 * m + 1) ρ) (fun m ↦ embedPM (kernelIter κG (2 * m + 1) δ₀)) μ
        (fun m ↦ by
          rw [embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
          exact domLe_kernelIter_odd_envKernel h.p_nonneg h.q_nonneg h.add_le_one hdom1 m)
        (fun m ↦ by
          rw [embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
          exact domLe_kernelIter_odd_envKernel h.p_nonneg h.q_nonneg h.add_le_one hdom0 m)
        (by rw [tendsto_embedPM_iff]; exact (hν_tend ν δ₁ hν_stat).comp hstep21)
        (by rw [tendsto_embedPM_iff]; exact (hν_tend ν δ₀ hν_stat).comp hstep21) hq0
  · rintro ⟨⟨μ, hμ_stat, _⟩, hμ_tend⟩
    let δ₀ : ProbabilityMeasure (ℤ → Fin 2) := diracPM (fun _ ↦ 0)
    have hcyl_q : ∀ x : ℤ,
        (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := fun x ↦ by
      have ht := (tendsto_envPM_iff_forall_cyl _ μ).1 (hμ_tend μ (embedPM δ₀) hμ_stat) x 1
        (fun _ : Fin 1 ↦ EnvSymbol.qmark)
      have hzero : ∀ t : ℕ, (kernelIter κE t (embedPM δ₀) : Measure (ℤ → EnvSymbol))
          (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := fun t ↦ by
        rw [← embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
        exact embedPM_cyl_eq_zero_of_qmark _ x (j₀ := 0) rfl
      simp_rw [hzero] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds
    have hcompl_zero : (μ : Measure (ℤ → EnvSymbol)) (Set.range embedConfig)ᶜ = 0 := by
      have hsub : (Set.range embedConfig)ᶜ ⊆ ⋃ x : ℤ, cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by
        intro ζ hζ; rw [range_embedConfig, Set.mem_compl_iff, Set.mem_pi] at hζ; push Not at hζ
        obtain ⟨x, _, hx⟩ := hζ; refine Set.mem_iUnion.2 ⟨x, fun j ↦ ?_⟩; fin_cases j
        change ζ (x + 0) = EnvSymbol.qmark; rw [add_zero]; cases hζx : ζ x <;> simp_all
      exact measure_mono_null hsub (measure_iUnion_null hcyl_q)
    let ν_meas : Measure (ℤ → Fin 2) := (μ : Measure (ℤ → EnvSymbol)).comap embedConfig
    have hmap_ν : ν_meas.map embedConfig = (μ : Measure (ℤ → EnvSymbol)) := by
      rw [measurableEmbedding_embedConfig.map_comap]
      exact Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hcompl_zero)
    have hν_prob : IsProbabilityMeasure ν_meas := ⟨by
      have h1 : ν_meas Set.univ = (μ : Measure (ℤ → EnvSymbol)) Set.univ := by
        simpa only [Measure.map_apply measurable_embedConfig MeasurableSet.univ,
          preimage_univ] using congrArg (fun m : Measure (ℤ → EnvSymbol) ↦ m Set.univ) hmap_ν
      exact h1.trans measure_univ⟩
    let ν : ProbabilityMeasure (ℤ → Fin 2) := ⟨ν_meas, hν_prob⟩
    have hμ_eq : embedPM ν = μ := by ext s _; exact congrArg (fun m : Measure _ ↦ m s) hmap_ν
    have hν_stat : IsStationary κG ν :=
      (isStationary_embedPM_iff h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one ν).1
        (hμ_eq ▸ hμ_stat)
    refine isErgodic_of_exists_stationary_tendsto κG ν hν_stat fun ρ ↦ ?_
    rw [← tendsto_embedPM_iff, hμ_eq]
    have heq : (fun t ↦ embedPM (kernelIter κG t ρ)) = fun t ↦ kernelIter κE t (embedPM ρ) :=
      funext fun t ↦ embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one t ρ
    rw [heq]; exact hμ_tend μ (embedPM ρ) hμ_stat

end EnvelopeReduction

end Papers.arxiv_2212_01753
