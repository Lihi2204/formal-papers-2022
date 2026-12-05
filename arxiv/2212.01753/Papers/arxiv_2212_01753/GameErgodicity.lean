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
public import Papers.arxiv_2212_01753.Cylinders
public import Papers.arxiv_2212_01753.EnvelopeReduction
public import Papers.arxiv_2212_01753.OrderCoupling
public import Papers.arxiv_2212_01753.PercolationGame

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Top-Configuration Stationary Limit and Game-Ergodicity Equivalence

Existence and stationarity of the monotone weak limit `envTopLimit = lim_{N → ∞} Ê_{p,q}^N δ_?`,
preservation of the four cylinder symmetries on `envTopLimit`, `?`-free stationary reductions for
ergodicity of `E_{p,q}` and `Ê_{p,q}`, and the exact equivalence between zero probability of a
draw in the two-player percolation game and ergodicity of `E_{p,q}` (`prop_game_ergodic`).

## Main declarations

- `Papers.arxiv_2212_01753.envTopLimit`,
  `Papers.arxiv_2212_01753.isStationary_envTopLimit`,
  `Papers.arxiv_2212_01753.isSymmetricEnvMeasure_envTopLimit`: stationary symmetric weak limit
  of `Ê_{p,q}^N δ_?`.
- `Papers.arxiv_2212_01753.tendsto_kernelIter_of_envTopLimit_qmark_zero`,
  `Papers.arxiv_2212_01753.isErgodic_of_forall_stationary_qmark_zero`,
  `Papers.arxiv_2212_01753.isErgodic_of_forall_symmetric_stationary_qmark_zero`,
  `Papers.arxiv_2212_01753.no_stationary_qmark_of_forall_symmetric_stationary_qmark_zero`:
  `?`-free stationary reductions.
- `Papers.arxiv_2212_01753.boardMeasure_gameIsDraw_eq`,
  `Papers.arxiv_2212_01753.prop_game_ergodic`: exact identity between draw probability and
  `envTopLimit` `?`-density, and equivalence between zero draw probability and ergodicity of
  `E_{p,q}`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 2.4 and Section 4):
  - `\ref{prop:game_ergodic}`: `prop_game_ergodic`.
  - Remark following `\ref{lemma:suffice}`: `isSymmetricEnvMeasure_envTopLimit`,
    `isErgodic_of_forall_symmetric_stationary_qmark_zero`,
    `no_stationary_qmark_of_forall_symmetric_stationary_qmark_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### Top-Configuration Stationary Limit and Game-Ergodicity Equivalence -/

section GameErgodicity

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

theorem diamondDomLe_kernelIter_topQmark {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (N : ℕ) :
    DiamondDomLe
      (kernelIter (envKernel p q hp hq hpq) (N + 1) (diracPM (fun _ ↦ EnvSymbol.qmark)) :
        Measure (ℤ → EnvSymbol))
      (kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)) :
        Measure (ℤ → EnvSymbol)) := by
  rw [kernelIter_succ']
  exact diamondDomLe_kernelIter_envKernel hp hq hpq
    (diamondDomLe_dirac_qmark (kernelPush (envKernel p q hp hq hpq)
      (diracPM (fun _ ↦ EnvSymbol.qmark)))) N

private lemma card_filter_update_qmark {I : Finset ℤ} {f : ℤ → EnvSymbol} {x₀ : ℤ}
    (hx₀ : x₀ ∈ I) (hfx₀ : f x₀ = EnvSymbol.qmark) {b : EnvSymbol} (hb : b ≠ EnvSymbol.qmark) :
    (I.filter fun x ↦ Function.update f x₀ b x = EnvSymbol.qmark).card =
      (I.filter fun x ↦ f x = EnvSymbol.qmark).card - 1 := by
  classical
  have heq : (I.filter fun x ↦ Function.update f x₀ b x = EnvSymbol.qmark) =
      (I.filter fun x ↦ f x = EnvSymbol.qmark).erase x₀ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases hx : x = x₀
    · subst hx; simp [hb]
    · simp [hx]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨hx₀, hfx₀⟩)]

private lemma tendsto_real_finCyl_of_diamond_antitone
    (μs : ℕ → ProbabilityMeasure (ℤ → EnvSymbol))
    (hanti : ∀ N : ℕ, DiamondDomLe
      (μs (N + 1) : Measure (ℤ → EnvSymbol)) (μs N : Measure (ℤ → EnvSymbol)))
    (I : Finset ℤ) (f : ℤ → EnvSymbol) :
    ∃ L : ℝ, Tendsto (fun N ↦ ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f)).toReal)
      atTop (𝓝 L) := by
  classical
  suffices h : ∀ (m : ℕ) (I : Finset ℤ) (f : ℤ → EnvSymbol),
      (I.filter fun x ↦ f x = EnvSymbol.qmark).card = m →
      ∃ L : ℝ, Tendsto (fun N ↦ ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f)).toReal)
        atTop (𝓝 L) from h _ I f rfl
  intro m; induction m with
  | zero =>
    intro I f hm
    have hnq : ∀ x ∈ I, f x ≠ EnvSymbol.qmark := fun x hx hfx ↦ by
      have hmem : x ∈ I.filter fun z ↦ f z = EnvSymbol.qmark := Finset.mem_filter.2 ⟨hx, hfx⟩
      rw [Finset.card_eq_zero.1 hm] at hmem; simp at hmem
    let Lset : Set (ℤ → DiamondEnv) := toDiamondConfig.symm ⁻¹' (finCyl I f)
    have hL_meas : MeasurableSet Lset := toDiamondConfig.symm.measurable (measurableSet_finCyl I f)
    have hL_lower : IsLowerSet Lset := fun a b hba ha x hx ↦ by
      have haeq : (a x).toEnv = f x := ha x hx
      have hba' : DiamondEnv.ofEnv (b x).toEnv ≤ DiamondEnv.ofEnv (a x).toEnv := hba x
      rw [DiamondEnv.le_iff] at hba'
      rcases hba' with heq | hq
      · exact (congrArg DiamondEnv.toEnv heq).trans haeq
      · rw [haeq] at hq; exact absurd hq (hnq x hx)
    have heval : ∀ N : ℕ, ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f)).toReal =
        (((μs N : Measure (ℤ → EnvSymbol)).map toDiamondConfig) Lset).toReal := fun N ↦ by
      rw [Measure.map_apply toDiamondConfig.measurable hL_meas]; rfl
    simp_rw [heval]
    refine ⟨_, tendsto_atTop_ciSup (monotone_nat_of_le_succ fun N ↦
        ENNReal.toReal_mono (measure_ne_top _ _) ((hanti N).measure_lowerSet_le hL_meas hL_lower))
      ⟨1, by
        rintro _ ⟨N, rfl⟩; dsimp only
        rw [Measure.map_apply toDiamondConfig.measurable hL_meas]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top ((measure_mono (Set.subset_univ _)).trans_eq
          (measure_univ : (μs N : Measure (ℤ → EnvSymbol)) Set.univ = 1))).trans_eq
          ENNReal.toReal_one⟩⟩
  | succ m ih =>
    intro I f hm
    obtain ⟨x₀, hx₀_mem⟩ := Finset.card_pos.1
      (by omega : 0 < (I.filter fun x ↦ f x = EnvSymbol.qmark).card)
    obtain ⟨hx₀, hfx₀⟩ := Finset.mem_filter.1 hx₀_mem
    let I' := I.erase x₀; let f₀ := Function.update f x₀ EnvSymbol.zero
    let f₁ := Function.update f x₀ EnvSymbol.one
    obtain ⟨L', hL'⟩ := ih I' f
      (by rw [Finset.filter_erase, Finset.card_erase_of_mem hx₀_mem, hm]; simp)
    obtain ⟨L₀, hL₀⟩ := ih I f₀ (by rw [card_filter_update_qmark hx₀ hfx₀ (by decide), hm]; simp)
    obtain ⟨L₁, hL₁⟩ := ih I f₁ (by rw [card_filter_update_qmark hx₀ hfx₀ (by decide), hm]; simp)
    have hunion : finCyl I' f = finCyl I f₀ ∪ (finCyl I f ∪ finCyl I f₁) := by
      ext η
      simp only [mem_finCyl_iff, Set.mem_union, Finset.mem_erase, I', f₀, f₁]
      refine ⟨fun h ↦ ?_, ?_⟩
      · cases hηx : η x₀ <;> [left; (right; left); (right; right)] <;>
          intro x hx <;> by_cases hxx₀ : x = x₀ <;> simp_all [h x]
      · rintro (h | h | h) x ⟨hxx₀, hx⟩ <;> [simpa [hxx₀] using h x hx; exact h x hx;
          simpa [hxx₀] using h x hx]
    have hdisj₁ : Disjoint (finCyl I f₀) (finCyl I f ∪ finCyl I f₁) := by
      rw [Set.disjoint_left]; intro η h0 h12
      have e0 := h0 x₀ hx₀; simp only [f₀, Function.update_self] at e0
      rcases h12 with h | h
      · have := h x₀ hx₀; rw [e0, hfx₀] at this; exact absurd this (by decide)
      · have := h x₀ hx₀; simp only [f₁, Function.update_self] at this
        rw [e0] at this; exact absurd this (by decide)
    have hdisj₂ : Disjoint (finCyl I f) (finCyl I f₁) := by
      rw [Set.disjoint_left]; intro η h h1
      have e := h x₀ hx₀; have e1 := h1 x₀ hx₀
      simp only [f₁, Function.update_self] at e1; rw [hfx₀] at e; rw [e] at e1
      exact absurd e1 (by decide)
    have hsplit : ∀ N : ℕ, ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f)).toReal =
        ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I' f)).toReal -
          ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f₀)).toReal -
          ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f₁)).toReal := fun N ↦ by
      have hmeas_sum : (μs N : Measure (ℤ → EnvSymbol)) (finCyl I' f) =
          (μs N : Measure (ℤ → EnvSymbol)) (finCyl I f₀) +
            ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f) +
              (μs N : Measure (ℤ → EnvSymbol)) (finCyl I f₁)) := by
        rw [hunion,
          measure_union hdisj₁ ((measurableSet_finCyl I f).union (measurableSet_finCyl I f₁)),
          measure_union hdisj₂ (measurableSet_finCyl I f₁)]
      have hreal : ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I' f)).toReal =
          ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f₀)).toReal +
            (((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f)).toReal +
              ((μs N : Measure (ℤ → EnvSymbol)) (finCyl I f₁)).toReal) := by
        rw [hmeas_sum, ENNReal.toReal_add (measure_ne_top _ _)
            (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    simp_rw [hsplit]; exact ⟨L' - L₀ - L₁, (hL'.sub hL₀).sub hL₁⟩

/-- Existence of the weak limit of `Ê_{p,q}^N δ_?` as `N → ∞`. -/
theorem exists_tendsto_kernelIter_topQmark {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    ∃ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      Tendsto (fun N ↦ kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)))
        atTop (𝓝 μ) := by
  let μs : ℕ → ProbabilityMeasure (ℤ → EnvSymbol) :=
    fun N ↦ kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark))
  obtain ⟨μ, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := μs) (fun _ ↦ Set.mem_univ _)
  refine ⟨μ, (tendsto_envPM_iff_forall_cyl μs μ).2 fun i k w ↦ ?_⟩
  obtain ⟨f, hcyl⟩ := cyl_eq_finCyl i w
  obtain ⟨L, hL⟩ := tendsto_real_finCyl_of_diamond_antitone μs
    (diamondDomLe_kernelIter_topQmark hp hq hpq) (intervalFinset i k) f
  simp_rw [hcyl]
  have hsub2 : Tendsto (fun n ↦ ((μs (φ n) : Measure (ℤ → EnvSymbol))
      (finCyl (intervalFinset i k) f)).toReal)
      atTop (𝓝 ((μ : Measure (ℤ → EnvSymbol)) (finCyl (intervalFinset i k) f)).toReal) := by
    rw [← hcyl]; exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_isClopen _ μ hφ_tend ⟨isClosed_cyl i w, isOpen_cyl i w⟩)
  have hLeq := tendsto_nhds_unique (hL.comp hφ_mono.tendsto_atTop) hsub2
  exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1
    (hLeq ▸ hL)

/-- Stationary weak limit `μ_* = lim_{N → ∞} Ê_{p,q}^N δ_?` starting from all-`?`. -/
noncomputable def envTopLimit (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    ProbabilityMeasure (ℤ → EnvSymbol) := (exists_tendsto_kernelIter_topQmark hp hq hpq).choose

theorem tendsto_kernelIter_topQmark {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    Tendsto (fun N ↦ kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)))
      atTop (𝓝 (envTopLimit p q hp hq hpq)) :=
  (exists_tendsto_kernelIter_topQmark hp hq hpq).choose_spec

theorem isStationary_envTopLimit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsStationary (envKernel p q hp hq hpq) (envTopLimit p q hp hq hpq) := by
  rw [isStationary_def]
  have h1 := ((continuous_envPush hp hq hpq).tendsto _).comp (tendsto_kernelIter_topQmark hp hq hpq)
  have h2 : Tendsto (fun N ↦ kernelPush (envKernel p q hp hq hpq)
      (kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark))))
      atTop (𝓝 (envTopLimit p q hp hq hpq)) := by
    simp_rw [← kernelIter_succ]
    exact (tendsto_kernelIter_topQmark hp hq hpq).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

theorem isSymmetricEnvMeasure_envTopLimit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    IsSymmetricEnvMeasure (envTopLimit p q hp hq hpq) := by
  refine isSymmetricEnvMeasure_of_tendsto (tendsto_kernelIter_topQmark hp hq hpq) fun N ↦ ?_
  induction N with
  | zero => exact isSymmetricEnvMeasure_dirac_qmark
  | succ N ih => rw [kernelIter_succ]; exact lemma_suffice hp hq hpq ih

private lemma isLowerSet_diamond_cyl_embed (i : ℤ) {k : ℕ} (w : Fin k → Fin 2) :
    IsLowerSet (toDiamondConfig.symm ⁻¹' cyl i (fun j ↦ embedFin2 (w j))) := by
  intro a b hba ha j
  have haeq : (a (i + j.1)).toEnv = embedFin2 (w j) := ha j
  have hba' : DiamondEnv.ofEnv (b (i + j.1)).toEnv ≤ DiamondEnv.ofEnv (a (i + j.1)).toEnv :=
    hba (i + j.1)
  rw [DiamondEnv.le_iff] at hba'
  rcases hba' with heq | hq
  · exact (congrArg DiamondEnv.toEnv heq).trans haeq
  · rw [haeq] at hq; exact absurd hq (embedFin2_ne_qmark (w j))

private lemma pairwiseDisjoint_cyl_embed (i : ℤ) (k : ℕ) :
    Pairwise (Function.onFun Disjoint fun w : Fin k → Fin 2 ↦
      cyl i (fun j ↦ embedFin2 (w j))) := by
  intro w₁ w₂ hne; rw [Function.onFun, Set.disjoint_left]
  intro η h1 h2; apply hne; funext j; exact embedFin2_injective ((h1 j).symm.trans (h2 j))

private lemma compl_iUnion_cyl_embed (i : ℤ) (k : ℕ) :
    (⋃ w : Fin k → Fin 2, cyl i (fun j ↦ embedFin2 (w j)))ᶜ =
      ⋃ j : Fin k, cyl (i + j.1) (fun _ : Fin 1 ↦ EnvSymbol.qmark) := by
  ext η; simp only [Set.mem_compl_iff, Set.mem_iUnion, mem_cyl_iff]; push Not
  refine ⟨fun h ↦ ?_, fun ⟨j, hj⟩ w ↦ ⟨j, fun h ↦ ?_⟩⟩
  · by_contra hnq; push Not at hnq
    obtain ⟨j, hj⟩ := h (fun j ↦ if η (i + j.1) = EnvSymbol.zero then 0 else 1)
    cases hη : η (i + j.1) <;> simp_all
  · have hj0 := hj ⟨0, Nat.zero_lt_one⟩
    change η (i + j.1 + 0) = EnvSymbol.qmark at hj0; rw [add_zero] at hj0
    exact embedFin2_ne_qmark (w j) (h.symm.trans hj0)

/-- Squeeze theorem: if `envTopLimit` assigns probability zero to `?` at every site, then
`Ê_{p,q}^N ν` converges weakly to `envTopLimit` for every initial probability measure `ν`. -/
theorem tendsto_kernelIter_of_envTopLimit_qmark_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1)
    (hq0 : ∀ x : ℤ,
      (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
        (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0)
    (ν : ProbabilityMeasure (ℤ → EnvSymbol)) :
    Tendsto (fun N ↦ kernelIter (envKernel p q hp hq hpq) N ν)
      atTop (𝓝 (envTopLimit p q hp hq hpq)) := by
  classical
  let μStar := envTopLimit p q hp hq hpq
  let μs : ℕ → ProbabilityMeasure (ℤ → EnvSymbol) :=
    fun N ↦ kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark))
  let νs : ℕ → ProbabilityMeasure (ℤ → EnvSymbol) :=
    fun N ↦ kernelIter (envKernel p q hp hq hpq) N ν
  have hdom : ∀ N : ℕ, DiamondDomLe (νs N : Measure (ℤ → EnvSymbol))
      (μs N : Measure (ℤ → EnvSymbol)) :=
    fun N ↦ diamondDomLe_kernelIter_envKernel hp hq hpq (diamondDomLe_dirac_qmark ν) N
  have htμ : Tendsto μs atTop (𝓝 μStar) := tendsto_kernelIter_topQmark hp hq hpq
  rw [tendsto_envPM_iff_forall_cyl]; intro i k u
  let C : (Fin k → Fin 2) → Set (ℤ → EnvSymbol) := fun w ↦ cyl i (fun j ↦ embedFin2 (w j))
  have hC_meas : ∀ w, MeasurableSet (C w) := fun w ↦ measurableSet_cyl i _
  have hC_lower_le : ∀ (N : ℕ) (w : Fin k → Fin 2),
      ((μs N : Measure (ℤ → EnvSymbol)) (C w)).toReal ≤
        ((νs N : Measure (ℤ → EnvSymbol)) (C w)).toReal := fun N w ↦ by
    have hmeas : MeasurableSet (toDiamondConfig.symm ⁻¹' C w) :=
      toDiamondConfig.symm.measurable (hC_meas w)
    have hle := (hdom N).measure_lowerSet_le hmeas (isLowerSet_diamond_cyl_embed i w)
    rw [Measure.map_apply toDiamondConfig.measurable hmeas,
      Measure.map_apply toDiamondConfig.measurable hmeas,
      show toDiamondConfig ⁻¹' (toDiamondConfig.symm ⁻¹' C w) = C w by ext; simp] at hle
    exact ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hsum_le_one : ∀ ρ : ProbabilityMeasure (ℤ → EnvSymbol),
      ∑ w : Fin k → Fin 2, ((ρ : Measure (ℤ → EnvSymbol)) (C w)).toReal ≤ 1 := fun ρ ↦ by
    have hunion : (ρ : Measure (ℤ → EnvSymbol)) (⋃ w, C w) =
        ∑ w : Fin k → Fin 2, (ρ : Measure (ℤ → EnvSymbol)) (C w) :=
      (measure_iUnion (pairwiseDisjoint_cyl_embed i k) hC_meas).trans (tsum_fintype _)
    rw [← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _), ← hunion]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ _)).trans_eq
        (measure_univ : (ρ : Measure (ℤ → EnvSymbol)) Set.univ = 1))).trans_eq
      ENNReal.toReal_one
  have hsum_star : ∑ w : Fin k → Fin 2, ((μStar : Measure (ℤ → EnvSymbol)) (C w)).toReal = 1 := by
    have hcompl : (μStar : Measure (ℤ → EnvSymbol)) (⋃ w, C w)ᶜ = 0 := by
      rw [compl_iUnion_cyl_embed]; exact measure_iUnion_null fun j ↦ hq0 (i + j.1)
    have hunion_eq : (μStar : Measure (ℤ → EnvSymbol)) (⋃ w, C w) = 1 := by
      have hadd := measure_add_measure_compl (μ := (μStar : Measure (ℤ → EnvSymbol)))
        (MeasurableSet.iUnion hC_meas)
      rw [hcompl, add_zero, measure_univ] at hadd; exact hadd
    rw [measure_iUnion (pairwiseDisjoint_cyl_embed i k) hC_meas, tsum_fintype] at hunion_eq
    rw [← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _), hunion_eq, ENNReal.toReal_one]
  have ht_C : ∀ w : Fin k → Fin 2,
      Tendsto (fun N ↦ ((μs N : Measure (ℤ → EnvSymbol)) (C w)).toReal)
        atTop (𝓝 ((μStar : Measure (ℤ → EnvSymbol)) (C w)).toReal) :=
    fun w ↦ (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_of_isClopen μs μStar htμ ⟨isClosed_cyl i _, isOpen_cyl i _⟩)
  by_cases hqu : ∃ j₀ : Fin k, u j₀ = EnvSymbol.qmark
  · obtain ⟨j₀, hj₀⟩ := hqu
    have hdisj_u : Disjoint (cyl i u) (⋃ w, C w) := by
      rw [Set.disjoint_right]; intro η hη hu; obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hη
      exact embedFin2_ne_qmark (w j₀) ((hw j₀).symm.trans ((hu j₀).trans hj₀))
    have hbound : ∀ N : ℕ, ((νs N : Measure (ℤ → EnvSymbol)) (cyl i u)).toReal ≤
        1 - ∑ w : Fin k → Fin 2, ((μs N : Measure (ℤ → EnvSymbol)) (C w)).toReal := fun N ↦ by
      have hadd : (νs N : Measure (ℤ → EnvSymbol)) (cyl i u) +
          (νs N : Measure (ℤ → EnvSymbol)) (⋃ w, C w) ≤ 1 := by
        rw [← measure_union hdisj_u (MeasurableSet.iUnion hC_meas)]
        exact (measure_mono (Set.subset_univ _)).trans_eq
          (measure_univ : (νs N : Measure (ℤ → EnvSymbol)) Set.univ = 1)
      rw [measure_iUnion (pairwiseDisjoint_cyl_embed i k) hC_meas, tsum_fintype] at hadd
      have hreal_add : ((νs N : Measure (ℤ → EnvSymbol)) (cyl i u)).toReal +
          ∑ w : Fin k → Fin 2, ((νs N : Measure (ℤ → EnvSymbol)) (C w)).toReal ≤ 1 := by
        rw [← ENNReal.toReal_sum (fun w _ ↦ measure_ne_top _ _),
          ← ENNReal.toReal_add (measure_ne_top _ _)
            (ENNReal.sum_ne_top.2 fun w _ ↦ measure_ne_top _ _)]
        exact (ENNReal.toReal_mono ENNReal.one_ne_top hadd).trans_eq ENNReal.toReal_one
      have hsum_le : ∑ w : Fin k → Fin 2, ((μs N : Measure (ℤ → EnvSymbol)) (C w)).toReal ≤
          ∑ w : Fin k → Fin 2, ((νs N : Measure (ℤ → EnvSymbol)) (C w)).toReal :=
        Finset.sum_le_sum fun w _ ↦ hC_lower_le N w
      linarith
    have hlim_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [hsum_star] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_finsetSum Finset.univ fun w _ ↦ ht_C w))
      (fun _ ↦ ENNReal.toReal_nonneg) hbound
    have hμu : (μStar : Measure (ℤ → EnvSymbol)) (cyl i u) = 0 :=
      measure_mono_null (fun η hη ↦ Set.mem_iUnion.2 ⟨j₀, fun j ↦ by
        fin_cases j; change η (i + j₀.1 + 0) = EnvSymbol.qmark; rw [add_zero]
        exact (hη j₀).trans hj₀⟩) (measure_iUnion_null fun j ↦ hq0 (i + j.1))
    rw [hμu]; exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (by simp)).1
      (by simpa using hlim_zero)
  · push Not at hqu
    let w₀ : Fin k → Fin 2 := fun j ↦ if u j = EnvSymbol.zero then 0 else 1
    have hu_eq : u = fun j ↦ embedFin2 (w₀ j) := by funext j; cases hj : u j <;> simp_all [w₀]
    rw [show cyl i u = C w₀ by rw [hu_eq]]
    have hhigh : ∀ N : ℕ, ((νs N : Measure (ℤ → EnvSymbol)) (C w₀)).toReal ≤
        1 - ∑ w ∈ Finset.univ.erase w₀,
          ((μs N : Measure (ℤ → EnvSymbol)) (C w)).toReal := fun N ↦ by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun w ↦ ((νs N : Measure (ℤ → EnvSymbol)) (C w)).toReal) (Finset.mem_univ w₀)
      have hsum1 := hsum_le_one (νs N)
      have herase : ∑ w ∈ Finset.univ.erase w₀, ((μs N : Measure (ℤ → EnvSymbol)) (C w)).toReal ≤
          ∑ w ∈ Finset.univ.erase w₀, ((νs N : Measure (ℤ → EnvSymbol)) (C w)).toReal :=
        Finset.sum_le_sum fun w _ ↦ hC_lower_le N w
      linarith
    have hstar_erase : 1 - ∑ w ∈ Finset.univ.erase w₀,
        ((μStar : Measure (ℤ → EnvSymbol)) (C w)).toReal =
        ((μStar : Measure (ℤ → EnvSymbol)) (C w₀)).toReal := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun w ↦ ((μStar : Measure (ℤ → EnvSymbol)) (C w)).toReal) (Finset.mem_univ w₀)
      linarith
    rw [← ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (ht_C w₀)
      (hstar_erase ▸ (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_finsetSum _ fun w _ ↦ ht_C w))
      (fun N ↦ hC_lower_le N w₀) hhigh

theorem isErgodic_env_of_envTopLimit_qmark_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1)
    (hq0 : ∀ x : ℤ,
      (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
        (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0) :
    IsErgodic (envKernel p q hp hq hpq) :=
  isErgodic_of_exists_stationary_tendsto (envKernel p q hp hq hpq)
    (envTopLimit p q hp hq hpq) (isStationary_envTopLimit hp hq hpq)
    (tendsto_kernelIter_of_envTopLimit_qmark_zero hp hq hpq hq0)

/-- `?`-free stationary reduction: if every stationary distribution of `Ê_{p,q}` assigns
probability zero to `?` at every site, then both `Ê_{p,q}` and `E_{p,q}` are ergodic. -/
theorem isErgodic_of_forall_stationary_qmark_zero {p q : ℝ} (h : InParamSpace p q)
    (hstat_q : ∀ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) μ →
      ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0) :
    IsErgodic (gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) :=
  (prop_ergodic_env h).2
    (isErgodic_env_of_envTopLimit_qmark_zero h.p_nonneg h.q_nonneg h.add_le_one
      (hstat_q (envTopLimit p q h.p_nonneg h.q_nonneg h.add_le_one)
        (isStationary_envTopLimit h.p_nonneg h.q_nonneg h.add_le_one)))

/-- Symmetric `?`-free stationary reduction: if every symmetric stationary distribution of
`Ê_{p,q}` assigns probability zero to `?` at every site, then *every* stationary distribution of
`Ê_{p,q}` assigns probability zero to `?` at every site. -/
theorem no_stationary_qmark_of_forall_symmetric_stationary_qmark_zero
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (hsym_q : ∀ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel p q hp hq hpq) μ →
      IsSymmetricEnvMeasure μ →
      ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0)
    (μ : ProbabilityMeasure (ℤ → EnvSymbol))
    (hstat : IsStationary (envKernel p q hp hq hpq) μ) :
    ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
  have htop_q : ∀ x : ℤ,
      (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
        (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 :=
    hsym_q (envTopLimit p q hp hq hpq) (isStationary_envTopLimit hp hq hpq)
      (isSymmetricEnvMeasure_envTopLimit hp hq hpq)
  have htend := tendsto_kernelIter_of_envTopLimit_qmark_zero hp hq hpq htop_q μ
  have hconst : Tendsto (fun N ↦ kernelIter (envKernel p q hp hq hpq) N μ) atTop (𝓝 μ) := by
    simp [hstat.kernelIter_eq]
  have hμ_eq : μ = envTopLimit p q hp hq hpq := tendsto_nhds_unique hconst htend
  intro x; rw [hμ_eq]; exact htop_q x

/-- Symmetric `?`-free stationary reduction to ergodicity of `E_{p,q}`. -/
theorem isErgodic_of_forall_symmetric_stationary_qmark_zero {p q : ℝ} (h : InParamSpace p q)
    (hsym_q : ∀ μ : ProbabilityMeasure (ℤ → EnvSymbol),
      IsStationary (envKernel p q h.p_nonneg h.q_nonneg h.add_le_one) μ →
      IsSymmetricEnvMeasure μ →
      ∀ x : ℤ, (μ : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0) :
    IsErgodic (gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) :=
  isErgodic_of_forall_stationary_qmark_zero h
    (no_stationary_qmark_of_forall_symmetric_stationary_qmark_zero
      h.p_nonneg h.q_nonneg h.add_le_one hsym_q)

theorem boardMeasure_gameIsDraw_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (x y : ℤ) :
    boardMeasure p q hp hq hpq {ω | GameIsDraw ω x y} =
      (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
        (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) := by
  let E : ℕ → Set Board := fun N ↦ {ω : Board | gameState ω N (x, y) = EnvSymbol.qmark}
  have hE_meas : ∀ N, MeasurableSet (E N) :=
    fun N ↦ (measurable_gameState N (x, y)) (MeasurableSet.singleton EnvSymbol.qmark)
  have hE_anti : Antitone E := fun M N hMN ω hN ↦ gameState_eq_qmark_of_le ω hMN (x, y) hN
  have hE_inter : (⋂ N : ℕ, E N) = {ω : Board | GameIsDraw ω x y} := by
    ext ω; simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, gameIsDraw_iff_forall_gameState_qmark]
  have ht_board : Tendsto (fun N ↦ boardMeasure p q hp hq hpq (E N))
      atTop (𝓝 (boardMeasure p q hp hq hpq {ω | GameIsDraw ω x y})) := by
    rw [← hE_inter]; exact tendsto_measure_iInter_atTop
      (fun N ↦ (hE_meas N).nullMeasurableSet) hE_anti ⟨0, measure_ne_top _ _⟩
  have hE_eq : ∀ N : ℕ, boardMeasure p q hp hq hpq (E N) =
      (kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)) :
        Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) := fun N ↦ by
    rw [← map_gameState_boardMeasure hp hq hpq N y,
      Measure.map_apply (measurable_pi_iff.mpr fun z ↦ measurable_gameState N (z, y))
        (measurableSet_cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark))]
    congr 1; ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, mem_cyl_iff]
    constructor
    · intro h j; fin_cases j; simpa using h
    · intro h; simpa using h ⟨0, Nat.zero_lt_one⟩
  have ht_env : Tendsto (fun N ↦ (kernelIter (envKernel p q hp hq hpq) N
        (diracPM (fun _ ↦ EnvSymbol.qmark)) : Measure (ℤ → EnvSymbol))
        (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)))
      atTop (𝓝 ((envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
        (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)))) :=
    tendsto_measure_of_isClopen _ (envTopLimit p q hp hq hpq)
      (tendsto_kernelIter_topQmark hp hq hpq) ⟨isClosed_cyl x _, isOpen_cyl x _⟩
  simp_rw [hE_eq] at ht_board; exact tendsto_nhds_unique ht_board ht_env

private def localUpdate3 : (SiteLabel × EnvSymbol) × EnvSymbol → EnvSymbol :=
  fun q ↦ localUpdate q.1.1 q.1.2 q.2

private lemma gameState_cone_blockSigma_measurable (N : ℕ) {x z : ℤ} (hx : 1 ≤ x) (hz : 1 ≤ z) :
    Measurable[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v)
      {v : ℤ × ℤ | 1 ≤ v.1 ∧ 1 ≤ v.2}] (fun ω ↦ gameState ω N (x, z)) := by
  induction N generalizing x z with
  | zero => exact measurable_const
  | succ N ih =>
    simp only [gameState_succ]
    have h0 := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := fun v (ω : Board) ↦ ω v) (S := {v : ℤ × ℤ | 1 ≤ v.1 ∧ 1 ≤ v.2}) (i := (x, z)) ⟨hx, hz⟩
    have hn1 : 1 ≤ (nbrPair x).1 := by
      by_cases h : Even x <;> [rw [nbrPair_even h]; rw [nbrPair_odd h]] <;> simp <;> omega
    have hn2 : 1 ≤ (nbrPair x).2 := by
      by_cases h : Even x <;> [rw [nbrPair_even h]; rw [nbrPair_odd h]] <;> simp <;> omega
    exact (Measurable.of_discrete : Measurable localUpdate3).comp
      ((h0.prodMk (ih hn1 (by omega))).prodMk (ih hn2 (by omega)))

private lemma boardMeasure_gameIsDraw_one_one_eq_zero {p q : ℝ} (h : InParamSpace p q)
    (hdraw0 : boardMeasure p q h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω 0 0} = 0) :
    boardMeasure p q h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω 1 1} = 0 := by
  let P := boardMeasure p q h.p_nonneg h.q_nonneg h.add_le_one
  change P {ω | GameIsDraw ω 1 1} = 0
  by_cases hpq1 : p + q = 1
  · have hsub : {ω : Board | GameIsDraw ω 1 1} ⊆ {ω : Board | ω (1, 1) = SiteLabel.open_} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, gameIsDraw_iff_forall_gameState_qmark] at hω
      have h1 := hω 1; rw [gameState_succ] at h1; cases hlab : ω (1, 1) <;> simp_all
    have hopen0 : P {ω : Board | ω (1, 1) = SiteLabel.open_} = 0 := by
      have heq : {ω : Board | ω (1, 1) = SiteLabel.open_} =
          (({(1, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi (fun _ ↦ {SiteLabel.open_}) := by
        ext ω; simp
      rw [heq]; dsimp only [P]; rw [boardMeasure_def]
      rw [Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete), Finset.prod_singleton,
        PMF.toMeasure_apply_singleton _ _ .of_discrete, siteLabelPMF_apply, siteLabelRule_open]
      simp [show 1 - p - q = 0 by linarith]
    exact measure_mono_null hsub hopen0
  · have hr_pos : 0 < 1 - p - q := lt_of_le_of_ne (by linarith [h.add_le_one])
      (fun heq ↦ hpq1 (by linarith))
    let S : Set (ℤ × ℤ) := {v : ℤ × ℤ | v.1 = 0}
    let T : Set (ℤ × ℤ) := {v : ℤ × ℤ | 1 ≤ v.1 ∧ 1 ≤ v.2}
    have hdisj : Disjoint S T := Set.disjoint_left.2 fun v hS hT ↦ by
      change v.1 = 0 at hS; change 1 ≤ v.1 ∧ 1 ≤ v.2 at hT; omega
    let B : Set Board := {ω | GameIsDraw ω 1 1}
    have hB_block :
        MeasurableSet[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) T] B := by
      have heq : B = ⋂ N : ℕ, (fun ω : Board ↦ gameState ω N (1, 1)) ⁻¹' {EnvSymbol.qmark} := by
        ext ω; simp only [B, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_singleton_iff, gameIsDraw_iff_forall_gameState_qmark]
      rw [heq]; exact MeasurableSet.iInter fun N ↦
        (gameState_cone_blockSigma_measurable N le_rfl le_rfl) MeasurableSet.of_discrete
    have hindep_blocks := TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_infinitePi
        (P := fun _ : ℤ × ℤ ↦ (siteLabelPMF p q h.p_nonneg h.q_nonneg h.add_le_one).toMeasure)
        fun _ ↦ measurable_id)
      (fun _ ↦ measurable_pi_apply _) hdisj
    have hkill : ∀ A : Set Board,
        MeasurableSet[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) S] A →
        P A ≠ 0 → A ∩ B ⊆ {ω | GameIsDraw ω 0 0} → P B = 0 := fun A hA hPA hsub ↦ by
      have hIndep := hindep_blocks.indepSet_of_measurableSet hA hB_block
      have hmul0 : P A * P B = 0 := by
        have hinter : P (A ∩ B) = P A * P B := by
          simpa only [P, boardMeasure_def] using hIndep.measure_inter_eq_mul
        rw [← hinter]; exact measure_mono_null hsub hdraw0
      exact (mul_eq_zero.1 hmul0).resolve_left hPA
    by_cases hp0 : 0 < p
    · let A : Set Board := {ω | ω (0, 0) = SiteLabel.open_ ∧ ω (0, 1) = SiteLabel.trap}
      have hA_meas :
          MeasurableSet[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) S] A :=
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun v (ω : Board) ↦ ω v) (S := S) (i := (0, 0)) (rfl : (0 : ℤ) = 0)
          (MeasurableSet.singleton SiteLabel.open_)).inter
          (TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun v (ω : Board) ↦ ω v) (S := S) (i := (0, 1)) (rfl : (0 : ℤ) = 0)
            (MeasurableSet.singleton SiteLabel.trap))
      refine hkill A hA_meas ?_ ?_
      · have hpi : A = (({(0, 0), (0, 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi
            (fun v ↦ if v = (0, 0) then {SiteLabel.open_} else {SiteLabel.trap}) := by
          ext ω
          simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, ↓reduceIte, forall_eq,
            show ((0, 1) : ℤ × ℤ) ≠ (0, 0) by decide]
        rw [hpi]; dsimp only [P]; rw [boardMeasure_def]
        rw [Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
          Finset.prod_insert (by decide), Finset.prod_singleton]
        simp only [↓reduceIte, show ((0, 1) : ℤ × ℤ) ≠ (0, 0) by decide]
        simp only [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, siteLabelPMF_apply,
          siteLabelRule_open, siteLabelRule_trap]
        exact mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne'
          (ENNReal.ofReal_pos.2 hp0).ne'
      · rintro ω ⟨⟨h00, h01⟩, h11⟩
        simp only [B, Set.mem_ofPred_eq, gameIsDraw_iff_forall_gameState_qmark] at h11 ⊢
        intro N; rcases N with _ | _ | N
        · rfl
        · simp [gameState_succ, h00, localUpdate_open]
        · simp [gameState_succ, h00, h01, h11 (N + 1), localUpdate_open]
    · have hq0 : 0 < q := lt_of_le_of_ne h.q_nonneg (fun heq ↦ hp0 (by linarith [h.add_pos]))
      let A : Set Board :=
        {ω | ω (0, 0) = SiteLabel.open_ ∧ ω (0, 1) = SiteLabel.open_ ∧ ω (0, 2) = SiteLabel.target}
      have hA_meas :
          MeasurableSet[TauCeti.Probability.blockSigma (fun v (ω : Board) ↦ ω v) S] A :=
        (TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := fun v (ω : Board) ↦ ω v) (S := S) (i := (0, 0)) (rfl : (0 : ℤ) = 0)
          (MeasurableSet.singleton SiteLabel.open_)).inter
          ((TauCeti.Probability.measurable_blockSigma_of_mem
            (Z := fun v (ω : Board) ↦ ω v) (S := S) (i := (0, 1)) (rfl : (0 : ℤ) = 0)
            (MeasurableSet.singleton SiteLabel.open_)).inter
            (TauCeti.Probability.measurable_blockSigma_of_mem
              (Z := fun v (ω : Board) ↦ ω v) (S := S) (i := (0, 2)) (rfl : (0 : ℤ) = 0)
              (MeasurableSet.singleton SiteLabel.target)))
      refine hkill A hA_meas ?_ ?_
      · have hpi : A = (({(0, 0), (0, 1), (0, 2)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).pi
            (fun v ↦ if v = (0, 2) then {SiteLabel.target} else {SiteLabel.open_}) := by
          ext ω
          simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_singleton,
            Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
            show ((0, 0) : ℤ × ℤ) ≠ (0, 2) by decide,
            show ((0, 1) : ℤ × ℤ) ≠ (0, 2) by decide, ↓reduceIte]
        rw [hpi]; dsimp only [P]; rw [boardMeasure_def]
        rw [Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete),
          Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        simp only [show ((0, 0) : ℤ × ℤ) ≠ (0, 2) by decide, ↓reduceIte,
          show ((0, 1) : ℤ × ℤ) ≠ (0, 2) by decide]
        simp only [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, siteLabelPMF_apply,
          siteLabelRule_open, siteLabelRule_target]
        exact mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne'
          (mul_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne'
            (ENNReal.ofReal_pos.2 hq0).ne')
      · rintro ω ⟨⟨h00, h01, h02⟩, h11⟩
        simp only [B, Set.mem_ofPred_eq, gameIsDraw_iff_forall_gameState_qmark] at h11 ⊢
        intro N; rcases N with _ | _ | _ | N
        · rfl
        · simp [gameState_succ, h00, localUpdate_open]
        · simp [gameState_succ, h00, h01, h11 1, localUpdate_open]
        · have h02_val : gameState ω (N + 1) (0, 2) = EnvSymbol.one := by simp [gameState_succ, h02]
          have h01_val : gameState ω (N + 2) (0, 1) = EnvSymbol.zero := by
            simp [gameState_succ, h01, h02_val, localUpdate_open]
          simp [gameState_succ, h00, h01_val, h11 (N + 2), localUpdate_open]

private def shift2ME : (ℤ → EnvSymbol) ≃ᵐ (ℤ → EnvSymbol) where
  toFun η x := η (x + 2)
  invFun η x := η (x - 2)
  left_inv η := by funext x; simp
  right_inv η := by funext x; simp
  measurable_toFun := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (x + 2)
  measurable_invFun := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (x - 2)

private lemma map_shift2ME_envKernel {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) :
    (envKernel p q hp hq hpq η).map shift2ME = envKernel p q hp hq hpq (shift2ME η) := by
  rw [envKernel_apply, envStepMeasure_def, envKernel_apply, envStepMeasure_def]
  apply Measure.eq_infinitePi; intro s t _
  rw [Measure.map_apply shift2ME.measurable (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  have hpre : shift2ME ⁻¹' ((s : Set ℤ).pi t) =
      ((s.image (fun x ↦ x + 2) : Finset ℤ) : Set ℤ).pi (fun y ↦ t (y - 2)) := by
    ext ζ; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    change (∀ i ∈ s, ζ (i + 2) ∈ t i) ↔ ∀ a ∈ s, ζ (a + 2) ∈ t (a + 2 - 2)
    exact forall₂_congr fun a _ ↦ by rw [add_sub_cancel_right]
  rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ .of_discrete]
  refine (Finset.prod_bij (fun x (_ : x ∈ s) ↦ x + 2)
    (fun x hx ↦ Finset.mem_image_of_mem _ hx) (fun x₁ _ x₂ _ h ↦ by omega)
    (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy; exact ⟨x, hx, rfl⟩)
    (fun x _ ↦ ?_)).symm
  simp only [shift2ME, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, nbrPair_shift_two]
  rw [add_sub_cancel_right]

private lemma map_shift2ME_kernelIter_topQmark {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) (N : ℕ) :
    (kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)) :
      Measure (ℤ → EnvSymbol)).map shift2ME =
    (kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark)) :
      Measure (ℤ → EnvSymbol)) := by
  induction N with
  | zero =>
    ext s hs
    rw [kernelIter_zero, coe_diracPM, Measure.map_apply shift2ME.measurable hs,
      Measure.dirac_apply' _ (shift2ME.measurable hs), Measure.dirac_apply' _ hs]; rfl
  | succ N ih =>
    rw [kernelIter_succ, coe_kernelPush,
      Measure.map_bind (Kernel.aemeasurable _) shift2ME.measurable.aemeasurable]
    conv_rhs => rw [← ih, Measure.bind_map shift2ME.measurable.aemeasurable (Kernel.aemeasurable _)]
    congr 1; funext η; exact map_shift2ME_envKernel hp hq hpq η

private lemma envTopLimit_qmark_shift2 {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (x : ℤ) :
    (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
      (cyl (x + 2) (fun _ : Fin 1 ↦ EnvSymbol.qmark)) =
    (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol))
      (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) := by
  let μs : ℕ → ProbabilityMeasure (ℤ → EnvSymbol) :=
    fun N ↦ kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark))
  have heq : ∀ N : ℕ,
      (μs N : Measure (ℤ → EnvSymbol)) (cyl (x + 2) (fun _ : Fin 1 ↦ EnvSymbol.qmark)) =
        (μs N : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) := fun N ↦ by
    conv_rhs => rw [← map_shift2ME_kernelIter_topQmark hp hq hpq N]
    rw [Measure.map_apply shift2ME.measurable (measurableSet_cyl x _)]
    congr 1; ext η; simp [shift2ME, mem_cyl_iff]
  have ht1 := tendsto_measure_of_isClopen μs (envTopLimit p q hp hq hpq)
    (tendsto_kernelIter_topQmark hp hq hpq)
    ⟨isClosed_cyl (x + 2) (fun _ : Fin 1 ↦ EnvSymbol.qmark),
      isOpen_cyl (x + 2) (fun _ : Fin 1 ↦ EnvSymbol.qmark)⟩
  have ht2 := tendsto_measure_of_isClopen μs (envTopLimit p q hp hq hpq)
    (tendsto_kernelIter_topQmark hp hq hpq)
    ⟨isClosed_cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark),
      isOpen_cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)⟩
  simp_rw [heq] at ht1; exact tendsto_nhds_unique ht1 ht2

/-- Exact equivalence between zero probability of a draw in the two-player percolation game and
ergodicity of the GPCA `E_{p,q}` across the parameter space `𝒮`. -/
theorem prop_game_ergodic {p q : ℝ} (h : InParamSpace p q) :
    boardMeasure p q h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω 0 0} = 0 ↔
      IsErgodic (gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one) := by
  let κG := gpcaKernel p q h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one
  let κE := envKernel p q h.p_nonneg h.q_nonneg h.add_le_one
  let μStar := envTopLimit p q h.p_nonneg h.q_nonneg h.add_le_one
  change boardMeasure p q h.p_nonneg h.q_nonneg h.add_le_one {ω | GameIsDraw ω 0 0} = 0 ↔
    IsErgodic κG
  constructor
  · intro hdraw0
    have h0 : (μStar : Measure (ℤ → EnvSymbol)) (cyl 0 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
      rw [← boardMeasure_gameIsDraw_eq h.p_nonneg h.q_nonneg h.add_le_one 0 0]; exact hdraw0
    have h1 : (μStar : Measure (ℤ → EnvSymbol)) (cyl 1 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
      rw [← boardMeasure_gameIsDraw_eq h.p_nonneg h.q_nonneg h.add_le_one 1 1]
      exact boardMeasure_gameIsDraw_one_one_eq_zero h hdraw0
    have hadd2 : ∀ (b : ℤ) (n : ℕ),
        (μStar : Measure (ℤ → EnvSymbol)) (cyl (b + 2 * n) (fun _ : Fin 1 ↦ EnvSymbol.qmark)) =
          (μStar : Measure (ℤ → EnvSymbol)) (cyl b (fun _ : Fin 1 ↦ EnvSymbol.qmark)) := by
      intro b n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show b + 2 * ↑(n + 1) = (b + 2 * ↑n) + 2 by push_cast; ring,
          envTopLimit_qmark_shift2 h.p_nonneg h.q_nonneg h.add_le_one, ih]
    have hsub2 : ∀ (b : ℤ) (n : ℕ),
        (μStar : Measure (ℤ → EnvSymbol)) (cyl (b - 2 * n) (fun _ : Fin 1 ↦ EnvSymbol.qmark)) =
          (μStar : Measure (ℤ → EnvSymbol)) (cyl b (fun _ : Fin 1 ↦ EnvSymbol.qmark)) := by
      intro b n; induction n with
      | zero => simp
      | succ n ih =>
        rw [← envTopLimit_qmark_shift2 h.p_nonneg h.q_nonneg h.add_le_one (b - 2 * ↑(n + 1))]
        simpa [show b - 2 * (↑n + 1 : ℤ) + 2 = b - 2 * ↑n by ring] using ih
    have hall : ∀ x : ℤ,
        (μStar : Measure (ℤ → EnvSymbol)) (cyl x (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := by
      intro x; rcases le_or_gt 0 x with hx | hx
      · obtain ⟨n, hn⟩ | ⟨n, hn⟩ := Nat.even_or_odd x.toNat
        · rw [show x = 0 + 2 * ↑n by omega, hadd2]; exact h0
        · rw [show x = 1 + 2 * ↑n by omega, hadd2]; exact h1
      · obtain ⟨n, hn⟩ | ⟨n, hn⟩ := Nat.even_or_odd (-x).toNat
        · rw [show x = 0 - 2 * ↑n by omega, hsub2]; exact h0
        · rw [show x = 1 - 2 * ↑(n + 1) by omega, hsub2]; exact h1
    exact (prop_ergodic_env h).2
      (isErgodic_env_of_envTopLimit_qmark_zero h.p_nonneg h.q_nonneg h.add_le_one hall)
  · intro hgpca
    have henv : IsErgodic κE := (prop_ergodic_env h).1 hgpca
    obtain ⟨⟨μ, hμ_stat, hμ_uniq⟩, hμ_tend⟩ := henv
    let δ₀ : ProbabilityMeasure (ℤ → Fin 2) := diracPM (fun _ ↦ 0)
    have htend_δ₀ := hμ_tend μ (embedPM δ₀) hμ_stat
    have hμ_eq : μStar = μ :=
      hμ_uniq μStar (isStationary_envTopLimit h.p_nonneg h.q_nonneg h.add_le_one)
    rw [boardMeasure_gameIsDraw_eq h.p_nonneg h.q_nonneg h.add_le_one 0 0]
    change (μStar : Measure (ℤ → EnvSymbol)) (cyl 0 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0
    rw [hμ_eq]
    have ht := (tendsto_envPM_iff_forall_cyl _ μ).1 htend_δ₀ 0 1 (fun _ : Fin 1 ↦ EnvSymbol.qmark)
    have hzero : ∀ t : ℕ, (kernelIter κE t (embedPM δ₀) : Measure (ℤ → EnvSymbol))
        (cyl 0 (fun _ : Fin 1 ↦ EnvSymbol.qmark)) = 0 := fun t ↦ by
      rw [← embedPM_kernelIter h.p_nonneg h.p_le_one h.q_nonneg h.q_le_one h.add_le_one]
      exact embedPM_cyl_eq_zero_of_qmark _ 0 (j₀ := 0) rfl
    simp_rw [hzero] at ht; exact tendsto_nhds_unique ht tendsto_const_nhds

end GameErgodicity

end Papers.arxiv_2212_01753
