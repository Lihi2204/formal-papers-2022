module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.AttractorDefs
public import Papers.arxiv_2205_05556.DifferenceEquations

/-!
# Pullback Limit Sets, Maximal Invariant Subsets, and Pullback Attractors

Formalization of Sections 3.1–3.2 of `arXiv:2205.05556v1` (*Forward and Pullback Dynamics of
Nonautonomous Integrodifference Equations: Basic Constructions*) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_05556.mem_pullbackLimitFibre_iff_seq`,
  `Papers.arxiv_2205_05556.pullbackLimitSet_properties`,
  `Papers.arxiv_2205_05556.pullbackLimitSet_hausdorffSemidist_tendsto`,
  `Papers.arxiv_2205_05556.pullbackLimitFibre_eq_iInter_closure_of_isPosInvariant`:
  sequential characterization, compactness, invariance, and pullback attraction of
  $\omega_{\mathcal{A}}$.
* `Papers.arxiv_2205_05556.pullbackCore_eq_pullbackLimitSet`,
  `Papers.arxiv_2205_05556.pullbackCore_properties`,
  `Papers.arxiv_2205_05556.pullbackCore_properties_of_compact`,
  `Papers.arxiv_2205_05556.pullbackCore_maximal`: maximal invariant core $\mathcal{A}^\star$.
* `Papers.arxiv_2205_05556.isPullbackAttractor_unique`,
  `Papers.arxiv_2205_05556.isPullbackAttractor_eq_bounded_entire_solutions`,
  `Papers.arxiv_2205_05556.isPullbackAttractor_pullbackCore_of_isPullbackAbsorbing`,
  `Papers.arxiv_2205_05556.semilinearPullbackRadius`,
  `Papers.arxiv_2205_05556.semilinear_pullback_absorbing_pointwise`:
  pullback attractor uniqueness, bounded entire solutions, and pointwise semilinear absorption.

## Source correspondence

* `ForwardPullbackDynamics.tex` (`arXiv:2205.05556v1`):
  * Section 3.1 (L362–394):  and Proposition 3.1.
  * Section 3.2 (L396–430): uniqueness, bounded entire solutions, , and
    pointwise pullback absorption in Proposition 3.2.

## Formalization Notes

* Proposition 3.2: pointwise finiteness $R_\tau < \infty$ yields fibrewise
  pullback absorption (`semilinear_pullback_absorbing_pointwise`), while boundedness of
  $\mathcal{A}$ requires $\sup_{\tau \in \mathbb{I}} R_\tau < \infty$; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

private lemma mem_U_of_sub {X : Type*} {I : Set ℤ} {U : ℤ → Set X} {𝒜 : Set (ℤ × X)}
    (h : 𝒜 ⊆ extDomain I U) {t : ℤ} {x : X} (hx : x ∈ nonautFibre 𝒜 t) : x ∈ U t :=
  (mem_extDomain_iff.mp (h (mem_nonautFibre_iff.mp hx))).2

private lemma genSol_mem_of_ext {X : Type*} {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X}
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1))) {𝒜 : Set (ℤ × X)}
    (h𝒜 : 𝒜 ⊆ extDomain I U) {τ : ℤ} (hτ : τ ∈ I) {s : ℕ} {x : X}
    (hx : x ∈ nonautFibre 𝒜 (τ - s)) : genSol F τ (τ - s) x ∈ U τ :=
  genSol_mem hI hMaps (hI.sub_nat_mem hbot hτ s) hτ (by omega) (mem_U_of_sub h𝒜 hx)

private lemma genSol_step_back {X : Type*} (F : ℤ → X → X) (τ : ℤ) (s : ℕ) (a : X) :
    F τ (genSol F τ (τ - s) a) = genSol F (τ + 1) (τ + 1 - ((s + 1 : ℕ) : ℤ)) a := by
  have h : τ + 1 - ((s + 1 : ℕ) : ℤ) = τ - (s : ℤ) := by push_cast; ring
  rw [h, ← genSol_succ_of_le F (by omega)]

private lemma tendsto_edist_zero_of_tendsto {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    {y : X} (h : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun j ↦ edist (x j) y) atTop (𝓝 0) := by
  have h0 : (ENNReal.ofReal 0 : ℝ≥0∞) = 0 := ENNReal.ofReal_zero
  exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_iff_dist_tendsto_zero.mp h)).congr fun j ↦ (edist_dist _ _).symm

private lemma tendsto_hausdorffSemidist_of_esemidist {X : Type*} [PseudoMetricSpace X]
    {f : ℕ → Set X} {K : Set X}
    (h : Tendsto (fun s ↦ Metric.hausdorffESemidist (f s) K) atTop (𝓝 0)) :
    Tendsto (fun s ↦ Metric.hausdorffSemidist (f s) K) atTop (𝓝 0) := by
  have h' : Tendsto (fun s ↦ (Metric.hausdorffESemidist (f s) K).toReal) atTop
      (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [ENNReal.toReal_zero, Metric.hausdorffSemidist_def] using h'

/-! ### Section 3.1: Pullback limit sets and maximal invariant subsets -/

section PullbackLimitSets

variable {X : Type*} [MetricSpace X]

/-- Sequential characterization of the pullback limit fibre $\omega_{\mathcal{A}}(\tau)$. -/
theorem mem_pullbackLimitFibre_iff_seq {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {τ : ℤ} {y : X} :
    y ∈ pullbackLimitFibre F 𝒜 τ ↔
      ∃ (s : ℕ → ℕ) (a : ℕ → X), Tendsto s atTop atTop ∧
        (∀ n, a n ∈ nonautFibre 𝒜 (τ - s n)) ∧
        Tendsto (fun n ↦ genSol F τ (τ - s n) (a n)) atTop (𝓝 y) := by
  rw [pullbackLimitFibre_def, mem_iInter]
  constructor
  · intro hy
    have hstep : ∀ n : ℕ, ∃ t ≥ n, ∃ x ∈ nonautFibre 𝒜 (τ - t),
        dist (genSol F τ (τ - t) x) y < 1 / ((n : ℝ) + 1) := fun n ↦ by
      rcases Metric.mem_closure_iff.mp (hy n) (1 / ((n : ℝ) + 1)) (by positivity) with
        ⟨_, hz, hdz⟩
      rcases mem_iUnion.mp hz with ⟨t, ht⟩
      rcases mem_iUnion.mp ht with ⟨htn, x, hx, rfl⟩
      exact ⟨t, htn, x, hx, by simpa [dist_comm] using hdz⟩
    choose s hs a ha hdist using hstep
    exact ⟨s, a, tendsto_atTop_mono hs tendsto_id, ha, tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun n ↦ (hdist n).le)⟩
  · rintro ⟨s, a, hs, ha, hlim⟩ k
    refine mem_closure_of_tendsto hlim (eventually_atTop.mpr ?_)
    rcases (tendsto_atTop.mp hs k).exists_forall_of_atTop with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ mem_iUnion.mpr ⟨s n, mem_iUnion.mpr ⟨hN n hn, a n, ha n, rfl⟩⟩⟩

private lemma pullback_subseq_of_pac {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U) (h𝒜_bdd : IsBoundedNonaut I 𝒜)
    (hPAC : IsPullbackAsymptoticallyCompact I U F) {τ : ℤ} (hτ : τ ∈ I)
    {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) {a : ℕ → X}
    (ha : ∀ n, a n ∈ nonautFibre 𝒜 (τ - s n)) :
    ∃ y : X, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun j ↦ genSol F τ (τ - s (k j)) (a (k j))) atTop (𝓝 y) := by
  rcases isBoundedNonaut_iff.mp h𝒜_bdd with ⟨R, x₀, _, hBall⟩
  have ha_bdd : IsBounded (range a) := Metric.isBounded_ball.subset (range_subset_iff.mpr fun n ↦
    hBall (τ - s n) (hI.sub_nat_mem hbot hτ (s n)) (ha n))
  exact (isPullbackAsymptoticallyCompact_iff.mp hPAC) τ hτ s hs a ha_bdd
    fun n ↦ mem_U_of_sub h𝒜_sub (ha n)

/-- Under pullback asymptotic compactness, $\omega_{\mathcal{A}} \subseteq \mathcal{U}$ has
nonempty, compact fibres, is invariant, and pullback attracts $\mathcal{A}$. -/
theorem pullbackLimitSet_properties {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} (hU_cl : ∀ t ∈ I, IsClosed (U t))
    {F : ℤ → X → X} (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    {𝒜 : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U) (h𝒜_bdd : IsBoundedNonaut I 𝒜)
    (h𝒜_ne : IsFibreNonempty I 𝒜) (hPAC : IsPullbackAsymptoticallyCompact I U F) :
    pullbackLimitSet I F 𝒜 ⊆ extDomain I U ∧
      IsFibreNonempty I (pullbackLimitSet I F 𝒜) ∧
      IsFibreCompact I (pullbackLimitSet I F 𝒜) ∧
      IsInvariant I F (pullbackLimitSet I F 𝒜) ∧
      PullbackAttracts I F (pullbackLimitSet I F 𝒜) 𝒜 := by
  have hsub_ext : pullbackLimitSet I F 𝒜 ⊆ extDomain I U := fun ⟨τ, y⟩ hy ↦ by
    rw [pullbackLimitSet_def] at hy
    rcases mem_pullbackLimitFibre_iff_seq.mp hy.2 with ⟨s, a, _, ha, hlim⟩
    exact mem_extDomain_iff.mpr ⟨hy.1, (hU_cl τ hy.1).mem_of_tendsto hlim
      (Eventually.of_forall fun n ↦ genSol_mem_of_ext hI hbot hMaps h𝒜_sub hy.1 (ha n))⟩
  have hne : IsFibreNonempty I (pullbackLimitSet I F 𝒜) := isFibreNonempty_iff.mpr fun τ hτ ↦ by
    rw [nonautFibre_pullbackLimitSet hτ]
    choose a ha using fun n : ℕ ↦ (isFibreNonempty_iff.mp h𝒜_ne) (τ - n)
      (hI.sub_nat_mem hbot hτ n)
    rcases pullback_subseq_of_pac hI hbot h𝒜_sub h𝒜_bdd hPAC hτ tendsto_id ha with
      ⟨y, k, hk_mono, hlim⟩
    exact ⟨y, mem_pullbackLimitFibre_iff_seq.mpr
      ⟨k, a ∘ k, hk_mono.tendsto_atTop, fun j ↦ ha (k j), hlim⟩⟩
  have hcpct : IsFibreCompact I (pullbackLimitSet I F 𝒜) := isFibreCompact_iff.mpr fun τ hτ ↦ by
    rw [nonautFibre_pullbackLimitSet hτ]
    refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
    have hstep : ∀ n : ℕ, ∃ t ≥ n, ∃ x ∈ nonautFibre 𝒜 (τ - t),
        dist (genSol F τ (τ - t) x) (y n) < 1 / ((n : ℝ) + 1) := fun n ↦ by
      have hyn := hy n
      rw [pullbackLimitFibre_def, mem_iInter] at hyn
      rcases Metric.mem_closure_iff.mp (hyn n) (1 / ((n : ℝ) + 1)) (by positivity) with
        ⟨_, hz, hdz⟩
      rcases mem_iUnion.mp hz with ⟨t, ht⟩
      rcases mem_iUnion.mp ht with ⟨htn, x, hx, rfl⟩
      exact ⟨t, htn, x, hx, by simpa [dist_comm] using hdz⟩
    choose s hs a ha hdist using hstep
    rcases pullback_subseq_of_pac hI hbot h𝒜_sub h𝒜_bdd hPAC hτ
        (tendsto_atTop_mono hs tendsto_id) ha with ⟨z, k, hk_mono, hlim⟩
    refine ⟨z, mem_pullbackLimitFibre_iff_seq.mpr
      ⟨s ∘ k, a ∘ k, (tendsto_atTop_mono hs tendsto_id).comp hk_mono.tendsto_atTop,
        fun j ↦ ha (k j), hlim⟩, k, hk_mono, ?_⟩
    have hdist_k : Tendsto (fun j ↦ dist (genSol F τ (τ - s (k j)) (a (k j))) (y (k j)))
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk_mono.tendsto_atTop)
        (fun _ ↦ dist_nonneg) fun j ↦ (hdist (k j)).le
    have hsum_lim : Tendsto (fun j ↦
        dist (genSol F τ (τ - s (k j)) (a (k j))) (y (k j)) +
          dist (genSol F τ (τ - s (k j)) (a (k j))) z) atTop (𝓝 0) := by
      simpa [add_zero] using hdist_k.add (tendsto_iff_dist_tendsto_zero.mp hlim)
    exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hsum_lim (fun _ ↦ dist_nonneg) fun j ↦ by
        simpa [dist_comm] using dist_triangle (y (k j)) (genSol F τ (τ - s (k j)) (a (k j))) z)
  have hinv : IsInvariant I F (pullbackLimitSet I F 𝒜) := isInvariant_iff.mpr fun τ hτstep ↦ by
    have hτ : τ ∈ I := (mem_stepSet_iff.mp hτstep).1
    have hτ1 : τ + 1 ∈ I := (mem_stepSet_iff.mp hτstep).2
    rw [nonautFibre_pullbackLimitSet hτ, nonautFibre_pullbackLimitSet hτ1]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hxU : x ∈ U τ :=
        (mem_extDomain_iff.mp (hsub_ext (by simpa [pullbackLimitSet_def, hτ] using hx))).2
      rcases mem_pullbackLimitFibre_iff_seq.mp hx with ⟨s, a, hs, ha, hlim⟩
      have hF_lim : Tendsto (fun n ↦ F τ (genSol F τ (τ - s n) (a n))) atTop (𝓝 (F τ x)) :=
        ((hCont τ hτstep).continuousWithinAt hxU).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
            (Eventually.of_forall fun n ↦ genSol_mem_of_ext hI hbot hMaps h𝒜_sub hτ (ha n)))
      refine mem_pullbackLimitFibre_iff_seq.mpr
        ⟨fun n ↦ s n + 1, a, tendsto_atTop_mono (fun n ↦ Nat.le_succ (s n)) hs, fun n ↦ ?_,
          hF_lim.congr fun n ↦ genSol_step_back F τ (s n) (a n)⟩
      simpa [show τ + 1 - ((s n + 1 : ℕ) : ℤ) = τ - (s n : ℤ) by push_cast; ring] using ha n
    · intro y hy
      rcases mem_pullbackLimitFibre_iff_seq.mp hy with ⟨s, a, hs, ha, hlim⟩
      rcases (tendsto_atTop.mp hs 1).exists_forall_of_atTop with ⟨N, hN⟩
      let s' : ℕ → ℕ := fun n ↦ s (n + N) - 1
      let a' : ℕ → X := fun n ↦ a (n + N)
      have hs'_ge : ∀ n, 1 ≤ s (n + N) := fun n ↦ hN (n + N) (by omega)
      have hs'_lim : Tendsto s' atTop atTop := tendsto_atTop.mpr fun b ↦ by
        rcases (tendsto_atTop.mp (hs.comp (tendsto_add_atTop_nat N))
          (b + 1)).exists_forall_of_atTop with ⟨M, hM⟩
        exact eventually_atTop.mpr ⟨M, fun n hn ↦ Nat.le_sub_of_add_le (hM n hn)⟩
      have ha'_mem : ∀ n, a' n ∈ nonautFibre 𝒜 (τ - s' n) := fun n ↦ by
        have h1 := hs'_ge n
        rw [show τ - (s' n : ℤ) = τ + 1 - (s (n + N) : ℤ) by dsimp only [s']; omega]
        exact ha (n + N)
      rcases pullback_subseq_of_pac hI hbot h𝒜_sub h𝒜_bdd hPAC hτ hs'_lim ha'_mem with
        ⟨x, k, hk_mono, hx_lim⟩
      have hx_mem : x ∈ pullbackLimitFibre F 𝒜 τ := mem_pullbackLimitFibre_iff_seq.mpr
        ⟨s' ∘ k, a' ∘ k, hs'_lim.comp hk_mono.tendsto_atTop, fun j ↦ ha'_mem (k j), hx_lim⟩
      have hxU : x ∈ U τ :=
        (mem_extDomain_iff.mp (hsub_ext (by simpa [pullbackLimitSet_def, hτ] using hx_mem))).2
      have hstep_lim : Tendsto (fun j ↦ F τ (genSol F τ (τ - s' (k j)) (a' (k j)))) atTop
          (𝓝 (F τ x)) :=
        ((hCont τ hτstep).continuousWithinAt hxU).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
            (Eventually.of_forall fun j ↦
              genSol_mem_of_ext hI hbot hMaps h𝒜_sub hτ (ha'_mem (k j))))
      have hy_lim : Tendsto (fun j ↦ F τ (genSol F τ (τ - s' (k j)) (a' (k j)))) atTop
          (𝓝 y) := by
        refine (hlim.comp ((tendsto_add_atTop_nat N).comp hk_mono.tendsto_atTop)).congr fun j ↦ ?_
        have h1 := hs'_ge (k j)
        have heq : τ + 1 - (s (k j + N) : ℤ) = τ + 1 - ((s' (k j) + 1 : ℕ) : ℤ) := by
          dsimp only [s']; omega
        dsimp only [Function.comp_apply]
        rw [heq, ← genSol_step_back F τ (s' (k j)) (a' (k j))]
      exact ⟨x, hx_mem, tendsto_nhds_unique hstep_lim hy_lim⟩
  have hattr : PullbackAttracts I F (pullbackLimitSet I F 𝒜) 𝒜 := by
    rw [pullbackAttracts_iff]; intro τ hτ
    rw [nonautFibre_pullbackLimitSet hτ, ENNReal.tendsto_nhds_zero]; intro ε hε
    by_contra! hnot
    have hex : ∀ n : ℕ, ∃ s ≥ n, ε < Metric.hausdorffESemidist
        (genSol F τ (τ - s) '' nonautFibre 𝒜 (τ - s)) (pullbackLimitFibre F 𝒜 τ) :=
      fun n ↦ Filter.frequently_atTop.mp hnot n
    choose s hs hsε using hex
    have hpt : ∀ n : ℕ, ∃ a ∈ nonautFibre 𝒜 (τ - s n),
        ε < Metric.infEDist (genSol F τ (τ - s n) a) (pullbackLimitFibre F 𝒜 τ) := fun n ↦ by
      rcases (Metric.lt_hausdorffESemidist_iff).mp (hsε n) with ⟨_, ⟨a, ha, rfl⟩, haε⟩
      exact ⟨a, ha, haε⟩
    choose a ha hinf using hpt
    rcases pullback_subseq_of_pac hI hbot h𝒜_sub h𝒜_bdd hPAC hτ
        (tendsto_atTop_mono hs tendsto_id) ha with ⟨y, k, hk_mono, hlim⟩
    have hy_mem : y ∈ pullbackLimitFibre F 𝒜 τ := mem_pullbackLimitFibre_iff_seq.mpr
      ⟨s ∘ k, a ∘ k, (tendsto_atTop_mono hs tendsto_id).comp hk_mono.tendsto_atTop,
        fun j ↦ ha (k j), hlim⟩
    rcases eventually_atTop.mp
        ((ENNReal.tendsto_nhds_zero.mp (tendsto_edist_zero_of_tendsto hlim)) ε hε) with ⟨J, hJ⟩
    exact not_lt_of_ge ((Metric.infEDist_le_edist_of_mem hy_mem).trans (hJ J le_rfl)) (hinf (k J))
  exact ⟨hsub_ext, hne, hcpct, hinv, hattr⟩

/-- Real Hausdorff semidistance attraction corollary for `pullbackLimitSet`. -/
theorem pullbackLimitSet_hausdorffSemidist_tendsto {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} (hU_cl : ∀ t ∈ I, IsClosed (U t))
    {F : ℤ → X → X} (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    {𝒜 : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U) (h𝒜_bdd : IsBoundedNonaut I 𝒜)
    (h𝒜_ne : IsFibreNonempty I 𝒜) (hPAC : IsPullbackAsymptoticallyCompact I U F)
    {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun s : ℕ ↦ Metric.hausdorffSemidist
        (genSol F τ (τ - s) '' nonautFibre 𝒜 (τ - s))
        (nonautFibre (pullbackLimitSet I F 𝒜) τ))
      atTop (𝓝 0) :=
  tendsto_hausdorffSemidist_of_esemidist
    ((pullbackAttracts_iff.mp
      (pullbackLimitSet_properties hI hbot hU_cl hCont hMaps h𝒜_sub h𝒜_bdd h𝒜_ne hPAC).2.2.2.2)
      τ hτ)

omit [MetricSpace X] in
private lemma genSol_image_antitone_of_isPosInvariant {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hpos : IsPosInvariant I F 𝒜) {τ : ℤ} (hτ : τ ∈ I) {s t : ℕ} (hst : s ≤ t) :
    genSol F τ (τ - (t : ℕ)) '' nonautFibre 𝒜 (τ - (t : ℕ)) ⊆
      genSol F τ (τ - (s : ℕ)) '' nonautFibre 𝒜 (τ - (s : ℕ)) := by
  rintro _ ⟨x, hx, rfl⟩
  have h1 : genSol F (τ - (s : ℤ)) (τ - (t : ℤ)) x ∈ nonautFibre 𝒜 (τ - (s : ℤ)) :=
    hpos.image_genSol_subset hI (hI.sub_nat_mem hbot hτ t) (hI.sub_nat_mem hbot hτ s) (by omega)
      ⟨x, hx, rfl⟩
  exact ⟨_, h1, genSol_process F (by omega) (by omega) x⟩

/-- For positively invariant sets $\mathcal{A}$, the pullback limit fibre reduces to
$\bigcap_{s \ge 0} \overline{\varphi(\tau; \tau - s, \mathcal{A}(\tau - s))}$. -/
theorem pullbackLimitFibre_eq_iInter_closure_of_isPosInvariant {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {F : ℤ → X → X}
    {𝒜 : Set (ℤ × X)} (hpos : IsPosInvariant I F 𝒜) {τ : ℤ} (hτ : τ ∈ I) :
    pullbackLimitFibre F 𝒜 τ =
      ⋂ s : ℕ, closure (genSol F τ (τ - s) '' nonautFibre 𝒜 (τ - s)) := by
  rw [pullbackLimitFibre_def]
  refine iInter_congr fun s ↦ congrArg closure (Subset.antisymm
    (iUnion₂_subset fun t hst ↦ genSol_image_antitone_of_isPosInvariant hI hbot hpos hτ hst) ?_)
  exact subset_iUnion₂ (s := fun t _ ↦ genSol F τ (τ - (t : ℕ)) '' nonautFibre 𝒜 (τ - (t : ℕ)))
    s (le_refl s)

/-- Under pullback asymptotic compactness and positive invariance of a closed bounded set
$\mathcal{A}$, the maximal invariant set $\mathcal{A}^\star$ equals $\omega_{\mathcal{A}}$. -/
theorem pullbackCore_eq_pullbackLimitSet {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X}
    (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    {𝒜 : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U) (hpos : IsPosInvariant I F 𝒜)
    (hcl : IsFibreClosed I 𝒜) (h𝒜_bdd : IsBoundedNonaut I 𝒜)
    (hPAC : IsPullbackAsymptoticallyCompact I U F) :
    pullbackCore I F 𝒜 = pullbackLimitSet I F 𝒜 := by
  ext ⟨τ, y⟩
  rw [pullbackCore_def, pullbackLimitSet_def]
  refine and_congr_right fun hτ ↦ ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · rw [pullbackLimitFibre_eq_iInter_closure_of_isPosInvariant hI hbot hpos hτ, mem_iInter]
    exact fun s ↦ subset_closure ((mem_iInter.mp (pullbackCoreFibre_def F 𝒜 τ ▸ hy)) s)
  · rw [pullbackCoreFibre_def, mem_iInter]; intro s
    rcases mem_pullbackLimitFibre_iff_seq.mp hy with ⟨t, a, ht, ha, hlim⟩
    rcases (tendsto_atTop.mp ht s).exists_forall_of_atTop with ⟨N, hN⟩
    let d : ℕ → ℕ := fun n ↦ t (n + N) - s
    let a' : ℕ → X := fun n ↦ a (n + N)
    have hts : ∀ n, s ≤ t (n + N) := fun n ↦ hN (n + N) (by omega)
    have hd_lim : Tendsto d atTop atTop := tendsto_atTop.mpr fun b ↦ by
      rcases (tendsto_atTop.mp (ht.comp (tendsto_add_atTop_nat N))
        (b + s)).exists_forall_of_atTop with ⟨M, hM⟩
      exact eventually_atTop.mpr ⟨M, fun n hn ↦ Nat.le_sub_of_add_le (hM n hn)⟩
    have ha'_mem : ∀ n, a' n ∈ nonautFibre 𝒜 ((τ - s) - d n) := fun n ↦ by
      have h1 := hts n
      rw [show (τ - (s : ℤ)) - (d n : ℤ) = τ - (t (n + N) : ℤ) by dsimp only [d]; omega]
      exact ha (n + N)
    have hτs : τ - (s : ℤ) ∈ I := hI.sub_nat_mem hbot hτ s
    rcases pullback_subseq_of_pac hI hbot h𝒜_sub h𝒜_bdd hPAC hτs hd_lim ha'_mem with
      ⟨z, k, hk_mono, hz_lim⟩
    have hz_mem_𝒜 : z ∈ nonautFibre 𝒜 (τ - s) := by
      refine (isFibreClosed_iff.mp hcl (τ - s) hτs).mem_of_tendsto hz_lim
        (Eventually.of_forall fun j ↦ ?_)
      have h1 := hts (k j)
      have heq : (τ - (s : ℤ)) - (d (k j) : ℤ) = τ - (t (k j + N) : ℤ) := by
        dsimp only [d]; omega
      exact hpos.image_genSol_subset hI (hI.sub_nat_mem hbot hτ (t (k j + N))) hτs
        (by omega) ⟨a' (k j), heq ▸ ha'_mem (k j), by simp [heq]⟩
    have hz_U : z ∈ U (τ - s) := mem_U_of_sub h𝒜_sub hz_mem_𝒜
    have hg_lim : Tendsto (fun j ↦ genSol F τ (τ - s) (genSol F (τ - s) ((τ - s) - d (k j))
        (a' (k j)))) atTop (𝓝 (genSol F τ (τ - s) z)) :=
      ((continuousOn_genSol hI hCont hMaps hτs hτ (by omega)).continuousWithinAt
        hz_U).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
          (Eventually.of_forall fun j ↦
            genSol_mem_of_ext hI hbot hMaps h𝒜_sub hτs (ha'_mem (k j))))
    have hg_lim_y : Tendsto (fun j ↦ genSol F τ (τ - s) (genSol F (τ - s) ((τ - s) - d (k j))
        (a' (k j)))) atTop (𝓝 y) := by
      refine (hlim.comp ((tendsto_add_atTop_nat N).comp hk_mono.tendsto_atTop)).congr fun j ↦ ?_
      have h1 := hts (k j)
      have heq : (τ - (s : ℤ)) - (d (k j) : ℤ) = τ - (t (k j + N) : ℤ) := by
        dsimp only [d]; omega
      dsimp only [Function.comp_apply]
      rw [heq, genSol_process F (τ := τ - (t (k j + N) : ℤ)) (s := τ - (s : ℤ)) (t := τ)
        (by omega) (by omega)]
    exact ⟨z, hz_mem_𝒜, tendsto_nhds_unique hg_lim hg_lim_y⟩

omit [MetricSpace X] in
/-- Maximality of $\mathcal{A}^\star$: every invariant subset $\mathcal{B} \subseteq \mathcal{A}$
of $\mathcal{A} \subseteq \mathcal{U}$ is contained in `pullbackCore I F 𝒜`. -/
theorem pullbackCore_maximal {I : Set ℤ} (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I)
    {U : ℤ → Set X} {F : ℤ → X → X} {𝒜 ℬ : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U)
    (hsub : ℬ ⊆ 𝒜) (hinv : IsInvariant I F ℬ) :
    ℬ ⊆ pullbackCore I F 𝒜 := by
  rintro ⟨τ, x⟩ hx
  have hτ : τ ∈ I := (mem_extDomain_iff.mp (h𝒜_sub (hsub hx))).1
  rw [pullbackCore_def, mem_ofPred_eq]; dsimp only; rw [pullbackCoreFibre_def]
  refine ⟨hτ, mem_iInter.mpr fun s ↦ ?_⟩
  have heq := hinv.image_genSol_eq hI (hI.sub_nat_mem hbot hτ s) hτ (by omega)
  have hx_img : x ∈ genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) := by
    rw [heq]; exact mem_nonautFibre_iff.mpr hx
  rcases hx_img with ⟨y, hy, rfl⟩
  exact ⟨y, mem_nonautFibre_iff.mpr (hsub (mem_nonautFibre_iff.mp hy)), rfl⟩

/-- Properties of $\mathcal{A}^\star$ under pullback asymptotic compactness: $\mathcal{A}^\star
= \omega_{\mathcal{A}} \subseteq \mathcal{A}$ is nonempty, compact, invariant, maximal
invariant in $\mathcal{A}$, and pullback attracts $\mathcal{A}$. -/
theorem pullbackCore_properties {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} (hU_cl : ∀ t ∈ I, IsClosed (U t))
    {F : ℤ → X → X} (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    {𝒜 : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U) (h𝒜_ne : IsFibreNonempty I 𝒜)
    (hpos : IsPosInvariant I F 𝒜) (hcl : IsFibreClosed I 𝒜) (h𝒜_bdd : IsBoundedNonaut I 𝒜)
    (hPAC : IsPullbackAsymptoticallyCompact I U F) :
    pullbackCore I F 𝒜 = pullbackLimitSet I F 𝒜 ∧
      pullbackCore I F 𝒜 ⊆ 𝒜 ∧
      IsFibreNonempty I (pullbackCore I F 𝒜) ∧
      IsFibreCompact I (pullbackCore I F 𝒜) ∧
      IsInvariant I F (pullbackCore I F 𝒜) ∧
      PullbackAttracts I F (pullbackCore I F 𝒜) 𝒜 ∧
      ∀ ℬ ⊆ 𝒜, IsInvariant I F ℬ → ℬ ⊆ pullbackCore I F 𝒜 := by
  have heq := pullbackCore_eq_pullbackLimitSet hI hbot hCont hMaps h𝒜_sub hpos hcl h𝒜_bdd hPAC
  have hprops := pullbackLimitSet_properties hI hbot hU_cl hCont hMaps h𝒜_sub h𝒜_bdd h𝒜_ne hPAC
  have hsub_𝒜 : pullbackCore I F 𝒜 ⊆ 𝒜 := fun ⟨τ, y⟩ hy ↦ by
    rw [pullbackCore_def] at hy
    have hy0 : y ∈ genSol F τ (τ - (0 : ℕ)) '' nonautFibre 𝒜 (τ - (0 : ℕ)) :=
      (mem_iInter.mp (pullbackCoreFibre_def F 𝒜 τ ▸ hy.2)) 0
    simpa [mem_nonautFibre_iff] using hy0
  exact ⟨heq, hsub_𝒜, heq ▸ hprops.2.1, heq ▸ hprops.2.2.1, heq ▸ hprops.2.2.2.1,
    heq ▸ hprops.2.2.2.2, fun _ hℬ hinv ↦ pullbackCore_maximal hI hbot h𝒜_sub hℬ hinv⟩

/-- Compact-fibre variant without assuming pullback asymptotic compactness: when $\mathcal{A}$
has compact fibres, all conclusions on $\mathcal{A}^\star$ and $\omega_{\mathcal{A}}$ hold. -/
theorem pullbackCore_properties_of_compact {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} (hU_cl : ∀ t ∈ I, IsClosed (U t))
    {F : ℤ → X → X} (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    {𝒜 : Set (ℤ × X)} (h𝒜_sub : 𝒜 ⊆ extDomain I U) (h𝒜_ne : IsFibreNonempty I 𝒜)
    (hpos : IsPosInvariant I F 𝒜) (hcpct : IsFibreCompact I 𝒜) :
    pullbackCore I F 𝒜 = pullbackLimitSet I F 𝒜 ∧
      pullbackCore I F 𝒜 ⊆ 𝒜 ∧
      IsFibreNonempty I (pullbackCore I F 𝒜) ∧
      IsFibreCompact I (pullbackCore I F 𝒜) ∧
      IsInvariant I F (pullbackCore I F 𝒜) ∧
      PullbackAttracts I F (pullbackCore I F 𝒜) 𝒜 ∧
      ∀ ℬ ⊆ 𝒜, IsInvariant I F ℬ → ℬ ⊆ pullbackCore I F 𝒜 := by
  let K : ℤ → ℕ → Set X := fun τ s ↦ genSol F τ (τ - s) '' nonautFibre 𝒜 (τ - s)
  have hK_cpct : ∀ τ ∈ I, ∀ s : ℕ, IsCompact (K τ s) := fun τ hτ s ↦ by
    have hτs := hI.sub_nat_mem hbot hτ s
    exact ((isFibreCompact_iff.mp hcpct) (τ - s) hτs).image_of_continuousOn
      ((continuousOn_genSol hI hCont hMaps hτs hτ (by omega)).mono
        fun _ hx ↦ mem_U_of_sub h𝒜_sub hx)
  have hK_ne : ∀ τ ∈ I, ∀ s : ℕ, (K τ s).Nonempty := fun τ hτ s ↦
    ((isFibreNonempty_iff.mp h𝒜_ne) (τ - s) (hI.sub_nat_mem hbot hτ s)).image _
  have hK_anti : ∀ τ ∈ I, Antitone (K τ) := fun τ hτ _ _ hst ↦
    genSol_image_antitone_of_isPosInvariant hI hbot hpos hτ hst
  have heq : pullbackCore I F 𝒜 = pullbackLimitSet I F 𝒜 := by
    ext ⟨τ, y⟩
    rw [pullbackCore_def, pullbackLimitSet_def, mem_ofPred_eq, mem_ofPred_eq]; dsimp only
    refine and_congr_right fun hτ ↦ ?_
    have hset : pullbackCoreFibre F 𝒜 τ = pullbackLimitFibre F 𝒜 τ := by
      rw [pullbackLimitFibre_eq_iInter_closure_of_isPosInvariant hI hbot hpos hτ,
        pullbackCoreFibre_def]
      exact iInter_congr fun s ↦ ((hK_cpct τ hτ s).isClosed.closure_eq).symm
    rw [hset]
  have hsub_𝒜 : pullbackCore I F 𝒜 ⊆ 𝒜 := fun ⟨τ, y⟩ hy ↦ by
    rw [pullbackCore_def] at hy
    have hy0 : y ∈ K τ 0 := (mem_iInter.mp (pullbackCoreFibre_def F 𝒜 τ ▸ hy.2)) 0
    simpa [K, mem_nonautFibre_iff] using hy0
  have hne : IsFibreNonempty I (pullbackCore I F 𝒜) := isFibreNonempty_iff.mpr fun τ hτ ↦ by
    rw [nonautFibre_pullbackCore hτ, pullbackCoreFibre_def]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (K τ) (fun i ↦ hK_anti τ hτ (Nat.le_succ i)) (hK_ne τ hτ) (hK_cpct τ hτ 0)
      fun s ↦ (hK_cpct τ hτ s).isClosed
  have hcore_cpct : IsFibreCompact I (pullbackCore I F 𝒜) := isFibreCompact_iff.mpr fun τ hτ ↦ by
    rw [nonautFibre_pullbackCore hτ, pullbackCoreFibre_def]
    exact IsCompact.of_isClosed_subset (hK_cpct τ hτ 0)
      (isClosed_iInter fun s ↦ (hK_cpct τ hτ s).isClosed) (iInter_subset _ 0)
  have hinv : IsInvariant I F (pullbackCore I F 𝒜) := isInvariant_iff.mpr fun τ hτstep ↦ by
    have hτ : τ ∈ I := (mem_stepSet_iff.mp hτstep).1
    have hτ1 : τ + 1 ∈ I := (mem_stepSet_iff.mp hτstep).2
    rw [nonautFibre_pullbackCore hτ, nonautFibre_pullbackCore hτ1]
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [pullbackCoreFibre_def, mem_iInter] at hx ⊢; intro s
      cases s with
      | zero =>
        have hx0 : x ∈ nonautFibre 𝒜 τ := by simpa using hx 0
        simpa using (isPosInvariant_iff.mp hpos) τ hτstep ⟨x, hx0, rfl⟩
      | succ k =>
        rcases hx k with ⟨z, hz, rfl⟩
        refine ⟨z, ?_, (genSol_step_back F τ k z).symm⟩
        rw [show τ + 1 - ((k + 1 : ℕ) : ℤ) = τ - (k : ℤ) by push_cast; ring]; exact hz
    · intro y hy
      rw [pullbackCoreFibre_def, mem_iInter] at hy
      let D : ℕ → Set X := fun s ↦ K τ s ∩ (U τ ∩ F τ ⁻¹' {y})
      have hpre_cl : IsClosed (U τ ∩ F τ ⁻¹' {y}) :=
        (hCont τ hτstep).preimage_isClosed_of_isClosed (hU_cl τ hτ) isClosed_singleton
      have hD_cpct : ∀ s, IsCompact (D s) := fun s ↦ (hK_cpct τ hτ s).inter_right hpre_cl
      have hD_ne : ∀ s, (D s).Nonempty := fun s ↦ by
        have hys := hy (s + 1)
        rw [show τ + 1 - ((s + 1 : ℕ) : ℤ) = τ - (s : ℤ) by push_cast; ring] at hys
        rcases hys with ⟨z, hz, hfz⟩
        have hF_eq : F τ (genSol F τ (τ - s) z) = y := by
          rw [genSol_step_back F τ s z]
          simpa [show τ + 1 - ((s + 1 : ℕ) : ℤ) = τ - (s : ℤ) by push_cast; ring] using hfz
        exact ⟨genSol F τ (τ - s) z, ⟨z, hz, rfl⟩,
          genSol_mem_of_ext hI hbot hMaps h𝒜_sub hτ hz, hF_eq⟩
      rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
          D (fun i ↦ inter_subset_inter_left _ (hK_anti τ hτ (Nat.le_succ i)))
          hD_ne (hD_cpct 0) (fun s ↦ (hD_cpct s).isClosed) with ⟨x, hxD⟩
      rw [mem_iInter] at hxD; rw [pullbackCoreFibre_def]
      exact ⟨x, mem_iInter.mpr fun s ↦ (hxD s).1, (hxD 0).2.2⟩
  have hattr : PullbackAttracts I F (pullbackCore I F 𝒜) 𝒜 := pullbackAttracts_iff.mpr
    fun τ hτ ↦ by
      rw [nonautFibre_pullbackCore hτ, ENNReal.tendsto_nhds_zero]; intro ε hε
      by_contra! hnot
      have hex : ∀ n : ℕ, ∃ s ≥ n,
          ε < Metric.hausdorffESemidist (K τ s) (pullbackCoreFibre F 𝒜 τ) :=
        fun n ↦ Filter.frequently_atTop.mp hnot n
      choose s hs hsε using hex
      have hpt : ∀ n : ℕ, ∃ x ∈ K τ (s n), ε < Metric.infEDist x (pullbackCoreFibre F 𝒜 τ) :=
        fun n ↦ (Metric.lt_hausdorffESemidist_iff).mp (hsε n)
      choose x hx hinf using hpt
      rcases (hK_cpct τ hτ 0).isSeqCompact (fun n ↦ hK_anti τ hτ (Nat.zero_le (s n)) (hx n)) with
        ⟨y, _, k, hk_mono, hlim⟩
      have hy_core : y ∈ pullbackCoreFibre F 𝒜 τ := by
        rw [pullbackCoreFibre_def, mem_iInter]; intro m
        rcases (tendsto_atTop.mp ((tendsto_atTop_mono hs tendsto_id).comp hk_mono.tendsto_atTop)
          m).exists_forall_of_atTop with ⟨J, hJ⟩
        exact (hK_cpct τ hτ m).isClosed.mem_of_tendsto hlim
          (eventually_atTop.mpr ⟨J, fun j hj ↦ hK_anti τ hτ (hJ j hj) (hx (k j))⟩)
      rcases eventually_atTop.mp
          ((ENNReal.tendsto_nhds_zero.mp (tendsto_edist_zero_of_tendsto hlim)) ε hε) with ⟨J, hJ⟩
      exact not_lt_of_ge ((Metric.infEDist_le_edist_of_mem hy_core).trans (hJ J le_rfl))
        (hinf (k J))
  exact ⟨heq, hsub_𝒜, hne, hcore_cpct, hinv, hattr,
    fun _ hℬ hinvℬ ↦ pullbackCore_maximal hI hbot h𝒜_sub hℬ hinvℬ⟩

end PullbackLimitSets

/-! ### Section 3.2: Pullback attractors, uniqueness, and entire solutions -/

section PullbackAttractors

variable {X : Type*} [MetricSpace X]

/-- Bounded pullback attractors are unique. -/
theorem isPullbackAttractor_unique {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X} {𝒜₁ 𝒜₂ : Set (ℤ × X)}
    (h₁ : IsPullbackAttractor I U F 𝒜₁) (hB₁ : IsBoundedNonaut I 𝒜₁)
    (h₂ : IsPullbackAttractor I U F 𝒜₂) (hB₂ : IsBoundedNonaut I 𝒜₂) :
    𝒜₁ = 𝒜₂ := by
  have hsub : ∀ {𝒜 ℬ : Set (ℤ × X)}, IsPullbackAttractor I U F 𝒜 → IsBoundedNonaut I 𝒜 →
      IsPullbackAttractor I U F ℬ → 𝒜 ⊆ ℬ := by
    intro 𝒜 ℬ h𝒜 hB𝒜 hℬ
    have h𝒜' := isPullbackAttractor_iff.mp h𝒜
    have hℬ' := isPullbackAttractor_iff.mp hℬ
    rintro ⟨τ, x⟩ hx
    have hτ : τ ∈ I := (mem_extDomain_iff.mp (h𝒜'.1 hx)).1
    have hattr := (pullbackAttracts_iff.mp (hℬ'.2.2.2.2 𝒜 h𝒜'.1 hB𝒜)) τ hτ
    have hconst : Tendsto (fun _ : ℕ ↦ Metric.hausdorffESemidist
        (nonautFibre 𝒜 τ) (nonautFibre ℬ τ)) atTop (𝓝 0) :=
      hattr.congr fun s ↦ by
        rw [h𝒜'.2.2.2.1.image_genSol_eq hI (hI.sub_nat_mem hbot hτ s) hτ (by omega)]
    have he0 : Metric.hausdorffESemidist (nonautFibre 𝒜 τ) (nonautFibre ℬ τ) = 0 :=
      tendsto_nhds_unique tendsto_const_nhds hconst
    exact mem_nonautFibre_iff.mp
      (((isFibreCompact_iff.mp hℬ'.2.2.1) τ hτ).isClosed.hausdorffESemidist_eq_zero_iff.mp he0
        (mem_nonautFibre_iff.mpr hx))
  exact Subset.antisymm (hsub h₁ hB₁ h₂) (hsub h₂ hB₂ h₁)

/-- Dynamical characterization of a bounded pullback attractor as the union of all bounded entire
solutions on $\mathbb{I}$. -/
theorem isPullbackAttractor_eq_bounded_entire_solutions {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (h𝒜 : IsPullbackAttractor I U F 𝒜) (hB : IsBoundedNonaut I 𝒜) :
    𝒜 = {p ∈ extDomain I U | ∃ φ : ℤ → X,
      IsEntireSolution I U F φ ∧ IsBounded (φ '' I) ∧ φ p.1 = p.2} := by
  have h𝒜' := isPullbackAttractor_iff.mp h𝒜
  ext ⟨τ, u⟩; constructor
  · intro hu
    have hτ : τ ∈ I := (mem_extDomain_iff.mp (h𝒜'.1 hu)).1
    have hneg := (isInvariant_iff_pos_and_neg.mp h𝒜'.2.2.2.1).2
    have hpos := (isInvariant_iff_pos_and_neg.mp h𝒜'.2.2.2.1).1
    have hex_prev : ∀ n : ℕ, ∀ x ∈ nonautFibre 𝒜 (τ - n),
        τ - ((n + 1 : ℕ) : ℤ) ∈ stepSet I ∧
          ∃ y ∈ nonautFibre 𝒜 (τ - ((n + 1 : ℕ) : ℤ)), F (τ - ((n + 1 : ℕ) : ℤ)) y = x := by
      intro n x hx
      have heq_step : τ - ((n + 1 : ℕ) : ℤ) + 1 = τ - (n : ℤ) := by push_cast; ring
      have hstep : τ - ((n + 1 : ℕ) : ℤ) ∈ stepSet I := mem_stepSet_iff.mpr
        ⟨hI.sub_nat_mem hbot hτ (n + 1), heq_step ▸ hI.sub_nat_mem hbot hτ n⟩
      exact ⟨hstep, (isNegInvariant_iff.mp hneg) _ hstep (heq_step ▸ hx)⟩
    let step : ∀ n : ℕ, {x : X // x ∈ nonautFibre 𝒜 (τ - n)} →
        {x : X // x ∈ nonautFibre 𝒜 (τ - (n + 1 : ℕ))} := fun n x ↦
      ⟨Classical.choose (hex_prev n x.1 x.2).2,
        (Classical.choose_spec (hex_prev n x.1 x.2).2).1⟩
    let backSeq : (n : ℕ) → {x : X // x ∈ nonautFibre 𝒜 (τ - n)} :=
      Nat.rec ⟨u, by simpa [mem_nonautFibre_iff] using hu⟩ step
    have hback_eq : ∀ n : ℕ, F (τ - ((n + 1 : ℕ) : ℤ)) (backSeq (n + 1)).1 = (backSeq n).1 :=
      fun n ↦ (Classical.choose_spec (hex_prev n (backSeq n).1 (backSeq n).2).2).2
    let φ : ℤ → X := fun t ↦ if τ ≤ t then genSol F t τ u else (backSeq (τ - t).toNat).1
    have hφ_mem : ∀ t ∈ I, φ t ∈ nonautFibre 𝒜 t := fun t ht ↦ by
      by_cases h : τ ≤ t
      · simp only [φ, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
        exact hpos.image_genSol_subset hI hτ ht h ⟨u, mem_nonautFibre_iff.mpr hu, rfl⟩
      · have heq : τ - ((τ - t).toNat : ℤ) = t := by omega
        simp only [φ, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
        let z : X := (backSeq (τ - t).toNat).1
        have hp : z ∈ nonautFibre 𝒜 (τ - ((τ - t).toNat : ℤ)) := (backSeq (τ - t).toNat).2
        rwa [heq] at hp
    have hφ_ent : IsEntireSolution I U F φ := by
      rw [isEntireSolution_iff]
      refine ⟨fun t ht ↦ mem_U_of_sub h𝒜'.1 (hφ_mem t ht), fun t _ ↦ ?_⟩
      by_cases h : τ ≤ t
      · simp only [φ, ite_eq_left_iff.mpr fun h' ↦ absurd h h',
          ite_eq_left_iff.mpr fun h' ↦ absurd (by omega : τ ≤ t + 1) h']
        exact genSol_succ_of_le F h u
      · by_cases h1 : τ ≤ t + 1
        · have ht_eq : t = τ - 1 := by omega
          subst ht_eq
          have htau : τ - 1 + 1 = τ := sub_add_cancel τ 1
          have hto : (τ - (τ - 1)).toNat = 1 := by omega
          dsimp only [φ]
          rw [htau, ite_eq_left_iff.mpr fun h' ↦ absurd le_rfl h', genSol_self,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' h, hto]
          simpa [backSeq] using (hback_eq 0).symm
        · set m := (τ - (t + 1)).toNat
          have hto : (τ - t).toNat = m + 1 := by dsimp [m]; omega
          have hteq : t = τ - ((m + 1 : ℕ) : ℤ) := by dsimp [m]; omega
          dsimp only [φ]
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h1,
            ite_eq_right_iff.mpr fun h' ↦ absurd h' h, hto]
          change (backSeq m).1 = F t (backSeq (m + 1)).1
          rw [hteq]; exact (hback_eq m).symm
    have hφ_bdd : IsBounded (φ '' I) := by
      rcases isBoundedNonaut_iff.mp hB with ⟨R, x₀, _, hBall⟩
      exact Metric.isBounded_ball.subset fun _ ⟨t, ht, htx⟩ ↦ htx ▸ hBall t ht (hφ_mem t ht)
    exact ⟨mem_extDomain_iff.mpr ⟨hτ, (mem_extDomain_iff.mp (h𝒜'.1 hu)).2⟩,
      φ, hφ_ent, hφ_bdd, by simp [φ]⟩
  · rintro ⟨hp, φ, hφ_ent, hφ_bdd, hφ_val⟩
    dsimp only at hφ_val
    have hτ : τ ∈ I := (mem_extDomain_iff.mp hp).1
    have hφ' := isEntireSolution_iff.mp hφ_ent
    let ℬ : Set (ℤ × X) := {q : ℤ × X | q.1 ∈ I ∧ q.2 = φ q.1}
    have hℬ_sub : ℬ ⊆ extDomain I U := by
      rintro ⟨t, x⟩ ⟨ht, hx⟩; dsimp only at ht hx
      exact mem_extDomain_iff.mpr ⟨ht, hx ▸ hφ'.1 t ht⟩
    have hℬ_bdd : IsBoundedNonaut I ℬ := by
      rcases hφ_bdd.subset_ball u with ⟨R, hR⟩
      exact isBoundedNonaut_iff.mpr ⟨max R 1, u, by positivity, fun t _ x hx ↦ by
        rcases mem_nonautFibre_iff.mp hx with ⟨ht, hxt⟩; dsimp only at ht hxt
        exact hxt ▸ (Metric.ball_subset_ball (le_max_left R 1)) (hR ⟨t, ht, rfl⟩)⟩
    have hattr := (pullbackAttracts_iff.mp (h𝒜'.2.2.2.2 ℬ hℬ_sub hℬ_bdd)) τ hτ
    have hfwd : ∀ s : ℕ, IsForwardSolution I U F (τ - s) φ := fun s ↦
      isForwardSolution_iff.mpr ⟨fun t ht _ ↦ hφ'.1 t ht, fun t ht _ ↦ hφ'.2 t ht⟩
    have hinf_zero : Metric.infEDist u (nonautFibre 𝒜 τ) = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hattr fun s ↦ ?_) zero_le
      have hgen : u = genSol F τ (τ - s) (φ (τ - s)) := by
        rw [← hφ_val]
        exact eq_genSol_of_isForwardSolution hI (hfwd s) (hI.sub_nat_mem hbot hτ s) hτ (by omega)
      exact Metric.infEDist_le_hausdorffESemidist ⟨φ (τ - s),
        mem_nonautFibre_iff.mpr ⟨hI.sub_nat_mem hbot hτ s, rfl⟩, hgen.symm⟩
    have hu_cl := ((isFibreCompact_iff.mp h𝒜'.2.2.1) τ hτ).isClosed
    exact mem_nonautFibre_iff.mp ((Metric.mem_iff_infEDist_zero_of_closed hu_cl).mpr hinf_zero)

/-- Transitivity of pullback attraction under pointwise pullback absorption: if $\mathcal{K}$
pullback attracts $\mathcal{A}$ and $\mathcal{A}$ absorbs $\mathcal{B}$ at every
$\tau \in \mathbb{I}$, then $\mathcal{K}$ pullback attracts $\mathcal{B}$. -/
theorem pullbackAttracts_of_absorbed {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {F : ℤ → X → X} {𝒜 ℬ 𝒦 : Set (ℤ × X)}
    (hattr : PullbackAttracts I F 𝒦 𝒜) (habs : ∀ τ ∈ I, ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
      genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ) :
    PullbackAttracts I F 𝒦 ℬ := by
  rw [pullbackAttracts_iff]; intro τ hτ; rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp
    ((pullbackAttracts_iff.mp hattr) τ hτ)) ε hε) with ⟨S₁, hS₁⟩
  rcases habs (τ - S₁) (hI.sub_nat_mem hbot hτ S₁) with ⟨S₂, _, hS₂⟩
  refine eventually_atTop.mpr ⟨S₁ + S₂, fun s hs ↦ (Metric.hausdorffESemidist_mono_left ?_).trans
    (hS₁ S₁ le_rfl)⟩
  rintro _ ⟨x, hx, rfl⟩
  have hsplit : τ - (s : ℤ) = (τ - (S₁ : ℤ)) - ((s - S₁ : ℕ) : ℤ) := by omega
  rw [← genSol_process F (s := τ - (S₁ : ℤ)) (by omega) (by omega)]
  exact ⟨_, hS₂ (s - S₁) (by omega) ⟨x, hsplit ▸ hx, by rw [hsplit]⟩, rfl⟩

/-- Characterization $\mathcal{A}^\star = \omega_{\mathcal{A}}$ as the pullback attractor when
$\mathcal{A}$ is pullback absorbing, positively invariant, closed, nonempty, and the equation is
pullback asymptotically compact. -/
theorem isPullbackAttractor_pullbackCore_of_isPullbackAbsorbing {I : Set ℤ}
    (hI : IsDiscreteInterval I) (hbot : IsUnboundedBelow I) {U : ℤ → Set X}
    (hU_cl : ∀ t ∈ I, IsClosed (U t)) {F : ℤ → X → X}
    (hCont : ∀ t ∈ stepSet I, ContinuousOn (F t) (U t))
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1))) {𝒜 : Set (ℤ × X)}
    (hAbs : IsPullbackAbsorbing I U F 𝒜) (hpos : IsPosInvariant I F 𝒜)
    (hcl : IsFibreClosed I 𝒜) (h𝒜_ne : IsFibreNonempty I 𝒜)
    (hPAC : IsPullbackAsymptoticallyCompact I U F) :
    IsPullbackAttractor I U F (pullbackCore I F 𝒜) ∧
      IsBoundedNonaut I (pullbackCore I F 𝒜) ∧
      pullbackCore I F 𝒜 = pullbackLimitSet I F 𝒜 := by
  have hAbs' := isPullbackAbsorbing_iff.mp hAbs
  have hcore := pullbackCore_properties hI hbot hU_cl hCont hMaps hAbs'.1 h𝒜_ne hpos hcl
    hAbs'.2.1 hPAC
  refine ⟨isPullbackAttractor_iff.mpr ⟨hcore.2.1.trans hAbs'.1, hcore.2.2.1, hcore.2.2.2.1,
    hcore.2.2.2.2.1, fun ℬ hℬ_sub hℬ_bdd ↦ pullbackAttracts_of_absorbed hI hbot
      hcore.2.2.2.2.2.1 fun τ hτ ↦ hAbs'.2.2 τ hτ ℬ hℬ_sub hℬ_bdd⟩,
    hAbs'.2.1.mono hcore.2.1, hcore.1⟩

end PullbackAttractors

/-! ### Semilinear pullback radius and pointwise absorption (Proposition 3.2) -/

section SemilinearRadius

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Pullback absorbing radius series $R_\tau$ for a semilinear difference equation. -/
noncomputable def semilinearPullbackRadius (α a b : ℤ → ℝ) (K : ℝ) (τ : ℤ) : ℝ :=
  K * ∑' n : ℕ, b (τ - 1 - (n : ℤ)) * ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r)

lemma semilinearPullbackRadius_def (α a b : ℤ → ℝ) (K : ℝ) (τ : ℤ) :
    semilinearPullbackRadius α a b K τ =
      K * ∑' n : ℕ, b (τ - 1 - (n : ℤ)) *
        ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r) := by rfl

/-- Finite partial-sum upper bound in terms of `semilinearPullbackRadius`. -/
theorem semilinear_sum_Ico_le_radius {α a b : ℤ → ℝ} {K : ℝ} (hα : ∀ t, 0 ≤ α t)
    (hK : 1 ≤ K) (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t) {τ : ℤ}
    (hSum : Summable fun n : ℕ ↦
      b (τ - 1 - (n : ℤ)) * ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r)) (k : ℕ) :
    K * ∑ s ∈ Finset.Ico (τ - (k : ℤ)) τ, b s * ∏ r ∈ Finset.Ico (s + 1) τ, (α r + K * a r) ≤
      semilinearPullbackRadius α a b K τ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  rw [semilinearPullbackRadius_def]; refine mul_le_mul_of_nonneg_left ?_ hK0
  let f : ℕ → ℝ := fun n ↦
    b (τ - 1 - (n : ℤ)) * ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r)
  have heq : ∑ s ∈ Finset.Ico (τ - (k : ℤ)) τ,
        b s * ∏ r ∈ Finset.Ico (s + 1) τ, (α r + K * a r) = ∑ n ∈ Finset.range k, f n :=
    Finset.sum_bij (fun s _ ↦ (τ - 1 - s).toNat)
      (fun s hs ↦ by rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega)
      (fun _ h1 _ h2 _ ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
      (fun n hn ↦ ⟨τ - 1 - (n : ℤ), Finset.mem_Ico.mpr
        ⟨by rw [Finset.mem_range] at hn; omega, by omega⟩, by omega⟩)
      (fun s hs ↦ by
        rw [Finset.mem_Ico] at hs; dsimp only [f]
        rw [show τ - 1 - ((τ - 1 - s).toNat : ℤ) = s by omega,
          show τ - ((τ - 1 - s).toNat : ℤ) = s + 1 by omega])
  rw [heq]; exact hSum.sum_le_tsum (Finset.range k) fun n _ ↦
    mul_nonneg (hb _) (Finset.prod_nonneg fun r _ ↦ add_nonneg (hα r) (mul_nonneg hK0 (ha r)))

omit [NormedSpace ℝ X] in
private lemma norm_le_of_mem_ball {x u : X} {M : ℝ} (h : u ∈ Metric.ball x M) :
    ‖u‖ ≤ M + ‖x‖ := by
  have hux : ‖u - x‖ < M := by simpa [dist_eq_norm] using h
  exact (by abel_nf : ‖u‖ = ‖(u - x) + x‖) ▸ (norm_add_le _ _).trans (add_le_add hux.le le_rfl)

/-- Pointwise pullback absorption of bounded subsets into
$\mathcal{A} = \{(\tau, u) \in \mathcal{U} : \|u\| \le \rho + R_\tau\}$. -/
theorem semilinear_pullback_absorbing_pointwise {I : Set ℤ} (hI : IsDiscreteInterval I)
    (hbot : IsUnboundedBelow I) {U : ℤ → Set X} {F : ℤ → X → X}
    (L : ℤ → X →L[ℝ] X) (N : ℤ → X → X)
    (hMaps : ∀ t ∈ stepSet I, MapsTo (F t) (U t) (U (t + 1)))
    (hSemilin : ∀ t ∈ stepSet I, ∀ u ∈ U t, F t u = L t u + N t u)
    {α a b : ℤ → ℝ} {K ρ : ℝ} (hρ : 0 < ρ) (hα : ∀ t, 0 ≤ α t) (hK : 1 ≤ K)
    (hLin : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition L t s‖ ≤ K * ∏ r ∈ Finset.Ico s t, α r)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hN : ∀ t ∈ stepSet I, ∀ u ∈ U t, ‖N t u‖ ≤ b t + a t * ‖u‖)
    (hProd : ∀ τ ∈ I, Tendsto (fun s : ℕ ↦ ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r))
      atTop (𝓝 0))
    (hSum : ∀ τ ∈ I, Summable fun n : ℕ ↦
      b (τ - 1 - (n : ℤ)) * ∏ r ∈ Finset.Ico (τ - (n : ℤ)) τ, (α r + K * a r)) :
    let 𝒜 : Set (ℤ × X) :=
      {p ∈ extDomain I U | ‖p.2‖ ≤ ρ + semilinearPullbackRadius α a b K p.1}
    𝒜 ⊆ extDomain I U ∧ ∀ τ ∈ I, ∀ ℬ ⊆ extDomain I U, IsBoundedNonaut I ℬ →
      ∃ S : ℕ, 0 < S ∧ ∀ s ≥ S,
        genSol F τ (τ - s) '' nonautFibre ℬ (τ - s) ⊆ nonautFibre 𝒜 τ := by
  intro 𝒜; refine ⟨fun _ hp ↦ hp.1, fun τ hτ ℬ hℬ_sub hℬ_bdd ↦ ?_⟩
  rcases isBoundedNonaut_iff.mp hℬ_bdd with ⟨M, x₀, _, hBall⟩
  let C : ℝ := M + ‖x₀‖
  have hlim : Tendsto (fun s : ℕ ↦
      K * C * ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r)) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds.mul (hProd τ hτ))
  rcases eventually_atTop.mp (hlim.eventually (Iic_mem_nhds hρ)) with ⟨S₀, hS₀⟩
  refine ⟨max S₀ 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun s hs ↦ ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have hsI : τ - (s : ℤ) ∈ I := hI.sub_nat_mem hbot hτ s
  have huU : u ∈ U (τ - (s : ℤ)) := mem_U_of_sub hℬ_sub hu
  have hbound := norm_genSol_semilinear_le hI L N hMaps hSemilin hα hK hLin ha hN hsI hτ
    (by omega) huU
  have hprod_nn : 0 ≤ ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r) :=
    Finset.prod_nonneg fun r _ ↦ add_nonneg (hα r) (mul_nonneg (zero_le_one.trans hK) (ha r))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hunorm := norm_le_of_mem_ball (hBall _ hsI hu)
  have hterm1 : K * ‖u‖ * ∏ r ∈ Finset.Ico (τ - (s : ℤ)) τ, (α r + K * a r) ≤ ρ :=
    (by gcongr : K * ‖u‖ * _ ≤ K * C * _).trans (hS₀ s (le_trans (le_max_left _ _) hs))
  exact mem_nonautFibre_iff.mpr ⟨mem_extDomain_iff.mpr ⟨hτ, genSol_mem hI hMaps hsI hτ
    (by omega) huU⟩, hbound.trans (add_le_add hterm1
    (semilinear_sum_Ico_le_radius hα hK ha hb (hSum τ hτ) s))⟩

end SemilinearRadius

end Papers.arxiv_2205_05556

end
