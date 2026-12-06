module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Maullin-Sapey, Armin Schwartzman,
   Thomas E. Nichols, "Spatial Confidence Regions for Combinations of Excursion Sets in Image
   Analysis", arXiv:2201.02743 (v1), https://arxiv.org/abs/2201.02743. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02743.Assumptions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 2.1: Asymptotic Coverage of Spatial Conjunction Confidence Regions

This module proves Theorem 2.1 of Thomas
Maullin-Sapey, Armin Schwartzman, and Thomas E. Nichols, *"Spatial Confidence Regions for
Combinations of Excursion Sets in Image Analysis"* (`arXiv:2201.02743v1`):

1. **Sample-path uniform neighborhood lemmas**:
   * `eventually_disjoint_ball_confInclusionSet_of_gt`: when $H(f_0) > a \geq 0$, an open ball
     $B(f_0, \varepsilon) \subseteq C(S, \mathcal{M} \to \mathbb{R})$ is eventually disjoint from
     the inclusion event $\mathcal{E}_n(a)$.
   * `eventually_ball_subset_confInclusionSet_of_lt`: when $H(f_0) < a$, an open ball
     $B(f_0, \varepsilon) \subseteq C(S, \mathcal{M} \to \mathbb{R})$ is eventually contained in
     the inclusion event $\mathcal{E}_n(a)$.
2. **General Portmanteau sandwich theorem** (`portmanteau_sandwich_of_eventually_ball`) for
   sequences of event sets $E_n$ in a metric space.
3. **Theorem 2.1**: unconditional Portmanteau sandwich bounds
   (`prob_lt_le_liminf_and_limsup_le_prob_le`) and asymptotic coverage convergence
   $$\lim_{n \to \infty}
     \mathbb{P}\left[\hat{\mathcal{F}}_c^+(a) \subseteq \mathcal{F}_c \subseteq
       \hat{\mathcal{F}}_c^-(a)\right] = \mathbb{P}[H \leq a]$$
   (`tendsto_prob_confRegion_inclusion`).

## Main declarations

* `Papers.arxiv_2201_02743.eventually_disjoint_ball_confInclusionSet_of_gt`,
  `Papers.arxiv_2201_02743.eventually_ball_subset_confInclusionSet_of_lt`: sample-path
  neighborhood violation and inclusion lemmas.
* `Papers.arxiv_2201_02743.portmanteau_sandwich_of_eventually_ball`: Portmanteau sandwich
  theorem.
* `Papers.arxiv_2201_02743.prob_lt_le_liminf_and_limsup_le_prob_le`,
  `Papers.arxiv_2201_02743.tendsto_prob_confRegion_inclusion`: Theorem 2.1.

## Source correspondence

* Section 2.3 & Theorem 2.1 (`JASA-template.tex:215-236`):
  `prob_lt_le_liminf_and_limsup_le_prob_le`, `tendsto_prob_confRegion_inclusion`.

## Formalization notes

* `MainTheoremProof` assumes `[CompactSpace S]` (tightening "closed spatial domain
  $S \subset \mathbb{R}^N$" at `JASA-template.tex:97` to compact $S$), which is required for
  the uniform sup-norm metric on $C(S, \mathcal{M} \to \mathbb{R})$ and Theorem 2.1.
* `tendsto_prob_confRegion_inclusion` makes explicit the Portmanteau continuity-point
  hypothesis `hcont_a : P' {ω' | boundaryMaxStat μ c (G ω') = a} = 0` (`JASA-template.tex:228-235`);
  the unconditional Portmanteau sandwich bounds `prob_lt_le_liminf_and_limsup_le_prob_le` are
  proved without `hcont_a`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_02743

section MainTheoremProof

variable {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {S : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace S]

/-- **Violation of confidence region inclusion when $H(f_0) > a$.** Under Assumptions 2.2.1–2.2.3,
if $a \geq 0$ and $H(f_0) > a$ for $f_0 \in C(S, \mathcal{M} \to \mathbb{R})$, there exist
$\varepsilon > 0$ and $N_0 \in \mathbb{N}$ such that for all $n \geq N_0$, the open ball
$B(f_0, \varepsilon) \subseteq C(S, \mathcal{M} \to \mathbb{R})$ is disjoint from the inclusion
event $\mathcal{E}_n(a)$. -/
theorem eventually_disjoint_ball_confInclusionSet_of_gt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c)
    (ha : 0 ≤ a) {f₀ : C(S, ι → ℝ)} (hf₀ : a < boundaryMaxStat μ c f₀) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Disjoint (Metric.ball f₀ ε) (confInclusionSet μ σ c (τ n) a) := by
  obtain ⟨α, hα, s₀, hs₀, hlt⟩ := (lt_boundaryMaxStat_iff μ c f₀ ha).1 hf₀
  set m₀ := α.inf' hα (fun i ↦ f₀ s₀ i)
  have hm₀ : a < |m₀| := by simpa [minAbsOn_def, m₀] using hlt
  set ε := (|m₀| - a) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hpoint (f : C(S, ι → ℝ)) (hf : f ∈ Metric.ball f₀ ε) (s : S) (i : ι) :
      |f s i - f₀ s i| < ε := by
    have h1 : dist (f s i) (f₀ s i) ≤ dist f f₀ :=
      (dist_le_pi_dist (f s) (f₀ s) i).trans (ContinuousMap.dist_apply_le_dist s)
    exact h1.trans_lt hf
  rcases le_or_gt 0 m₀ with hm₀_nonneg | hm₀_neg
  · -- Case 1: m₀ > a (violation of lowerConfRegion ⊆ conjExcursionSet near s₀ in exteriorRegion)
    have hm₀_eq : m₀ = a + 3 * ε := by
      have : |m₀| = m₀ := abs_of_nonneg hm₀_nonneg
      dsimp [ε]; linarith
    have hcont_f₀ (i : ι) : ContinuousAt (fun s : S ↦ f₀ s i) s₀ :=
      ((continuous_apply i).comp f₀.continuous).continuousAt
    have h_ev_f₀ : ∀ᶠ s in 𝓝 s₀, ∀ i ∈ α, a + 2 * ε < f₀ s i := by
      rw [eventually_all_finset]
      intro i hi
      have hge : a + 3 * ε ≤ f₀ s₀ i := hm₀_eq ▸ Finset.inf'_le _ hi
      have hlt' : a + 2 * ε < f₀ s₀ i := by linarith
      exact (hcont_f₀ i).eventually (lt_mem_nhds hlt')
    have hs₀_iff := (mem_boundarySegment_iff hα).1 hs₀
    have hg_pos_outside (j : ι) (hj : j ∉ α) : 0 < stdField μ σ c j s₀ := by
      rw [stdField_def, div_pos_iff_of_pos_right (hclt.sigma_pos j s₀), sub_pos]
      exact hs₀_iff.2 j hj
    have h_ev_j : ∀ j : ι, j ∉ α → ∀ᶠ s in 𝓝 s₀,
        stdField μ σ c j s₀ / 2 ≤ stdField μ σ c j s := by
      intro j hj
      exact (hcont.continuous_stdTarget j).continuousAt.eventually
        (le_mem_nhds (half_lt_self (hg_pos_outside j hj)))
    have h_ev_all_j : ∀ᶠ s in 𝓝 s₀, ∀ j : ι, j ∉ α →
        stdField μ σ c j s₀ / 2 ≤ stdField μ σ c j s :=
      eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 (h_ev_j j)
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (h_ev_f₀.and h_ev_all_j)
    set M₀ := dist f₀ 0 + ε
    have h_f_bdd (f : C(S, ι → ℝ)) (hf : f ∈ Metric.ball f₀ ε) (s : S) (i : ι) :
        -M₀ ≤ f s i := by
      have h1 : |f₀ s i| ≤ dist f₀ 0 := by
        simpa [Real.dist_eq] using
          (dist_le_pi_dist (f₀ s) 0 i).trans
            (ContinuousMap.dist_apply_le_dist (f := f₀) (g := 0) s)
      have h2 := (abs_lt.1 (hpoint f hf s i)).1
      have h3 := (abs_le.1 h1).1
      dsimp [M₀]; linarith
    have h_tendsto_inv : ∀ j : ι, j ∉ α →
        ∀ᶠ n in atTop, a + M₀ ≤ (τ n)⁻¹ * (stdField μ σ c j s₀ / 2) := by
      intro j hj
      have hδ : 0 < stdField μ σ c j s₀ / 2 := half_pos (hg_pos_outside j hj)
      have hM_pos : 0 < a + M₀ + 1 := by
        have : 0 ≤ dist f₀ 0 := dist_nonneg
        dsimp [M₀]; linarith
      have h_pos_ev : ∀ᶠ n in atTop, 0 < τ n ∧
          τ n ≤ (stdField μ σ c j s₀ / 2) / (a + M₀ + 1) := by
        refine (Eventually.of_forall hclt.tau_pos).and ?_
        exact hclt.tau_tendsto.eventually (ge_mem_nhds (div_pos hδ hM_pos))
      filter_upwards [h_pos_ev] with n ⟨hτn, hle⟩
      have h1 : a + M₀ + 1 ≤ (stdField μ σ c j s₀ / 2) / τ n :=
        (le_div_iff₀ hτn).2 (by linarith [(le_div_iff₀ hM_pos).1 hle])
      rw [div_eq_inv_mul] at h1
      linarith
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 (h_tendsto_inv j))
    refine ⟨ε, hε, N₀, fun n hn ↦ Set.disjoint_left.2 fun f hf hinc ↦ ?_⟩
    have h_ev_g_small : ∀ᶠ s in 𝓝 s₀, ∀ i ∈ α, -ε < (τ n)⁻¹ * stdField μ σ c i s := by
      rw [eventually_all_finset]
      intro i hi
      have hg0 : stdField μ σ c i s₀ = 0 := by
        rw [stdField_def, hs₀_iff.1 i hi, sub_self, zero_div]
      have hcont_i : ContinuousAt (fun s ↦ (τ n)⁻¹ * stdField μ σ c i s) s₀ :=
        (continuous_const.mul (hcont.continuous_stdTarget i)).continuousAt
      refine hcont_i.eventually ?_
      dsimp only
      rw [hg0, mul_zero]
      exact lt_mem_nhds (neg_lt_zero.2 hε)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 h_ev_g_small
    set r := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    obtain ⟨sn, hsn_ball, hsn_ext⟩ :=
      hreg.ball_inter_exteriorRegion_nonempty α (mem_nonemptyPowerset_iff.2 hα) s₀ hs₀ r hr
    have hsn_not_F : sn ∉ conjExcursionSet μ c :=
      exteriorRegion_subset_compl_conjExcursionSet hα hsn_ext
    have hsn_ball₁ : sn ∈ Metric.ball s₀ r₁ :=
      Metric.ball_subset_ball (min_le_left _ _) hsn_ball
    have hsn_ball₂ : sn ∈ Metric.ball s₀ r₂ :=
      Metric.ball_subset_ball (min_le_right _ _) hsn_ball
    have hsn_in_plus : sn ∈ fieldConfRegion μ σ c (τ n) a f := by
      rw [mem_fieldConfRegion_iff]
      intro i
      by_cases hi : i ∈ α
      · have h1 := (hball₁ hsn_ball₁).1 i hi
        have h2 := hball₂ hsn_ball₂ i hi
        have h3 := (abs_lt.1 (hpoint f hf sn i)).1
        linarith
      · have h1 := (hball₁ hsn_ball₁).2 i hi
        have h2 := hN₀ n hn i hi
        have h3 : (τ n)⁻¹ * (stdField μ σ c i s₀ / 2) ≤ (τ n)⁻¹ * stdField μ σ c i sn :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hclt.tau_pos n)).le
        have h4 := h_f_bdd f hf sn i
        linarith
    exact hsn_not_F ((mem_confInclusionSet_iff.1 hinc).1 hsn_in_plus)
  · -- Case 2: m₀ < -a (violation of conjExcursionSet ⊆ upperConfRegion right at s₀)
    have hm₀_eq : m₀ = -a - 3 * ε := by
      have : |m₀| = -m₀ := abs_of_neg hm₀_neg
      dsimp [ε]; linarith
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hα (fun i ↦ f₀ s₀ i)
    refine ⟨ε, hε, 0, fun n _ ↦ Set.disjoint_left.2 fun f hf hinc ↦ ?_⟩
    have hs₀_F : s₀ ∈ conjExcursionSet μ c :=
      conjLevelSet_subset_conjExcursionSet μ c (boundarySegment_subset_conjLevelSet μ c α hs₀)
    have h_upper := mem_fieldConfRegion_iff.1 ((mem_confInclusionSet_iff.1 hinc).2 hs₀_F) i₀
    have hg0 : stdField μ σ c i₀ s₀ = 0 := by
      rw [stdField_def, ((mem_boundarySegment_iff hα).1 hs₀).1 i₀ hi₀, sub_self, zero_div]
    rw [hg0, mul_zero, zero_add] at h_upper
    have h1 := (abs_lt.1 (hpoint f hf s₀ i₀)).2
    have h2 : f₀ s₀ i₀ = -a - 3 * ε := hi₀_eq.symm.trans hm₀_eq
    linarith

omit [CompactSpace S] in
private lemma exists_boundary_crossing_of_outside {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c)
    {s₀ : S} (hs₀ : s₀ ∈ conjLevelSet μ c) {r : ℝ} (hr : 0 < r)
    (hr_sep : ∀ j : ι, j ∉ activeIndices μ c s₀ →
      ∀ z ∈ Metric.ball s₀ r, 0 < stdField μ σ c j z)
    (hr_conn : ∀ α ∈ nonemptyPowerset ι,
      s₀ ∈ frontier (⋂ i ∈ α, excursionSet μ c i) →
      IsPathConnected (Metric.ball s₀ r ∩ interior (⋂ i ∈ α, excursionSet μ c i)))
    {s : S} (hs_ball : s ∈ Metric.ball s₀ r) (hs_notF : s ∉ conjExcursionSet μ c) :
    ∃ β ∈ nonemptyPowerset ι, ∃ sStar ∈ Metric.ball s₀ r ∩ boundarySegment μ c β,
      ∀ i ∈ β, stdField μ σ c i s ≤ 0 := by
  classical
  set α₀ := activeIndices μ c s₀
  set αPlus := Finset.univ.filter (fun j : ι ↦ 0 < stdField μ σ c j s)
  set αMinus := Finset.univ.filter (fun i : ι ↦ stdField μ σ c i s ≤ 0)
  by_cases h_eq : αMinus = α₀
  · refine ⟨α₀, activeIndices_mem_nonemptyPowerset hs₀, s₀,
      ⟨Metric.mem_ball_self hr, mem_boundarySegment_activeIndices hs₀⟩, fun i hi ↦ ?_⟩
    have : i ∈ αMinus := h_eq.symm ▸ hi
    exact (Finset.mem_filter.1 this).2
  · have h_sub : αMinus ⊆ α₀ := by
      intro i hi
      have hle := (Finset.mem_filter.1 hi).2
      by_contra hne
      exact hle.not_gt (hr_sep i hne s hs_ball)
    obtain ⟨j₀, hj₀_α₀, hj₀_not_minus⟩ :=
      Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨h_sub, h_eq⟩)
    have hj₀_plus : j₀ ∈ αPlus := by
      simp only [αPlus, αMinus, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        at hj₀_not_minus ⊢
      exact hj₀_not_minus
    have hαPlus_ne : αPlus.Nonempty := ⟨j₀, hj₀_plus⟩
    have hαPlus_mem : αPlus ∈ nonemptyPowerset ι := mem_nonemptyPowerset_iff.2 hαPlus_ne
    have hs₀_fr : s₀ ∈ frontier (⋂ j ∈ αPlus, excursionSet μ c j) := by
      have hclosed : IsClosed (⋂ j ∈ αPlus, excursionSet μ c j) :=
        isClosed_biInter fun j _ ↦ isClosed_excursionSet hσ hcont.continuous_stdTarget j
      rw [hclosed.frontier_eq]
      refine ⟨mem_iInter₂.2 fun j _ ↦
        mem_excursionSet_iff.2 ((mem_conjLevelSet_iff.1 hs₀).1 j), fun hs₀_int ↦ ?_⟩
      have hj₀_int : s₀ ∈ interior (excursionSet μ c j₀) :=
        interior_mono (biInter_subset_of_mem hj₀_plus) hs₀_int
      obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hj₀_int)
      obtain ⟨z, hz_ball, hz_ext⟩ := hreg.ball_inter_exteriorRegion_nonempty
        α₀ (activeIndices_mem_nonemptyPowerset hs₀) s₀
        (mem_boundarySegment_activeIndices hs₀) r' hr'
      exact ((mem_exteriorRegion_iff.1 hz_ext).1 j₀ hj₀_α₀).not_ge
        (mem_excursionSet_iff.1 (hball' hz_ball))
    have hconn := hr_conn αPlus hαPlus_mem hs₀_fr
    obtain ⟨x, hx_ball, hx_int⟩ := hreg.ball_inter_interior_nonempty s₀ hs₀ r hr
    have hx_in : x ∈ Metric.ball s₀ r ∩ interior (⋂ j ∈ αPlus, excursionSet μ c j) := by
      refine ⟨hx_ball, interior_mono (fun z hz ↦ mem_iInter₂.2 fun j _ ↦ ?_) hx_int⟩
      exact mem_excursionSet_iff.2 ((mem_conjExcursionSet_iff.1 hz) j)
    have hs_in : s ∈ Metric.ball s₀ r ∩ interior (⋂ j ∈ αPlus, excursionSet μ c j) := by
      refine ⟨hs_ball, subset_interior_biInter_excursionSet hσ hcont.continuous_stdTarget αPlus ?_⟩
      intro j hj
      have hpos : 0 < stdField μ σ c j s := (Finset.mem_filter.1 hj).2
      rw [stdField_def, div_pos_iff_of_pos_right (hσ j s), sub_pos] at hpos
      exact hpos
    obtain ⟨γ, hγ_in⟩ := hconn.joinedIn x hx_in s hs_in
    set φ : Icc (0 : ℝ) 1 → ℝ :=
      fun t ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ stdField μ σ c i (γ t))
    have hφ_cont : Continuous φ :=
      Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦
        (hcont.continuous_stdTarget i).comp γ.continuous
    have hγ0 : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = x := γ.source
    have hγ1 : γ ⟨1, right_mem_Icc.2 zero_le_one⟩ = s := γ.target
    have hφ0 : 0 ≤ φ ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
      simp only [φ, hγ0, Finset.le_inf'_iff]
      intro i _
      have hx_F : x ∈ conjExcursionSet (stdField μ σ c) 0 := by
        rw [← conjExcursionSet_eq_stdField_ge_zero μ σ c hσ]
        exact interior_subset hx_int
      exact (mem_conjExcursionSet_iff.1 hx_F) i
    have hφ1 : φ ⟨1, right_mem_Icc.2 zero_le_one⟩ ≤ 0 := by
      simp only [φ, hγ1]
      rw [conjExcursionSet_eq_stdField_ge_zero μ σ c hσ, mem_conjExcursionSet_iff, not_forall]
        at hs_notF
      obtain ⟨i, hi⟩ := hs_notF
      exact (Finset.inf'_le _ (Finset.mem_univ i)).trans (not_le.1 hi).le
    have h0_mem : (0 : ℝ) ∈ Icc (φ ⟨1, right_mem_Icc.2 zero_le_one⟩)
        (φ ⟨0, left_mem_Icc.2 zero_le_one⟩) := ⟨hφ1, hφ0⟩
    have h_ivt := intermediate_value_Icc' zero_le_one hφ_cont.continuousOn h0_mem
    obtain ⟨t, ht_mem, ht0⟩ := h_ivt
    set sStar := γ ⟨t, ht_mem⟩
    have hsStar_in := hγ_in ⟨t, ht_mem⟩
    have hsStar_level : sStar ∈ conjLevelSet μ c := by
      rw [conjLevelSet_eq_stdField_eq_zero μ σ c hσ, conjLevelSet_eq_setOf_inf_eq]
      exact ht0
    set β := activeIndices μ c sStar
    refine ⟨β, activeIndices_mem_nonemptyPowerset hsStar_level, sStar,
      ⟨hsStar_in.1, mem_boundarySegment_activeIndices hsStar_level⟩, fun i hi ↦ ?_⟩
    by_contra! hpos
    have hi_plus : i ∈ αPlus := Finset.mem_filter.2 ⟨Finset.mem_univ i, hpos⟩
    have hsStar_int_i : sStar ∈ interior (excursionSet μ c i) :=
      interior_mono (biInter_subset_of_mem hi_plus) hsStar_in.2
    obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hsStar_int_i)
    obtain ⟨z, hz_ball, hz_ext⟩ := hreg.ball_inter_exteriorRegion_nonempty
      β (activeIndices_mem_nonemptyPowerset hsStar_level) sStar
      (mem_boundarySegment_activeIndices hsStar_level) r' hr'
    exact ((mem_exteriorRegion_iff.1 hz_ext).1 i hi).not_ge
      (mem_excursionSet_iff.1 (hball' hz_ball))

omit [Nonempty ι] [CompactSpace S] in
private lemma exists_good_radius_at_levelSet {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c)
    (f₀ : C(S, ι → ℝ)) {ε : ℝ} (hε : 0 < ε) (p : conjLevelSet μ c) :
    ∃ r > 0,
      (∀ z ∈ Metric.ball p.1 r, ∀ i : ι, |f₀ z i - f₀ p.1 i| < ε) ∧
      (∀ j ∉ activeIndices μ c p.1, ∀ z ∈ Metric.ball p.1 r,
        stdField μ σ c j p.1 / 2 ≤ stdField μ σ c j z ∧ 0 < stdField μ σ c j p.1 / 2) ∧
      (∀ α ∈ nonemptyPowerset ι, p.1 ∈ frontier (⋂ i ∈ α, excursionSet μ c i) →
        IsPathConnected (Metric.ball p.1 r ∩ interior (⋂ i ∈ α, excursionSet μ c i))) := by
  classical
  rcases p with ⟨s₀, hs₀⟩
  have h1 : ∀ᶠ z in 𝓝 s₀, ∀ i : ι, |f₀ z i - f₀ s₀ i| < ε := by
    rw [eventually_all]
    intro i
    exact (((continuous_apply i).comp f₀.continuous).continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds _ hε)
  have h3 : ∀ᶠ z in 𝓝 s₀, ∀ j ∉ activeIndices μ c s₀,
      stdField μ σ c j s₀ / 2 ≤ stdField μ σ c j z ∧ 0 < stdField μ σ c j s₀ / 2 := by
    rw [eventually_all]
    intro j
    by_cases hj : j ∉ activeIndices μ c s₀
    · have hpos : 0 < stdField μ σ c j s₀ := by
        have hs₀_seg := mem_boundarySegment_activeIndices hs₀
        have hα₀ := mem_nonemptyPowerset_iff.1 (activeIndices_mem_nonemptyPowerset hs₀)
        have hlt := ((mem_boundarySegment_iff hα₀).1 hs₀_seg).2 j hj
        rw [stdField_def, div_pos_iff_of_pos_right (hσ j s₀), sub_pos]
        exact hlt
      filter_upwards [(hcont.continuous_stdTarget j).continuousAt.eventually
        (le_mem_nhds (half_lt_self hpos))] with z hz _
      exact ⟨hz, half_pos hpos⟩
    · exact Eventually.of_forall fun _ h ↦ (hj h).elim
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (h1.and h3)
  have h4 : ∀ α : Finset ι, ∃ ρ > 0, ∀ r ∈ Ioo 0 ρ,
      α ∈ nonemptyPowerset ι → s₀ ∈ frontier (⋂ i ∈ α, excursionSet μ c i) →
      IsPathConnected (Metric.ball s₀ r ∩ interior (⋂ i ∈ α, excursionSet μ c i)) := by
    intro α
    by_cases hα : α ∈ nonemptyPowerset ι ∧ s₀ ∈ frontier (⋂ i ∈ α, excursionSet μ c i)
    · obtain ⟨r₀, hr₀, hconn⟩ := hreg.local_two_component_partition s₀ hs₀ α hα.1 hα.2
      exact ⟨r₀, hr₀, fun r hr _ _ ↦ (hconn r hr).1⟩
    · exact ⟨1, one_pos, fun _ _ hα₁ hα₂ ↦ (hα ⟨hα₁, hα₂⟩).elim⟩
  choose ρ_α hρ_α_pos hρ_α using h4
  set ρ₂ := Finset.univ.inf' Finset.univ_nonempty ρ_α
  have hρ₂ : 0 < ρ₂ := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun α _ ↦ hρ_α_pos α
  set r := min ρ₁ (ρ₂ / 2)
  have hr : 0 < r := lt_min hρ₁ (half_pos hρ₂)
  refine ⟨r, hr,
    fun z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1,
    fun j hj z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).2 j hj,
    fun α hα hs₀_fr ↦ hρ_α α r ⟨hr, ?_⟩ hα hs₀_fr⟩
  exact (min_le_right _ _).trans_lt
    ((half_lt_self hρ₂).trans_le (Finset.inf'_le _ (Finset.mem_univ α)))

/-- **Satisfaction of confidence region inclusion when $H(f_0) < a$.** Under
Assumptions 2.2.1–2.2.3, if $a > 0$ and $H(f_0) < a$ for
$f_0 \in C(S, \mathcal{M} \to \mathbb{R})$, there exist $\varepsilon > 0$ and $N_0 \in \mathbb{N}$
such that for all $n \geq N_0$, the open ball
$B(f_0, \varepsilon) \subseteq C(S, \mathcal{M} \to \mathbb{R})$ is contained in the inclusion
event $\mathcal{E}_n(a)$. -/
theorem eventually_ball_subset_confInclusionSet_of_lt {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c)
    {f₀ : C(S, ι → ℝ)} (hf₀ : boundaryMaxStat μ c f₀ < a) :
    ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Metric.ball f₀ ε ⊆ confInclusionSet μ σ c (τ n) a := by
  classical
  have ha : 0 < a := (boundaryMaxStat_nonneg μ c f₀).trans_lt hf₀
  set ε := (a - boundaryMaxStat μ c f₀) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hH_eq : boundaryMaxStat μ c f₀ = a - 4 * ε := by dsimp [ε]; ring
  have hK_level : IsCompact (conjLevelSet μ c) :=
    (isClosed_conjLevelSet hclt.sigma_pos hcont.continuous_stdTarget).isCompact
  choose rad hrad_pos hrad_f₀ hrad_inactive hrad_conn using
    exists_good_radius_at_levelSet hclt.sigma_pos hcont hreg f₀ hε
  obtain ⟨pts, hcover⟩ := hK_level.elim_finite_subcover
    (fun p : conjLevelSet μ c ↦ Metric.ball p.1 (rad p))
    (fun _ ↦ Metric.isOpen_ball)
    (fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, Metric.mem_ball_self (hrad_pos ⟨s, hs⟩)⟩)
  set V : Set S := ⋃ p ∈ pts, Metric.ball p.1 (rad p)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  set gMin : S → ℝ := fun s ↦
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ stdField μ σ c i s)
  have hgMin_cont : Continuous gMin :=
    Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ ↦ hcont.continuous_stdTarget i
  have hKin_closed : IsClosed (conjExcursionSet μ c \ V) :=
    (isClosed_conjExcursionSet hclt.sigma_pos hcont.continuous_stdTarget).sdiff hV_open
  have hKin_pos : ∀ s ∈ conjExcursionSet μ c \ V, 0 < gMin s := by
    intro s ⟨hsF, hsV⟩
    have hge : 0 ≤ gMin s := (Finset.le_inf'_iff _ _).2 fun i _ ↦ by
      have hsF' : s ∈ conjExcursionSet (stdField μ σ c) 0 := by
        rwa [← conjExcursionSet_eq_stdField_ge_zero μ σ c hclt.sigma_pos]
      exact (mem_conjExcursionSet_iff.1 hsF') i
    refine lt_of_le_of_ne hge fun heq ↦ hsV (hcover ?_)
    rw [conjLevelSet_eq_stdField_eq_zero μ σ c hclt.sigma_pos, conjLevelSet_eq_setOf_inf_eq]
    exact heq.symm
  obtain ⟨δ_in, hδ_in_pos, hδ_in⟩ :
      ∃ δ > 0, ∀ s ∈ conjExcursionSet μ c \ V, δ ≤ gMin s := by
    by_cases hne : (conjExcursionSet μ c \ V).Nonempty
    · obtain ⟨s_min, hs_min, hle⟩ :=
        hKin_closed.isCompact.exists_isMinOn hne hgMin_cont.continuousOn
      exact ⟨gMin s_min, hKin_pos s_min hs_min, fun s hs ↦ hle hs⟩
    · exact ⟨1, one_pos, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩
  have hKout_eq : (conjExcursionSet μ c ∪ V)ᶜ = (interior (conjExcursionSet μ c) ∪ V)ᶜ := by
    ext s
    simp only [mem_compl_iff, mem_union, not_or]
    refine and_congr_left fun hsV ↦ ⟨fun h h_int ↦ h (interior_subset h_int), fun h hF ↦ h ?_⟩
    by_contra hnot_int
    have hfr : s ∈ frontier (conjExcursionSet μ c) := ⟨subset_closure hF, hnot_int⟩
    rw [frontier_conjExcursionSet_eq_conjLevelSet hclt.sigma_pos hcont hreg] at hfr
    exact hsV (hcover hfr)
  have hKout_closed : IsClosed ((conjExcursionSet μ c ∪ V)ᶜ) := by
    rw [hKout_eq]
    exact (isOpen_interior.union hV_open).isClosed_compl
  have hKout_neg : ∀ s ∈ (conjExcursionSet μ c ∪ V)ᶜ, gMin s < 0 := by
    intro s hs
    have hsnotF : s ∉ conjExcursionSet (stdField μ σ c) 0 := by
      rw [← conjExcursionSet_eq_stdField_ge_zero μ σ c hclt.sigma_pos]
      exact fun h ↦ hs (Or.inl h)
    rw [conjExcursionSet_eq_setOf_inf_ge] at hsnotF
    exact not_le.1 hsnotF
  obtain ⟨δ_out, hδ_out_pos, hδ_out⟩ :
      ∃ δ > 0, ∀ s ∈ (conjExcursionSet μ c ∪ V)ᶜ, gMin s ≤ -δ := by
    by_cases hne : ((conjExcursionSet μ c ∪ V)ᶜ).Nonempty
    · obtain ⟨s_max, hs_max, hge⟩ :=
        hKout_closed.isCompact.exists_isMaxOn hne hgMin_cont.continuousOn
      refine ⟨-gMin s_max, neg_pos.2 (hKout_neg s_max hs_max), fun s hs ↦ ?_⟩
      have hmax : gMin s ≤ gMin s_max := isMaxOn_iff.1 hge s hs
      linarith
    · exact ⟨1, one_pos, fun s hs ↦ (hne ⟨s, hs⟩).elim⟩
  have hex_δ_inact :
      ∃ δ > 0, ∀ p ∈ pts, ∀ j ∉ activeIndices μ c p.1, ∀ z ∈ Metric.ball p.1 (rad p),
        δ ≤ stdField μ σ c j z := by
    let S_pairs : Finset (conjLevelSet μ c × ι) :=
      (pts.product Finset.univ).filter fun q ↦ q.2 ∉ activeIndices μ c q.1.1
    by_cases hne : S_pairs.Nonempty
    · set δ := S_pairs.inf' hne (fun q ↦ stdField μ σ c q.2 q.1.1 / 2)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).2 fun q hq ↦ by
        have hj := (Finset.mem_filter.1 hq).2
        exact (hrad_inactive q.1 q.2 hj q.1.1 (Metric.mem_ball_self (hrad_pos q.1))).2
      refine ⟨δ, hδ_pos, fun p hp j hj z hz ↦ ?_⟩
      have hq : (p, j) ∈ S_pairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, Finset.mem_univ j⟩, hj⟩
      exact (Finset.inf'_le _ hq).trans (hrad_inactive p j hj z hz).1
    · refine ⟨1, one_pos, fun p hp j hj _ _ ↦ ?_⟩
      have hq : (p, j) ∈ S_pairs :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, Finset.mem_univ j⟩, hj⟩
      exact (hne ⟨(p, j), hq⟩).elim
  obtain ⟨δ_inact, hδ_inact_pos, hδ_inact⟩ := hex_δ_inact
  set δ := min δ_in (min δ_out δ_inact)
  have hδ_pos : 0 < δ := lt_min hδ_in_pos (lt_min hδ_out_pos hδ_inact_pos)
  set M₀ := dist f₀ 0 + ε
  have hM_pos : 0 < a + M₀ + 1 := by
    have : 0 ≤ dist f₀ 0 := dist_nonneg
    dsimp [M₀]; linarith
  have h_ev_τ : ∀ᶠ n in atTop, 0 < τ n ∧ τ n ≤ δ / (a + M₀ + 1) :=
    (Eventually.of_forall hclt.tau_pos).and
      (hclt.tau_tendsto.eventually (ge_mem_nhds (div_pos hδ_pos hM_pos)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h_ev_τ
  refine ⟨ε, hε, N₀, fun n hn f hf ↦ ?_⟩
  obtain ⟨hτn, hτ_le⟩ := hN₀ n hn
  have hτ_inv_δ : a + M₀ + 1 ≤ (τ n)⁻¹ * δ := by
    have h1 : a + M₀ + 1 ≤ δ / τ n :=
      (le_div_iff₀ hτn).2 (by linarith [(le_div_iff₀ hM_pos).1 hτ_le])
    rwa [div_eq_inv_mul] at h1
  have hpoint (s : S) (i : ι) : |f s i - f₀ s i| < ε := by
    have h1 : dist (f s i) (f₀ s i) ≤ dist f f₀ :=
      (dist_le_pi_dist (f s) (f₀ s) i).trans (ContinuousMap.dist_apply_le_dist s)
    exact h1.trans_lt hf
  have hf_bdd (s : S) (i : ι) : |f s i| ≤ M₀ := by
    have h1 : |f₀ s i| ≤ dist f₀ 0 := by
      simpa [Real.dist_eq] using
        (dist_le_pi_dist (f₀ s) 0 i).trans
          (ContinuousMap.dist_apply_le_dist (f := f₀) (g := 0) s)
    have h2 := le_of_lt (hpoint s i)
    dsimp [M₀]
    linarith [abs_sub_abs_le_abs_sub (f s i) (f₀ s i)]
  rw [mem_confInclusionSet_iff]
  refine ⟨?_, ?_⟩
  · -- Prove fieldConfRegion μ σ c (τ n) a f ⊆ conjExcursionSet μ c
    intro s hs_plus
    by_contra hs_notF
    by_cases hsV : s ∈ V
    · obtain ⟨p, hp_pts, hs_ball⟩ := by
        simpa only [V, mem_iUnion, exists_prop] using hsV
      obtain ⟨β, hβ_mem, sStar, ⟨hsStar_ball, hsStar_seg⟩, hβ_nonpos⟩ :=
        exists_boundary_crossing_of_outside hclt.sigma_pos hcont hreg p.2
          (hrad_pos p)
          (fun j hj z hz ↦
            (hrad_inactive p j hj z hz).2.trans_le (hrad_inactive p j hj z hz).1)
          (hrad_conn p) hs_ball hs_notF
      have hβ := mem_nonemptyPowerset_iff.1 hβ_mem
      have h_stat : minAbsOn β hβ f₀ sStar ≤ a - 4 * ε :=
        hH_eq ▸ (boundaryMaxStat_le_iff μ c f₀ (boundaryMaxStat_nonneg μ c f₀)).1
          le_rfl β hβ sStar hsStar_seg
      obtain ⟨iStar, hiStar_β, hiStar_eq⟩ :=
        Finset.exists_mem_eq_inf' hβ (fun i ↦ f₀ sStar i)
      have hf₀_sStar : f₀ sStar iStar ≤ a - 4 * ε := by
        rw [minAbsOn_def] at h_stat
        have := (abs_le.1 h_stat).2
        rwa [hiStar_eq] at this
      have h_diff₁ := (abs_lt.1 (hrad_f₀ p s hs_ball iStar)).2
      have h_diff₂ := (abs_lt.1 (hrad_f₀ p sStar hsStar_ball iStar)).1
      have h_diff₃ := (abs_lt.1 (hpoint s iStar)).2
      have hf_s : f s iStar < a - ε := by linarith
      have hg_nonpos : (τ n)⁻¹ * stdField μ σ c iStar s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hτn).le (hβ_nonpos iStar hiStar_β)
      have h_ge := mem_fieldConfRegion_iff.1 hs_plus iStar
      linarith
    · have hs_Kout : s ∈ (conjExcursionSet μ c ∪ V)ᶜ := fun h ↦ h.elim hs_notF hsV
      have hδ_le_out : δ ≤ δ_out :=
        (min_le_right δ_in (min δ_out δ_inact)).trans (min_le_left δ_out δ_inact)
      have hg_le : gMin s ≤ -δ :=
        (hδ_out s hs_Kout).trans (neg_le_neg hδ_le_out)
      obtain ⟨iStar, _, hiStar_eq⟩ :=
        Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ stdField μ σ c i s)
      have hg_iStar : stdField μ σ c iStar s ≤ -δ := hiStar_eq.symm ▸ hg_le
      have h1 : (τ n)⁻¹ * stdField μ σ c iStar s ≤ -(τ n)⁻¹ * δ := by
        have := mul_le_mul_of_nonneg_left hg_iStar (inv_pos.2 hτn).le
        linarith
      have h2 := (abs_le.1 (hf_bdd s iStar)).2
      have h3 := mem_fieldConfRegion_iff.1 hs_plus iStar
      linarith
  · -- Prove conjExcursionSet μ c ⊆ fieldConfRegion μ σ c (τ n) (-a) f
    intro s hsF
    rw [mem_fieldConfRegion_iff]
    intro i
    by_cases hsV : s ∈ V
    · obtain ⟨p, hp_pts, hs_ball⟩ := by
        simpa only [V, mem_iUnion, exists_prop] using hsV
      by_cases hi : i ∈ activeIndices μ c p.1
      · have hα₀_mem := activeIndices_mem_nonemptyPowerset p.2
        have hα₀ := mem_nonemptyPowerset_iff.1 hα₀_mem
        have hs₀_seg := mem_boundarySegment_activeIndices p.2
        have h_stat : minAbsOn (activeIndices μ c p.1) hα₀ f₀ p.1 ≤ a - 4 * ε :=
          hH_eq ▸ (boundaryMaxStat_le_iff μ c f₀ (boundaryMaxStat_nonneg μ c f₀)).1
            le_rfl _ hα₀ p.1 hs₀_seg
        rw [minAbsOn_def] at h_stat
        have hf₀_s₀ : -(a - 4 * ε) ≤ f₀ p.1 i :=
          (abs_le.1 h_stat).1.trans (Finset.inf'_le _ hi)
        have h_diff₁ := (abs_lt.1 (hrad_f₀ p s hs_ball i)).1
        have h_diff₂ := (abs_lt.1 (hpoint s i)).1
        have hg_nonneg : 0 ≤ (τ n)⁻¹ * stdField μ σ c i s := by
          have hsF' : s ∈ conjExcursionSet (stdField μ σ c) 0 := by
            rwa [← conjExcursionSet_eq_stdField_ge_zero μ σ c hclt.sigma_pos]
          exact mul_nonneg (inv_pos.2 hτn).le ((mem_conjExcursionSet_iff.1 hsF') i)
        linarith
      · have hg_ge : δ ≤ stdField μ σ c i s :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans
            (hδ_inact p hp_pts i hi s hs_ball)
        have h1 : (τ n)⁻¹ * δ ≤ (τ n)⁻¹ * stdField μ σ c i s :=
          mul_le_mul_of_nonneg_left hg_ge (inv_pos.2 hτn).le
        have h2 := (abs_le.1 (hf_bdd s i)).1
        linarith
    · have hs_Kin : s ∈ conjExcursionSet μ c \ V := ⟨hsF, hsV⟩
      have hg_ge : δ ≤ stdField μ σ c i s :=
        ((min_le_left _ _).trans (hδ_in s hs_Kin)).trans
          (Finset.inf'_le _ (Finset.mem_univ i))
      have h1 : (τ n)⁻¹ * δ ≤ (τ n)⁻¹ * stdField μ σ c i s :=
        mul_le_mul_of_nonneg_left hg_ge (inv_pos.2 hτn).le
      have h2 := (abs_le.1 (hf_bdd s i)).1
      linarith

/-- General Portmanteau sandwich theorem for a sequence of event sets $E_n$ in a metric space
whose interior limit contains $A_-$ and whose exterior limit contains $A_+^c$. -/
theorem portmanteau_sandwich_of_eventually_ball {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝒢 : (n : ℕ) → Ω n → X} {G : Ω' → X}
    (htendsto : MeasureTheory.TendstoInDistribution 𝒢 atTop G P P')
    {E : ℕ → Set X} {A_minus A_plus : Set X}
    (h_in : ∀ x ∈ A_minus, ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Metric.ball x ε ⊆ E n)
    (h_out : ∀ x ∈ A_plusᶜ, ∃ ε > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Disjoint (Metric.ball x ε) (E n)) :
    (P'.map G) A_minus ≤ atTop.liminf (fun n ↦ P n (𝒢 n ⁻¹' E n)) ∧
      atTop.limsup (fun n ↦ P n (𝒢 n ⁻¹' E n)) ≤ (P'.map G) A_plus := by
  set W : ℕ → Set X := fun k ↦ interior (⋂ n ≥ k, E n)
  set F : ℕ → Set X := fun k ↦ closure (⋃ n ≥ k, E n)
  have hW_mono : Monotone W := fun k₁ k₂ hk ↦
    interior_mono (fun x hx ↦ mem_iInter₂.2 fun n hn ↦ mem_iInter₂.1 hx n (le_trans hk hn))
  have hF_anti : Antitone F := fun k₁ k₂ hk ↦
    closure_mono (fun x hx ↦ by
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨n, le_trans hk hn, hxn⟩)
  have hA_minus_sub : A_minus ⊆ ⋃ k, W k := by
    intro x hx
    obtain ⟨ε, hε, k, hk⟩ := h_in x hx
    refine mem_iUnion.2 ⟨k, mem_interior.2 ⟨Metric.ball x ε, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hε⟩⟩
    exact subset_iInter₂ hk
  have hF_sub_A_plus : (⋂ k, F k) ⊆ A_plus := by
    intro x hx
    by_contra hx_not
    obtain ⟨ε, hε, k, hk⟩ := h_out x hx_not
    have hx_Fk : x ∈ F k := mem_iInter.1 hx k
    obtain ⟨y, hy_un, hy_ball⟩ := Metric.mem_closure_iff.1 hx_Fk ε hε
    obtain ⟨n, hn, hyn⟩ := mem_iUnion₂.1 hy_un
    exact Set.disjoint_left.1 (hk n hn) (Metric.mem_ball'.2 hy_ball) hyn
  constructor
  · calc
      (P'.map G) A_minus ≤ (P'.map G) (⋃ k, W k) := measure_mono hA_minus_sub
      _ = ⨆ k, (P'.map G) (W k) := hW_mono.measure_iUnion
      _ ≤ atTop.liminf (fun n ↦ P n (𝒢 n ⁻¹' E n)) := by
        refine iSup_le fun k ↦ ?_
        have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htendsto.tendsto
          (G := W k) isOpen_interior
        refine h1.trans (liminf_le_liminf ?_)
        filter_upwards [eventually_ge_atTop k] with n hn
        change ((P n).map (𝒢 n)) (W k) ≤ P n (𝒢 n ⁻¹' E n)
        rw [Measure.map_apply_of_aemeasurable (htendsto.forall_aemeasurable n)
          isOpen_interior.measurableSet]
        exact measure_mono (preimage_mono ((interior_subset : W k ⊆ _).trans (iInter₂_subset n hn)))
  · calc
      atTop.limsup (fun n ↦ P n (𝒢 n ⁻¹' E n)) ≤ ⨅ k, (P'.map G) (F k) := by
        refine le_iInf fun k ↦ ?_
        have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto htendsto.tendsto
          (F := F k) isClosed_closure
        refine (limsup_le_limsup ?_).trans h1
        filter_upwards [eventually_ge_atTop k] with n hn
        change P n (𝒢 n ⁻¹' E n) ≤ ((P n).map (𝒢 n)) (F k)
        rw [Measure.map_apply_of_aemeasurable (htendsto.forall_aemeasurable n)
          isClosed_closure.measurableSet]
        have hsub : E n ⊆ F k := fun x hx ↦ subset_closure (mem_iUnion₂.2 ⟨n, hn, hx⟩)
        exact measure_mono (preimage_mono hsub)
      _ = (P'.map G) (⋂ k, F k) := by
        have : IsProbabilityMeasure (P'.map G) :=
          (Measure.isProbabilityMeasure_map_iff htendsto.aemeasurable_limit).2 inferInstance
        exact (hF_anti.measure_iInter (fun _ ↦ isClosed_closure.measurableSet.nullMeasurableSet)
          ⟨0, measure_ne_top _ _⟩).symm
      _ ≤ (P'.map G) A_plus := measure_mono hF_sub_A_plus

/-- **Unconditional Portmanteau sandwich bounds for Theorem 2.1.** Under Assumptions 2.2.1–2.2.3,
for every $a \geq 0$:
$$\mathbb{P}[H < a] \leq
  \liminf_{n \to \infty} \mathbb{P}[\hat{\mathcal{F}}_c^+(a) \subseteq \mathcal{F}_c \subseteq
    \hat{\mathcal{F}}_c^-(a)] \quad \text{and} \quad
  \limsup_{n \to \infty} \mathbb{P}[\hat{\mathcal{F}}_c^+(a) \subseteq \mathcal{F}_c \subseteq
    \hat{\mathcal{F}}_c^-(a)] \leq \mathbb{P}[H \leq a].$$ -/
theorem prob_lt_le_liminf_and_limsup_le_prob_le {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c) (ha : 0 ≤ a) :
    P' {ω' | boundaryMaxStat μ c (G ω') < a} ≤
      atTop.liminf (fun n ↦ P n {ω |
        lowerConfRegion (μHat n ω) σ c (τ n) a ⊆ conjExcursionSet μ c ∧
          conjExcursionSet μ c ⊆ upperConfRegion (μHat n ω) σ c (τ n) a}) ∧
    atTop.limsup (fun n ↦ P n {ω |
        lowerConfRegion (μHat n ω) σ c (τ n) a ⊆ conjExcursionSet μ c ∧
          conjExcursionSet μ c ⊆ upperConfRegion (μHat n ω) σ c (τ n) a}) ≤
      P' {ω' | boundaryMaxStat μ c (G ω') ≤ a} := by
  let _ : MeasurableSpace C(S, ι → ℝ) := borel C(S, ι → ℝ)
  have _ : BorelSpace C(S, ι → ℝ) := ⟨rfl⟩
  set A_minus : Set C(S, ι → ℝ) := {f | boundaryMaxStat μ c f < a}
  set A_plus : Set C(S, ι → ℝ) := {f | boundaryMaxStat μ c f ≤ a}
  have hA_minus_open : IsOpen A_minus :=
    isOpen_lt (continuous_boundaryMaxStat μ c) continuous_const
  have hA_plus_closed : IsClosed A_plus :=
    isClosed_le (continuous_boundaryMaxStat μ c) continuous_const
  have hsand := portmanteau_sandwich_of_eventually_ball hclt.tendstoInDistribution
    (E := fun n ↦ confInclusionSet μ σ c (τ n) a)
    (A_minus := A_minus) (A_plus := A_plus)
    (fun f hf ↦ eventually_ball_subset_confInclusionSet_of_lt hclt hcont hreg hf)
    (fun f hf ↦ eventually_disjoint_ball_confInclusionSet_of_gt hclt hcont hreg ha (not_le.1 hf))
  have h_prob_eq :
      (fun n ↦ P n (𝒢 n ⁻¹' confInclusionSet μ σ c (τ n) a)) =ᶠ[atTop]
        (fun n ↦ P n {ω |
          lowerConfRegion (μHat n ω) σ c (τ n) a ⊆ conjExcursionSet μ c ∧
            conjExcursionSet μ c ⊆ upperConfRegion (μHat n ω) σ c (τ n) a}) := by
    filter_upwards [hclt.stdError_eq] with n hn
    congr 1
    ext ω
    have hconf := confRegion_eq_fieldConfRegion (μHat n ω) μ σ c (τ n) a (𝒢 n ω) (hn ω)
    simp only [mem_preimage, mem_confInclusionSet_iff, Set.mem_ofPred_eq, hconf.1, hconf.2]
  have h_minus_eq : (P'.map G) A_minus =
      P' {ω' | boundaryMaxStat μ c (G ω') < a} :=
    Measure.map_apply_of_aemeasurable hclt.tendstoInDistribution.aemeasurable_limit
      hA_minus_open.measurableSet
  have h_plus_eq : (P'.map G) A_plus =
      P' {ω' | boundaryMaxStat μ c (G ω') ≤ a} :=
    Measure.map_apply_of_aemeasurable hclt.tendstoInDistribution.aemeasurable_limit
      hA_plus_closed.measurableSet
  rw [h_minus_eq, h_plus_eq, Filter.liminf_congr h_prob_eq, Filter.limsup_congr h_prob_eq] at hsand
  exact hsand

/-- **Theorem 2.1.** Under the assumptions of Section 2.2
(Assumptions 2.2.1–2.2.3), at any threshold $a \geq 0$ with $\mathbb{P}[H = a] = 0$,
$$\lim_{n \to \infty}
  \mathbb{P}\left[\hat{\mathcal{F}}_c^+(a) \subseteq \mathcal{F}_c \subseteq
    \hat{\mathcal{F}}_c^-(a)\right] = \mathbb{P}[H \leq a],$$
where $H = \max_{\alpha \in \mathcal{P}^+(\mathcal{M})}
  \sup_{s \in \partial^\alpha \mathcal{F}_c} \left|\min_{i \in \alpha} G^i(s)\right|$. -/
theorem tendsto_prob_confRegion_inclusion {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {μ σ : ι → S → ℝ} {τ : ℕ → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ}
    {𝒢 : (n : ℕ) → Ω n → C(S, ι → ℝ)} {G : Ω' → C(S, ι → ℝ)} {c a : ℝ}
    (hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G)
    (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c) (ha : 0 ≤ a)
    (hcont_a : P' {ω' | boundaryMaxStat μ c (G ω') = a} = 0) :
    Tendsto (fun n ↦ P n {ω |
        lowerConfRegion (μHat n ω) σ c (τ n) a ⊆ conjExcursionSet μ c ∧
          conjExcursionSet μ c ⊆ upperConfRegion (μHat n ω) σ c (τ n) a})
      atTop (𝓝 (P' {ω' | boundaryMaxStat μ c (G ω') ≤ a})) := by
  obtain ⟨h_lower, h_upper⟩ := prob_lt_le_liminf_and_limsup_le_prob_le hclt hcont hreg ha
  have heq : P' {ω' | boundaryMaxStat μ c (G ω') ≤ a} =
      P' {ω' | boundaryMaxStat μ c (G ω') < a} := by
    have hunion : {ω' | boundaryMaxStat μ c (G ω') ≤ a} =
        {ω' | boundaryMaxStat μ c (G ω') < a} ∪ {ω' | boundaryMaxStat μ c (G ω') = a} := by
      ext ω'
      simp [le_iff_lt_or_eq]
    rw [hunion]
    exact le_antisymm
      ((measure_union_le _ _).trans (by simp [hcont_a]))
      (measure_mono subset_union_left)
  exact tendsto_of_le_liminf_of_limsup_le (heq ▸ h_lower) h_upper

end MainTheoremProof

/-! ### Counterexamples showing sharpness of $\mathbb{P}[H = a] = 0$ and compactness of $S$ -/

section SharpnessCounterexamples

private noncomputable def basis1D : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 1

private lemma basis1D_apply_zero : basis1D 0 = 1 := by
  simp [basis1D]

private lemma norm_basis1D : ‖basis1D‖ = 1 := by
  simp [basis1D]

private lemma norm_fin_one (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  have hu : u = u 0 • basis1D := by
    ext i; fin_cases i; simp [basis1D]
  conv_lhs => rw [hu]
  rw [norm_smul, Real.norm_eq_abs, norm_basis1D, mul_one]

private noncomputable def proj1D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 1)

private lemma proj1D_apply (x : EuclideanSpace ℝ (Fin 1)) : proj1D x = x 0 := rfl

private lemma proj1D_ne_zero : proj1D ≠ 0 := by
  intro h
  have h1 : proj1D basis1D = 1 := by simp [proj1D_apply, basis1D_apply_zero]
  rw [h] at h1
  simp at h1

private lemma isPathConnected_clamp_Ioo_closedBall {a b : ℝ} (hab : a < b)
    (ha : -1 ≤ a) (hb : b ≤ 1)
    {A : Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)}
    (hA : ∀ z : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
      z ∈ A ↔ a < (z : EuclideanSpace ℝ (Fin 1)) 0 ∧ (z : EuclideanSpace ℝ (Fin 1)) 0 < b) :
    IsPathConnected A := by
  let clamp : ℝ → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
    fun t ↦ ⟨(max (-1) (min 1 t)) • basis1D, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_basis1D, mul_one, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  have hclamp_cont : Continuous clamp := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_const.max (continuous_const.min continuous_id)).smul continuous_const)
  have hA_eq : A = clamp '' Ioo a b := by
    ext z
    constructor
    · intro hz
      obtain ⟨hza, hzb⟩ := (hA z).1 hz
      refine ⟨(z : EuclideanSpace ℝ (Fin 1)) 0, ⟨hza, hzb⟩, Subtype.ext ?_⟩
      ext i; fin_cases i
      have hz1 : |(z : EuclideanSpace ℝ (Fin 1)) 0| ≤ 1 := by
        rw [← norm_fin_one]
        exact mem_closedBall_zero_iff.1 z.2
      simp [clamp, basis1D_apply_zero, min_eq_right (abs_le.1 hz1).2,
        max_eq_right (abs_le.1 hz1).1]
    · rintro ⟨t, ht, rfl⟩
      rw [hA]
      have hmin : min 1 t = t := min_eq_right (ht.2.le.trans hb)
      have hmax : max (-1) t = t := max_eq_right (ha.trans ht.1.le)
      simpa [clamp, basis1D_apply_zero, hmin, hmax] using ht
  rw [hA_eq]
  exact ((convex_Ioo a b).isPathConnected (nonempty_Ioo.2 hab)).image hclamp_cont

/-- **Necessity of the Portmanteau continuity-point hypothesis $\mathbb{P}[H = a] = 0$ in
Theorem 2.1.** On $S = \overline{B(0, 1)} \subset \mathbb{R}^1$ with $M = 1$, $c = 0$, $a = 1$,
$\mu(s) = s_0$, $\sigma \equiv 1$, $\tau_n = (n + 1)^{-1}$, and deterministic
$\hat{\mu}_n(s) = \mu(s) + \tau_n(1 + \tau_n) \to G \equiv 1$, all hypotheses of Theorem 2.1 hold
except `hcont_a` ($\mathbb{P}[H = 1] = 1$), and the inclusion probability is $0$ for every $n$,
contradicting convergence to $\mathbb{P}[H \leq 1] = 1$. -/
theorem tendsto_prob_confRegion_inclusion_false_at_atom :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 1))) (_ : CompactSpace S)
      (P : (n : ℕ) → Measure Unit) (_ : ∀ n, IsProbabilityMeasure (P n))
      (P' : Measure Unit) (_ : IsProbabilityMeasure P')
      (μ σ : Fin 1 → S → ℝ) (τ : ℕ → ℝ) (μHat : (n : ℕ) → Unit → Fin 1 → S → ℝ)
      (𝒢 : (n : ℕ) → Unit → C(S, Fin 1 → ℝ)) (G : Unit → C(S, Fin 1 → ℝ)) (c a : ℝ),
      ExcursionCLT S P P' μ σ τ μHat 𝒢 G ∧
      ExcursionContinuity S μ σ μHat c ∧
      ExcursionBoundaryRegularity S μ σ μHat c ∧
      0 ≤ a ∧
      ¬ Tendsto (fun n ↦ P n {ω |
          lowerConfRegion (μHat n ω) σ c (τ n) a ⊆ conjExcursionSet μ c ∧
            conjExcursionSet μ c ⊆ upperConfRegion (μHat n ω) σ c (τ n) a})
        atTop (𝓝 (P' {ω' | boundaryMaxStat μ c (G ω') ≤ a})) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let P : (n : ℕ) → Measure Unit := fun _ ↦ Measure.dirac ()
  let P' : Measure Unit := Measure.dirac ()
  let μ : Fin 1 → S → ℝ := fun _ s ↦ proj1D (s : EuclideanSpace ℝ (Fin 1))
  let σ : Fin 1 → S → ℝ := fun _ _ ↦ 1
  let τ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let μHat : (n : ℕ) → Unit → Fin 1 → S → ℝ :=
    fun n _ _ s ↦ proj1D (s : EuclideanSpace ℝ (Fin 1)) + τ n * (1 + τ n)
  let 𝒢 : (n : ℕ) → Unit → C(S, Fin 1 → ℝ) :=
    fun n _ ↦ ContinuousMap.const S (fun _ ↦ 1 + τ n)
  let G : Unit → C(S, Fin 1 → ℝ) :=
    fun _ ↦ ContinuousMap.const S (fun _ ↦ (1 : ℝ))
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ by dsimp [τ]; positivity
  have hτ_tendsto : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G :=
    { sigma_pos := fun _ _ ↦ zero_lt_one
      sigma_bdd := ⟨1, fun _ _ ↦ le_rfl⟩
      tau_pos := hτ_pos
      tau_tendsto := hτ_tendsto
      stdError_eq := Eventually.of_forall fun n _ i s ↦ by
        have hτ : τ n ≠ 0 := (hτ_pos n).ne'
        simp only [𝒢, ContinuousMap.const_apply, stdErrorField_def, μHat, μ, σ, mul_one,
          add_sub_cancel_left]
        field_simp [hτ]
      tendstoInDistribution := by
        let _ : MeasurableSpace C(S, Fin 1 → ℝ) := borel C(S, Fin 1 → ℝ)
        have _ : BorelSpace C(S, Fin 1 → ℝ) := ⟨rfl⟩
        refine MeasureTheory.tendstoInDistribution_of_ae_tendsto
          (fun _ ↦ measurable_const.aemeasurable) measurable_const.aemeasurable ?_
        refine Eventually.of_forall fun _ ↦ ?_
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hτ_tendsto) ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [ContinuousMap.dist_lt_iff hε]
        intro s
        rw [dist_pi_lt_iff hε]
        intro i
        simpa [𝒢, G, dist_zero_right] using hN n hn }
  have hcont : ExcursionContinuity S μ σ μHat 0 :=
    { continuous_stdTarget := fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        have heq : stdField μ σ 0 0 = fun s : S ↦ proj1D (s : EuclideanSpace ℝ (Fin 1)) := by
          ext s; simp [stdField_def, μ, σ]
        rw [heq]
        exact proj1D.continuous.comp continuous_subtype_val
      eventually_continuous_stdEst := Eventually.of_forall fun n _ i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        have heq : stdField (μHat n ()) σ 0 0 =
            fun s : S ↦ proj1D (s : EuclideanSpace ℝ (Fin 1)) + τ n * (1 + τ n) := by
          ext s; simp [stdField_def, μHat, σ]
        rw [heq]
        exact (proj1D.continuous.comp continuous_subtype_val).add continuous_const }
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := by simp [S]
  let z₀ : S := ⟨0, hzero_mem⟩
  have hlevel_iff : ∀ s : S, s ∈ conjLevelSet μ 0 ↔ s = z₀ := by
    intro s
    simp only [mem_conjLevelSet_iff, μ, proj1D_apply, Fin.forall_fin_one, Fin.exists_fin_one,
      Subtype.ext_iff]
    constructor
    · intro h; ext i; fin_cases i; simpa [z₀] using h.2
    · intro h; rw [h]; simp [z₀]
  have hreg : ExcursionBoundaryRegularity S μ σ μHat 0 :=
    { ball_inter_interior_nonempty := fun s hs r hr ↦ by
        rw [hlevel_iff s] at hs; subst hs
        let d := min (r / 2) (1 / 2)
        have hd_pos : 0 < d := lt_min (half_pos hr) (by norm_num)
        have hd_le1 : |d| ≤ 1 := abs_le.2 ⟨by linarith, (min_le_right _ _).trans (by norm_num)⟩
        let z : S := ⟨d • basis1D, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_basis1D, mul_one]
          exact hd_le1⟩
        refine ⟨z, ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
            norm_basis1D, mul_one, abs_of_pos hd_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        · refine strictSuperLevel_subset_interior_conjExcursionSet hclt.sigma_pos
            hcont.continuous_stdTarget ?_
          intro i; fin_cases i
          simpa [z, μ, proj1D_apply, basis1D_apply_zero] using hd_pos
      ball_inter_exteriorRegion_nonempty := fun α hα s hs r hr ↦ by
        have hs' : s = z₀ := (hlevel_iff s).1 (boundarySegment_subset_conjLevelSet μ 0 α hs)
        subst hs'
        let d := min (r / 2) (1 / 2)
        have hd_pos : 0 < d := lt_min (half_pos hr) (by norm_num)
        let z : S := ⟨(-d) • basis1D, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_basis1D, mul_one, abs_neg]
          exact abs_le.2 ⟨by linarith, (min_le_right _ _).trans (by norm_num)⟩⟩
        refine ⟨z, ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
            norm_basis1D, mul_one, abs_neg, abs_of_pos hd_pos]
          exact (min_le_left _ _).trans_lt (half_lt_self hr)
        · rw [mem_exteriorRegion_iff]
          refine ⟨fun i _ ↦ ?_, fun j hj ↦ ?_⟩
          · fin_cases i
            simpa [z, μ, proj1D_apply, basis1D_apply_zero] using hd_pos
          · have : α = Finset.univ := Finset.eq_univ_of_forall fun i ↦ by
              fin_cases i
              obtain ⟨k, hk⟩ := mem_nonemptyPowerset_iff.1 hα
              fin_cases k; exact hk
            exact (hj (this ▸ Finset.mem_univ j)).elim
      exists_c1_nhds := by
        refine ⟨Set.univ, isOpen_univ, subset_univ _, ?_, ?_⟩
        · refine ⟨fun _ x ↦ proj1D x, fun _ ↦ ⟨proj1D.contDiff.contDiffOn,
            fun s _ ↦ by simp [stdField_def, μ, σ],
            fun x _ ↦ by simpa [proj1D.hasFDerivAt.fderiv] using proj1D_ne_zero⟩⟩
        · refine Eventually.of_forall fun n _ ↦ ⟨fun _ x ↦ proj1D x + τ n * (1 + τ n),
            fun _ ↦ ⟨(proj1D.contDiff.add contDiff_const).contDiffOn,
              fun s _ ↦ by simp [stdField_def, μHat, σ],
              fun x _ ↦ by simpa [(proj1D.hasFDerivAt.add_const _).fderiv] using proj1D_ne_zero⟩⟩
      local_two_component_partition := fun s hs α _ hs_fr ↦ by
        rw [hlevel_iff s] at hs; subst hs
        have hα_eq : α = Finset.univ := by
          ext i; fin_cases i; simp only [Finset.mem_univ, iff_true]
          by_contra hi
          have hEmpty : (⋂ j ∈ α, excursionSet μ 0 j) = Set.univ := by
            ext z; simp only [mem_iInter, mem_excursionSet_iff, mem_univ, iff_true]
            intro j hj; fin_cases j; exact (hi hj).elim
          rw [hEmpty, frontier_univ] at hs_fr
          exact hs_fr
        subst hα_eq
        refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
        have hinter_eq : (⋂ i ∈ (Finset.univ : Finset (Fin 1)), excursionSet μ 0 i) =
            excursionSet μ 0 0 := by
          ext z; simp
        rw [hinter_eq]
        constructor
        · refine isPathConnected_clamp_Ioo_closedBall hr.1 (by linarith [hr.1]) hr.2.le fun z ↦ ?_
          have hz_dist : dist z z₀ = |(z : EuclideanSpace ℝ (Fin 1)) 0| := by
            rw [Subtype.dist_eq, show (z₀ : EuclideanSpace ℝ (Fin 1)) = 0 from rfl,
              dist_zero_right, norm_fin_one]
          simp only [mem_inter_iff, Metric.mem_ball, hz_dist]
          constructor
          · rintro ⟨hzb, hzi⟩
            have hz0 : 0 ≤ (z : EuclideanSpace ℝ (Fin 1)) 0 := by
              simpa [μ, proj1D_apply] using interior_subset hzi
            have hne : (z : EuclideanSpace ℝ (Fin 1)) 0 ≠ 0 := by
              intro h0
              have hz_eq : z = z₀ := Subtype.ext (by ext i; fin_cases i; simpa [z₀] using h0)
              subst hz_eq
              exact hs_fr.2 (by simpa [hinter_eq] using hzi)
            exact ⟨lt_of_le_of_ne hz0 hne.symm, (abs_lt.1 hzb).2⟩
          · rintro ⟨hz0, hzr⟩
            refine ⟨abs_lt.2 ⟨by linarith [hr.1], hzr⟩, ?_⟩
            have hsub := subset_interior_biInter_excursionSet hclt.sigma_pos
              hcont.continuous_stdTarget ({0} : Finset (Fin 1))
            have hmem : z ∈ interior (⋂ i ∈ ({0} : Finset (Fin 1)), excursionSet μ 0 i) := by
              refine hsub ?_
              intro i hi
              rw [Finset.mem_singleton] at hi; subst hi
              simpa [μ, proj1D_apply] using hz0
            simpa using hmem
        · refine isPathConnected_clamp_Ioo_closedBall (neg_lt_zero.2 hr.1)
            (by linarith [hr.2]) zero_le_one fun z ↦ ?_
          have hz_dist : dist z z₀ = |(z : EuclideanSpace ℝ (Fin 1)) 0| := by
            rw [Subtype.dist_eq, show (z₀ : EuclideanSpace ℝ (Fin 1)) = 0 from rfl,
              dist_zero_right, norm_fin_one]
          simp only [Set.mem_sdiff, Metric.mem_ball, hz_dist, mem_excursionSet_iff, μ,
            proj1D_apply, not_le]
          exact ⟨fun ⟨hzb, hz0⟩ ↦ ⟨(abs_lt.1 hzb).1, hz0⟩,
            fun ⟨hzr, hz0⟩ ↦ ⟨abs_lt.2 ⟨hzr, by linarith [hr.1]⟩, hz0⟩⟩ }
  refine ⟨S, inferInstance, P, inferInstance, P', inferInstance, μ, σ, τ, μHat, 𝒢, G, 0, 1,
    hclt, hcont, hreg, zero_le_one, fun h_tend ↦ ?_⟩
  have hH_le : ∀ ω', boundaryMaxStat μ 0 (G ω') ≤ 1 := by
    intro ω'
    rw [boundaryMaxStat_le_iff μ 0 (G ω') zero_le_one]
    intro α hα s _
    simp [minAbsOn_def, G]
  have h_lim : P' {ω' | boundaryMaxStat μ 0 (G ω') ≤ 1} = 1 := by
    have : {ω' | boundaryMaxStat μ 0 (G ω') ≤ 1} = Set.univ := by ext ω'; simp [hH_le ω']
    simp [this, P']
  have h_ev0 : ∀ n : ℕ, P n {ω |
      lowerConfRegion (μHat n ω) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0 ∧
        conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ω) σ 0 (τ n) 1} = 0 := by
    intro n
    have hnot : ¬ (lowerConfRegion (μHat n ()) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0) := by
      intro hsub
      let δ := min ((τ n) ^ 2 / 2) 1
      have hδ_pos : 0 < δ := lt_min (by positivity) one_pos
      let z : S := ⟨(-δ) • basis1D, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, norm_basis1D, mul_one, abs_neg,
          abs_of_pos hδ_pos]
        exact min_le_right _ _⟩
      have hz_in : z ∈ lowerConfRegion (μHat n ()) σ 0 (τ n) 1 := by
        rw [mem_lowerConfRegion_iff]
        intro i; fin_cases i
        have hτ : 0 < τ n := hτ_pos n
        have hδ_le : δ ≤ (τ n) ^ 2 / 2 := min_le_left _ _
        have hz0 : proj1D (z : EuclideanSpace ℝ (Fin 1)) = -δ := by
          simp [z, proj1D_apply, basis1D_apply_zero]
        simp only [stdField_def, μHat, σ, hz0, sub_zero, div_one]
        have hτne : τ n ≠ 0 := hτ.ne'
        calc (1 : ℝ) ≤ 1 + τ n / 2 := by linarith
          _ = (τ n)⁻¹ * (-((τ n) ^ 2 / 2) + τ n * (1 + τ n)) := by field_simp [hτne]; ring
          _ ≤ (τ n)⁻¹ * (-δ + τ n * (1 + τ n)) := by gcongr
      have hz_F := (mem_conjExcursionSet_iff.1 (hsub hz_in)) 0
      have hz0 : proj1D (z : EuclideanSpace ℝ (Fin 1)) = -δ := by
        simp [z, proj1D_apply, basis1D_apply_zero]
      change 0 ≤ proj1D (z : EuclideanSpace ℝ (Fin 1)) at hz_F
      rw [hz0] at hz_F
      linarith
    have hempty : {ω : Unit |
        lowerConfRegion (μHat n ω) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0 ∧
          conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ω) σ 0 (τ n) 1} = ∅ := by
      ext ω; simp [hnot]
    simp [hempty]
  rw [h_lim] at h_tend
  have h_tend0 : Tendsto (fun n ↦ P n {ω |
      lowerConfRegion (μHat n ω) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0 ∧
        conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ω) σ 0 (τ n) 1}) atTop (𝓝 0) := by
    simp_rw [h_ev0]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique h_tend0 h_tend)

/-- **Necessity of compactness (`[CompactSpace S]`) on closed spatial domains
$S \subset \mathbb{R}^N$.**
On the closed but unbounded spatial domain $S = \mathbb{R}^1$ (`Set.univ`), with $M = 1$, $c = 0$,
$a = 1$, $\mu(s) = s_0 / (1 + s_0^2)$, $\sigma \equiv 1$, $\tau_n = (n + 1)^{-1}$, and
$G(s) = -2 \max(0, |s_0| - 1)$ (identically $0$ near $\partial \mathcal{F}_0 = \{0\}$), all of
`ExcursionCLT`, `ExcursionContinuity`, `ExcursionBoundaryRegularity`, $0 \leq a$, and
$\mathbb{P}[H = a] = 0$ hold, yet the inclusion probability is $0$ for every $n \geq 1$,
contradicting convergence to $\mathbb{P}[H \leq 1] = 1$. -/
theorem tendsto_prob_confRegion_inclusion_false_of_noncompact :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 1))) (_ : IsClosed S)
      (P : (n : ℕ) → Measure Unit) (_ : ∀ n, IsProbabilityMeasure (P n))
      (P' : Measure Unit) (_ : IsProbabilityMeasure P')
      (μ σ : Fin 1 → S → ℝ) (τ : ℕ → ℝ) (μHat : (n : ℕ) → Unit → Fin 1 → S → ℝ)
      (𝒢 : (n : ℕ) → Unit → C(S, Fin 1 → ℝ)) (G : Unit → C(S, Fin 1 → ℝ)) (c a : ℝ),
      ExcursionCLT S P P' μ σ τ μHat 𝒢 G ∧
      ExcursionContinuity S μ σ μHat c ∧
      ExcursionBoundaryRegularity S μ σ μHat c ∧
      0 ≤ a ∧
      P' {ω' | boundaryMaxStat μ c (G ω') = a} = 0 ∧
      ¬ Tendsto (fun n ↦ P n {ω |
          lowerConfRegion (μHat n ω) σ c (τ n) a ⊆ conjExcursionSet μ c ∧
            conjExcursionSet μ c ⊆ upperConfRegion (μHat n ω) σ c (τ n) a})
        atTop (𝓝 (P' {ω' | boundaryMaxStat μ c (G ω') ≤ a})) := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let P : (n : ℕ) → Measure Unit := fun _ ↦ Measure.dirac ()
  let P' : Measure Unit := Measure.dirac ()
  let μFun : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ proj1D x / (1 + (proj1D x) ^ 2)
  let μ : Fin 1 → S → ℝ := fun _ s ↦ μFun (s : EuclideanSpace ℝ (Fin 1))
  let σ : Fin 1 → S → ℝ := fun _ _ ↦ 1
  let τ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let φ : ℝ → ℝ := fun t ↦ max 0 (|t| - 1)
  let gCts : C(S, Fin 1 → ℝ) :=
    ⟨fun s _ ↦ -2 * φ (proj1D (s : EuclideanSpace ℝ (Fin 1))),
      continuous_pi fun _ ↦ continuous_const.mul
        (continuous_const.max ((proj1D.continuous.comp continuous_subtype_val).abs.sub
          continuous_const))⟩
  let G : Unit → C(S, Fin 1 → ℝ) := fun _ ↦ gCts
  let 𝒢 : (n : ℕ) → Unit → C(S, Fin 1 → ℝ) := fun _ _ ↦ gCts
  let μHat : (n : ℕ) → Unit → Fin 1 → S → ℝ :=
    fun n _ i s ↦ μ i s + τ n * gCts s i
  have hτ_pos : ∀ n, 0 < τ n := fun n ↦ by dsimp [τ]; positivity
  have hτ_tendsto : Tendsto τ atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hclt : ExcursionCLT S P P' μ σ τ μHat 𝒢 G :=
    { sigma_pos := fun _ _ ↦ zero_lt_one
      sigma_bdd := ⟨1, fun _ _ ↦ le_rfl⟩
      tau_pos := hτ_pos
      tau_tendsto := hτ_tendsto
      stdError_eq := Eventually.of_forall fun n _ i s ↦ by
        have hτ : τ n ≠ 0 := (hτ_pos n).ne'
        simp only [𝒢, stdErrorField_def, μHat, σ, mul_one, add_sub_cancel_left]
        field_simp [hτ]
      tendstoInDistribution := by
        let _ : MeasurableSpace C(S, Fin 1 → ℝ) := borel C(S, Fin 1 → ℝ)
        have _ : BorelSpace C(S, Fin 1 → ℝ) := ⟨rfl⟩
        exact MeasureTheory.tendstoInDistribution_of_ae_tendsto
          (fun _ ↦ measurable_const.aemeasurable) measurable_const.aemeasurable
          (Eventually.of_forall fun _ ↦ tendsto_const_nhds) }
  have hμFun_cont : Continuous μFun :=
    proj1D.continuous.div (continuous_const.add (proj1D.continuous.pow 2)) fun x ↦ by positivity
  have hcont : ExcursionContinuity S μ σ μHat 0 :=
    { continuous_stdTarget := fun i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        have heq : stdField μ σ 0 0 = fun s : S ↦ μFun (s : EuclideanSpace ℝ (Fin 1)) := by
          ext s; simp [stdField_def, μ, σ]
        rw [heq]
        exact hμFun_cont.comp continuous_subtype_val
      eventually_continuous_stdEst := Eventually.of_forall fun n _ i ↦ by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        have heq : stdField (μHat n ()) σ 0 0 =
            fun s : S ↦ μFun (s : EuclideanSpace ℝ (Fin 1)) + τ n * gCts s 0 := by
          ext s; simp [stdField_def, μHat, μ, σ]
        rw [heq]
        exact (hμFun_cont.comp continuous_subtype_val).add
          (continuous_const.mul ((continuous_apply 0).comp gCts.continuous)) }
  let z₀ : S := ⟨0, mem_univ _⟩
  have hμ_pos_iff : ∀ s : S, 0 < μ 0 s ↔ 0 < proj1D (s : EuclideanSpace ℝ (Fin 1)) := by
    intro s
    have hden : 0 < 1 + (proj1D (s : EuclideanSpace ℝ (Fin 1))) ^ 2 := by positivity
    dsimp [μ, μFun]
    rw [lt_div_iff₀ hden, zero_mul]
  have hμ_neg_iff : ∀ s : S, μ 0 s < 0 ↔ proj1D (s : EuclideanSpace ℝ (Fin 1)) < 0 := by
    intro s
    have hden : 0 < 1 + (proj1D (s : EuclideanSpace ℝ (Fin 1))) ^ 2 := by positivity
    dsimp [μ, μFun]
    rw [div_lt_iff₀ hden, zero_mul]
  have hlevel_iff : ∀ s : S, s ∈ conjLevelSet μ 0 ↔ s = z₀ := by
    intro s
    have hden : 1 + (proj1D (s : EuclideanSpace ℝ (Fin 1))) ^ 2 ≠ 0 := by positivity
    simp only [mem_conjLevelSet_iff, μ, μFun, div_eq_zero_iff, hden, or_false, Fin.forall_fin_one,
      Fin.exists_fin_one, Subtype.ext_iff]
    constructor
    · intro h; ext i; fin_cases i; simpa [z₀, proj1D_apply] using h.2
    · intro h; rw [h]; simp [z₀]
  have hreg : ExcursionBoundaryRegularity S μ σ μHat 0 :=
    { ball_inter_interior_nonempty := fun s hs r hr ↦ by
        rw [hlevel_iff s] at hs; subst hs
        let z : S := ⟨(r / 2) • basis1D, mem_univ _⟩
        refine ⟨z, ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
            norm_basis1D, mul_one, abs_of_pos (half_pos hr)]
          exact half_lt_self hr
        · refine strictSuperLevel_subset_interior_conjExcursionSet hclt.sigma_pos
            hcont.continuous_stdTarget ?_
          intro i; fin_cases i
          rw [hμ_pos_iff]
          simpa [z, proj1D_apply, basis1D_apply_zero] using half_pos hr
      ball_inter_exteriorRegion_nonempty := fun α hα s hs r hr ↦ by
        have hs' : s = z₀ := (hlevel_iff s).1 (boundarySegment_subset_conjLevelSet μ 0 α hs)
        subst hs'
        let z : S := ⟨(-(r / 2)) • basis1D, mem_univ _⟩
        refine ⟨z, ?_, ?_⟩
        · rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, norm_smul, Real.norm_eq_abs,
            norm_basis1D, mul_one, abs_neg, abs_of_pos (half_pos hr)]
          exact half_lt_self hr
        · rw [mem_exteriorRegion_iff]
          refine ⟨fun i _ ↦ ?_, fun j hj ↦ ?_⟩
          · fin_cases i
            rw [hμ_neg_iff]
            simpa [z, proj1D_apply, basis1D_apply_zero] using neg_lt_zero.2 (half_pos hr)
          · have : α = Finset.univ := Finset.eq_univ_of_forall fun i ↦ by
              fin_cases i
              obtain ⟨k, hk⟩ := mem_nonemptyPowerset_iff.1 hα
              fin_cases k; exact hk
            exact (hj (this ▸ Finset.mem_univ j)).elim
      exists_c1_nhds := by
        let U : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 (1 / 2)
        have hμFun_c1 : ContDiffOn ℝ 1 μFun U :=
          proj1D.contDiff.contDiffOn.div (contDiff_const.add (proj1D.contDiff.pow 2)).contDiffOn
            fun x _ ↦ by positivity
        have hμFun_fderiv : ∀ x ∈ U, fderiv ℝ μFun x ≠ 0 := by
          intro x hx
          have hden_pos : 0 < 1 + (proj1D x) ^ 2 := by positivity
          have hd : HasDerivAt (fun t : ℝ ↦ t / (1 + t ^ 2))
              ((1 * (1 + (proj1D x) ^ 2) - proj1D x * (0 + 2 * (proj1D x) ^ 1)) /
                (1 + (proj1D x) ^ 2) ^ 2) (proj1D x) :=
            HasDerivAt.div (hasDerivAt_id (proj1D x))
              ((hasDerivAt_const _ _).add (hasDerivAt_pow 2 (proj1D x))) hden_pos.ne'
          have hfderiv_eq : fderiv ℝ μFun x =
              ((1 - (proj1D x) ^ 2) / (1 + (proj1D x) ^ 2) ^ 2) • proj1D := by
            change fderiv ℝ ((fun t : ℝ ↦ t / (1 + t ^ 2)) ∘ proj1D) x = _
            rw [(hd.comp_hasFDerivAt x proj1D.hasFDerivAt).fderiv]
            congr 1; ring
          rw [hfderiv_eq]
          have hx_lt : |proj1D x| < 1 / 2 := by
            rw [proj1D_apply, ← norm_fin_one]
            exact mem_ball_zero_iff.1 hx
          have hnum_pos : 0 < 1 - (proj1D x) ^ 2 := by
            have : (proj1D x) ^ 2 < 1 / 4 := by
              nlinarith [sq_abs (proj1D x), abs_lt.1 hx_lt]
            linarith
          exact smul_ne_zero (div_pos hnum_pos (by positivity)).ne' proj1D_ne_zero
        have hφ_zero : ∀ s : S, (s : EuclideanSpace ℝ (Fin 1)) ∈ U →
            φ (proj1D (s : EuclideanSpace ℝ (Fin 1))) = 0 := by
          intro s hsU
          have hs_lt : |proj1D (s : EuclideanSpace ℝ (Fin 1))| < 1 / 2 := by
            rw [proj1D_apply, ← norm_fin_one]
            exact mem_ball_zero_iff.1 hsU
          simp [φ, max_eq_left (by linarith : |proj1D (s : EuclideanSpace ℝ (Fin 1))| - 1 ≤ 0)]
        refine ⟨U, isOpen_ball, ?_, ?_, ?_⟩
        · rintro _ ⟨s, hs, rfl⟩
          rw [hlevel_iff s] at hs; subst hs
          simp [U, z₀]
        · exact ⟨fun _ ↦ μFun, fun _ ↦ ⟨hμFun_c1,
            fun s _ ↦ by simp [stdField_def, μ, σ], hμFun_fderiv⟩⟩
        · refine Eventually.of_forall fun n _ ↦ ⟨fun _ ↦ μFun, fun _ ↦ ⟨hμFun_c1,
            fun s hsU ↦ ?_, hμFun_fderiv⟩⟩
          simp [stdField_def, μHat, μ, σ, gCts, hφ_zero s hsU]
      local_two_component_partition := fun s hs α _ hs_fr ↦ by
        rw [hlevel_iff s] at hs; subst hs
        have hα_eq : α = Finset.univ := by
          ext i; fin_cases i; simp only [Finset.mem_univ, iff_true]
          by_contra hi
          have hEmpty : (⋂ j ∈ α, excursionSet μ 0 j) = Set.univ := by
            ext z; simp only [mem_iInter, mem_excursionSet_iff, mem_univ, iff_true]
            intro j hj; fin_cases j; exact (hi hj).elim
          rw [hEmpty, frontier_univ] at hs_fr
          exact hs_fr
        subst hα_eq
        refine ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
        have hinter_eq : (⋂ i ∈ (Finset.univ : Finset (Fin 1)), excursionSet μ 0 i) =
            excursionSet μ 0 0 := by
          ext z; simp
        rw [hinter_eq]
        let mkPt : ℝ → S := fun t ↦ ⟨t • basis1D, mem_univ _⟩
        have hmkPt_cont : Continuous mkPt :=
          Continuous.subtype_mk (continuous_id.smul continuous_const) _
        have hz_dist (z : S) : dist z z₀ = |proj1D (z : EuclideanSpace ℝ (Fin 1))| := by
          rw [Subtype.dist_eq, show (z₀ : EuclideanSpace ℝ (Fin 1)) = 0 from rfl,
            dist_zero_right, norm_fin_one, proj1D_apply]
        constructor
        · have heq : Metric.ball z₀ r ∩ interior (excursionSet μ 0 0) = mkPt '' Ioo 0 r := by
            ext z
            simp only [mem_inter_iff, Metric.mem_ball, hz_dist, mem_image, mem_Ioo]
            constructor
            · rintro ⟨hzb, hzi⟩
              have hz_nonneg : 0 ≤ proj1D (z : EuclideanSpace ℝ (Fin 1)) := by
                have hz_mem : z ∈ excursionSet μ 0 0 := interior_subset hzi
                by_contra! hlt
                exact (mem_excursionSet_iff.1 hz_mem).not_gt ((hμ_neg_iff z).2 hlt)
              have hz_ne : proj1D (z : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
                intro h0
                have hz_eq : z = z₀ :=
                  Subtype.ext (by ext i; fin_cases i; simpa [z₀, proj1D_apply] using h0)
                subst hz_eq
                exact hs_fr.2 (by simpa [hinter_eq] using hzi)
              refine ⟨proj1D (z : EuclideanSpace ℝ (Fin 1)),
                ⟨lt_of_le_of_ne hz_nonneg hz_ne.symm, (abs_lt.1 hzb).2⟩, Subtype.ext ?_⟩
              ext i; fin_cases i; simp [mkPt, proj1D_apply, basis1D_apply_zero]
            · rintro ⟨t, ht, rfl⟩
              refine ⟨?_, ?_⟩
              · have hproj : proj1D ((mkPt t : S) : EuclideanSpace ℝ (Fin 1)) = t := by
                  simp [mkPt, proj1D_apply, basis1D_apply_zero]
                rw [hproj, abs_of_pos ht.1]
                exact ht.2
              · have hsub := subset_interior_biInter_excursionSet hclt.sigma_pos
                  hcont.continuous_stdTarget ({0} : Finset (Fin 1))
                have hmem : mkPt t ∈
                    interior (⋂ i ∈ ({0} : Finset (Fin 1)), excursionSet μ 0 i) := by
                  refine hsub ?_
                  intro i hi
                  rw [Finset.mem_singleton] at hi; subst hi
                  rw [hμ_pos_iff]
                  simpa [mkPt, proj1D_apply, basis1D_apply_zero] using ht.1
                simpa using hmem
          rw [heq]
          exact ((convex_Ioo 0 r).isPathConnected (nonempty_Ioo.2 hr.1)).image hmkPt_cont
        · have heq : Metric.ball z₀ r \ excursionSet μ 0 0 = mkPt '' Ioo (-r) 0 := by
            ext z
            simp only [Set.mem_sdiff, Metric.mem_ball, hz_dist, mem_excursionSet_iff, not_le,
              hμ_neg_iff, mem_image, mem_Ioo]
            constructor
            · rintro ⟨hzb, hzn⟩
              refine ⟨proj1D (z : EuclideanSpace ℝ (Fin 1)), ⟨(abs_lt.1 hzb).1, hzn⟩,
                Subtype.ext ?_⟩
              ext i; fin_cases i; simp [mkPt, proj1D_apply, basis1D_apply_zero]
            · rintro ⟨t, ht, rfl⟩
              have hproj : proj1D ((mkPt t : S) : EuclideanSpace ℝ (Fin 1)) = t := by
                simp [mkPt, proj1D_apply, basis1D_apply_zero]
              rw [hproj]
              exact ⟨abs_lt.2 ⟨ht.1, ht.2.trans hr.1⟩, ht.2⟩
          rw [heq]
          exact ((convex_Ioo (-r) 0).isPathConnected
            (nonempty_Ioo.2 (neg_lt_zero.2 hr.1))).image hmkPt_cont }
  have hH0 : ∀ ω', boundaryMaxStat μ 0 (G ω') = 0 := by
    intro ω'
    rw [boundaryMaxStat_def]
    have hseg : ∀ α : Finset (Fin 1), ∀ hα : α.Nonempty,
        segmentSup μ 0 α hα (G ω') = 0 := by
      intro α hα
      rw [segmentSup_def]
      by_cases hne : (boundarySegment μ 0 α).Nonempty
      · have himg : minAbsOn α hα (G ω') '' boundarySegment μ 0 α = {0} := by
          ext y
          simp only [mem_image, mem_singleton_iff]
          constructor
          · rintro ⟨s, hs, rfl⟩
            have hs' : s = z₀ := (hlevel_iff s).1 (boundarySegment_subset_conjLevelSet μ 0 α hs)
            subst hs'
            have hα_eq : α = {0} := by
              ext i
              obtain rfl : i = 0 := Subsingleton.elim _ _
              obtain ⟨k, hk⟩ := hα
              obtain rfl : k = 0 := Subsingleton.elim _ _
              exact iff_of_true hk (Finset.mem_singleton_self 0)
            subst hα_eq
            simp [minAbsOn_def, G, gCts, z₀, φ]
          · rintro rfl
            obtain ⟨s, hs⟩ := hne
            have hs' : s = z₀ := (hlevel_iff s).1 (boundarySegment_subset_conjLevelSet μ 0 α hs)
            subst hs'
            have hα_eq : α = {0} := by
              ext i
              obtain rfl : i = 0 := Subsingleton.elim _ _
              obtain ⟨k, hk⟩ := hα
              obtain rfl : k = 0 := Subsingleton.elim _ _
              exact iff_of_true hk (Finset.mem_singleton_self 0)
            subst hα_eq
            exact ⟨z₀, hs, by simp [minAbsOn_def, G, gCts, z₀, φ]⟩
        rw [himg, csSup_singleton]
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, image_empty, Real.sSup_empty]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro α _
      exact (hseg α.1 (mem_nonemptyPowerset_iff.1 α.2)).le
    · have hmem : (⟨Finset.univ, mem_nonemptyPowerset_iff.2 Finset.univ_nonempty⟩ :
          {α // α ∈ nonemptyPowerset (Fin 1)}) ∈ (nonemptyPowerset (Fin 1)).attach :=
        Finset.mem_attach _ _
      exact (hseg Finset.univ Finset.univ_nonempty).symm.le.trans
        (Finset.le_sup' (f := fun α : {α // α ∈ nonemptyPowerset (Fin 1)} ↦
          segmentSup μ 0 α.1 (mem_nonemptyPowerset_iff.1 α.2) (G ω')) hmem)
  have hcont_a : P' {ω' | boundaryMaxStat μ 0 (G ω') = 1} = 0 := by
    have : {ω' | boundaryMaxStat μ 0 (G ω') = 1} = ∅ := by
      ext ω'; simp [hH0 ω']
    simp [this]
  have h_lim : P' {ω' | boundaryMaxStat μ 0 (G ω') ≤ 1} = 1 := by
    have : {ω' | boundaryMaxStat μ 0 (G ω') ≤ 1} = Set.univ := by
      ext ω'; simp [hH0 ω']
    simp [this, P']
  have h_ev0 : ∀ n ≥ 1, P n {ω |
      lowerConfRegion (μHat n ω) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0 ∧
        conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ω) σ 0 (τ n) 1} = 0 := by
    intro n hn
    have hnot : ¬ (conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ()) σ 0 (τ n) 1) := by
      intro hsub
      let z : S := ⟨((n : ℝ) + 1) • basis1D, mem_univ _⟩
      have hz_F : z ∈ conjExcursionSet μ 0 := by
        refine mem_conjExcursionSet_iff.2 fun i ↦ ?_
        fin_cases i
        exact ((hμ_pos_iff z).2
          (by simpa [z, proj1D_apply, basis1D_apply_zero] using by positivity)).le
      have hz_up := mem_upperConfRegion_iff.1 (hsub hz_F) 0
      have hz0 : proj1D (z : EuclideanSpace ℝ (Fin 1)) = (n : ℝ) + 1 := by
        simp [z, proj1D_apply, basis1D_apply_zero]
      simp only [stdField_def, μHat, μ, μFun, σ, gCts, ContinuousMap.coe_mk, φ, hz0,
        sub_zero, div_one] at hz_up
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hpos : 0 < (n : ℝ) + 1 := by positivity
      have h_abs : |(n : ℝ) + 1| = (n : ℝ) + 1 := abs_of_pos hpos
      have h_max : max (0 : ℝ) ((n : ℝ) + 1 - 1) = (n : ℝ) := by simp
      rw [h_abs, h_max] at hz_up
      have hτ_mul : (τ n)⁻¹ = (n : ℝ) + 1 := by simp [τ]
      rw [hτ_mul, mul_add, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hz_up
      have h_frac : ((n : ℝ) + 1) * (((n : ℝ) + 1) / (1 + ((n : ℝ) + 1) ^ 2)) < 1 := by
        have hden : 0 < 1 + ((n : ℝ) + 1) ^ 2 := by positivity
        rw [mul_div_assoc', div_lt_one hden]
        nlinarith
      linarith
    have hempty : {ω : Unit |
        lowerConfRegion (μHat n ω) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0 ∧
          conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ω) σ 0 (τ n) 1} = ∅ := by
      ext ω; simp [hnot]
    simp [hempty]
  refine ⟨S, isClosed_univ, P, inferInstance, P', inferInstance, μ, σ, τ, μHat, 𝒢, G, 0, 1,
    hclt, hcont, hreg, zero_le_one, hcont_a, fun h_tend ↦ ?_⟩
  rw [h_lim] at h_tend
  have h_tend0 : Tendsto (fun n ↦ P n {ω |
      lowerConfRegion (μHat n ω) σ 0 (τ n) 1 ⊆ conjExcursionSet μ 0 ∧
        conjExcursionSet μ 0 ⊆ upperConfRegion (μHat n ω) σ 0 (τ n) 1}) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn ↦ (h_ev0 n hn).symm⟩)
  exact zero_ne_one (tendsto_nhds_unique h_tend0 h_tend)

end SharpnessCounterexamples

end Papers.arxiv_2201_02743
