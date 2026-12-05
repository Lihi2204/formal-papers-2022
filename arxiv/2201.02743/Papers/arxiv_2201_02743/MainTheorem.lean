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

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2201_02743.Assumptions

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

* Section 2.3 & Theorem 2.1 (, , ,
  lines 215–236 of `JASA-template.tex`): `prob_lt_le_liminf_and_limsup_le_prob_le`,
  `tendsto_prob_confRegion_inclusion`.

## Formalization notes

None in this module.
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
  have hm₀ : a < |m₀| := hlt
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
    exact hsn_not_F (hinc.1 hsn_in_plus)
  · -- Case 2: m₀ < -a (violation of conjExcursionSet ⊆ upperConfRegion right at s₀)
    have hm₀_eq : m₀ = -a - 3 * ε := by
      have : |m₀| = -m₀ := abs_of_neg hm₀_neg
      dsimp [ε]; linarith
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hα (fun i ↦ f₀ s₀ i)
    refine ⟨ε, hε, 0, fun n _ ↦ Set.disjoint_left.2 fun f hf hinc ↦ ?_⟩
    have hs₀_F : s₀ ∈ conjExcursionSet μ c :=
      conjLevelSet_subset_conjExcursionSet μ c (boundarySegment_subset_conjLevelSet μ c α hs₀)
    have h_upper := hinc.2 hs₀_F i₀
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
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U) (hUS : U ⊆ S)
    {gExt : ι → EuclideanSpace ℝ (Fin N) → ℝ}
    (hgExt : ∀ i : ι, ContDiffOn ℝ 1 (gExt i) U ∧
      (∀ z : S, (z : EuclideanSpace ℝ (Fin N)) ∈ U → gExt i z = stdField μ σ c i z) ∧
      (∀ x ∈ U, fderiv ℝ (gExt i) x ≠ 0))
    {s₀ : S} (hs₀ : s₀ ∈ conjLevelSet μ c) {r : ℝ} (hr : 0 < r)
    (hrU : ∀ z ∈ Metric.ball s₀ r, (z : EuclideanSpace ℝ (Fin N)) ∈ U)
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
      refine ⟨mem_iInter₂.2 fun j _ ↦ (mem_conjLevelSet_iff.1 hs₀).1 j, fun hs₀_int ↦ ?_⟩
      have hj₀_int : s₀ ∈ interior (excursionSet μ c j₀) :=
        interior_mono (biInter_subset_of_mem hj₀_plus) hs₀_int
      have hj₀_zero : stdField μ σ c j₀ s₀ = 0 := by
        rw [stdField_def, mem_activeIndices_iff.1 hj₀_α₀, sub_self, zero_div]
      exact not_mem_interior_excursionSet_of_fderiv_ne_zero hσ hU_open hUS
        (hgExt j₀).2.1 (hrU s₀ (Metric.mem_ball_self hr))
        ((hgExt j₀).2.2 _ (hrU s₀ (Metric.mem_ball_self hr))) hj₀_zero hj₀_int
    have hconn := hr_conn αPlus hαPlus_mem hs₀_fr
    obtain ⟨x, hx_ball, hx_int⟩ := hreg.ball_inter_interior_nonempty s₀ hs₀ r hr
    have hx_in : x ∈ Metric.ball s₀ r ∩ interior (⋂ j ∈ αPlus, excursionSet μ c j) := by
      refine ⟨hx_ball, interior_mono (fun z hz ↦ mem_iInter₂.2 fun j _ ↦ ?_) hx_int⟩
      exact (mem_conjExcursionSet_iff.1 hz) j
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
    have hi_zero : stdField μ σ c i sStar = 0 := by
      rw [stdField_def, mem_activeIndices_iff.1 hi, sub_self, zero_div]
    exact not_mem_interior_excursionSet_of_fderiv_ne_zero hσ hU_open hUS
      (hgExt i).2.1 (hrU sStar hsStar_in.1)
      ((hgExt i).2.2 _ (hrU sStar hsStar_in.1)) hi_zero hsStar_int_i

omit [Nonempty ι] [CompactSpace S] in
private lemma exists_good_radius_at_levelSet {Ω : ℕ → Type*}
    {μ σ : ι → S → ℝ} {μHat : (n : ℕ) → Ω n → ι → S → ℝ} {c : ℝ}
    (hσ : ∀ i s, 0 < σ i s) (hcont : ExcursionContinuity S μ σ μHat c)
    (hreg : ExcursionBoundaryRegularity S μ σ μHat c)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU_open : IsOpen U)
    (hU_level : Subtype.val '' conjLevelSet μ c ⊆ U)
    (f₀ : C(S, ι → ℝ)) {ε : ℝ} (hε : 0 < ε) (p : conjLevelSet μ c) :
    ∃ r > 0,
      (∀ z ∈ Metric.ball p.1 r, ∀ i : ι, |f₀ z i - f₀ p.1 i| < ε) ∧
      (∀ z ∈ Metric.ball p.1 r, (z : EuclideanSpace ℝ (Fin N)) ∈ U) ∧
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
  have h2 : ∀ᶠ z : S in 𝓝 s₀, (z : EuclideanSpace ℝ (Fin N)) ∈ U :=
    continuous_subtype_val.continuousAt (hU_open.mem_nhds (hU_level ⟨s₀, hs₀, rfl⟩))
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
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.1 ((h1.and h2).and h3)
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
    fun z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1.1,
    fun z hz ↦ (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)).1.2,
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
  obtain ⟨U, hU_open, hU_level, hUS, ⟨gExt, hgExt⟩, _⟩ := hreg.exists_c1_nhds
  have hK_level : IsCompact (conjLevelSet μ c) :=
    (isClosed_conjLevelSet hclt.sigma_pos hcont.continuous_stdTarget).isCompact
  choose rad hrad_pos hrad_f₀ hrad_U hrad_inactive hrad_conn using
    exists_good_radius_at_levelSet hclt.sigma_pos hcont hreg hU_open hU_level f₀ hε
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
  refine ⟨?_, ?_⟩
  · -- Prove fieldConfRegion μ σ c (τ n) a f ⊆ conjExcursionSet μ c
    intro s hs_plus
    by_contra hs_notF
    by_cases hsV : s ∈ V
    · obtain ⟨p, hp_pts, hs_ball⟩ := by
        simpa only [V, mem_iUnion, exists_prop] using hsV
      obtain ⟨β, hβ_mem, sStar, ⟨hsStar_ball, hsStar_seg⟩, hβ_nonpos⟩ :=
        exists_boundary_crossing_of_outside hclt.sigma_pos hcont hreg hU_open hUS hgExt p.2
          (hrad_pos p) (hrad_U p)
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
        have := (abs_le.1 h_stat).2
        rwa [hiStar_eq] at this
      have h_diff₁ := (abs_lt.1 (hrad_f₀ p s hs_ball iStar)).2
      have h_diff₂ := (abs_lt.1 (hrad_f₀ p sStar hsStar_ball iStar)).1
      have h_diff₃ := (abs_lt.1 (hpoint s iStar)).2
      have hf_s : f s iStar < a - ε := by linarith
      have hg_nonpos : (τ n)⁻¹ * stdField μ σ c iStar s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 hτn).le (hβ_nonpos iStar hiStar_β)
      have h_ge := hs_plus iStar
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
      have h3 := hs_plus iStar
      linarith
  · -- Prove conjExcursionSet μ c ⊆ fieldConfRegion μ σ c (τ n) (-a) f
    intro s hsF i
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

end Papers.arxiv_2201_02743
