module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Wu, "A sharp leading order
   asymptotic of the diameter of a long range percolation graph", arXiv:2211.16500,
   https://arxiv.org/abs/2211.16500. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16500.WeightBounds

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Chernoff Concentration, Iterative Boundary Growth, and Multi-Step Bounds

This module establishes the two-sided conditional Chernoff concentration inequality for successive
boundary shells $\partial B_{m+1}(U)$, the one-step conditional high-probability growth bounds, the
fresh-edge locality and step-by-step independence decomposition of the trajectory prefix event
$\mathcal{E}_m$, and the multi-step exponential concentration corollaries up to
$m \le \alpha d \log N / \log \log N$.

## Main declarations

- `Papers.arxiv_2211_16500.chernoff_boundary_cond_mul`,
  `Papers.arxiv_2211_16500.chernoff_boundary_cond`: two-sided conditional Chernoff concentration
  for $|\partial B_{m+1}(U)|$ given $\mathbf{B}_m(U) = s$.
- `Papers.arxiv_2211_16500.prob_iterate_2_mul`,
  `Papers.arxiv_2211_16500.prob_iterate_2`: high-probability one-step conditional growth
  bounds for $|\partial B_{m+1}(U)|$ when $|B_m(U)| \le N^{\alpha d}$.
- `Papers.arxiv_2211_16500.goodStepEvent`, `Papers.arxiv_2211_16500.goodPrefixEvent`,
  `Papers.arxiv_2211_16500.card_graphBoundary_ge_of_mem_goodPrefixEvent`,
  `Papers.arxiv_2211_16500.card_graphBoundary_le_of_mem_goodPrefixEvent`,
  `Papers.arxiv_2211_16500.card_graphExpansion_le_of_mem_goodPrefixEvent`: trajectory
  prefix event $\mathcal{E}_m$ and deterministic geometric growth bounds on $\partial B_m(U)$ and
  $B_m(U)$.
- `Papers.arxiv_2211_16500.concentration_goodPrefixEvent`,
  `Papers.arxiv_2211_16500.concentration_mul`, `Papers.arxiv_2211_16500.concentration`:
  multi-step high-probability growth concentration for $m \le \alpha d \log N / \log \log N$.
- `Papers.arxiv_2211_16500.concentration_2_mul`, `Papers.arxiv_2211_16500.concentration_2`,
  `Papers.arxiv_2211_16500.concentration_2_expansion_upper`: explicit stretched-power boundary
  and expansion bounds at $m = \lfloor \alpha d \log N / \log \log N \rfloor$.

## Source correspondence

- `LRP_arxiv_preprint.tex`:
  - Lemma : `Papers.arxiv_2211_16500.chernoff_boundary_cond_mul`,
    `Papers.arxiv_2211_16500.chernoff_boundary_cond`.
  - Corollary : `Papers.arxiv_2211_16500.prob_iterate_2_mul`,
    `Papers.arxiv_2211_16500.prob_iterate_2`.
  - Section : `Papers.arxiv_2211_16500.goodStepEvent`,
    `Papers.arxiv_2211_16500.goodPrefixEvent`,
    `Papers.arxiv_2211_16500.goodPrefixEvent_mem_iff_of_eq_on_compl_crossingEdges`,
    `Papers.arxiv_2211_16500.concentration_goodPrefixEvent`.
  - Corollary : `Papers.arxiv_2211_16500.concentration_mul`,
    `Papers.arxiv_2211_16500.concentration`.
  - Corollary : `Papers.arxiv_2211_16500.concentration_2_mul`,
    `Papers.arxiv_2211_16500.concentration_2`,
    `Papers.arxiv_2211_16500.concentration_2_expansion_upper`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_16500

open MeasureTheory Filter
open scoped ProbabilityTheory ENNReal Sym2

/-! ### Conditional Chernoff concentration -/

section ChernoffBoundary

private def boundaryAdjIndicator {d N : ℕ} (s : DisjointState d N)
    (y : ↥((s.explored ∪ s.boundary)ᶜ)) (ω : LRPConfig d N) : ℝ :=
  if ∃ x ∈ s.boundary, (lrpGraph ω).Adj x y.1 then 1 else 0

private lemma boundaryAdjIndicator_aemeasurable {d N : ℕ} (s : DisjointState d N)
    (μ : Measure (LRPConfig d N)) (y : ↥((s.explored ∪ s.boundary)ᶜ)) :
    AEMeasurable (boundaryAdjIndicator s y) μ :=
  (measurable_of_countable (boundaryAdjIndicator s y)).aemeasurable

private lemma boundaryAdjIndicator_mem_Icc {d N : ℕ} (s : DisjointState d N)
    (y : ↥((s.explored ∪ s.boundary)ᶜ)) (ω : LRPConfig d N) :
    boundaryAdjIndicator s y ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [boundaryAdjIndicator]
  split_ifs <;> norm_num

private lemma sum_boundaryAdjIndicator_ae_eq {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N) :
    ∀ᵐ ω ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}],
      ((graphBoundary ω (m + 1) U).card : ℝ) =
        ∑ y : ↥((s.explored ∪ s.boundary)ᶜ), boundaryAdjIndicator s y ω := by
  have hE_meas : MeasurableSet {ω : LRPConfig d N | ballProcess ω m U = s} :=
    (Set.to_countable _).measurableSet
  refine (ProbabilityTheory.ae_cond_mem hE_meas).mono fun ω hω ↦ ?_
  rw [card_graphBoundary_succ_eq_sum_indicator_of_ballProcess_eq hω]
  exact (Finset.sum_coe_sort (s.explored ∪ s.boundary)ᶜ fun y ↦
    if ∃ x ∈ s.boundary, (lrpGraph ω).Adj x y then (1 : ℝ) else 0).symm

private lemma integral_finset_sum_lrpConfig' {d N : ℕ} {ι : Type*} (μ : Measure (LRPConfig d N))
    [IsFiniteMeasure μ] (S : Finset ι) (f : ι → LRPConfig d N → ℝ) :
    ∫ ω, (∑ i ∈ S, f i ω) ∂μ = ∑ i ∈ S, ∫ ω, f i ω ∂μ := by
  classical
  let _ : Fintype (LRPConfig d N) := Fintype.ofFinite (LRPConfig d N)
  rw [integral_countable Integrable.of_finite, tsum_fintype]
  simp_rw [smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_countable Integrable.of_finite, tsum_fintype]
  simp_rw [smul_eq_mul]

private lemma integral_card_graphBoundary_succ_eq_sum_integral {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0) :
    ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ)
        ∂(lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}] =
      ∑ y : ↥((s.explored ∪ s.boundary)ᶜ),
        ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}])[boundaryAdjIndicator s y] := by
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hs
  rw [integral_congr_ae (sum_boundaryAdjIndicator_ae_eq hβ m U s)]
  exact integral_finset_sum_lrpConfig' μ Finset.univ (fun y ω ↦ boundaryAdjIndicator s y ω)

/-- Multiplicative form of the conditional Chernoff concentration inequality: for any
$m \in \mathbb{N}$, reachable state $s \in \mathbf{S}$, and $\delta \in (0, 1)$, under
$\mu = \mathbb{P}(\cdot \mid \mathbf{B}_m(U) = s)$ with conditional mean
$E = \mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s]$, we have
$\mu(\{(1 - \delta) E \le |\partial B_{m+1}(U)| \le (1 + \delta) E\}) \ge
1 - 2 \exp(-(\delta^2 / 3) E)$. -/
theorem chernoff_boundary_cond_mul {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
    let E := ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ) ∂μ
    1 - 2 * Real.exp (-(δ ^ 2 / 3) * E) ≤
      μ.real {ω | (1 - δ) * E ≤ ((graphBoundary ω (m + 1) U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + δ) * E} := by
  intro μ E
  have _ : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hs
  have h_indep : ProbabilityTheory.iIndepFun (boundaryAdjIndicator s) μ :=
    iIndepFun_boundaryAdjIndicator_cond hβ m U s hs
  have hX : ∀ y ∈ (Finset.univ : Finset ↥((s.explored ∪ s.boundary)ᶜ)),
      AEMeasurable (boundaryAdjIndicator s y) μ :=
    fun y _ ↦ boundaryAdjIndicator_aemeasurable s μ y
  have h01 : ∀ y ∈ (Finset.univ : Finset ↥((s.explored ∪ s.boundary)ᶜ)),
      ∀ᵐ ω ∂μ, boundaryAdjIndicator s y ω ∈ Set.Icc (0 : ℝ) 1 :=
    fun y _ ↦ ae_of_all μ (boundaryAdjIndicator_mem_Icc s y)
  have hchern := two_sided_chernoff_bernoulli_sum h_indep hX h01 hδ0 hδ1
  have hE_eq : E = ∑ y ∈ (Finset.univ : Finset ↥((s.explored ∪ s.boundary)ᶜ)),
      μ[boundaryAdjIndicator s y] :=
    integral_card_graphBoundary_succ_eq_sum_integral hβ m U s hs
  have hae_set :
      {ω | (1 - δ) * E ≤ ((graphBoundary ω (m + 1) U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + δ) * E} =ᵐ[μ]
      {ω | (1 - δ) * (∑ y ∈ Finset.univ, μ[boundaryAdjIndicator s y]) ≤
          ∑ y ∈ Finset.univ, boundaryAdjIndicator s y ω ∧
        ∑ y ∈ Finset.univ, boundaryAdjIndicator s y ω ≤
          (1 + δ) * (∑ y ∈ Finset.univ, μ[boundaryAdjIndicator s y])} := by
    filter_upwards [sum_boundaryAdjIndicator_ae_eq hβ m U s] with ω hω
    simp only [hE_eq, hω]
  rw [measureReal_congr hae_set, hE_eq]
  exact hchern

/-- Ratio form of the conditional Chernoff concentration inequality: for any $m \in \mathbb{N}$,
reachable state $s \in \mathbf{S}$, and $\delta \in (0, 1)$, under
$\mu = \mathbb{P}(\cdot \mid \mathbf{B}_m(U) = s)$ with conditional mean
$E = \mathbb{E}[|\partial B_{m+1}(U)| \mid \mathbf{B}_m(U) = s]$, we have
$\mu(\{1 - \delta \le |\partial B_{m+1}(U)| / E \le 1 + \delta\}) \ge
1 - 2 \exp(-(\delta^2 / 3) E)$. -/
theorem chernoff_boundary_cond {d N : ℕ} {β : ℝ} (hβ : 0 < β) (m : ℕ)
    (U : Finset (BoxVertex d N)) (s : DisjointState d N)
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
    let E := ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ) ∂μ
    1 - 2 * Real.exp (-(δ ^ 2 / 3) * E) ≤
      μ.real {ω | 1 - δ ≤ ((graphBoundary ω (m + 1) U).card : ℝ) / E ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) / E ≤ 1 + δ} := by
  intro μ E
  have hE_nonneg : 0 ≤ E := integral_nonneg fun ω ↦ Nat.cast_nonneg _
  rcases hE_nonneg.eq_or_lt with hE0 | hE_pos
  · have hnonneg : 0 ≤ μ.real {ω | 1 - δ ≤ ((graphBoundary ω (m + 1) U).card : ℝ) / E ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) / E ≤ 1 + δ} := measureReal_nonneg
    have hexp : Real.exp (-(δ ^ 2 / 3) * E) = 1 := by rw [← hE0, mul_zero, Real.exp_zero]
    linarith
  · have hset :
        {ω | 1 - δ ≤ ((graphBoundary ω (m + 1) U).card : ℝ) / E ∧
          ((graphBoundary ω (m + 1) U).card : ℝ) / E ≤ 1 + δ} =
        {ω | (1 - δ) * E ≤ ((graphBoundary ω (m + 1) U).card : ℝ) ∧
          ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + δ) * E} := by
      ext ω
      simp only [Set.mem_ofPred_eq, le_div_iff₀ hE_pos, div_le_iff₀ hE_pos]
    rw [hset]
    exact chernoff_boundary_cond_mul hβ m U s hs hδ0 hδ1

end ChernoffBoundary

/-! ### High-probability one-step iterative bounds -/

section ProbIterate2

private lemma card_boundary_pos_of_ballProcess_ne_zero {d N : ℕ} (hd : 1 ≤ d) {β : ℝ}
    (hβ : 0 < β) (hN : 2 ≤ N) {α : ℝ} (hα1 : α < 1) {m : ℕ}
    {U : Finset (BoxVertex d N)} (hU : U.Nonempty) {s : DisjointState d N}
    (hs : lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0)
    (hB_le : ((s.explored ∪ s.boundary).card : ℝ) ≤ (N : ℝ) ^ (α * (d : ℝ))) :
    0 < (s.boundary.card : ℝ) := by
  have hAE : lrpMeasure d N β hβ {ω | HasAllNearestNeighbors ω} = 1 :=
    lrpMeasure_hasAllNearestNeighbors_eq_one d N β hβ
  have hinter_ne : ({ω : LRPConfig d N | ballProcess ω m U = s} ∩
      {ω : LRPConfig d N | HasAllNearestNeighbors ω}).Nonempty := by
    by_contra hinter_empty
    rw [Set.not_nonempty_iff_eq_empty] at hinter_empty
    have hsub : {ω : LRPConfig d N | ballProcess ω m U = s} ⊆
        {ω : LRPConfig d N | HasAllNearestNeighbors ω}ᶜ := by
      intro ω hω hnn
      have hmem : ω ∈ ({ω : LRPConfig d N | ballProcess ω m U = s} ∩
          {ω : LRPConfig d N | HasAllNearestNeighbors ω}) := ⟨hω, hnn⟩
      rw [hinter_empty] at hmem
      exact hmem
    have hnull : lrpMeasure d N β hβ {ω | HasAllNearestNeighbors ω}ᶜ = 0 :=
      (prob_compl_eq_zero_iff (Set.to_countable _).measurableSet).mpr hAE
    exact hs (measure_mono_null hsub hnull)
  obtain ⟨ω, hωs, hωnn⟩ := hinter_ne
  have hproper : graphExpansion ω m U ≠ Finset.univ := by
    intro huniv
    have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hN_pos : (0 : ℝ) < N := by linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hlt_rpow : (N : ℝ) ^ (α * (d : ℝ)) < (N : ℝ) ^ (d : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hN_gt1 (by nlinarith)
    have hlt_pow : (N : ℝ) ^ (d : ℝ) < (N + 1 : ℝ) ^ d := by
      rw [Real.rpow_natCast]
      exact pow_lt_pow_left₀ (by linarith) hN_pos.le (by omega)
    have hcard_eq : (graphExpansion ω m U).card = (s.explored ∪ s.boundary).card := by
      rw [← hωs, explored_union_boundary_ballProcess]
    have hcard_lt : (graphExpansion ω m U).card < Fintype.card (BoxVertex d N) := by
      rw [card_boxVertex]
      have : ((s.explored ∪ s.boundary).card : ℝ) < ((N + 1) ^ d : ℕ) := by
        push_cast; exact hB_le.trans_lt (hlt_rpow.trans hlt_pow)
      exact_mod_cast (hcard_eq ▸ this)
    rw [huniv, Finset.card_univ] at hcard_lt
    exact lt_irrefl _ hcard_lt
  have hbd_ne := graphBoundary_nonempty_of_hasAllNearestNeighbors hωnn hU hproper
  have hbd_eq : graphBoundary ω m U = s.boundary := by rw [← hωs, ballProcess_boundary]
  exact Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hbd_eq ▸ hbd_ne))

/-- Multiplicative one-step high-probability iterative growth bound: there exist
$C = C(\beta, d) > 0$ and $N_* = N_*(\beta, d) \ge 2$ such that for all $\alpha \in (0, 1)$,
there exist $c_1 = c_1(\beta, d, \alpha) > 0$ and $c_2 = c_2(\beta, d, \alpha) > 0$ satisfying
$\mathbb{P}(c_1 \log N \cdot |\partial B_m| \le |\partial B_{m+1}| \le
C \log N \cdot |\partial B_m| \mid \mathbf{B}_m(U) = s) \ge
1 - 2 \exp(-c_2 \log N \cdot |\partial B_m|)$ whenever $N \ge N_*$ and
$|B_m| \le N^{\alpha d}$. -/
theorem prob_iterate_2_mul {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∃ N_star : ℕ, 2 ≤ N_star ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
        ∀ N ≥ N_star, ∀ (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N),
          lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0 →
          ((s.explored ∪ s.boundary).card : ℝ) ≤ (N : ℝ) ^ (α * (d : ℝ)) →
            1 - 2 * Real.exp (-c₂ * Real.log N * (s.boundary.card : ℝ)) ≤
              ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]).real
                {ω | c₁ * Real.log N * (s.boundary.card : ℝ) ≤
                    ((graphBoundary ω (m + 1) U).card : ℝ) ∧
                  ((graphBoundary ω (m + 1) U).card : ℝ) ≤
                    C * Real.log N * (s.boundary.card : ℝ)} := by
  obtain ⟨C₀, hC₀_pos, N_star, hN_star, h_it⟩ := prob_iterate_mul hd hβ
  refine ⟨(3 / 2 : ℝ) * C₀, by positivity, N_star, hN_star, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₀, hc₀_pos, hbound⟩ := h_it α hα0 hα1
  refine ⟨(1 / 2 : ℝ) * c₀, by positivity, (1 / 12 : ℝ) * c₀, by positivity,
    fun N hN m U s hs hB_le ↦ ?_⟩
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
  set E := ∫ ω, ((graphBoundary ω (m + 1) U).card : ℝ) ∂μ
  obtain ⟨hE_lo, hE_hi⟩ := hbound N hN m U s hs hB_le
  have hchern := chernoff_boundary_cond_mul hβ m U s hs
    (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hexp_le : Real.exp (-(((1 / 2 : ℝ) ^ 2 / 3) * E)) ≤
      Real.exp (-((1 / 12 : ℝ) * c₀) * Real.log N * (s.boundary.card : ℝ)) := by
    apply Real.exp_le_exp.mpr
    have hcoeff : ((1 / 2 : ℝ) ^ 2 / 3 : ℝ) = (1 / 12 : ℝ) := by norm_num
    rw [hcoeff]
    linarith
  have hsub : {ω : LRPConfig d N | (1 - (1 / 2 : ℝ)) * E ≤ ((graphBoundary ω (m + 1) U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + (1 / 2 : ℝ)) * E} ⊆
      {ω : LRPConfig d N | ((1 / 2 : ℝ) * c₀) * Real.log N * (s.boundary.card : ℝ) ≤
          ((graphBoundary ω (m + 1) U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤
          ((3 / 2 : ℝ) * C₀) * Real.log N * (s.boundary.card : ℝ)} := by
    intro ω ⟨hω_lo, hω_hi⟩
    have h12 : (1 - (1 / 2 : ℝ)) * E = (1 / 2 : ℝ) * E := by ring
    have h32 : (1 + (1 / 2 : ℝ)) * E = (3 / 2 : ℝ) * E := by ring
    refine ⟨?_, ?_⟩
    · calc
        ((1 / 2 : ℝ) * c₀) * Real.log N * (s.boundary.card : ℝ)
          = (1 / 2 : ℝ) * (c₀ * Real.log N * (s.boundary.card : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * E := by linarith
        _ = (1 - (1 / 2 : ℝ)) * E := h12.symm
        _ ≤ ((graphBoundary ω (m + 1) U).card : ℝ) := hω_lo
    · calc
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + (1 / 2 : ℝ)) * E := hω_hi
        _ = (3 / 2 : ℝ) * E := h32
        _ ≤ (3 / 2 : ℝ) * (C₀ * Real.log N * (s.boundary.card : ℝ)) := by linarith
        _ = ((3 / 2 : ℝ) * C₀) * Real.log N * (s.boundary.card : ℝ) := by ring
  have h_prob_mono : μ.real {ω | (1 - (1 / 2 : ℝ)) * E ≤
        ((graphBoundary ω (m + 1) U).card : ℝ) ∧
      ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + (1 / 2 : ℝ)) * E} ≤
      μ.real {ω | ((1 / 2 : ℝ) * c₀) * Real.log N * (s.boundary.card : ℝ) ≤
        ((graphBoundary ω (m + 1) U).card : ℝ) ∧
      ((graphBoundary ω (m + 1) U).card : ℝ) ≤
        ((3 / 2 : ℝ) * C₀) * Real.log N * (s.boundary.card : ℝ)} :=
    measureReal_mono hsub
  have hchern' : 1 - 2 * Real.exp (-(((1 / 2 : ℝ) ^ 2 / 3) * E)) ≤
      μ.real {ω | (1 - (1 / 2 : ℝ)) * E ≤ ((graphBoundary ω (m + 1) U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤ (1 + (1 / 2 : ℝ)) * E} := by
    simpa [μ, E, neg_mul] using hchern
  linarith

/-- Ratio one-step high-probability iterative growth bound: when $U \ne \emptyset$,
$|B_m(U)| \le N^{\alpha d}$, and $N \ge N_*$, the conditional probability that
$c_1 \log N \le |\partial B_{m+1}| / |\partial B_m| \le C \log N$ given $\mathbf{B}_m(U) = s$
is at least $1 - 2 \exp(-c_2 \log N \cdot |\partial B_m|)$. -/
theorem prob_iterate_2 {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∃ N_star : ℕ, 2 ≤ N_star ∧
      ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
        ∀ N ≥ N_star, ∀ (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N),
          U.Nonempty →
          lrpMeasure d N β hβ {ω | ballProcess ω m U = s} ≠ 0 →
          ((s.explored ∪ s.boundary).card : ℝ) ≤ (N : ℝ) ^ (α * (d : ℝ)) →
            1 - 2 * Real.exp (-c₂ * Real.log N * (s.boundary.card : ℝ)) ≤
              ((lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]).real
                {ω | c₁ * Real.log N ≤
                    ((graphBoundary ω (m + 1) U).card : ℝ) /
                      ((graphBoundary ω m U).card : ℝ) ∧
                  ((graphBoundary ω (m + 1) U).card : ℝ) /
                      ((graphBoundary ω m U).card : ℝ) ≤
                    C * Real.log N} := by
  obtain ⟨C, hC_pos, N_star, hN_star, hmul⟩ := prob_iterate_2_mul hd hβ
  refine ⟨C, hC_pos, N_star, hN_star, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hbound⟩ := hmul α hα0 hα1
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun N hN m U s hU hs hB_le ↦ ?_⟩
  set μ := (lrpMeasure d N β hβ)[|{ω | ballProcess ω m U = s}]
  have hN2 : 2 ≤ N := hN_star.trans hN
  have hs_pos : 0 < (s.boundary.card : ℝ) :=
    card_boundary_pos_of_ballProcess_ne_zero hd hβ hN2 hα1 hU hs hB_le
  have hE_meas : MeasurableSet {ω : LRPConfig d N | ballProcess ω m U = s} :=
    (Set.to_countable _).measurableSet
  have hae :
      {ω : LRPConfig d N | c₁ * Real.log N * (s.boundary.card : ℝ) ≤
          ((graphBoundary ω (m + 1) U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) ≤
          C * Real.log N * (s.boundary.card : ℝ)} =ᵐ[μ]
      {ω : LRPConfig d N | c₁ * Real.log N ≤
          ((graphBoundary ω (m + 1) U).card : ℝ) / ((graphBoundary ω m U).card : ℝ) ∧
        ((graphBoundary ω (m + 1) U).card : ℝ) / ((graphBoundary ω m U).card : ℝ) ≤
          C * Real.log N} := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hE_meas] with ω hω
    have hbd_eq : graphBoundary ω m U = s.boundary := by rw [← hω, ballProcess_boundary]
    simp only [hbd_eq, le_div_iff₀ hs_pos, div_le_iff₀ hs_pos]
  rw [← measureReal_congr hae]
  exact hbound N hN m U s hs hB_le

end ProbIterate2

/-! ### Trajectory prefix event, locality, and independence -/

section TrajectoryPrefix

/-- One-step boundary growth event $E_i$ requiring
$c_1 \log N \cdot |\partial B_{i-1}(U)| \le |\partial B_i(U)| \le
C \log N \cdot |\partial B_{i-1}(U)|$. -/
def goodStepEvent (d N : ℕ) (c₁ C : ℝ) (i : ℕ) (U : Finset (BoxVertex d N)) :
    Set (LRPConfig d N) :=
  {ω : LRPConfig d N |
    c₁ * Real.log N * ((graphBoundary ω (i - 1) U).card : ℝ) ≤
      ((graphBoundary ω i U).card : ℝ) ∧
    ((graphBoundary ω i U).card : ℝ) ≤
      C * Real.log N * ((graphBoundary ω (i - 1) U).card : ℝ)}

/-- Definitional unfolding of `goodStepEvent`. -/
lemma goodStepEvent_def (d N : ℕ) (c₁ C : ℝ) (i : ℕ) (U : Finset (BoxVertex d N)) :
    goodStepEvent d N c₁ C i U =
      {ω : LRPConfig d N |
        c₁ * Real.log N * ((graphBoundary ω (i - 1) U).card : ℝ) ≤
          ((graphBoundary ω i U).card : ℝ) ∧
        ((graphBoundary ω i U).card : ℝ) ≤
          C * Real.log N * ((graphBoundary ω (i - 1) U).card : ℝ)} := rfl

@[simp, grind =]
lemma mem_goodStepEvent {d N : ℕ} {c₁ C : ℝ} {i : ℕ} {U : Finset (BoxVertex d N)}
    {ω : LRPConfig d N} :
    ω ∈ goodStepEvent d N c₁ C i U ↔
      c₁ * Real.log N * ((graphBoundary ω (i - 1) U).card : ℝ) ≤
        ((graphBoundary ω i U).card : ℝ) ∧
      ((graphBoundary ω i U).card : ℝ) ≤
        C * Real.log N * ((graphBoundary ω (i - 1) U).card : ℝ) := Iff.rfl

/-- Trajectory prefix event $\mathcal{E}_m = \bigcap_{i=1}^m E_i$ requiring one-step boundary
growth bounds at every step $1 \le i \le m$. -/
def goodPrefixEvent (d N : ℕ) (c₁ C : ℝ) (m : ℕ) (U : Finset (BoxVertex d N)) :
    Set (LRPConfig d N) :=
  {ω : LRPConfig d N | ∀ i ∈ Finset.Icc 1 m, ω ∈ goodStepEvent d N c₁ C i U}

/-- Definitional unfolding of `goodPrefixEvent`. -/
lemma goodPrefixEvent_def (d N : ℕ) (c₁ C : ℝ) (m : ℕ) (U : Finset (BoxVertex d N)) :
    goodPrefixEvent d N c₁ C m U =
      {ω : LRPConfig d N | ∀ i ∈ Finset.Icc 1 m, ω ∈ goodStepEvent d N c₁ C i U} := rfl

@[simp, grind =]
lemma mem_goodPrefixEvent {d N : ℕ} {c₁ C : ℝ} {m : ℕ} {U : Finset (BoxVertex d N)}
    {ω : LRPConfig d N} :
    ω ∈ goodPrefixEvent d N c₁ C m U ↔
      ∀ i ∈ Finset.Icc 1 m, ω ∈ goodStepEvent d N c₁ C i U := Iff.rfl

@[simp]
lemma goodPrefixEvent_zero (d N : ℕ) (c₁ C : ℝ) (U : Finset (BoxVertex d N)) :
    goodPrefixEvent d N c₁ C 0 U = Set.univ := by
  ext ω
  simp [goodPrefixEvent_def]

lemma goodPrefixEvent_succ (d N : ℕ) (c₁ C : ℝ) (m : ℕ) (U : Finset (BoxVertex d N)) :
    goodPrefixEvent d N c₁ C (m + 1) U =
      goodPrefixEvent d N c₁ C m U ∩ goodStepEvent d N c₁ C (m + 1) U := by
  ext ω
  simp only [mem_goodPrefixEvent, Set.mem_inter_iff, Finset.mem_Icc]
  constructor
  · intro h
    exact ⟨fun i ⟨hi1, him⟩ ↦ h i ⟨hi1, by omega⟩, h (m + 1) ⟨by omega, le_rfl⟩⟩
  · rintro ⟨hm, hlast⟩ i ⟨hi1, him1⟩
    rcases Nat.lt_or_eq_of_le him1 with hlt | rfl
    · exact hm i ⟨hi1, by omega⟩
    · exact hlast

lemma goodPrefixEvent_mono {d N : ℕ} (c₁ C : ℝ) {j m : ℕ} (hjm : j ≤ m)
    (U : Finset (BoxVertex d N)) :
    goodPrefixEvent d N c₁ C m U ⊆ goodPrefixEvent d N c₁ C j U := fun _ hω i hi ↦
  hω i (Finset.Icc_subset_Icc_right hjm hi)

/-- Deterministic geometric lower bound on $|\partial B_m(U)|$ on `goodPrefixEvent`:
if $0 \le c_1 \log N$ and $\omega \in \mathcal{E}_m$, then
$(c_1 \log N)^m |U| \le |\partial B_m(U)|$. -/
theorem card_graphBoundary_ge_of_mem_goodPrefixEvent {d N : ℕ} {c₁ C : ℝ}
    (hc₁ : 0 ≤ c₁ * Real.log N) {m : ℕ} {U : Finset (BoxVertex d N)} {ω : LRPConfig d N}
    (hω : ω ∈ goodPrefixEvent d N c₁ C m U) :
    (c₁ * Real.log N) ^ m * (U.card : ℝ) ≤ ((graphBoundary ω m U).card : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [goodPrefixEvent_succ] at hω
    have hstep := (mem_goodStepEvent.mp hω.2).1
    simp only [Nat.add_sub_cancel] at hstep
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih hω.1) hc₁).trans hstep

/-- Deterministic geometric upper bound on $|\partial B_m(U)|$ on `goodPrefixEvent`:
if $0 \le C \log N$ and $\omega \in \mathcal{E}_m$, then
$|\partial B_m(U)| \le (C \log N)^m |U|$. -/
theorem card_graphBoundary_le_of_mem_goodPrefixEvent {d N : ℕ} {c₁ C : ℝ}
    (hC : 0 ≤ C * Real.log N) {m : ℕ} {U : Finset (BoxVertex d N)} {ω : LRPConfig d N}
    (hω : ω ∈ goodPrefixEvent d N c₁ C m U) :
    ((graphBoundary ω m U).card : ℝ) ≤ (C * Real.log N) ^ m * (U.card : ℝ) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [goodPrefixEvent_succ] at hω
    have hstep := (mem_goodStepEvent.mp hω.2).2
    simp only [Nat.add_sub_cancel] at hstep
    rw [pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left (ih hω.1) hC)

private lemma sum_range_succ_pow_le {r : ℝ} (hr : 2 ≤ r) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), r ^ j ≤ 2 * r ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk_pow : 0 ≤ r ^ k := pow_nonneg (by linarith) k
    have h2r : 2 * r ^ k ≤ r * r ^ k := mul_le_mul_of_nonneg_right hr hk_pow
    rw [pow_succ']
    linarith

/-- Deterministic expansion upper bound on $|B_m(U)|$ on `goodPrefixEvent`:
if $2 \le C \log N$ and $\omega \in \mathcal{E}_m$, then
$|B_m(U)| \le 2 (C \log N)^m |U|$. -/
theorem card_graphExpansion_le_of_mem_goodPrefixEvent {d N : ℕ} {c₁ C : ℝ}
    (hC : 2 ≤ C * Real.log N) {m : ℕ} {U : Finset (BoxVertex d N)} {ω : LRPConfig d N}
    (hω : ω ∈ goodPrefixEvent d N c₁ C m U) :
    ((graphExpansion ω m U).card : ℝ) ≤ 2 * (C * Real.log N) ^ m * (U.card : ℝ) := by
  have hC_nonneg : 0 ≤ C * Real.log N := by linarith
  rw [card_graphExpansion_eq_sum_card_graphBoundary, Nat.cast_sum]
  calc
    ∑ j ∈ Finset.range (m + 1), ((graphBoundary ω j U).card : ℝ)
      ≤ ∑ j ∈ Finset.range (m + 1), (C * Real.log N) ^ j * (U.card : ℝ) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact card_graphBoundary_le_of_mem_goodPrefixEvent hC_nonneg
          (goodPrefixEvent_mono c₁ C hjm U hω)
    _ = (∑ j ∈ Finset.range (m + 1), (C * Real.log N) ^ j) * (U.card : ℝ) := by
        rw [Finset.sum_mul]
    _ ≤ (2 * (C * Real.log N) ^ m) * (U.card : ℝ) :=
        mul_le_mul_of_nonneg_right (sum_range_succ_pow_le hC m) (Nat.cast_nonneg _)
    _ = 2 * (C * Real.log N) ^ m * (U.card : ℝ) := by ring

private lemma notMem_crossingEdges_of_both_mem_union {d N : ℕ} {s : DisjointState d N}
    {a b : BoxVertex d N} (ha : a ∈ s.explored ∪ s.boundary)
    (hb : b ∈ s.explored ∪ s.boundary) (hab : a ≠ b) :
    (⟨s(a, b), mem_top_edgeSet_iff.mpr hab⟩ : BoxEdge d N) ∉ crossingEdges s := by
  rintro ⟨x, _, y, hy, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Finset.mem_compl.mp hy hb
  · exact Finset.mem_compl.mp hy ha

private lemma graphExpansion_subset_of_ballProcess_eq_of_eq_on_compl_crossingEdges
    {d N : ℕ} {k : ℕ} {U : Finset (BoxVertex d N)} {s : DisjointState d N}
    {ω₁ ω₂ : LRPConfig d N} (hω₁ : ballProcess ω₁ (k + 1) U = s)
    (heq : ∀ e ∉ crossingEdges s, ω₁ e = ω₂ e) :
    ∀ j ≤ k + 1, graphExpansion ω₁ j U ⊆ graphExpansion ω₂ j U := by
  have hunion : s.explored ∪ s.boundary = graphExpansion ω₁ (k + 1) U := by
    rw [← hω₁]; exact explored_union_boundary_ballProcess ω₁ (k + 1) U
  intro j hj y hy
  obtain ⟨u, hu, hdist⟩ := mem_graphExpansion.mp hy
  obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top j) hdist)
  have hw_len : w.length ≤ j := Nat.cast_le.mp (hw ▸ hdist)
  have hwalk : ∀ {a b : BoxVertex d N} (p : (lrpGraph ω₁).Walk a b),
      (lrpGraph ω₁).edist u a + (p.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) →
        (lrpGraph ω₂).edist a b ≤ (p.length : ℕ∞) := by
    intro a b p
    induction p with
    | nil => intro _; simp
    | @cons a c b hadj q ih =>
      intro hlen
      rw [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one] at hlen ⊢
      have hua : (lrpGraph ω₁).edist u a ≤ ((k + 1 : ℕ) : ℕ∞) := le_self_add.trans hlen
      have huc_step : (lrpGraph ω₁).edist u c ≤ (lrpGraph ω₁).edist u a + 1 :=
        SimpleGraph.edist_triangle.trans (by rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj])
      have huc : (lrpGraph ω₁).edist u c ≤ ((k + 1 : ℕ) : ℕ∞) :=
        huc_step.trans ((add_le_add le_rfl le_add_self).trans hlen)
      have ha_mem : a ∈ s.explored ∪ s.boundary :=
        hunion.symm ▸ mem_graphExpansion.mpr ⟨u, hu, hua⟩
      have hc_mem : c ∈ s.explored ∪ s.boundary :=
        hunion.symm ▸ mem_graphExpansion.mpr ⟨u, hu, huc⟩
      have hnot_cross := notMem_crossingEdges_of_both_mem_union ha_mem hc_mem hadj.ne
      have hadj₂ : (lrpGraph ω₂).Adj a c := by
        rcases hadj with ⟨hne, htrue⟩
        exact ⟨hne, (heq _ hnot_cross).symm.trans htrue⟩
      have hq_bound : (lrpGraph ω₁).edist u c + (q.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) :=
        (add_le_add huc_step le_rfl).trans (by rw [add_assoc, add_comm 1]; exact hlen)
      calc
        (lrpGraph ω₂).edist a b ≤ (lrpGraph ω₂).edist a c + (lrpGraph ω₂).edist c b :=
          SimpleGraph.edist_triangle
        _ ≤ 1 + (q.length : ℕ∞) := by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj₂]
          exact add_le_add le_rfl (ih hq_bound)
        _ = (q.length : ℕ∞) + 1 := add_comm _ _
  have hw_le : (lrpGraph ω₁).edist u u + (w.length : ℕ∞) ≤ ((k + 1 : ℕ) : ℕ∞) := by
    rw [SimpleGraph.edist_self, zero_add]
    exact Nat.cast_le.mpr (hw_len.trans hj)
  exact mem_graphExpansion.mpr ⟨u, hu, (hwalk w hw_le).trans (Nat.cast_le.mpr hw_len)⟩

/-- Fresh-edge prefix invariance for $B_j(U)$: if $\mathbf{B}_m(U)(\omega) = s$ and
$\omega, \omega'$ agree outside `crossingEdges s`, then $B_j(U)(\omega) = B_j(U)(\omega')$ for
all $j \le m$. -/
theorem graphExpansion_eq_of_ballProcess_eq_of_eq_on_compl_crossingEdges {d N : ℕ} {m : ℕ}
    {U : Finset (BoxVertex d N)} {s : DisjointState d N} {ω ω' : LRPConfig d N}
    (hω : ballProcess ω m U = s) (heq : ∀ e ∉ crossingEdges s, ω e = ω' e) :
    ∀ j ≤ m, graphExpansion ω j U = graphExpansion ω' j U := by
  cases m with
  | zero =>
    intro j hj
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    simp [graphExpansion_zero]
  | succ k =>
    have hω' : ballProcess ω' (k + 1) U = s :=
      (ballProcess_eq_iff_of_eq_on_compl_crossingEdges (k + 1) U s heq).mp hω
    intro j hj
    exact Finset.Subset.antisymm
      (graphExpansion_subset_of_ballProcess_eq_of_eq_on_compl_crossingEdges hω heq j hj)
      (graphExpansion_subset_of_ballProcess_eq_of_eq_on_compl_crossingEdges
        hω' (fun e he ↦ (heq e he).symm) j hj)

/-- Fresh-edge prefix invariance for $\partial B_j(U)$: if $\mathbf{B}_m(U)(\omega) = s$ and
$\omega, \omega'$ agree outside `crossingEdges s`, then
$\partial B_j(U)(\omega) = \partial B_j(U)(\omega')$ for all $j \le m$. -/
theorem graphBoundary_eq_of_ballProcess_eq_of_eq_on_compl_crossingEdges {d N : ℕ} {m : ℕ}
    {U : Finset (BoxVertex d N)} {s : DisjointState d N} {ω ω' : LRPConfig d N}
    (hω : ballProcess ω m U = s) (heq : ∀ e ∉ crossingEdges s, ω e = ω' e) :
    ∀ j ≤ m, graphBoundary ω j U = graphBoundary ω' j U := by
  intro j hj
  cases j with
  | zero => simp
  | succ i =>
    have h1 := graphExpansion_eq_of_ballProcess_eq_of_eq_on_compl_crossingEdges hω heq (i + 1) hj
    have h0 := graphExpansion_eq_of_ballProcess_eq_of_eq_on_compl_crossingEdges
      hω heq i (Nat.le_of_succ_le hj)
    simp only [graphBoundary_succ_eq_sdiff, h1, h0]

/-- **Fresh-edge locality of `goodPrefixEvent`**: if $\mathbf{B}_m(U)(\omega) = s$ and
$\omega, \omega'$ agree outside `crossingEdges s`, then
$\omega \in \mathcal{E}_m \iff \omega' \in \mathcal{E}_m$. -/
theorem goodPrefixEvent_mem_iff_of_eq_on_compl_crossingEdges {d N : ℕ} (c₁ C : ℝ) {m : ℕ}
    {U : Finset (BoxVertex d N)} {s : DisjointState d N} {ω ω' : LRPConfig d N}
    (hω : ballProcess ω m U = s) (heq : ∀ e ∉ crossingEdges s, ω e = ω' e) :
    ω ∈ goodPrefixEvent d N c₁ C m U ↔ ω' ∈ goodPrefixEvent d N c₁ C m U := by
  have hbd := graphBoundary_eq_of_ballProcess_eq_of_eq_on_compl_crossingEdges hω heq
  simp only [mem_goodPrefixEvent, mem_goodStepEvent]
  refine forall₂_congr fun i hi ↦ ?_
  have hi_le : i ≤ m := (Finset.mem_Icc.mp hi).2
  rw [hbd i hi_le, hbd (i - 1) (Nat.sub_le_of_le_add (hi_le.trans (Nat.le_succ m)))]

private lemma exists_preimage_domRestrict_compl_crossingEdges_goodPrefixEvent {d N : ℕ}
    (c₁ C : ℝ) (m : ℕ) (U : Finset (BoxVertex d N)) (s : DisjointState d N) :
    ∃ A : Set (((crossingEdges s)ᶜ : Set (BoxEdge d N)) → Bool),
      MeasurableSet A ∧
        (goodPrefixEvent d N c₁ C m U ∩ {ω : LRPConfig d N | ballProcess ω m U = s}) =
          (crossingEdges s)ᶜ.domRestrict ⁻¹' A := by
  let liftCompl : (((crossingEdges s)ᶜ : Set (BoxEdge d N)) → Bool) → LRPConfig d N :=
    fun z ↦ (ProbabilityTheory.splitSetMeasurableEquiv (crossingEdges s)ᶜ).symm
      (z, fun _ ↦ false)
  let E : Set (LRPConfig d N) :=
    goodPrefixEvent d N c₁ C m U ∩ {ω : LRPConfig d N | ballProcess ω m U = s}
  let A : Set (((crossingEdges s)ᶜ : Set (BoxEdge d N)) → Bool) := liftCompl ⁻¹' E
  refine ⟨A, (Set.to_countable A).measurableSet, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, A, E]
  have heq : ∀ e ∉ crossingEdges s, ω e = liftCompl ((crossingEdges s)ᶜ.domRestrict ω) e := by
    intro e he
    have he' : e ∈ (crossingEdges s)ᶜ := he
    simp [liftCompl, he']
  constructor
  · rintro ⟨hpref, hball⟩
    have hball' : ballProcess (liftCompl ((crossingEdges s)ᶜ.domRestrict ω)) m U = s :=
      (ballProcess_eq_iff_of_eq_on_compl_crossingEdges m U s heq).mp hball
    have hpref' : liftCompl ((crossingEdges s)ᶜ.domRestrict ω) ∈ goodPrefixEvent d N c₁ C m U :=
      (goodPrefixEvent_mem_iff_of_eq_on_compl_crossingEdges c₁ C hball heq).mp hpref
    exact ⟨hpref', hball'⟩
  · rintro ⟨hpref', hball'⟩
    have hball : ballProcess ω m U = s :=
      (ballProcess_eq_iff_of_eq_on_compl_crossingEdges m U s heq).mpr hball'
    have hpref : ω ∈ goodPrefixEvent d N c₁ C m U :=
      (goodPrefixEvent_mem_iff_of_eq_on_compl_crossingEdges c₁ C hball heq).mpr hpref'
    exact ⟨hpref, hball⟩

private def crossingStepCount {d N : ℕ} (s : DisjointState d N)
    (z : crossingEdges s → Bool) : ℝ :=
  ∑ y ∈ (s.explored ∪ s.boundary)ᶜ.attach,
    if ∃ x ∈ s.boundary.attach,
      z ⟨⟨s(x.1, y.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 y.2⟩,
        mk_mem_crossingEdges x.2 y.2⟩ = true then 1 else 0

private lemma crossingStepCount_domRestrict_eq_of_ballProcess_eq {d N : ℕ} {k : ℕ}
    {U : Finset (BoxVertex d N)} {s : DisjointState d N} {ω : LRPConfig d N}
    (hω : ballProcess ω k U = s) :
    crossingStepCount s ((crossingEdges s).domRestrict ω) =
      ((graphBoundary ω (k + 1) U).card : ℝ) := by
  rw [card_graphBoundary_succ_eq_sum_indicator_of_ballProcess_eq hω,
    crossingStepCount, ← Finset.sum_attach (s.explored ∪ s.boundary)ᶜ]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hiff :
      (∃ x ∈ s.boundary.attach,
        (crossingEdges s).domRestrict ω
          ⟨⟨s(x.1, y.1), mem_edgeSet_top_of_mem_boundary_of_mem_compl x.2 y.2⟩,
            mk_mem_crossingEdges x.2 y.2⟩ = true) ↔
      (∃ x ∈ s.boundary, (lrpGraph ω).Adj x y.1) := by
    constructor
    · rintro ⟨⟨x, hx⟩, _, htrue⟩
      exact ⟨x, hx, ne_of_mem_boundary_of_mem_compl hx y.2, htrue⟩
    · rintro ⟨x, hx, _, htrue⟩
      exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, htrue⟩
  simp only [hiff]

private lemma indep_compl_crossingEdges_crossingEdges {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (s : DisjointState d N) :
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (crossingEdges s)ᶜ.domRestrict MeasurableSpace.pi)
      (MeasurableSpace.comap (crossingEdges s).domRestrict MeasurableSpace.pi)
      (lrpMeasure d N β hβ) := by
  have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
    (ProbabilityTheory.iIndepFun_eval_bernoulliProdMeasure (lrpEdgeProb d N β hβ))
    (fun e ↦ measurable_pi_apply e) (disjoint_compl_left (a := crossingEdges s))
  rwa [TauCeti.Probability.blockSigma_eq_comap_restrict,
    TauCeti.Probability.blockSigma_eq_comap_restrict, ← lrpMeasure_def] at hind

private lemma measureReal_goodPrefixEvent_inter_compl_goodStepEvent_le
    {d N : ℕ} {β : ℝ} (hβ : 0 < β) (c₁ C : ℝ) (k : ℕ) (U : Finset (BoxVertex d N))
    {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ s : DisjointState d N,
      lrpMeasure d N β hβ {ω | ballProcess ω k U = s} ≠ 0 →
      (goodPrefixEvent d N c₁ C k U ∩ {ω | ballProcess ω k U = s}).Nonempty →
      ((lrpMeasure d N β hβ)[|{ω | ballProcess ω k U = s}]).real
        (goodStepEvent d N c₁ C (k + 1) U)ᶜ ≤ r) :
    (lrpMeasure d N β hβ).real
      (goodPrefixEvent d N c₁ C k U ∩ (goodStepEvent d N c₁ C (k + 1) U)ᶜ) ≤ r := by
  set P := lrpMeasure d N β hβ
  set G := goodPrefixEvent d N c₁ C k U
  set H := (goodStepEvent d N c₁ C (k + 1) U)ᶜ
  have hmeas_all : ∀ E : Set (LRPConfig d N), MeasurableSet E :=
    fun E ↦ (Set.to_countable E).measurableSet
  have hpart_G :
      G = ⋃ s ∈ (Finset.univ : Finset (DisjointState d N)),
        (G ∩ {ω : LRPConfig d N | ballProcess ω k U = s}) := by
    ext ω
    simp [Set.mem_inter_iff]
  have hpart_GH :
      G ∩ H = ⋃ s ∈ (Finset.univ : Finset (DisjointState d N)),
        ((G ∩ {ω : LRPConfig d N | ballProcess ω k U = s}) ∩ H) := by
    ext ω
    simp [Set.mem_inter_iff]
  have hdisj_G :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (DisjointState d N)))
        (fun s ↦ G ∩ {ω : LRPConfig d N | ballProcess ω k U = s}) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
    exact hne (h1.symm.trans h2)
  have hdisj_GH :
      Set.PairwiseDisjoint (↑(Finset.univ : Finset (DisjointState d N)))
        (fun s ↦ (G ∩ {ω : LRPConfig d N | ballProcess ω k U = s}) ∩ H) := by
    intro s₁ _ s₂ _ hne
    rw [Function.onFun, Set.disjoint_iff]
    intro ω ⟨⟨⟨_, h1⟩, _⟩, ⟨⟨_, h2⟩, _⟩⟩
    exact hne (h1.symm.trans h2)
  have hsum_G : P.real G =
      ∑ s : DisjointState d N, P.real (G ∩ {ω | ballProcess ω k U = s}) := by
    conv_lhs => rw [hpart_G]
    exact measureReal_biUnion_finset hdisj_G (fun _ _ ↦ hmeas_all _)
  have hsum_GH : P.real (G ∩ H) =
      ∑ s : DisjointState d N, P.real ((G ∩ {ω | ballProcess ω k U = s}) ∩ H) := by
    conv_lhs => rw [hpart_GH]
    exact measureReal_biUnion_finset hdisj_GH (fun _ _ ↦ hmeas_all _)
  have hterm : ∀ s : DisjointState d N,
      P.real ((G ∩ {ω | ballProcess ω k U = s}) ∩ H) ≤
        P.real (G ∩ {ω | ballProcess ω k U = s}) * r := by
    intro s
    set S_s : Set (LRPConfig d N) := {ω | ballProcess ω k U = s}
    by_cases hs : P S_s = 0
    · have hzero : P.real ((G ∩ S_s) ∩ H) = 0 := by
        have hnull : P ((G ∩ S_s) ∩ H) = 0 :=
          measure_mono_null (Set.inter_subset_left.trans Set.inter_subset_right) hs
        rw [measureReal_def, hnull, ENNReal.toReal_zero]
      rw [hzero]
      exact mul_nonneg measureReal_nonneg hr
    · by_cases hne : (G ∩ S_s).Nonempty
      · let B_cross : Set (crossingEdges s → Bool) :=
          {z | c₁ * Real.log N * (s.boundary.card : ℝ) ≤ crossingStepCount s z ∧
            crossingStepCount s z ≤ C * Real.log N * (s.boundary.card : ℝ)}ᶜ
        let B : Set (LRPConfig d N) := (crossingEdges s).domRestrict ⁻¹' B_cross
        have hB_meas_cross : MeasurableSet B_cross := (Set.to_countable _).measurableSet
        have hB_eq_on : ∀ {ω : LRPConfig d N}, ω ∈ S_s → (ω ∈ H ↔ ω ∈ B) := by
          intro ω hω
          have hω_ball : ballProcess ω k U = s := hω
          have hbd_k : graphBoundary ω k U = s.boundary := by rw [← hω_ball, ballProcess_boundary]
          have hcount := crossingStepCount_domRestrict_eq_of_ballProcess_eq hω_ball
          simp only [H, B, B_cross, Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            mem_goodStepEvent, Nat.add_sub_cancel, hbd_k, hcount]
        have hinter1 : (G ∩ S_s) ∩ H = (G ∩ S_s) ∩ B := by
          ext ω
          constructor
          · rintro ⟨⟨hG, hS⟩, hH⟩; exact ⟨⟨hG, hS⟩, (hB_eq_on hS).mp hH⟩
          · rintro ⟨⟨hG, hS⟩, hB⟩; exact ⟨⟨hG, hS⟩, (hB_eq_on hS).mpr hB⟩
        have hinter2 : S_s ∩ H = S_s ∩ B := by
          ext ω
          constructor
          · rintro ⟨hS, hH⟩; exact ⟨hS, (hB_eq_on hS).mp hH⟩
          · rintro ⟨hS, hB⟩; exact ⟨hS, (hB_eq_on hS).mpr hB⟩
        obtain ⟨A, hA_meas, hA_eq⟩ :=
          exists_preimage_domRestrict_compl_crossingEdges_goodPrefixEvent c₁ C k U s
        have hind_GS : ProbabilityTheory.IndepSet (G ∩ S_s) B P :=
          (indep_compl_crossingEdges_crossingEdges hβ s).indepSet_of_measurableSet
            ⟨A, hA_meas, hA_eq.symm⟩ ⟨B_cross, hB_meas_cross, rfl⟩
        have hind_S : ProbabilityTheory.IndepSet S_s B P :=
          indepSet_ballProcess_eq_preimage_domRestrict_crossingEdges hβ k U s hB_meas_cross
        have hPB_eq : P.real B = (P[|S_s]).real H := by
          simp only [measureReal_def]
          rw [ProbabilityTheory.cond_apply (hmeas_all S_s), hinter2,
            hind_S.measure_inter_eq_mul, ← mul_assoc,
            ENNReal.inv_mul_cancel hs (measure_ne_top P S_s), one_mul]
        have hmul_real : P.real ((G ∩ S_s) ∩ B) = P.real (G ∩ S_s) * P.real B := by
          simp only [measureReal_def, hind_GS.measure_inter_eq_mul, ENNReal.toReal_mul]
        rw [hinter1, hmul_real, hPB_eq]
        exact mul_le_mul_of_nonneg_left (hstep s hs hne) measureReal_nonneg
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        have hzero : P.real ((G ∩ S_s) ∩ H) = 0 := by
          rw [hne, Set.empty_inter, measureReal_empty]
        rw [hzero]
        exact mul_nonneg measureReal_nonneg hr
  have hPG_le : P.real G ≤ 1 :=
    (measureReal_mono (Set.subset_univ G)).trans_eq probReal_univ
  calc
    P.real (G ∩ H)
      = ∑ s : DisjointState d N, P.real ((G ∩ {ω | ballProcess ω k U = s}) ∩ H) := hsum_GH
    _ ≤ ∑ s : DisjointState d N, P.real (G ∩ {ω | ballProcess ω k U = s}) * r :=
        Finset.sum_le_sum fun s _ ↦ hterm s
    _ = (∑ s : DisjointState d N, P.real (G ∩ {ω | ballProcess ω k U = s})) * r :=
        (Finset.sum_mul Finset.univ _ r).symm
    _ = P.real G * r := by rw [← hsum_G]
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right hPG_le hr
    _ = r := one_mul r

end TrajectoryPrefix

/-! ### Multi-step exponential concentration -/

section ConcentrationCorollaries

private lemma nat_succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ j ih =>
    rw [pow_succ']
    omega

private lemma sum_range_pow_le_four_thirds {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4) (m : ℕ) :
    ∑ k ∈ Finset.range m, r ^ k ≤ 4 / 3 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ', pow_zero]
    have hsum_nonneg : 0 ≤ ∑ x ∈ Finset.range k, r ^ (x + 1) :=
      Finset.sum_nonneg fun x _ ↦ pow_nonneg hr0 (x + 1)
    have hsplit : ∑ x ∈ Finset.range k, r ^ (x + 1) = r * ∑ x ∈ Finset.range k, r ^ x := by
      simp_rw [pow_succ', Finset.mul_sum]
    rw [hsplit]
    have hprod : r * ∑ x ∈ Finset.range k, r ^ x ≤ (1 / 4 : ℝ) * (4 / 3) :=
      mul_le_mul hr4 ih (Finset.sum_nonneg fun x _ ↦ pow_nonneg hr0 x) (by norm_num)
    linarith

private lemma sum_range_two_mul_pow_succ_le_two_sqrt {r : ℝ} (hr0 : 0 ≤ r) (hr4 : r ≤ 1 / 4)
    (m : ℕ) :
    ∑ k ∈ Finset.range m, 2 * r ^ (k + 1) ≤ 2 * Real.sqrt r := by
  have hgeom : ∑ k ∈ Finset.range m, 2 * r ^ (k + 1) =
      2 * r * ∑ k ∈ Finset.range m, r ^ k := by
    calc
      ∑ k ∈ Finset.range m, 2 * r ^ (k + 1)
        = ∑ k ∈ Finset.range m, (2 * r) * r ^ k :=
            Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
      _ = 2 * r * ∑ k ∈ Finset.range m, r ^ k := (Finset.mul_sum _ _ _).symm
  have h1 : 2 * r * ∑ k ∈ Finset.range m, r ^ k ≤ 2 * r * (4 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_left (sum_range_pow_le_four_thirds hr0 hr4 m) (by linarith)
  have h2 : 2 * r * (4 / 3 : ℝ) ≤ 4 * r := by linarith
  have hsqrt : 2 * r ≤ Real.sqrt r := Real.le_sqrt_of_sq_le (by nlinarith)
  linarith

private lemma measureReal_compl_goodPrefixEvent_le {d N : ℕ} {β : ℝ} (hβ : 0 < β)
    (c₁ C : ℝ) (U : Finset (BoxVertex d N)) (m : ℕ) :
    (lrpMeasure d N β hβ).real (goodPrefixEvent d N c₁ C m U)ᶜ ≤
      ∑ k ∈ Finset.range m,
        (lrpMeasure d N β hβ).real
          (goodPrefixEvent d N c₁ C k U ∩ (goodStepEvent d N c₁ C (k + 1) U)ᶜ) := by
  set P := lrpMeasure d N β hβ
  induction m with
  | zero =>
    rw [goodPrefixEvent_zero, Set.compl_univ, measureReal_empty, Finset.range_zero,
      Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_range_succ, goodPrefixEvent_succ]
    have hsub : (goodPrefixEvent d N c₁ C k U ∩ goodStepEvent d N c₁ C (k + 1) U)ᶜ ⊆
        (goodPrefixEvent d N c₁ C k U)ᶜ ∪
          (goodPrefixEvent d N c₁ C k U ∩ (goodStepEvent d N c₁ C (k + 1) U)ᶜ) := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
      tauto
    have hle := (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_union_le _ _)
    linarith

private lemma two_mul_exp_neg_rpow_le_prefix_step {d N : ℕ} (hN16 : 16 ≤ N) {α α_tilde C : ℝ}
    (hα_tilde : α_tilde = (1 + α) / 2)
    (hC_ge2 : 2 ≤ C * Real.log (N : ℝ))
    (hloglog_gt1 : 1 < Real.log (Real.log (N : ℝ)))
    {K : ℕ} (hK_log : Real.log (2 * ((K : ℝ) + 1)) ≤
      ((1 - α) / 4) * (d : ℝ) * Real.log (N : ℝ))
    (hlogC_le : α * Real.log C / Real.log (Real.log (N : ℝ)) ≤ (1 - α) / 4)
    {m k : ℕ} (hkm : k ≤ m)
    (hm : (m : ℝ) ≤ α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :
    2 * ((K : ℝ) + 1) * (C * Real.log (N : ℝ)) ^ k ≤ (N : ℝ) ^ (α_tilde * (d : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hClog_ge1 : 1 ≤ C * Real.log (N : ℝ) := by linarith
  have hClog_pos : 0 < C * Real.log (N : ℝ) := by linarith
  have hC_pos : 0 < C := pos_of_mul_pos_left hClog_pos hlogN_pos.le
  have hpow_le : (C * Real.log (N : ℝ)) ^ k ≤ (C * Real.log (N : ℝ)) ^ m :=
    pow_le_pow_right₀ hClog_ge1 hkm
  have hprod_le : 2 * ((K : ℝ) + 1) * (C * Real.log (N : ℝ)) ^ k ≤
      2 * ((K : ℝ) + 1) * (C * Real.log (N : ℝ)) ^ m := by
    gcongr
  refine hprod_le.trans ?_
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hN_pos _),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hC_pos.ne' hlogN_pos.ne', Real.log_rpow hN_pos]
  have hClog_log_nonneg : 0 ≤ Real.log C + Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_mul hC_pos.ne' hlogN_pos.ne']
    exact Real.log_nonneg hClog_ge1
  have hm_mul : (m : ℝ) * (Real.log C + Real.log (Real.log (N : ℝ))) ≤
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Real.log C + Real.log (Real.log (N : ℝ))) :=
    mul_le_mul_of_nonneg_right hm hClog_log_nonneg
  have hrew :
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Real.log C + Real.log (Real.log (N : ℝ))) =
      (d : ℝ) * Real.log (N : ℝ) * (α + α * Real.log C / Real.log (Real.log (N : ℝ))) := by
    field_simp [hloglog_pos.ne']
    ring
  have h_err : (d : ℝ) * Real.log (N : ℝ) * (α + α * Real.log C / Real.log (Real.log (N : ℝ))) ≤
      (d : ℝ) * Real.log (N : ℝ) * (α + (1 - α) / 4) := by
    gcongr
  have hsum_eq :
      ((1 - α) / 4) * (d : ℝ) * Real.log (N : ℝ) +
        (d : ℝ) * Real.log (N : ℝ) * (α + (1 - α) / 4) =
      ((1 + α) / 2) * (d : ℝ) * Real.log (N : ℝ) := by
    ring
  rw [hα_tilde]
  linarith

/-- Trajectory prefix concentration bound: there exists $C = C(\beta, d) > 0$ such that for all
$\alpha \in (0, 1)$, there exist $c_1 = c_1(\beta, d, \alpha) > 0$ and
$c_2 = c_2(\beta, d, \alpha) > 0$, and for every $K \in \mathbb{N}$ there exists
$N_* = N_*(\beta, d, \alpha, K) \ge 2$ such that for all $N \ge N_*$, nonempty
$U \subseteq [N]^d$ with $|U| \le K$, and $m \le \alpha d \log N / \log \log N$,
$\mathbb{P}(\mathcal{E}_m) \ge 1 - 2 \exp(-c_2 \log N \cdot |U|)$. -/
theorem concentration_goodPrefixEvent {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 2 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          ∀ m : ℕ, (m : ℝ) ≤ α * (d : ℝ) * Real.log N / Real.log (Real.log N) →
            1 - 2 * Real.exp (-c₂ * Real.log N * (U.card : ℝ)) ≤
              (lrpMeasure d N β hβ).real (goodPrefixEvent d N c₁ C m U) := by
  obtain ⟨C, hC_pos, N₀, hN₀, h_it⟩ := prob_iterate_2_mul hd hβ
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  let α_tilde : ℝ := (1 + α) / 2
  have hα_tilde0 : 0 < α_tilde := by dsimp only [α_tilde]; linarith
  have hα_tilde1 : α_tilde < 1 := by dsimp only [α_tilde]; linarith
  obtain ⟨c₁, hc₁_pos, c₂_tilde, hc₂_tilde_pos, hbound⟩ := h_it α_tilde hα_tilde0 hα_tilde1
  refine ⟨c₁, hc₁_pos, c₂_tilde / 2, by positivity, fun K ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hev_base : ∀ᶠ N : ℕ in atTop, max N₀ 16 ≤ N := eventually_ge_atTop (max N₀ 16)
  have hev_loglog_gt1 : ∀ᶠ N : ℕ in atTop, 1 < Real.log (Real.log (N : ℝ)) :=
    hloglog_atTop.eventually_gt_atTop 1
  have hev_c1 : ∀ᶠ N : ℕ in atTop, 2 ≤ c₁ * Real.log (N : ℝ) :=
    (Tendsto.const_mul_atTop hc₁_pos hlog_atTop).eventually_ge_atTop 2
  have hev_C : ∀ᶠ N : ℕ in atTop, 2 ≤ C * Real.log (N : ℝ) :=
    (Tendsto.const_mul_atTop hC_pos hlog_atTop).eventually_ge_atTop 2
  have hev_c2 : ∀ᶠ N : ℕ in atTop, Real.log 4 ≤ c₂_tilde * Real.log (N : ℝ) :=
    (Tendsto.const_mul_atTop hc₂_tilde_pos hlog_atTop).eventually_ge_atTop (Real.log 4)
  have hev_K : ∀ᶠ N : ℕ in atTop,
      Real.log (2 * ((K : ℝ) + 1)) ≤ ((1 - α) / 4) * (d : ℝ) * Real.log (N : ℝ) := by
    have hcoeff : 0 < ((1 - α) / 4) * (d : ℝ) := by positivity
    simpa only [mul_assoc] using
      (Tendsto.const_mul_atTop hcoeff hlog_atTop).eventually_ge_atTop (Real.log (2 * ((K : ℝ) + 1)))
  have hev_logC : ∀ᶠ N : ℕ in atTop,
      α * Real.log C / Real.log (Real.log (N : ℝ)) ≤ (1 - α) / 4 := by
    have hlim : Tendsto (fun N : ℕ ↦ α * Real.log C / Real.log (Real.log (N : ℝ)))
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hloglog_atTop
    exact hlim.eventually_le_const (by linarith)
  have hev_all : ∀ᶠ N : ℕ in atTop,
      max N₀ 16 ≤ N ∧ 1 < Real.log (Real.log (N : ℝ)) ∧
        2 ≤ c₁ * Real.log (N : ℝ) ∧ 2 ≤ C * Real.log (N : ℝ) ∧
        Real.log 4 ≤ c₂_tilde * Real.log (N : ℝ) ∧
        Real.log (2 * ((K : ℝ) + 1)) ≤ ((1 - α) / 4) * (d : ℝ) * Real.log (N : ℝ) ∧
        α * Real.log C / Real.log (Real.log (N : ℝ)) ≤ (1 - α) / 4 :=
    hev_base.and (hev_loglog_gt1.and (hev_c1.and (hev_C.and
      (hev_c2.and (hev_K.and hev_logC)))))
  obtain ⟨N_star, hN_star⟩ := eventually_atTop.mp hev_all
  have hN_star_16 : 16 ≤ N_star := le_trans (le_max_right N₀ 16) (hN_star N_star le_rfl).1
  refine ⟨N_star, by omega, fun N hN U hU hUK m hm ↦ ?_⟩
  obtain ⟨hN_max, hloglog_gt1, hc1_ge2, hC_ge2, hc2_ge_log4, hK_log, hlogC_le⟩ := hN_star N hN
  have hN0_le : N₀ ≤ N := (le_max_left N₀ 16).trans hN_max
  have hN16 : 16 ≤ N := (le_max_right N₀ 16).trans hN_max
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hc₁_nonneg : 0 ≤ c₁ * Real.log (N : ℝ) := by linarith
  have hC_nonneg : 0 ≤ C * Real.log (N : ℝ) := by linarith
  set P := lrpMeasure d N β hβ
  set r : ℝ := Real.exp (-c₂_tilde * Real.log N * (U.card : ℝ))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le4 : r ≤ 1 / 4 := by
    have hU_ge1 : (1 : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hU
    have hexp_le : Real.log 4 ≤ c₂_tilde * Real.log N * (U.card : ℝ) := by
      calc
        Real.log 4 ≤ c₂_tilde * Real.log N := hc2_ge_log4
        _ = c₂_tilde * Real.log N * 1 := (mul_one _).symm
        _ ≤ c₂_tilde * Real.log N * (U.card : ℝ) :=
            mul_le_mul_of_nonneg_left hU_ge1 (mul_nonneg hc₂_tilde_pos.le hlogN_pos.le)
    have hneg : -c₂_tilde * Real.log N * (U.card : ℝ) ≤ -Real.log 4 := by linarith
    calc
      r ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr hneg
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hstep_bound : ∀ k ∈ Finset.range m,
      P.real (goodPrefixEvent d N c₁ C k U ∩ (goodStepEvent d N c₁ C (k + 1) U)ᶜ) ≤
        2 * r ^ (k + 1) := by
    intro k hk
    have hk_lt : k < m := Finset.mem_range.mp hk
    refine measureReal_goodPrefixEvent_inter_compl_goodStepEvent_le hβ c₁ C k U (by positivity) ?_
    intro s hs hne
    obtain ⟨ω₀, hω₀_pref, hω₀_ball⟩ := hne
    have hB_eq : s.explored ∪ s.boundary = graphExpansion ω₀ k U := by
      rw [← hω₀_ball, explored_union_boundary_ballProcess]
    have hbd_eq : s.boundary = graphBoundary ω₀ k U := by
      rw [← hω₀_ball, ballProcess_boundary]
    have hExp_le : ((s.explored ∪ s.boundary).card : ℝ) ≤
        2 * (C * Real.log (N : ℝ)) ^ k * (U.card : ℝ) := by
      rw [hB_eq]
      exact card_graphExpansion_le_of_mem_goodPrefixEvent hC_ge2 hω₀_pref
    have hUK1 : (U.card : ℝ) ≤ (K : ℝ) + 1 := by
      exact_mod_cast hUK.trans (Nat.le_succ K)
    have hB_le : ((s.explored ∪ s.boundary).card : ℝ) ≤ (N : ℝ) ^ (α_tilde * (d : ℝ)) := by
      have h1 : 2 * (C * Real.log (N : ℝ)) ^ k * (U.card : ℝ) ≤
          2 * ((K : ℝ) + 1) * (C * Real.log (N : ℝ)) ^ k := by
        have hmul : 2 * (U.card : ℝ) ≤ 2 * ((K : ℝ) + 1) := by linarith
        have hpow_nonneg : 0 ≤ (C * Real.log (N : ℝ)) ^ k := pow_nonneg hC_nonneg k
        calc
          2 * (C * Real.log (N : ℝ)) ^ k * (U.card : ℝ)
            = (2 * (U.card : ℝ)) * (C * Real.log (N : ℝ)) ^ k := by ring
          _ ≤ (2 * ((K : ℝ) + 1)) * (C * Real.log (N : ℝ)) ^ k :=
              mul_le_mul_of_nonneg_right hmul hpow_nonneg
          _ = 2 * ((K : ℝ) + 1) * (C * Real.log (N : ℝ)) ^ k := by ring
      have h2 := two_mul_exp_neg_rpow_le_prefix_step hN16 rfl hC_ge2 hloglog_gt1
        hK_log hlogC_le hk_lt.le hm
      exact hExp_le.trans (h1.trans h2)
    set μ := P[|{ω | ballProcess ω k U = s}]
    have _ : IsProbabilityMeasure μ := ProbabilityTheory.cond_isProbabilityMeasure hs
    have hprob_step := hbound N hN0_le k U s hs hB_le
    have hS_meas : MeasurableSet {ω : LRPConfig d N | ballProcess ω k U = s} :=
      (Set.to_countable _).measurableSet
    have hae_step :
        {ω : LRPConfig d N | c₁ * Real.log N * (s.boundary.card : ℝ) ≤
            ((graphBoundary ω (k + 1) U).card : ℝ) ∧
          ((graphBoundary ω (k + 1) U).card : ℝ) ≤
            C * Real.log N * (s.boundary.card : ℝ)} =ᵐ[μ]
        goodStepEvent d N c₁ C (k + 1) U := by
      filter_upwards [ProbabilityTheory.ae_cond_mem hS_meas] with ω hω
      have hbd_k : graphBoundary ω k U = s.boundary := by rw [← hω, ballProcess_boundary]
      simp only [mem_goodStepEvent, Nat.add_sub_cancel, hbd_k]
    rw [measureReal_congr hae_step] at hprob_step
    have hcompl_eq : μ.real (goodStepEvent d N c₁ C (k + 1) U)ᶜ =
        1 - μ.real (goodStepEvent d N c₁ C (k + 1) U) := by
      have hadd := measureReal_add_measureReal_compl
        (s := goodStepEvent d N c₁ C (k + 1) U)
        (Set.to_countable _).measurableSet (μ := μ)
      rw [probReal_univ] at hadd
      linarith
    have hcompl_le : μ.real (goodStepEvent d N c₁ C (k + 1) U)ᶜ ≤
        2 * Real.exp (-c₂_tilde * Real.log N * (s.boundary.card : ℝ)) := by
      linarith
    have hs_ge_pow : (c₁ * Real.log N) ^ k * (U.card : ℝ) ≤ (s.boundary.card : ℝ) := by
      rw [hbd_eq]
      exact card_graphBoundary_ge_of_mem_goodPrefixEvent hc₁_nonneg hω₀_pref
    have hk_le_pow : ((k + 1 : ℕ) : ℝ) ≤ (c₁ * Real.log N) ^ k := by
      have h1 : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast nat_succ_le_two_pow k
      have h2 : (2 : ℝ) ^ k ≤ (c₁ * Real.log N) ^ k := pow_le_pow_left₀ (by norm_num) hc1_ge2 k
      exact h1.trans h2
    have hs_ge_mul : ((k + 1 : ℕ) : ℝ) * (U.card : ℝ) ≤ (s.boundary.card : ℝ) :=
      (mul_le_mul_of_nonneg_right hk_le_pow (Nat.cast_nonneg _)).trans hs_ge_pow
    have hexp_bound : Real.exp (-c₂_tilde * Real.log N * (s.boundary.card : ℝ)) ≤
        r ^ (k + 1) := by
      have hr_pow : r ^ (k + 1) =
          Real.exp (((k + 1 : ℕ) : ℝ) * (-c₂_tilde * Real.log N * (U.card : ℝ))) := by
        simp only [r, ← Real.exp_nat_mul]
      rw [hr_pow]
      apply Real.exp_le_exp.mpr
      have hcoeff : 0 ≤ c₂_tilde * Real.log N := mul_nonneg hc₂_tilde_pos.le hlogN_pos.le
      nlinarith
    exact hcompl_le.trans (mul_le_mul_of_nonneg_left hexp_bound (by norm_num))
  have hcompl_pref : P.real (goodPrefixEvent d N c₁ C m U)ᶜ ≤
      2 * Real.exp (-(c₂_tilde / 2) * Real.log N * (U.card : ℝ)) := by
    have h1 := measureReal_compl_goodPrefixEvent_le hβ c₁ C U m
    have h2 : ∑ k ∈ Finset.range m,
          P.real (goodPrefixEvent d N c₁ C k U ∩ (goodStepEvent d N c₁ C (k + 1) U)ᶜ) ≤
        ∑ k ∈ Finset.range m, 2 * r ^ (k + 1) :=
      Finset.sum_le_sum hstep_bound
    have h3 := sum_range_two_mul_pow_succ_le_two_sqrt hr_pos.le hr_le4 m
    have hsqrt_eq : Real.sqrt r = Real.exp (-(c₂_tilde / 2) * Real.log N * (U.card : ℝ)) := by
      symm
      rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add]
      congr 2
      ring
    linarith
  have hadd := measureReal_add_measureReal_compl
    (s := goodPrefixEvent d N c₁ C m U) (Set.to_countable _).measurableSet (μ := P)
  rw [probReal_univ] at hadd
  linarith

/-- Multiplicative multi-step concentration bound: there exists $C = C(\beta, d) > 0$ such that
for all $\alpha \in (0, 1)$, there exist $c_1 = c_1(\beta, d, \alpha) > 0$ and
$c_2 = c_2(\beta, d, \alpha) > 0$, and for every $K \in \mathbb{N}$ there exists
$N_* = N_*(\beta, d, \alpha, K) \ge 2$ such that for all $N \ge N_*$, nonempty
$U \subseteq [N]^d$ with $|U| \le K$, and $m \le \alpha d \log N / \log \log N$,
$\mathbb{P}((c_1 \log N)^m |U| \le |\partial B_m(U)| \le (C \log N)^m |U|) \ge
1 - 2 \exp(-c_2 \log N \cdot |U|)$. -/
theorem concentration_mul {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 2 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          ∀ m : ℕ, (m : ℝ) ≤ α * (d : ℝ) * Real.log N / Real.log (Real.log N) →
            1 - 2 * Real.exp (-c₂ * Real.log N * (U.card : ℝ)) ≤
              (lrpMeasure d N β hβ).real
                {ω | (c₁ * Real.log N) ^ m * (U.card : ℝ) ≤ ((graphBoundary ω m U).card : ℝ) ∧
                  ((graphBoundary ω m U).card : ℝ) ≤ (C * Real.log N) ^ m * (U.card : ℝ)} := by
  obtain ⟨C, hC_pos, hconc⟩ := concentration_goodPrefixEvent hd hβ
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hK⟩ := hconc α hα0 hα1
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun K ↦ ?_⟩
  obtain ⟨N_star, hN_star, hbound⟩ := hK K
  refine ⟨N_star, hN_star, fun N hN U hU hUK m hm ↦ ?_⟩
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hc₁_nonneg : 0 ≤ c₁ * Real.log (N : ℝ) := mul_nonneg hc₁_pos.le hlogN_nonneg
  have hC_nonneg : 0 ≤ C * Real.log (N : ℝ) := mul_nonneg hC_pos.le hlogN_nonneg
  have hsub : goodPrefixEvent d N c₁ C m U ⊆
      {ω : LRPConfig d N | (c₁ * Real.log N) ^ m * (U.card : ℝ) ≤
          ((graphBoundary ω m U).card : ℝ) ∧
        ((graphBoundary ω m U).card : ℝ) ≤ (C * Real.log N) ^ m * (U.card : ℝ)} :=
    fun _ hω ↦ ⟨card_graphBoundary_ge_of_mem_goodPrefixEvent hc₁_nonneg hω,
      card_graphBoundary_le_of_mem_goodPrefixEvent hC_nonneg hω⟩
  exact (hbound N hN U hU hUK m hm).trans (measureReal_mono hsub)

/-- Ratio multi-step concentration bound: under the same quantifiers as `concentration_mul`,
$\mathbb{P}((c_1 \log N)^m \le |\partial B_m(U)| / |U| \le (C \log N)^m) \ge
1 - 2 \exp(-c_2 \log N \cdot |U|)$. -/
theorem concentration {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 2 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          ∀ m : ℕ, (m : ℝ) ≤ α * (d : ℝ) * Real.log N / Real.log (Real.log N) →
            1 - 2 * Real.exp (-c₂ * Real.log N * (U.card : ℝ)) ≤
              (lrpMeasure d N β hβ).real
                {ω | (c₁ * Real.log N) ^ m ≤ ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ∧
                  ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ≤ (C * Real.log N) ^ m} := by
  obtain ⟨C, hC_pos, hconc⟩ := concentration_mul hd hβ
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hK⟩ := hconc α hα0 hα1
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun K ↦ ?_⟩
  obtain ⟨N_star, hN_star, hbound⟩ := hK K
  refine ⟨N_star, hN_star, fun N hN U hU hUK m hm ↦ ?_⟩
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hU)
  have hset :
      {ω : LRPConfig d N | (c₁ * Real.log N) ^ m ≤
          ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ∧
        ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ≤ (C * Real.log N) ^ m} =
      {ω : LRPConfig d N | (c₁ * Real.log N) ^ m * (U.card : ℝ) ≤
          ((graphBoundary ω m U).card : ℝ) ∧
        ((graphBoundary ω m U).card : ℝ) ≤ (C * Real.log N) ^ m * (U.card : ℝ)} := by
    ext ω
    simp only [le_div_iff₀ hU_pos, div_le_iff₀ hU_pos]
  rw [hset]
  exact hbound N hN U hU hUK m hm

end ConcentrationCorollaries

/-! ### Explicit stretched-power concentration -/

section Concentration2

private lemma rpow_lower_le_mul_log_pow {d N : ℕ} (hd : 1 ≤ d) (hN : 16 ≤ N) {α c₁ c₁₀ : ℝ}
    (hα0 : 0 < α) (hloglog_gt1 : 1 < Real.log (Real.log (N : ℝ)))
    (hc₁₀_ge1 : 1 ≤ c₁₀ * Real.log (N : ℝ))
    (herr : Real.log (Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) +
        Real.log c₁₀ * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤
      α * (d : ℝ) * (c₁ + Real.log c₁₀)) :
    let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))
    (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ)))) ≤
      (c₁₀ * Real.log (N : ℝ)) ^ m := by
  intro m
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hc₁₀_pos : 0 < c₁₀ := pos_of_mul_pos_left (by linarith) hlogN_pos.le
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hN_pos _) (pow_pos (by linarith) m),
    Real.log_rpow hN_pos, Real.log_pow, Real.log_mul hc₁₀_pos.ne' hlogN_pos.ne']
  have hlog_nonneg : 0 ≤ Real.log c₁₀ + Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_mul hc₁₀_pos.ne' hlogN_pos.ne']
    exact Real.log_nonneg hc₁₀_ge1
  have hm_gt : α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) - 1 ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)))
    change α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) < (m : ℝ) + 1 at hlt
    linarith
  have hmul_ge :
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) - 1) *
        (Real.log c₁₀ + Real.log (Real.log (N : ℝ))) ≤
      (m : ℝ) * (Real.log c₁₀ + Real.log (Real.log (N : ℝ))) :=
    mul_le_mul_of_nonneg_right hm_gt hlog_nonneg
  have hratio_pos : 0 < Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
    div_pos hlogN_pos hloglog_pos
  have herr_mul := mul_le_mul_of_nonneg_right herr hratio_pos.le
  have hlhs_eq :
      (Real.log (Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) +
        Real.log c₁₀ * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ))) *
          (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) =
      Real.log (Real.log (N : ℝ)) + Real.log c₁₀ := by
    field_simp [hlogN_pos.ne', hloglog_pos.ne']
  have hrhs_eq :
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) - 1) *
        (Real.log c₁₀ + Real.log (Real.log (N : ℝ))) =
      α * (d : ℝ) * Real.log (N : ℝ) +
        α * (d : ℝ) * Real.log c₁₀ * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) -
        (Real.log (Real.log (N : ℝ)) + Real.log c₁₀) := by
    field_simp [hloglog_pos.ne']
    ring
  have htarget_eq :
      α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) =
      α * (d : ℝ) * Real.log (N : ℝ) -
        α * (d : ℝ) * c₁ * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    field_simp [hloglog_pos.ne']
  have hdist_eq :
      α * (d : ℝ) * (c₁ + Real.log c₁₀) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) =
      α * (d : ℝ) * c₁ * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) +
        α * (d : ℝ) * Real.log c₁₀ * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    ring
  rw [hlhs_eq, hdist_eq] at herr_mul
  linarith

private lemma two_mul_log_pow_le_rpow_upper {d N : ℕ} (hN : 16 ≤ N) {α C C₀ : ℝ}
    (hα0 : 0 < α) (hloglog_gt1 : 1 < Real.log (Real.log (N : ℝ)))
    (hC₀_ge1 : 1 ≤ C₀ * Real.log (N : ℝ)) (hC_ge : Real.log C₀ + 1 ≤ C)
    (hlog2_le : Real.log 2 ≤ α * (d : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))))
    {m : ℕ} (hm : (m : ℝ) ≤ α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :
    2 * (C₀ * Real.log (N : ℝ)) ^ m ≤
      (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ)))) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hC₀_pos : 0 < C₀ := pos_of_mul_pos_left (by linarith) hlogN_pos.le
  rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hN_pos _),
    Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow,
    Real.log_mul hC₀_pos.ne' hlogN_pos.ne', Real.log_rpow hN_pos]
  have hlog_nonneg : 0 ≤ Real.log C₀ + Real.log (Real.log (N : ℝ)) := by
    rw [← Real.log_mul hC₀_pos.ne' hlogN_pos.ne']
    exact Real.log_nonneg hC₀_ge1
  have hm_mul : (m : ℝ) * (Real.log C₀ + Real.log (Real.log (N : ℝ))) ≤
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Real.log C₀ + Real.log (Real.log (N : ℝ))) :=
    mul_le_mul_of_nonneg_right hm hlog_nonneg
  have hrhs_eq :
      (α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) *
        (Real.log C₀ + Real.log (Real.log (N : ℝ))) =
      α * (d : ℝ) * Real.log (N : ℝ) +
        α * (d : ℝ) * Real.log C₀ * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    field_simp [hloglog_pos.ne']
    ring
  have htarget_eq :
      α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ))) * Real.log (N : ℝ) =
      α * (d : ℝ) * Real.log (N : ℝ) +
        α * (d : ℝ) * C * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    field_simp [hloglog_pos.ne']
  have hC_step :
      α * (d : ℝ) * (Real.log C₀ + 1) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) ≤
      α * (d : ℝ) * C * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) := by
    have hcoeff : 0 ≤ α * (d : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
      mul_nonneg (mul_nonneg hα0.le (Nat.cast_nonneg d)) (div_pos hlogN_pos hloglog_pos).le
    nlinarith
  linarith

private lemma concentration_2_goodPrefix_aux {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 3 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
          1 - 2 * (N : ℝ) ^ (-c₂ * (U.card : ℝ)) ≤
            (lrpMeasure d N β hβ).real
              {ω | (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log N))) * (U.card : ℝ) ≤
                  ((graphBoundary ω m U).card : ℝ) ∧
                ((graphBoundary ω m U).card : ℝ) ≤
                  (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N))) * (U.card : ℝ) ∧
                ((graphExpansion ω m U).card : ℝ) ≤
                  (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N))) * (U.card : ℝ)} := by
  obtain ⟨C₀, hC₀_pos, hconc⟩ := concentration_goodPrefixEvent hd hβ
  let C : ℝ := max (Real.log C₀) 0 + 1
  have hC_pos : 0 < C := by positivity
  have hC_ge : Real.log C₀ + 1 ≤ C := by
    dsimp only [C]
    linarith [le_max_left (Real.log C₀) 0]
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₁₀, hc₁₀_pos, c₂, hc₂_pos, hK⟩ := hconc α hα0 hα1
  let c₁ : ℝ := max (-Real.log c₁₀) 0 + 1
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁_sum : 1 ≤ c₁ + Real.log c₁₀ := by
    dsimp only [c₁]
    linarith [le_max_left (-Real.log c₁₀) 0]
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun K ↦ ?_⟩
  obtain ⟨N₁, _, hbound⟩ := hK K
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_atTop : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_atTop
  have hev_base : ∀ᶠ N : ℕ in atTop, max N₁ 16 ≤ N := eventually_ge_atTop (max N₁ 16)
  have hev_loglog : ∀ᶠ N : ℕ in atTop, 1 < Real.log (Real.log (N : ℝ)) :=
    hloglog_atTop.eventually_gt_atTop 1
  have hev_c10 : ∀ᶠ N : ℕ in atTop, 1 ≤ c₁₀ * Real.log (N : ℝ) :=
    (Tendsto.const_mul_atTop hc₁₀_pos hlog_atTop).eventually_ge_atTop 1
  have hev_C0 : ∀ᶠ N : ℕ in atTop, 2 ≤ C₀ * Real.log (N : ℝ) :=
    (Tendsto.const_mul_atTop hC₀_pos hlog_atTop).eventually_ge_atTop 2
  have hev_err : ∀ᶠ N : ℕ in atTop,
      Real.log (Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) +
          Real.log c₁₀ * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤
        α * (d : ℝ) * (c₁ + Real.log c₁₀) := by
    have hlim :
        Tendsto (fun N : ℕ ↦
          Real.log (Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) +
            Real.log c₁₀ * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)))
          atTop (nhds 0) := by
      simpa using tendsto_sq_log_log_div_log_zero.add
        (tendsto_const_nhds.mul tendsto_log_log_div_log_zero)
    have hpos : 0 < α * (d : ℝ) * (c₁ + Real.log c₁₀) := by positivity
    exact hlim.eventually_le_const hpos
  have hev_log2 : ∀ᶠ N : ℕ in atTop,
      Real.log 2 ≤ α * (d : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
    (Tendsto.const_mul_atTop (mul_pos hα0 hd_pos) tendsto_log_div_log_log_atTop).eventually_ge_atTop
      (Real.log 2)
  have hev_all : ∀ᶠ N : ℕ in atTop,
      max N₁ 16 ≤ N ∧ 1 < Real.log (Real.log (N : ℝ)) ∧
        1 ≤ c₁₀ * Real.log (N : ℝ) ∧ 2 ≤ C₀ * Real.log (N : ℝ) ∧
        Real.log (Real.log (N : ℝ)) ^ 2 / Real.log (N : ℝ) +
            Real.log c₁₀ * (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ≤
          α * (d : ℝ) * (c₁ + Real.log c₁₀) ∧
        Real.log 2 ≤ α * (d : ℝ) * (Real.log (N : ℝ) / Real.log (Real.log (N : ℝ))) :=
    hev_base.and (hev_loglog.and (hev_c10.and (hev_C0.and (hev_err.and hev_log2))))
  obtain ⟨N_star, hN_star⟩ := eventually_atTop.mp hev_all
  have hN_star16 : 16 ≤ N_star := le_trans (le_max_right N₁ 16) (hN_star N_star le_rfl).1
  refine ⟨N_star, by omega, fun N hN U hU hUK ↦ ?_⟩
  intro m
  obtain ⟨hN_max, hloglog_gt1, hc10_ge1, hC0_ge2, herr, hlog2_le⟩ := hN_star N hN
  have hN1_le : N₁ ≤ N := (le_max_left N₁ 16).trans hN_max
  have hN16 : 16 ≤ N := (le_max_right N₁ 16).trans hN_max
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hloglog_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hm_nonneg : 0 ≤ α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg hα0.le hd_pos.le) hlogN_pos.le) hloglog_pos.le
  have hm_le : (m : ℝ) ≤ α * (d : ℝ) * Real.log (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
    Nat.floor_le hm_nonneg
  have hrpow_exp : Real.exp (-c₂ * Real.log (N : ℝ) * (U.card : ℝ)) =
      (N : ℝ) ^ (-c₂ * (U.card : ℝ)) := by
    rw [Real.rpow_def_of_pos hN_pos]
    congr 1
    ring
  have hpref := hbound N hN1_le U hU hUK m hm_le
  rw [hrpow_exp] at hpref
  have hpow_lo := rpow_lower_le_mul_log_pow hd hN16 hα0 hloglog_gt1 hc10_ge1 herr
  have hpow_hi := two_mul_log_pow_le_rpow_upper hN16 hα0 hloglog_gt1
    (by linarith : 1 ≤ C₀ * Real.log (N : ℝ)) hC_ge hlog2_le hm_le
  have hsub : goodPrefixEvent d N c₁₀ C₀ m U ⊆
      {ω | (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log (N : ℝ)))) * (U.card : ℝ) ≤
          ((graphBoundary ω m U).card : ℝ) ∧
        ((graphBoundary ω m U).card : ℝ) ≤
          (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ)))) * (U.card : ℝ) ∧
        ((graphExpansion ω m U).card : ℝ) ≤
          (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log (N : ℝ)))) * (U.card : ℝ)} := by
    intro ω hω
    have hbd_lo := card_graphBoundary_ge_of_mem_goodPrefixEvent (by linarith) hω
    have hbd_hi := card_graphBoundary_le_of_mem_goodPrefixEvent (by linarith) hω
    have hexp_hi := card_graphExpansion_le_of_mem_goodPrefixEvent hC0_ge2 hω
    have hpow_hi_one : (C₀ * Real.log (N : ℝ)) ^ m ≤ 2 * (C₀ * Real.log (N : ℝ)) ^ m := by
      have hp : 0 ≤ (C₀ * Real.log (N : ℝ)) ^ m := pow_nonneg (by linarith) m
      linarith
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hpow_lo (Nat.cast_nonneg _)).trans hbd_lo
    · exact hbd_hi.trans
        (mul_le_mul_of_nonneg_right (hpow_hi_one.trans hpow_hi) (Nat.cast_nonneg _))
    · have hexp_hi' : ((graphExpansion ω m U).card : ℝ) ≤
          (2 * (C₀ * Real.log (N : ℝ)) ^ m) * (U.card : ℝ) := by
        simpa [mul_assoc] using hexp_hi
      exact hexp_hi'.trans (mul_le_mul_of_nonneg_right hpow_hi (Nat.cast_nonneg _))
  exact hpref.trans (measureReal_mono hsub)

/-- Multiplicative stretched-power multi-step concentration bound: there exists
$C = C(\beta, d) > 0$ such that for all $\alpha \in (0, 1)$, there exist
$c_1 = c_1(\beta, d, \alpha) > 0$ and $c_2 = c_2(\beta, d, \alpha) > 0$, and for every
$K \in \mathbb{N}$ there exists $N_* = N_*(\beta, d, \alpha, K) \ge 3$ such that for all $N \ge N_*$
and nonempty $U \subseteq [N]^d$ with $|U| \le K$, at
$m = \lfloor \alpha d \log N / \log \log N \rfloor$,
$\mathbb{P}(N^{\alpha d (1 - c_1 / \log \log N)} |U| \le |\partial B_m(U)| \le
N^{\alpha d (1 + C / \log \log N)} |U|) \ge 1 - 2 N^{-c_2 |U|}$. -/
theorem concentration_2_mul {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 3 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
          1 - 2 * (N : ℝ) ^ (-c₂ * (U.card : ℝ)) ≤
            (lrpMeasure d N β hβ).real
              {ω | (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log N))) * (U.card : ℝ) ≤
                  ((graphBoundary ω m U).card : ℝ) ∧
                ((graphBoundary ω m U).card : ℝ) ≤
                  (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N))) * (U.card : ℝ)} := by
  obtain ⟨C, hC_pos, haux⟩ := concentration_2_goodPrefix_aux hd hβ
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hK⟩ := haux α hα0 hα1
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun K ↦ ?_⟩
  obtain ⟨N_star, hN_star, hbound⟩ := hK K
  refine ⟨N_star, hN_star, fun N hN U hU hUK ↦ ?_⟩
  exact (hbound N hN U hU hUK).trans (measureReal_mono fun _ ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩)

/-- Ratio stretched-power multi-step concentration bound: under the same quantifiers as
`concentration_2_mul`, at $m = \lfloor \alpha d \log N / \log \log N \rfloor$,
$\mathbb{P}(N^{\alpha d (1 - c_1 / \log \log N)} \le |\partial B_m(U)| / |U| \le
N^{\alpha d (1 + C / \log \log N)}) \ge 1 - 2 N^{-c_2 |U|}$. -/
theorem concentration_2 {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 3 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
          1 - 2 * (N : ℝ) ^ (-c₂ * (U.card : ℝ)) ≤
            (lrpMeasure d N β hβ).real
              {ω | (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log N))) ≤
                  ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ∧
                ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ≤
                  (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N)))} := by
  obtain ⟨C, hC_pos, hconc⟩ := concentration_2_mul hd hβ
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hK⟩ := hconc α hα0 hα1
  refine ⟨c₁, hc₁_pos, c₂, hc₂_pos, fun K ↦ ?_⟩
  obtain ⟨N_star, hN_star, hbound⟩ := hK K
  refine ⟨N_star, hN_star, fun N hN U hU hUK ↦ ?_⟩
  intro m
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hU)
  have hset :
      {ω : LRPConfig d N |
          (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log N))) ≤
            ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ∧
          ((graphBoundary ω m U).card : ℝ) / (U.card : ℝ) ≤
            (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N)))} =
      {ω : LRPConfig d N |
          (N : ℝ) ^ (α * (d : ℝ) * (1 - c₁ / Real.log (Real.log N))) * (U.card : ℝ) ≤
            ((graphBoundary ω m U).card : ℝ) ∧
          ((graphBoundary ω m U).card : ℝ) ≤
            (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N))) * (U.card : ℝ)} := by
    ext ω
    simp only [le_div_iff₀ hU_pos, div_le_iff₀ hU_pos]
  rw [hset]
  exact hbound N hN U hU hUK

/-- Companion stretched-power expansion upper bound: under the same quantifiers, at
$m = \lfloor \alpha d \log N / \log \log N \rfloor$,
$\mathbb{P}(|B_m(U)| \le N^{\alpha d (1 + C / \log \log N)} |U|) \ge 1 - 2 N^{-c_2 |U|}$. -/
theorem concentration_2_expansion_upper {d : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    ∃ C > 0, ∀ α : ℝ, 0 < α → α < 1 → ∃ c₂ > 0,
      ∀ K : ℕ, ∃ N_star : ℕ, 3 ≤ N_star ∧
        ∀ N ≥ N_star, ∀ (U : Finset (BoxVertex d N)), U.Nonempty → U.card ≤ K →
          let m : ℕ := Nat.floor (α * (d : ℝ) * Real.log N / Real.log (Real.log N))
          1 - 2 * (N : ℝ) ^ (-c₂ * (U.card : ℝ)) ≤
            (lrpMeasure d N β hβ).real
              {ω | ((graphExpansion ω m U).card : ℝ) ≤
                (N : ℝ) ^ (α * (d : ℝ) * (1 + C / Real.log (Real.log N))) * (U.card : ℝ)} := by
  obtain ⟨C, hC_pos, haux⟩ := concentration_2_goodPrefix_aux hd hβ
  refine ⟨C, hC_pos, fun α hα0 hα1 ↦ ?_⟩
  obtain ⟨_, _, c₂, hc₂_pos, hK⟩ := haux α hα0 hα1
  refine ⟨c₂, hc₂_pos, fun K ↦ ?_⟩
  obtain ⟨N_star, hN_star, hbound⟩ := hK K
  refine ⟨N_star, hN_star, fun N hN U hU hUK ↦ ?_⟩
  exact (hbound N hN U hU hUK).trans (measureReal_mono fun _ ⟨_, _, h3⟩ ↦ h3)

end Concentration2

end Papers.arxiv_2211_16500
