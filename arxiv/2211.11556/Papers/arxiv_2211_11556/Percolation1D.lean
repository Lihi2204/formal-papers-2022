module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.GraphPercolation
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Analysis.SpecificLimits.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# One-Dimensional Site Percolation, Cluster-Size Concentration, and Binomial Bounds

This module formalizes under standard Lean axioms the analytic one-dimensional site percolation
results and binomial Cauchy–Schwarz bounds from Appendix A and Appendix E of
Vandenbroucque–Rodríguez Chiacchio–Munro (`arXiv:2211.11556v1`):

1. **Percolation threshold on $\mathbb{Z}^1$**: For every $p \in [0, 1)$ and site
   $x \in \mathbb{Z}^1$, `(SimpleGraph.intLatticeGraph 1).siteTheta p x` vanishes, whence the
   site critical probability `(SimpleGraph.intLatticeGraph 1).siteCritProb x` equals $1$.
2. **Cluster-size distribution, mean, tail concentration, and graph bridge**: The occupied-site
   1D cluster-size probability mass function `clusterSizePMF1D p s` ($s (1 - p)^2 p^{s-1}$ for
   $s \ge 1$ and $0$ at $s = 0$), its total mass $1$, mean $(1 + p)/(1 - p)$ ($3$ at $p = 1/2$),
   exact finite partial sums and exponential tail formulas, and the exact probability identity
   relating `clusterSizePMF1D` to finite cluster cardinalities of
   `(SimpleGraph.intLatticeGraph 1).siteCluster` under `siteMeasure p`.
3. **Binomial Cauchy–Schwarz bounds**: The second-moment identity
   $\sum_{i=0}^c \binom{c}{i} (c - 2i)^2 = c 2^c$, the Cauchy–Schwarz absolute-deviation bound
   $\sum_{i=0}^c \binom{c}{i} |c - 2i| \le 2^c \sqrt{c}$, and the resulting lower and upper
   bounds on $\frac{3}{2^c} \sum_{i=0}^c \binom{c}{i} \min(i, c - i)$.

## Main declarations

- `Papers.«arxiv-2211.11556».intLatticeGraph_one_siteTheta_eq_zero_of_lt_one`,
  `Papers.«arxiv-2211.11556».intLatticeGraph_one_siteCritProb`: subcritical vanishing of
  $\theta(p)$ for $p < 1$ and $p_c^{\mathrm{site}}(\mathbb{Z}^1) = 1$.
- `Papers.«arxiv-2211.11556».clusterSizePMF1D`,
  `Papers.«arxiv-2211.11556».tsum_clusterSizePMF1D_eq_one`,
  `Papers.«arxiv-2211.11556».tsum_mul_clusterSizePMF1D`,
  `Papers.«arxiv-2211.11556».one_sub_sum_range_clusterSizePMF1D`,
  `Papers.«arxiv-2211.11556».clusterSize_tail_formula`,
  `Papers.«arxiv-2211.11556».tsum_tail_clusterSizePMF1D_half`,
  `Papers.«arxiv-2211.11556».tsum_clusterSizePMF1D_abs_sub_ge`,
  `Papers.«arxiv-2211.11556».intLatticeGraph_one_siteMeasure_real_encard_siteCluster`:
  1D cluster-size distribution, mean, exact tail concentration, and site-cluster bridge.
- `Papers.«arxiv-2211.11556».sum_choose_mul_sub_sq`,
  `Papers.«arxiv-2211.11556».sum_choose_mul_abs_sub_le`,
  `Papers.«arxiv-2211.11556».three_div_two_pow_sum_choose_min_bounds`:
  binomial variance identity, Cauchy–Schwarz bound, and expected-flip bounds.

## Source correspondence

- `tail/appendix.tex` (`\label{appendix:percolation_theory}`,
  `\label{appendix:1d_graph}`), `arXiv:2211.11556v1`:
  - Site percolation threshold $p_c(\mathbb{Z}^1) = 1$:
    `intLatticeGraph_one_siteTheta_eq_zero_of_lt_one`, `intLatticeGraph_one_siteCritProb`.
  - Cluster-size PMF, mean, and concentration (`\label{equation:cluster_size_concentration}`):
    `clusterSizePMF1D`, `clusterSizePMF1D_nonneg`, `summable_clusterSizePMF1D`,
    `tsum_clusterSizePMF1D_eq_one`, `summable_mul_clusterSizePMF1D`, `tsum_mul_clusterSizePMF1D`,
    `tsum_mul_clusterSizePMF1D_half`, `one_sub_sum_range_clusterSizePMF1D`,
    `clusterSize_tail_formula`, `tsum_tail_clusterSizePMF1D_half`, `tsum_clusterSizePMF1D_tail`,
    `tsum_clusterSizePMF1D_abs_sub_ge`,
    `intLatticeGraph_one_siteMeasure_real_encard_siteCluster`,
    `intLatticeGraph_one_siteMeasure_real_encard_siteCluster_div`.
  - Binomial Cauchy–Schwarz bounds (`\label{equation:cauchy_schwartz}`,
    `\label{equation:binomial_i_squared}`) and `generalized_houdayer_move.tex`
    (`\label{example:1d_graph}`): `sum_choose_mul_sub_sq`, `sum_choose_mul_abs_sub_le`,
    `three_div_two_pow_sum_choose_min_bounds`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_11556

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal Topology

/-! ### 1D Lattice Walk Geometry and Percolation Threshold -/

section PercolationThreshold1D

private def pt1D (k : ℤ) : Fin 1 → ℤ := fun _ ↦ k

private lemma pt1D_apply_zero (k : ℤ) : pt1D k 0 = k := rfl

private lemma pt1D_injective : Function.Injective pt1D := fun _ _ h ↦ congr_fun h 0

private lemma pt1D_apply_eq (y : Fin 1 → ℤ) : pt1D (y 0) = y :=
  funext fun i ↦ congrArg y (Fin.eq_zero i).symm

private lemma intLatticeGraph_one_adj_iff (u v : Fin 1 → ℤ) :
    (intLatticeGraph 1).Adj u v ↔ |u 0 - v 0| = 1 := by
  rw [intLatticeGraph_adj, Fin.sum_univ_one]

private lemma exists_mem_support_apply_zero_eq_of_walk :
    ∀ {u v : Fin 1 → ℤ} (w : (intLatticeGraph 1).Walk u v) {k : ℤ},
      min (u 0) (v 0) ≤ k → k ≤ max (u 0) (v 0) → ∃ z ∈ w.support, z 0 = k
  | u, _, .nil, k, hmin, hmax =>
    ⟨u, Walk.start_mem_support _, by rw [min_self] at hmin; rw [max_self] at hmax; omega⟩
  | a, c, Walk.cons (v := b) hadj q, k, hmin, hmax => by
    by_cases hk : k = a 0
    · exact ⟨a, Walk.start_mem_support _, hk.symm⟩
    · have hadj0 : |a 0 - b 0| = 1 := (intLatticeGraph_one_adj_iff a b).mp hadj
      have hstep : b 0 = a 0 + 1 ∨ b 0 = a 0 - 1 := by
        rcases abs_cases (a 0 - b 0) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      obtain ⟨z, hz, hzk⟩ := exists_mem_support_apply_zero_eq_of_walk q (k := k)
        (by rcases hstep with hstep | hstep <;> omega)
        (by rcases hstep with hstep | hstep <;> omega)
      exact ⟨z, List.mem_cons_of_mem a hz, hzk⟩

private lemma walk_intLatticeGraph_one_of_le {u v : Fin 1 → ℤ} (huv : u 0 ≤ v 0) :
    ∃ w : (intLatticeGraph 1).Walk u v, ∀ z ∈ w.support, u 0 ≤ z 0 ∧ z 0 ≤ v 0 := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr huv)
  induction n generalizing u with
  | zero =>
    have heq : u = v := funext fun i ↦ by rw [Fin.eq_zero i]; omega
    subst heq
    exact ⟨Walk.nil, fun z hz ↦ by
      simp only [Walk.support_nil, List.mem_singleton] at hz; subst hz; exact ⟨le_rfl, le_rfl⟩⟩
  | succ n ih =>
    let u' : Fin 1 → ℤ := pt1D (u 0 + 1)
    have hadj : (intLatticeGraph 1).Adj u u' := by
      rw [intLatticeGraph_one_adj_iff, show u' 0 = u 0 + 1 by rfl, abs_of_neg (by omega)]; omega
    have hu' : u' 0 ≤ v 0 := by change u 0 + 1 ≤ v 0; omega
    have hn' : v 0 - u' 0 = (n : ℤ) := by change v 0 - (u 0 + 1) = (n : ℤ); omega
    obtain ⟨w, hw⟩ := ih hu' hn'
    refine ⟨Walk.cons hadj w, fun z hz ↦ ?_⟩
    rcases List.mem_cons.mp (Walk.support_cons hadj w ▸ hz) with rfl | hz'
    · exact ⟨le_rfl, huv⟩
    · have h := hw z hz'; change u 0 + 1 ≤ z 0 ∧ z 0 ≤ v 0 at h; omega

private lemma mem_siteCluster_of_between {σ : (Fin 1 → ℤ) → Bool} {x u : Fin 1 → ℤ}
    (hu : u ∈ (intLatticeGraph 1).siteCluster σ x) {k : ℤ}
    (hmin : min (x 0) (u 0) ≤ k) (hmax : k ≤ max (x 0) (u 0)) :
    pt1D k ∈ (intLatticeGraph 1).siteCluster σ x := by
  obtain ⟨w, hw⟩ := (mem_siteCluster_iff_exists_walk (intLatticeGraph 1) σ x u).mp hu
  obtain ⟨z, hz, hzk⟩ := exists_mem_support_apply_zero_eq_of_walk w (k := k) hmin hmax
  have hzx : pt1D k = z := by rw [← hzk, pt1D_apply_eq z]
  rw [hzx]
  exact (mem_siteCluster_iff_exists_walk (intLatticeGraph 1) σ x z).mpr
    ⟨w.takeUntil z hz, fun v hv ↦ hw v (Walk.support_takeUntil_subset_support w hz hv)⟩

private lemma siteCluster_one_infinite_dichotomy {σ : (Fin 1 → ℤ) → Bool} {x : Fin 1 → ℤ}
    (hinf : ((intLatticeGraph 1).siteCluster σ x).Infinite) :
    (∀ m : ℕ, ∀ i ∈ Finset.range (m + 1), σ (pt1D (x 0 + i)) = true) ∨
      (∀ m : ℕ, ∀ i ∈ Finset.range (m + 1), σ (pt1D (x 0 - i)) = true) := by
  have hdir :
      (∀ m : ℕ, ∃ y ∈ (intLatticeGraph 1).siteCluster σ x, x 0 + (m : ℤ) ≤ y 0) ∨
        (∀ m : ℕ, ∃ y ∈ (intLatticeGraph 1).siteCluster σ x, y 0 ≤ x 0 - (m : ℤ)) := by
    by_contra! h
    rcases h with ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    have hsub : (intLatticeGraph 1).siteCluster σ x ⊆
        ((Finset.Icc (x 0 - m₂) (x 0 + m₁)).image pt1D : Finset (Fin 1 → ℤ)) := by
      intro y hy
      simp only [Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
      exact ⟨y 0, ⟨(hm₂ y hy).le, (hm₁ y hy).le⟩, pt1D_apply_eq y⟩
    exact hinf ((Finset.finite_toSet _).subset hsub)
  rcases hdir with hpos | hneg
  · left
    intro m i hi
    obtain ⟨y, hy, hy0⟩ := hpos m
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (intLatticeGraph 1).true_of_mem_siteCluster
      (mem_siteCluster_of_between hy (k := x 0 + i) (by omega) (by omega))
  · right
    intro m i hi
    obtain ⟨y, hy, hy0⟩ := hneg m
    have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact (intLatticeGraph 1).true_of_mem_siteCluster
      (mem_siteCluster_of_between hy (k := x 0 - i) (by omega) (by omega))

private lemma siteMeasure_biInter_true_inter_false (p : unitInterval)
    {S T : Finset (Fin 1 → ℤ)} (hST : Disjoint S T) :
    (intLatticeGraph 1).siteMeasure p
        ((⋂ v ∈ S, {σ | σ v = true}) ∩ (⋂ v ∈ T, {σ | σ v = false})) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ S.card *
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ T.card := by
  classical
  rw [siteMeasure_def, bernoulliHomMeasure_def]
  have hind := iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin 1 → ℤ ↦ p)
  let ev : (Fin 1 → ℤ) → Set ((Fin 1 → ℤ) → Bool) :=
    fun v ↦ if v ∈ S then {σ | σ v = true} else {σ | σ v = false}
  have hset : (⋂ v ∈ S, {σ : (Fin 1 → ℤ) → Bool | σ v = true}) ∩
      (⋂ v ∈ T, {σ | σ v = false}) = ⋂ v ∈ S ∪ T, ev v := by
    ext σ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union, Set.mem_ofPred_eq, ev]
    constructor
    · rintro ⟨hS, hT⟩ v (hvS | hvT)
      · simp [hvS, hS v hvS]
      · have hvS' : v ∉ S := Finset.disjoint_right.mp hST hvT
        simp [hvS', hT v hvT]
    · intro h
      exact ⟨fun v hvS ↦ by simpa [hvS] using h v (Or.inl hvS),
        fun v hvT ↦ by
          have hvS' : v ∉ S := Finset.disjoint_right.mp hST hvT
          simpa [hvS'] using h v (Or.inr hvT)⟩
  have hmeas : ∀ v ∈ S ∪ T,
      MeasurableSet[MeasurableSpace.comap (fun σ : (Fin 1 → ℤ) → Bool ↦ σ v) inferInstance]
        (ev v) := by
    intro v _
    by_cases hv : v ∈ S
    · simp only [ev, hv, ↓reduceIte]
      exact ⟨{true}, measurableSet_singleton true, rfl⟩
    · simp only [ev, hv, ↓reduceIte]
      exact ⟨{false}, measurableSet_singleton false, rfl⟩
  rw [hset, hind.meas_biInter hmeas, Finset.prod_union hST]
  congr 1
  · calc
      ∏ v ∈ S, bernoulliProdMeasure (fun _ : Fin 1 → ℤ ↦ p) (ev v)
        = ∏ _v ∈ S, (unitInterval.toNNReal p : ℝ≥0∞) :=
          Finset.prod_congr rfl fun v hv ↦ by simp [ev, hv]
      _ = (unitInterval.toNNReal p : ℝ≥0∞) ^ S.card := by simp
  · calc
      ∏ v ∈ T, bernoulliProdMeasure (fun _ : Fin 1 → ℤ ↦ p) (ev v)
        = ∏ _v ∈ T, (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) :=
          Finset.prod_congr rfl fun v hv ↦ by
            have hvS : v ∉ S := Finset.disjoint_right.mp hST hv
            simp [ev, hvS]
      _ = (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) ^ T.card := by simp

private lemma siteMeasure_biInter_true (p : unitInterval) (S : Finset (Fin 1 → ℤ)) :
    (intLatticeGraph 1).siteMeasure p (⋂ v ∈ S, {σ | σ v = true}) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ S.card := by
  simpa using siteMeasure_biInter_true_inter_false p (Finset.disjoint_empty_right S)

/-- On the 1D integer lattice $\mathbb{Z}^1$, the site percolation probability
$\theta_{\mathbb{Z}^1}^{\mathrm{site}}(p, x)$ vanishes for every occupation probability $p < 1$
and every site $x \in \mathbb{Z}^1$. -/
theorem intLatticeGraph_one_siteTheta_eq_zero_of_lt_one {p : unitInterval} (hp : (p : ℝ) < 1)
    (x : Fin 1 → ℤ) :
    (intLatticeGraph 1).siteTheta p x = 0 := by
  let rayPlus : ℕ → Finset (Fin 1 → ℤ) :=
    fun m ↦ (Finset.range (m + 1)).image (fun i : ℕ ↦ pt1D (x 0 + i))
  let rayMinus : ℕ → Finset (Fin 1 → ℤ) :=
    fun m ↦ (Finset.range (m + 1)).image (fun i : ℕ ↦ pt1D (x 0 - i))
  let Eplus : Set ((Fin 1 → ℤ) → Bool) :=
    ⋂ m : ℕ, ⋂ v ∈ rayPlus m, {σ | σ v = true}
  let Eminus : Set ((Fin 1 → ℤ) → Bool) :=
    ⋂ m : ℕ, ⋂ v ∈ rayMinus m, {σ | σ v = true}
  have hsub : (intLatticeGraph 1).siteInfClusterEvent x ⊆ Eplus ∪ Eminus := by
    intro σ hσ
    rcases siteCluster_one_infinite_dichotomy hσ with hpos | hneg
    · left
      simp only [Eplus, Set.mem_iInter, Finset.mem_image, Finset.mem_range, rayPlus]
      rintro m _ ⟨i, hi, rfl⟩
      exact hpos m i (Finset.mem_range.mpr hi)
    · right
      simp only [Eminus, Set.mem_iInter, Finset.mem_image, Finset.mem_range, rayMinus]
      rintro m _ ⟨i, hi, rfl⟩
      exact hneg m i (Finset.mem_range.mpr hi)
  have hp_lt_enn : (unitInterval.toNNReal p : ℝ≥0∞) < 1 := by
    exact_mod_cast (show (unitInterval.toNNReal p : ℝ) < 1 by simpa using hp)
  have htend : Tendsto (fun m : ℕ ↦ (unitInterval.toNNReal p : ℝ≥0∞) ^ (m + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hp_lt_enn).comp (tendsto_add_atTop_nat 1)
  have hcard_plus : ∀ m : ℕ, (rayPlus m).card = m + 1 := fun m ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := pt1D_injective h; omega), Finset.card_range]
  have hcard_minus : ∀ m : ℕ, (rayMinus m).card = m + 1 := fun m ↦ by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := pt1D_injective h; omega), Finset.card_range]
  have hzero_plus : (intLatticeGraph 1).siteMeasure p Eplus = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_) bot_le
    calc
      (intLatticeGraph 1).siteMeasure p Eplus
        ≤ (intLatticeGraph 1).siteMeasure p (⋂ v ∈ rayPlus m, {σ | σ v = true}) :=
          measure_mono (Set.iInter_subset _ m)
      _ = (unitInterval.toNNReal p : ℝ≥0∞) ^ (m + 1) := by
          rw [siteMeasure_biInter_true p (rayPlus m), hcard_plus m]
  have hzero_minus : (intLatticeGraph 1).siteMeasure p Eminus = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_) bot_le
    calc
      (intLatticeGraph 1).siteMeasure p Eminus
        ≤ (intLatticeGraph 1).siteMeasure p (⋂ v ∈ rayMinus m, {σ | σ v = true}) :=
          measure_mono (Set.iInter_subset _ m)
      _ = (unitInterval.toNNReal p : ℝ≥0∞) ^ (m + 1) := by
          rw [siteMeasure_biInter_true p (rayMinus m), hcard_minus m]
  have hmeas_zero :
      (intLatticeGraph 1).siteMeasure p ((intLatticeGraph 1).siteInfClusterEvent x) = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      (intLatticeGraph 1).siteMeasure p ((intLatticeGraph 1).siteInfClusterEvent x)
        ≤ (intLatticeGraph 1).siteMeasure p (Eplus ∪ Eminus) := measure_mono hsub
      _ ≤ (intLatticeGraph 1).siteMeasure p Eplus + (intLatticeGraph 1).siteMeasure p Eminus :=
          measure_union_le _ _
      _ = 0 := by rw [hzero_plus, hzero_minus, add_zero]
  rw [siteTheta_def, measureReal_def, hmeas_zero, ENNReal.toReal_zero]

/-- The site percolation threshold of the 1D integer lattice $\mathbb{Z}^1$ is $p_c = 1$ at every
site $x \in \mathbb{Z}^1$. -/
theorem intLatticeGraph_one_siteCritProb (x : Fin 1 → ℤ) :
    (intLatticeGraph 1).siteCritProb x = 1 := by
  refine le_antisymm ((intLatticeGraph 1).siteCritProb_mem_Icc x).2 ?_
  by_contra! hlt
  have h0 : 0 ≤ (intLatticeGraph 1).siteCritProb x := ((intLatticeGraph 1).siteCritProb_mem_Icc x).1
  let r : ℝ := ((intLatticeGraph 1).siteCritProb x + 1) / 2
  have hr_eq : r = ((intLatticeGraph 1).siteCritProb x + 1) / 2 := rfl
  have hr_mem : r ∈ unitInterval := ⟨by linarith, by linarith⟩
  let q : unitInterval := ⟨r, hr_mem⟩
  have hq_lt : (q : ℝ) < 1 := by change r < 1; linarith
  have htheta : (intLatticeGraph 1).siteTheta q x = 0 :=
    intLatticeGraph_one_siteTheta_eq_zero_of_lt_one hq_lt x
  have hle : r ≤ (intLatticeGraph 1).siteCritProb x :=
    le_csSup ((intLatticeGraph 1).bddAbove_image_siteTheta_eq_zero x) ⟨q, htheta, rfl⟩
  linarith

end PercolationThreshold1D

/-! ### 1D Cluster-Size Distribution, Mean, Tail Concentration, and Cluster-Law Bridge -/

section ClusterSizeDistribution1D

/-- Conditional (occupied-site) 1D site-percolation cluster-size probability mass function
$\mathbb{P}(S(p) = s) = s (1 - p)^2 p^{s - 1}$ for $s \ge 1$, extended by $0$ at $s = 0$. -/
def clusterSizePMF1D (p : ℝ) (s : ℕ) : ℝ :=
  if s = 0 then 0 else (s : ℝ) * (1 - p) ^ 2 * p ^ (s - 1)

/-- Definitional expansion of `clusterSizePMF1D`. -/
theorem clusterSizePMF1D_def (p : ℝ) (s : ℕ) :
    clusterSizePMF1D p s = if s = 0 then 0 else (s : ℝ) * (1 - p) ^ 2 * p ^ (s - 1) := rfl

/-- At $s = 0$, the occupied-site cluster-size mass `clusterSizePMF1D p 0` vanishes. -/
@[simp, grind =]
theorem clusterSizePMF1D_zero (p : ℝ) : clusterSizePMF1D p 0 = 0 := rfl

/-- At $s + 1$, `clusterSizePMF1D p (s + 1)` evaluates to $(s + 1) (1 - p)^2 p^s$. -/
@[simp, grind =]
theorem clusterSizePMF1D_succ (p : ℝ) (s : ℕ) :
    clusterSizePMF1D p (s + 1) = ((s : ℝ) + 1) * (1 - p) ^ 2 * p ^ s := by
  simp [clusterSizePMF1D_def]

/-- For $p \ge 0$, `clusterSizePMF1D p s` is nonnegative for all $s \in \mathbb{N}$. -/
theorem clusterSizePMF1D_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (s : ℕ) : 0 ≤ clusterSizePMF1D p s := by
  cases s with
  | zero => simp
  | succ s => rw [clusterSizePMF1D_succ]; positivity

private lemma hasSum_clusterSizePMF1D {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    HasSum (clusterSizePMF1D p) 1 := by
  have hp_norm : ‖p‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one hp_norm
  have h0 := hasSum_geometric_of_lt_one hp₀ hp₁
  have hadd := (h1.add h0).mul_left ((1 - p) ^ 2)
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have hsum_val : (1 - p) ^ 2 * (p / (1 - p) ^ 2 + (1 - p)⁻¹) = 1 := by field_simp; ring
  have hshift : HasSum (fun n : ℕ ↦ clusterSizePMF1D p (n + 1)) 1 := by
    rw [← hsum_val]
    refine hadd.congr_fun fun n ↦ ?_
    rw [clusterSizePMF1D_succ]; ring
  have hzero : clusterSizePMF1D p 0 + 1 = 1 := by simp
  exact hzero ▸ hshift.zero_add

/-- For $p \in [0, 1)$, `clusterSizePMF1D p` is summable over $\mathbb{N}$. -/
theorem summable_clusterSizePMF1D {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (clusterSizePMF1D p) :=
  (hasSum_clusterSizePMF1D hp₀ hp₁).summable

/-- For $p \in [0, 1)$, the 1D occupied-site cluster-size probabilities sum to $1$. -/
theorem tsum_clusterSizePMF1D_eq_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    ∑' s : ℕ, clusterSizePMF1D p s = 1 :=
  (hasSum_clusterSizePMF1D hp₀ hp₁).tsum_eq

private lemma hasSum_mul_clusterSizePMF1D {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    HasSum (fun s : ℕ ↦ (s : ℝ) * clusterSizePMF1D p s) ((1 + p) / (1 - p)) := by
  have hp_norm : ‖p‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hp₀] using hp₁
  have h2 := hasSum_sq_mul_geometric_of_norm_lt_one hp_norm
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hp_norm).mul_left 2
  have h0 := hasSum_geometric_of_lt_one hp₀ hp₁
  have hadd := ((h2.add h1).add h0).mul_left ((1 - p) ^ 2)
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.ne'
  have hsum_val :
      (1 - p) ^ 2 * (p * (1 + p) / (1 - p) ^ 3 + 2 * (p / (1 - p) ^ 2) + (1 - p)⁻¹) =
        (1 + p) / (1 - p) := by
    field_simp
    ring
  have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * clusterSizePMF1D p (n + 1))
      ((1 + p) / (1 - p)) := by
    rw [← hsum_val]
    refine hadd.congr_fun fun n ↦ ?_
    rw [clusterSizePMF1D_succ, Nat.cast_add, Nat.cast_one]; ring
  have hzero : ((0 : ℕ) : ℝ) * clusterSizePMF1D p 0 + (1 + p) / (1 - p) = (1 + p) / (1 - p) := by
    simp
  exact hzero ▸ HasSum.zero_add (f := fun s : ℕ ↦ (s : ℝ) * clusterSizePMF1D p s) hshift

/-- For $p \in [0, 1)$, `fun s ↦ (s : ℝ) * clusterSizePMF1D p s` is summable over $\mathbb{N}$. -/
theorem summable_mul_clusterSizePMF1D {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    Summable (fun s : ℕ ↦ (s : ℝ) * clusterSizePMF1D p s) :=
  (hasSum_mul_clusterSizePMF1D hp₀ hp₁).summable

/-- For $p \in [0, 1)$, the mean occupied-site cluster size under `clusterSizePMF1D p` is
$\frac{1 + p}{1 - p}$. -/
theorem tsum_mul_clusterSizePMF1D {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) :
    ∑' s : ℕ, (s : ℝ) * clusterSizePMF1D p s = (1 + p) / (1 - p) :=
  (hasSum_mul_clusterSizePMF1D hp₀ hp₁).tsum_eq

/-- At $p = 1/2$, the mean occupied-site cluster size under `clusterSizePMF1D (1 / 2)` is $3$. -/
theorem tsum_mul_clusterSizePMF1D_half :
    ∑' s : ℕ, (s : ℝ) * clusterSizePMF1D (1 / 2) s = 3 := by
  rw [tsum_mul_clusterSizePMF1D (by norm_num) (by norm_num)]; norm_num

/-- Exact finite partial-sum complement formula for `clusterSizePMF1D`: for every $p \in \mathbb{R}$
and $k \ge 1$, $1 - \sum_{s=0}^{k-1} \mathrm{clusterSizePMF1D}(p, s) = p^{k-1}(k - (k - 1)p)$. -/
theorem one_sub_sum_range_clusterSizePMF1D {p : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    1 - ∑ s ∈ Finset.range k, clusterSizePMF1D p s =
      p ^ (k - 1) * ((k : ℝ) - ((k : ℝ) - 1) * p) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_assoc, Finset.sum_range_succ, sub_add_eq_sub_sub, ih, clusterSizePMF1D_succ]
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
    ring

/-- General 1D cluster-size tail concentration formula: for $p \ne 1$, $k \ge 1$, and
$\varepsilon = k - \frac{1 + p}{1 - p}$, the complementary partial sum satisfies
$1 - \sum_{s=0}^{k-1} \mathrm{clusterSizePMF1D}(p, s) = p^{k - 1}(1 + 2p + (1 - p)\varepsilon)$. -/
theorem clusterSize_tail_formula {p : ℝ} (hp₁ : p ≠ 1) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε = (k : ℝ) - (1 + p) / (1 - p)) :
    1 - ∑ s ∈ Finset.range k, clusterSizePMF1D p s =
      p ^ (k - 1) * (1 + 2 * p + (1 - p) * ε) := by
  rw [one_sub_sum_range_clusterSizePMF1D hk, hε]
  have hne : 1 - p ≠ 0 := sub_ne_zero.mpr hp₁.symm
  field_simp; ring

/-- At $p = 1/2$, for any integer deviation $\varepsilon \in \mathbb{N}$ above the mean $3$, the
complementary partial sum up to $\varepsilon + 2$ equals
$(4 + \varepsilon) / 2^{3 + \varepsilon}$. -/
theorem tsum_tail_clusterSizePMF1D_half (ε : ℕ) :
    1 - ∑ s ∈ Finset.range (ε + 3), clusterSizePMF1D (1 / 2) s =
      (4 + (ε : ℝ)) / (2 : ℝ) ^ (3 + ε) := by
  rw [one_sub_sum_range_clusterSizePMF1D (by omega), show ε + 3 - 1 = ε + 2 by omega]
  push_cast
  have hpow : (1 / 2 : ℝ) ^ (ε + 2) = 1 / (2 : ℝ) ^ (ε + 2) := by rw [one_div, inv_pow, one_div]
  rw [hpow, show 3 + ε = ε + 2 + 1 by omega, pow_succ]
  ring

/-- For $p \in [0, 1)$ and $k \ge 1$, the infinite upper tail
$\sum_{s \ge k} \mathrm{clusterSizePMF1D}(p, s)$ equals
$p^{k - 1} (1 + 2p + (1 - p)\varepsilon)$ for $\varepsilon = k - \frac{1 + p}{1 - p}$. -/
theorem tsum_clusterSizePMF1D_tail {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : ε = (k : ℝ) - (1 + p) / (1 - p)) :
    ∑' s : ℕ, (if k ≤ s then clusterSizePMF1D p s else 0) =
      p ^ (k - 1) * (1 + 2 * p + (1 - p) * ε) := by
  have hs := summable_clusterSizePMF1D hp₀ hp₁
  have hind : Summable (fun s : ℕ ↦ if k ≤ s then clusterSizePMF1D p s else 0) := by
    have heq : (fun s : ℕ ↦ if k ≤ s then clusterSizePMF1D p s else 0) =
        {s : ℕ | k ≤ s}.indicator (clusterSizePMF1D p) := by
      ext s; simp [Set.indicator_apply]
    rw [heq]
    exact hs.indicator {s : ℕ | k ≤ s}
  have hlt : Summable (fun s : ℕ ↦ if s < k then clusterSizePMF1D p s else 0) :=
    summable_of_ne_finset_zero (s := Finset.range k) fun s hs' ↦ by
      simp [show ¬ s < k by simpa using hs']
  have hsum_lt : ∑' s : ℕ, (if s < k then clusterSizePMF1D p s else 0) =
      ∑ s ∈ Finset.range k, clusterSizePMF1D p s := by
    rw [tsum_eq_sum (s := Finset.range k) fun s hs' ↦ by simp [show ¬ s < k by simpa using hs']]
    exact Finset.sum_congr rfl fun s hs' ↦ by simp [Finset.mem_range.mp hs']
  have htot : (∑' s : ℕ, (if s < k then clusterSizePMF1D p s else 0)) +
      ∑' s : ℕ, (if k ≤ s then clusterSizePMF1D p s else 0) = 1 := by
    rw [← hlt.tsum_add hind, ← tsum_clusterSizePMF1D_eq_one hp₀ hp₁]
    refine tsum_congr fun s ↦ ?_
    by_cases hks : k ≤ s <;> simp [hks, not_lt.mpr, lt_of_not_ge]
  rw [hsum_lt] at htot
  rw [show ∑' s : ℕ, (if k ≤ s then clusterSizePMF1D p s else 0) =
      1 - ∑ s ∈ Finset.range k, clusterSizePMF1D p s by linarith]
  exact clusterSize_tail_formula hp₁.ne hk hε

/-- Exact two-sided cluster-size concentration identity on $\mathbb{N}$: for $p \in [0, 1)$,
$k \ge 1$, and $\varepsilon = k - \frac{1 + p}{1 - p}$ with $\varepsilon \ge \frac{1 + p}{1 - p}$,
the two-sided deviation tail $\{s \mid |s - \frac{1+p}{1-p}| \ge \varepsilon\}$ equals
$p^{k - 1}(1 + 2p + (1 - p)\varepsilon)$. -/
theorem tsum_clusterSizePMF1D_abs_sub_ge {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {k : ℕ}
    (hk : 1 ≤ k) {ε : ℝ} (hε : ε = (k : ℝ) - (1 + p) / (1 - p))
    (hε_ge : (1 + p) / (1 - p) ≤ ε) :
    ∑' s : ℕ, (if ε ≤ |(s : ℝ) - (1 + p) / (1 - p)| then clusterSizePMF1D p s else 0) =
      p ^ (k - 1) * (1 + 2 * p + (1 - p) * ε) := by
  rw [← tsum_clusterSizePMF1D_tail hp₀ hp₁ hk hε]
  refine tsum_congr fun s ↦ ?_
  cases s with
  | zero => simp
  | succ s =>
    have hs1 : (1 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by norm_cast; omega
    have hiff : ε ≤ |((s + 1 : ℕ) : ℝ) - (1 + p) / (1 - p)| ↔ k ≤ s + 1 := by
      constructor
      · intro h
        by_contra! hlt
        have hs_lt : ((s + 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hlt
        have habs : |((s + 1 : ℕ) : ℝ) - (1 + p) / (1 - p)| < ε := by
          rcases abs_cases (((s + 1 : ℕ) : ℝ) - (1 + p) / (1 - p)) with ⟨hpos, _⟩ | ⟨hneg, _⟩
          · linarith
          · linarith
        exact h.not_gt habs
      · intro hle
        have hks : (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hle
        rw [abs_of_nonneg (by linarith)]
        linarith
    simp only [hiff]

private lemma siteCluster_one_encard_eq_iff (σ : (Fin 1 → ℤ) → Bool) (x : Fin 1 → ℤ)
    {s : ℕ} (hs : 1 ≤ s) :
    ((intLatticeGraph 1).siteCluster σ x).encard = s ↔
      ∃ a ∈ Finset.Ioc (x 0 - s) (x 0),
        σ (pt1D (a - 1)) = false ∧ σ (pt1D (a + s)) = false ∧
          ∀ i ∈ Finset.Ico a (a + s), σ (pt1D i) = true := by
  constructor
  · intro henc
    have hfin : ((intLatticeGraph 1).siteCluster σ x).Finite := Set.finite_of_encard_eq_coe henc
    have hne : ((intLatticeGraph 1).siteCluster σ x).Nonempty := by
      rw [← Set.encard_pos, henc]; exact_mod_cast hs
    have hx_open : σ x = true := by rcases hne with ⟨_, hy⟩; exact hy.1
    have hx_mem : x ∈ (intLatticeGraph 1).siteCluster σ x := ⟨hx_open, Reachable.refl x⟩
    let F : Finset (Fin 1 → ℤ) := hfin.toFinset
    let F₀ : Finset ℤ := F.image (fun y ↦ y 0)
    have hF₀_ne : F₀.Nonempty := ⟨x 0, Finset.mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hx_mem, rfl⟩⟩
    let a : ℤ := F₀.min' hF₀_ne
    let b : ℤ := F₀.max' hF₀_ne
    have ha_mem : pt1D a ∈ (intLatticeGraph 1).siteCluster σ x := by
      obtain ⟨y, hyF, hya⟩ := Finset.mem_image.mp (Finset.min'_mem F₀ hF₀_ne)
      rw [← pt1D_apply_eq y, hya] at hyF; exact hfin.mem_toFinset.mp hyF
    have hb_mem : pt1D b ∈ (intLatticeGraph 1).siteCluster σ x := by
      obtain ⟨y, hyF, hyb⟩ := Finset.mem_image.mp (Finset.max'_mem F₀ hF₀_ne)
      rw [← pt1D_apply_eq y, hyb] at hyF; exact hfin.mem_toFinset.mp hyF
    have hx_bounds : a ≤ x 0 ∧ x 0 ≤ b := by
      have hx0 : x 0 ∈ F₀ := Finset.mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hx_mem, rfl⟩
      exact ⟨Finset.min'_le F₀ _ hx0, Finset.le_max' F₀ _ hx0⟩
    have hF₀_eq : F₀ = Finset.Icc a b := by
      refine Finset.Subset.antisymm (fun k hk ↦ Finset.mem_Icc.mpr
        ⟨Finset.min'_le F₀ k hk, Finset.le_max' F₀ k hk⟩) fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      have hk_mem : pt1D k ∈ (intLatticeGraph 1).siteCluster σ x := by
        by_cases hkx : k ≤ x 0
        · exact mem_siteCluster_of_between ha_mem (k := k) (by simp [pt1D_apply_zero]; omega)
            (by simp [pt1D_apply_zero]; omega)
        · exact mem_siteCluster_of_between hb_mem (k := k) (by simp [pt1D_apply_zero]; omega)
            (by simp [pt1D_apply_zero]; omega)
      exact Finset.mem_image.mpr ⟨pt1D k, hfin.mem_toFinset.mpr hk_mem, pt1D_apply_zero k⟩
    have hcard_F : F.card = s := by
      rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard]
      simpa [F] using henc
    have hcard_F₀ : F₀.card = s := by
      rw [Finset.card_image_of_injective F
        (fun u v h ↦ by rw [← pt1D_apply_eq u, ← pt1D_apply_eq v, h]), hcard_F]
    have hba_eq : b + 1 = a + s := by
      have hcard_icc : (Finset.Icc a b).card = (b + 1 - a).toNat := Int.card_Icc a b
      rw [← hF₀_eq, hcard_F₀] at hcard_icc; omega
    have hIcc_eq : Finset.Icc a b = Finset.Ico a (a + s) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    refine ⟨a, Finset.mem_Ioc.mpr ⟨by omega, hx_bounds.1⟩, ?_, ?_, ?_⟩
    · by_contra htrue
      have hbool : σ (pt1D (a - 1)) = true := by cases h : σ (pt1D (a - 1)) <;> simp_all
      have hadj : (intLatticeGraph 1).Adj (pt1D a) (pt1D (a - 1)) := by
        rw [intLatticeGraph_one_adj_iff, pt1D_apply_zero, pt1D_apply_zero,
          show a - (a - 1) = 1 by omega]; norm_num
      have hmem_am1 : pt1D (a - 1) ∈ (intLatticeGraph 1).siteCluster σ x :=
        ⟨hx_open, ha_mem.2.trans (SimpleGraph.Adj.reachable
          ⟨hadj, (intLatticeGraph 1).true_of_mem_siteCluster ha_mem, hbool⟩)⟩
      have := Finset.min'_le F₀ (a - 1)
        (Finset.mem_image.mpr ⟨pt1D (a - 1), hfin.mem_toFinset.mpr hmem_am1, pt1D_apply_zero _⟩)
      omega
    · by_contra htrue
      have hbool : σ (pt1D (a + s)) = true := by cases h : σ (pt1D (a + s)) <;> simp_all
      have hadj : (intLatticeGraph 1).Adj (pt1D b) (pt1D (a + s)) := by
        rw [intLatticeGraph_one_adj_iff, pt1D_apply_zero, pt1D_apply_zero,
          show b - (a + s) = -1 by omega]; norm_num
      have hmem_as : pt1D (a + s) ∈ (intLatticeGraph 1).siteCluster σ x :=
        ⟨hx_open, hb_mem.2.trans (SimpleGraph.Adj.reachable
          ⟨hadj, (intLatticeGraph 1).true_of_mem_siteCluster hb_mem, hbool⟩)⟩
      have := Finset.le_max' F₀ (a + s)
        (Finset.mem_image.mpr ⟨pt1D (a + s), hfin.mem_toFinset.mpr hmem_as, pt1D_apply_zero _⟩)
      omega
    · intro i hi
      have hiF₀ : i ∈ F₀ := by rw [hF₀_eq, hIcc_eq]; exact hi
      obtain ⟨y, hyF, hyi⟩ := Finset.mem_image.mp hiF₀
      rw [← pt1D_apply_eq y, hyi] at hyF
      exact (intLatticeGraph 1).true_of_mem_siteCluster (hfin.mem_toFinset.mp hyF)
  · rintro ⟨a, ha_ioc, hleft, hright, hmid⟩
    rw [Finset.mem_Ioc] at ha_ioc
    have hx_open : σ x = true := by
      simpa [pt1D_apply_eq] using hmid (x 0) (Finset.mem_Ico.mpr ⟨ha_ioc.2, by omega⟩)
    have hcluster_eq : (intLatticeGraph 1).siteCluster σ x =
        pt1D '' (Finset.Ico a (a + s) : Set ℤ) := by
      ext y
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ico]
      constructor
      · intro hy
        refine ⟨y 0, ⟨?_, ?_⟩, pt1D_apply_eq y⟩
        · by_contra! hlt
          have h := (intLatticeGraph 1).true_of_mem_siteCluster
            (mem_siteCluster_of_between hy (k := a - 1) (by omega) (by omega))
          simp [hleft] at h
        · by_contra! hge
          have h := (intLatticeGraph 1).true_of_mem_siteCluster
            (mem_siteCluster_of_between hy (k := a + s) (by omega) (by omega))
          simp [hright] at h
      · rintro ⟨k, hk, rfl⟩
        by_cases hkx : k ≤ x 0
        · obtain ⟨w, hw⟩ := walk_intLatticeGraph_one_of_le (u := pt1D k) (v := x) hkx
          have hr := ((mem_siteCluster_iff_exists_walk (intLatticeGraph 1) σ (pt1D k) x).mpr
            ⟨w, fun z hz ↦ by
              have hzb := hw z hz
              rw [pt1D_apply_zero] at hzb
              rw [← pt1D_apply_eq z]
              exact hmid (z 0) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩).2
          exact ⟨hx_open, hr.symm⟩
        · obtain ⟨w, hw⟩ := walk_intLatticeGraph_one_of_le (u := x) (v := pt1D k) (le_of_not_ge hkx)
          exact (mem_siteCluster_iff_exists_walk (intLatticeGraph 1) σ x (pt1D k)).mpr
            ⟨w, fun z hz ↦ by
              have hzb := hw z hz
              rw [pt1D_apply_zero] at hzb
              rw [← pt1D_apply_eq z]
              exact hmid (z 0) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)⟩
    rw [hcluster_eq, pt1D_injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Int.card_Ico]
    congr 1; omega

/-- **1D site-percolation cluster-size law**: for any occupation parameter $p \in [0, 1]$, any site
$x \in \mathbb{Z}^1$, and any cluster size $s \ge 1$, the probability that the open site cluster at
$x$ has cardinality $s$ equals $p \cdot \mathrm{clusterSizePMF1D}(p, s) = s (1 - p)^2 p^s$. -/
theorem intLatticeGraph_one_siteMeasure_real_encard_siteCluster (p : unitInterval)
    (x : Fin 1 → ℤ) {s : ℕ} (hs : 1 ≤ s) :
    ((intLatticeGraph 1).siteMeasure p).real
        {σ | ((intLatticeGraph 1).siteCluster σ x).encard = s} =
      (p : ℝ) * clusterSizePMF1D (p : ℝ) s := by
  classical
  let E : ℤ → Set ((Fin 1 → ℤ) → Bool) := fun a ↦
    (⋂ v ∈ (Finset.Ico a (a + s)).image pt1D, {σ | σ v = true}) ∩
      (⋂ v ∈ ({pt1D (a - 1), pt1D (a + s)} : Finset (Fin 1 → ℤ)), {σ | σ v = false})
  have hEq : {σ : (Fin 1 → ℤ) → Bool | ((intLatticeGraph 1).siteCluster σ x).encard = s} =
      ⋃ a ∈ Finset.Ioc (x 0 - s) (x 0), E a := by
    ext σ
    simp only [Set.mem_ofPred_eq, siteCluster_one_encard_eq_iff σ x hs, Set.mem_iUnion, exists_prop,
      E, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨a, ha, hl, hr, hm⟩ ↦ ⟨a, ha, ⟨fun _ ⟨i, hi, heq⟩ ↦ heq ▸ hm i hi,
        fun _ h ↦ h.elim (fun heq ↦ heq ▸ hl) (fun heq ↦ heq ▸ hr)⟩⟩,
      fun ⟨a, ha, ⟨hm, hb⟩⟩ ↦ ⟨a, ha, hb _ (Or.inl rfl), hb _ (Or.inr rfl),
        fun i hi ↦ hm _ ⟨i, hi, rfl⟩⟩⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Ioc (x 0 - s : ℤ) (x 0) : Set ℤ) E := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [Function.onFun]
    rw [Finset.mem_coe, Finset.mem_Ioc] at ha₁ ha₂
    rw [Set.disjoint_left]
    intro σ h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hf : σ (pt1D (a₁ + s)) = false :=
        (Set.mem_iInter₂.mp h₁.2) (pt1D (a₁ + s)) (by simp)
      have hmem : pt1D (a₁ + s) ∈ (Finset.Ico a₂ (a₂ + s)).image pt1D :=
        Finset.mem_image.mpr ⟨a₁ + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      have ht : σ (pt1D (a₁ + s)) = true := (Set.mem_iInter₂.mp h₂.1) (pt1D (a₁ + s)) hmem
      simp [hf] at ht
    · have hf : σ (pt1D (a₂ + s)) = false :=
        (Set.mem_iInter₂.mp h₂.2) (pt1D (a₂ + s)) (by simp)
      have hmem : pt1D (a₂ + s) ∈ (Finset.Ico a₁ (a₁ + s)).image pt1D :=
        Finset.mem_image.mpr ⟨a₂ + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
      have ht : σ (pt1D (a₂ + s)) = true := (Set.mem_iInter₂.mp h₁.1) (pt1D (a₂ + s)) hmem
      simp [hf] at ht
  have hmeas_E : ∀ a : ℤ, MeasurableSet (E a) := fun a ↦
    (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
      (measurableSet_singleton true).preimage (measurable_pi_apply v)).inter
      (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply v))
  have hprob_E : ∀ a : ℤ,
      ((intLatticeGraph 1).siteMeasure p).real (E a) = (1 - (p : ℝ)) ^ 2 * (p : ℝ) ^ s := fun a ↦ by
    have hdisjST : Disjoint ((Finset.Ico a (a + s)).image pt1D)
        ({pt1D (a - 1), pt1D (a + s)} : Finset (Fin 1 → ℤ)) := by
      rw [Finset.disjoint_left]
      rintro v hv1 hv2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
      rw [Finset.mem_Ico] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2
      rcases hv2 with h | h <;> have := pt1D_injective h <;> omega
    have hcardS : ((Finset.Ico a (a + s)).image pt1D).card = s := by
      rw [Finset.card_image_of_injective _ pt1D_injective, Int.card_Ico]; omega
    have hcardT : ({pt1D (a - 1), pt1D (a + s)} : Finset (Fin 1 → ℤ)).card = 2 :=
      Finset.card_pair fun h ↦ by have := pt1D_injective h; omega
    rw [measureReal_def, siteMeasure_biInter_true_inter_false p hdisjST, hcardS, hcardT]
    simp [unitInterval.coe_symm_eq]; ring
  rw [hEq, measureReal_biUnion_finset hdisj fun a _ ↦ hmeas_E a]
  simp_rw [hprob_E]
  have hcard_ioc : (Finset.Ioc (x 0 - s : ℤ) (x 0)).card = s := by rw [Int.card_Ioc]; omega
  rw [Finset.sum_const, hcard_ioc, nsmul_eq_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [clusterSizePMF1D_succ]; push_cast; ring

/-- Conditional on site $x \in \mathbb{Z}^1$ being open ($p > 0$), the probability that the open
site cluster at $x$ has finite cardinality $s \ge 1$ equals `clusterSizePMF1D (p : ℝ) s`. -/
theorem intLatticeGraph_one_siteMeasure_real_encard_siteCluster_div {p : unitInterval}
    (hp : 0 < (p : ℝ)) (x : Fin 1 → ℤ) {s : ℕ} (hs : 1 ≤ s) :
    ((intLatticeGraph 1).siteMeasure p).real
        {σ | ((intLatticeGraph 1).siteCluster σ x).encard = s} /
      ((intLatticeGraph 1).siteMeasure p).real {σ | σ x = true} =
      clusterSizePMF1D (p : ℝ) s := by
  rw [intLatticeGraph_one_siteMeasure_real_encard_siteCluster p x hs, siteMeasure_def,
    bernoulliHomMeasure_def, bernoulliProdMeasure_real_eval_true, mul_div_cancel_left₀ _ hp.ne']

end ClusterSizeDistribution1D

/-! ### Deterministic Binomial Cauchy–Schwarz Bounds -/

section BinomialBounds

private lemma sum_range_mul_sub_one_choose (m : ℕ) :
    ∑ i ∈ Finset.range (m + 3), i * (i - 1) * (m + 2).choose i = (m + 2) * (m + 1) * 2 ^ m := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.zero_mul, zero_add, Nat.sub_self, Nat.mul_zero, add_zero]
  have hterm : ∀ j : ℕ,
      (j + 1 + 1) * (j + 1 + 1 - 1) * (m + 2).choose (j + 1 + 1) =
        (m + 2) * (m + 1) * m.choose j := fun j ↦ by
    have h1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
    have h2 := Nat.add_one_mul_choose_eq m j
    calc
      (j + 1 + 1) * (j + 1 + 1 - 1) * (m + 2).choose (j + 1 + 1)
        = (j + 1) * ((m + 2).choose (j + 2) * (j + 2)) := by
          rw [Nat.add_one_sub_one]; ring
      _ = (j + 1) * ((m + 2) * (m + 1).choose (j + 1)) := by rw [← h1]
      _ = (m + 2) * ((m + 1).choose (j + 1) * (j + 1)) := by ring
      _ = (m + 2) * ((m + 1) * m.choose j) := by rw [← h2]
      _ = (m + 2) * (m + 1) * m.choose j := by ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Nat.sum_range_choose]

/-- Binomial second-moment identity:
$\sum_{i=0}^c \binom{c}{i} (c - 2i)^2 = c 2^c$ for every $c \in \mathbb{N}$. -/
theorem sum_choose_mul_sub_sq (c : ℕ) :
    ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * ((c : ℝ) - 2 * (i : ℝ)) ^ 2 =
      (c : ℝ) * (2 : ℝ) ^ c := by
  rcases c with _ | _ | m
  · simp
  · norm_num [Finset.sum_range_succ]
  · have h0 : ∑ i ∈ Finset.range (m + 3), (Nat.choose (m + 2) i : ℝ) = (2 : ℝ) ^ (m + 2) := by
      exact_mod_cast Nat.sum_range_choose (m + 2)
    have h1 : ∑ i ∈ Finset.range (m + 3), (Nat.choose (m + 2) i : ℝ) * (i : ℝ) =
        ((m : ℝ) + 2) * (2 : ℝ) ^ (m + 1) := by
      have hreal : ∑ i ∈ Finset.range (m + 3), (i : ℝ) * (Nat.choose (m + 2) i : ℝ) =
          ((m : ℝ) + 2) * (2 : ℝ) ^ (m + 1) := by exact_mod_cast Nat.sum_range_mul_choose (m + 2)
      simpa [mul_comm] using hreal
    have h2 : ∑ i ∈ Finset.range (m + 3),
        (Nat.choose (m + 2) i : ℝ) * ((i : ℝ) * ((i : ℝ) - 1)) =
          ((m : ℝ) + 2) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
      have hreal : ∑ i ∈ Finset.range (m + 3),
          ((i : ℝ) * ((i : ℝ) - 1)) * (Nat.choose (m + 2) i : ℝ) =
            ((m : ℝ) + 2) * ((m : ℝ) + 1) * (2 : ℝ) ^ m := by
        have hcast : ∀ i : ℕ, ((i * (i - 1) : ℕ) : ℝ) = (i : ℝ) * ((i : ℝ) - 1) := fun i ↦ by
          cases i with
          | zero => simp
          | succ k => push_cast; ring
        simpa [hcast] using congrArg ((↑) : ℕ → ℝ) (sum_range_mul_sub_one_choose m)
      simpa [mul_comm] using hreal
    have hexp : ∀ i : ℕ, (Nat.choose (m + 2) i : ℝ) * (((m + 2 : ℕ) : ℝ) - 2 * (i : ℝ)) ^ 2 =
        (((m + 2 : ℕ) : ℝ) ^ 2) * (Nat.choose (m + 2) i : ℝ) -
          4 * ((m + 2 : ℕ) : ℝ) * ((Nat.choose (m + 2) i : ℝ) * (i : ℝ)) +
          4 * ((Nat.choose (m + 2) i : ℝ) * (i : ℝ)) +
          4 * ((Nat.choose (m + 2) i : ℝ) * ((i : ℝ) * ((i : ℝ) - 1))) := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h0, h1, h2]; push_cast; ring

/-- Binomial Cauchy–Schwarz absolute-deviation bound:
$\sum_{i=0}^c \binom{c}{i} |c - 2i| \le 2^c \sqrt{c}$ for every $c \in \mathbb{N}$. -/
theorem sum_choose_mul_abs_sub_le (c : ℕ) :
    ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)| ≤
      (2 : ℝ) ^ c * Real.sqrt c := by
  let f : ℕ → ℝ := fun i ↦ Real.sqrt (Nat.choose c i) * |(c : ℝ) - 2 * (i : ℝ)|
  let g : ℕ → ℝ := fun i ↦ Real.sqrt (Nat.choose c i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (c + 1)) f g
  have hfg : ∑ i ∈ Finset.range (c + 1), f i * g i =
      ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)| :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp [f, g]; rw [mul_right_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hf2 : ∑ i ∈ Finset.range (c + 1), f i ^ 2 = (c : ℝ) * (2 : ℝ) ^ c := by
    calc
      ∑ i ∈ Finset.range (c + 1), f i ^ 2
        = ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * ((c : ℝ) - 2 * (i : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp [f]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs]
      _ = (c : ℝ) * (2 : ℝ) ^ c := sum_choose_mul_sub_sq c
  have hg2 : ∑ i ∈ Finset.range (c + 1), g i ^ 2 = (2 : ℝ) ^ c := by
    calc
      ∑ i ∈ Finset.range (c + 1), g i ^ 2 = ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [g]; exact Real.sq_sqrt (Nat.cast_nonneg _)
      _ = (2 : ℝ) ^ c := by exact_mod_cast Nat.sum_range_choose c
  rw [hfg, hf2, hg2] at hcs
  have hsq_le :
      (∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|) ^ 2 ≤
        ((2 : ℝ) ^ c * Real.sqrt c) ^ 2 := by
    calc
      (∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|) ^ 2
        ≤ (c : ℝ) * (2 : ℝ) ^ c * (2 : ℝ) ^ c := hcs
      _ = ((2 : ℝ) ^ c) ^ 2 * (Real.sqrt c) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
      _ = ((2 : ℝ) ^ c * Real.sqrt c) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le (by positivity)

/-- Lower and upper bounds on the binomial expected-flip quantity
$\frac{3}{2^c} \sum_{i=0}^c \binom{c}{i} \min(i, c - i)$ for $c \ge 1$. -/
theorem three_div_two_pow_sum_choose_min_bounds {c : ℕ} (hc : 1 ≤ c) :
    ((3 * (c : ℝ)) / 2) * (1 - 1 / Real.sqrt c) ≤
        (3 / (2 : ℝ) ^ c) * ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * (min i (c - i) : ℝ) ∧
      (3 / (2 : ℝ) ^ c) * ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * (min i (c - i) : ℝ) ≤
        (3 * (c : ℝ)) / 2 := by
  have hsum_choose : ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) = (2 : ℝ) ^ c := by
    exact_mod_cast Nat.sum_range_choose c
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hpow_ne : (2 : ℝ) ^ c ≠ 0 := hpow_pos.ne'
  have hmin_eq : ∀ i ∈ Finset.range (c + 1),
      (min i (c - i) : ℝ) = ((c : ℝ) - |(c : ℝ) - 2 * (i : ℝ)|) / 2 := by
    intro i _
    rcases le_total (2 * (i : ℝ)) (c : ℝ) with h2i | h2i
    · rw [min_eq_left (by linarith), abs_of_nonneg (sub_nonneg.mpr h2i)]; ring
    · rw [min_eq_right (by linarith), abs_of_nonpos (sub_nonpos.mpr h2i)]; ring
  have hsum_min : ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * (min i (c - i) : ℝ) =
      ((c : ℝ) * (2 : ℝ) ^ c -
        ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|) / 2 := by
    calc
      ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * (min i (c - i) : ℝ)
        = ∑ i ∈ Finset.range (c + 1),
            (Nat.choose c i : ℝ) * (((c : ℝ) - |(c : ℝ) - 2 * (i : ℝ)|) / 2) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hmin_eq i hi]
      _ = (∑ i ∈ Finset.range (c + 1), ((c : ℝ) * (Nat.choose c i : ℝ) -
            (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|)) / 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ((c : ℝ) * (2 : ℝ) ^ c -
            ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|) / 2 := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_choose]
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (c + 1),
      (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hcs := sum_choose_mul_abs_sub_le c
  have hsqrt_pos : 0 < Real.sqrt (c : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hc)
  have hsqrt_ne : Real.sqrt (c : ℝ) ≠ 0 := hsqrt_pos.ne'
  have hsqrt_sq : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = (c : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg c)
  constructor
  · rw [hsum_min]
    have hlow : (3 / (2 : ℝ) ^ c) * (((c : ℝ) * (2 : ℝ) ^ c - (2 : ℝ) ^ c * Real.sqrt c) / 2) ≤
        (3 / (2 : ℝ) ^ c) * (((c : ℝ) * (2 : ℝ) ^ c -
          ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|) / 2) := by
      gcongr
    refine le_trans ?_ hlow
    have heq : ((3 * (c : ℝ)) / 2) * (1 - 1 / Real.sqrt c) =
        (3 / (2 : ℝ) ^ c) * (((c : ℝ) * (2 : ℝ) ^ c - (2 : ℝ) ^ c * Real.sqrt c) / 2) := by
      field_simp; nlinarith [hsqrt_sq]
    exact heq.le
  · rw [hsum_min]
    have hupp : (3 / (2 : ℝ) ^ c) * (((c : ℝ) * (2 : ℝ) ^ c -
          ∑ i ∈ Finset.range (c + 1), (Nat.choose c i : ℝ) * |(c : ℝ) - 2 * (i : ℝ)|) / 2) ≤
        (3 / (2 : ℝ) ^ c) * (((c : ℝ) * (2 : ℝ) ^ c) / 2) := by
      gcongr; linarith
    refine hupp.trans_eq ?_
    field_simp

end BinomialBounds

end Papers.arxiv_2211_11556
