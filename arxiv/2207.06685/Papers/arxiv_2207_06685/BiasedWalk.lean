module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Probability.ContactProcessPhaseTransition.RegularTree
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Infinite
public import TauCeti.Probability.MarkovChain.Recurrence

import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
import PaperLib.Combinatorics.SimpleGraph.KonigRay
import PaperLib.Probability.RandomWalk.ElectricalNetwork.NashWilliams

/-!
# Biased Random Walks on Locally Finite Infinite Graphs and Regular Trees

Formalization of Section 1 of Song He, *Spectral Radius of Biased Random Walks on Regular Trees*
(`arXiv:2207.06685v1`, `Spectral.tex`): metric balls, spheres, and
growth rate $\mathrm{gr}(G) = \liminf_{n \to \infty} M_n^{1/n}$, $\lambda$-biased conductances
and random walk Markov kernel $\mathrm{RW}_\lambda$, Rayleigh monotonicity, irreducibility for
$\lambda > 0$, explicit transition probabilities eq. `(1.1)` on $d$-regular
trees ($d \ge 2$), the critical parameter $\lambda_c(G) \in (0, \infty]$ with $\lambda_c(G) \ge 1$
on locally finite connected infinite graphs, and a concrete witness on
`SimpleGraph.regularTreeGraph 3`.

## Main declarations

- **Spheres and growth rate (`SimpleGraph`)**:
  `Papers.arxiv_2207_06685.mem_metricBall_iff_dist_le`,
  `Papers.arxiv_2207_06685.mem_metricSphere_iff_dist_eq`,
    `Papers.arxiv_2207_06685.graphGrowthRate`,
  `Papers.arxiv_2207_06685.graphGrowthRate_def`,
    `Papers.arxiv_2207_06685.graphGrowthRate_nonneg`,
  `Papers.arxiv_2207_06685.ncard_metricSphere_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.ncard_metricSphere_mul_le_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.tendsto_ncard_metricSphere_rpow_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.graphGrowthRate_of_isTree_isRegularOfDegree`.
- **Biased conductances and walk kernel (`ProbabilityTheory`)**:
  `Papers.arxiv_2207_06685.biasedConductance`, `Papers.arxiv_2207_06685.biasedConductance_def`,
  `Papers.arxiv_2207_06685.biasedConductance_apply_of_adj`,
  `Papers.arxiv_2207_06685.biasedConductance_apply_of_not_adj`,
  `Papers.arxiv_2207_06685.biasedConductance_coe_of_adj`,
  `Papers.arxiv_2207_06685.isConductanceNetwork_biasedConductance`,
  `Papers.arxiv_2207_06685.isLocallyFiniteConductance_biasedConductance`,
  `Papers.arxiv_2207_06685.conductanceSupportGraph_biasedConductance`,
  `Papers.arxiv_2207_06685.biasedConductance_antitone`,
  `Papers.arxiv_2207_06685.effectiveConductanceInf_mono`,
  `Papers.arxiv_2207_06685.effectiveConductanceInf_biasedConductance_antitone`,
  `Papers.arxiv_2207_06685.biasedWalkKernel`, `Papers.arxiv_2207_06685.biasedWalkKernel_def`,
  `Papers.arxiv_2207_06685.instIsMarkovKernelBiasedWalkKernel`,
  `Papers.arxiv_2207_06685.isIrreducible_biasedWalkKernel`,
  `Papers.arxiv_2207_06685.infVertexConductance_biasedConductance_root`,
  `Papers.arxiv_2207_06685.infVertexConductance_biasedConductance_ne_root`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_root`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_parent`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_child`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_real_singleton_of_not_adj`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_one_real_singleton`.
- **Critical parameter and witness**: `Papers.arxiv_2207_06685.biasedCriticalParam`,
  `Papers.arxiv_2207_06685.biasedCriticalParam_def`,
    `Papers.arxiv_2207_06685.one_le_biasedCriticalParam`,
  `Papers.arxiv_2207_06685.biasedCriticalParam_pos`,
  `Papers.arxiv_2207_06685.isTransient_biasedWalkKernel_of_lt_criticalParam`,
  `Papers.arxiv_2207_06685.isRecurrent_biasedWalkKernel_of_criticalParam_lt`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_regularTreeGraph_three_witness`.

## Source correspondence

Corresponds to Section 1 of `Spectral.tex`:
- Balls $B_G(n)$, spheres $\partial B_G(n)$, and growth rate $\mathrm{gr}(G)$:
  `Papers.arxiv_2207_06685.mem_metricBall_iff_dist_le`,
    `Papers.arxiv_2207_06685.mem_metricSphere_iff_dist_eq`,
  `Papers.arxiv_2207_06685.graphGrowthRate`,
  `Papers.arxiv_2207_06685.ncard_metricSphere_mul_le_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.tendsto_ncard_metricSphere_rpow_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.graphGrowthRate_of_isTree_isRegularOfDegree`.
- $\lambda$-biased conductances, $\mathrm{RW}_\lambda$, and eq. `(1.1)`:
  `Papers.arxiv_2207_06685.biasedConductance`, `Papers.arxiv_2207_06685.biasedWalkKernel`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree`,
  `Papers.arxiv_2207_06685.biasedWalkKernel_one_real_singleton`.
- Rayleigh monotonicity, critical parameter $\lambda_c(G) \in (0, \infty]$, and irreducibility:
  `Papers.arxiv_2207_06685.effectiveConductanceInf_mono`,
  `Papers.arxiv_2207_06685.effectiveConductanceInf_biasedConductance_antitone`,
  `Papers.arxiv_2207_06685.biasedCriticalParam`,
    `Papers.arxiv_2207_06685.one_le_biasedCriticalParam`,
  `Papers.arxiv_2207_06685.biasedCriticalParam_pos`,
  `Papers.arxiv_2207_06685.isTransient_biasedWalkKernel_of_lt_criticalParam`,
  `Papers.arxiv_2207_06685.isRecurrent_biasedWalkKernel_of_criticalParam_lt`,
  `Papers.arxiv_2207_06685.isIrreducible_biasedWalkKernel`.

## Formalization Notes

- **Sphere-cardinality submultiplicativity (`Spectral.tex`, line 181)**: the text claims that
  $M_n = |\partial B_G(n)|$ is submultiplicative for every locally finite, connected, infinite
  rooted graph $(G, o)$. A compiling counterexample is proved in
  `Papers.arxiv_2207_06685.ErrataCounterexamples` (`plantedRegularTreeThree`); on $d$-regular
  trees ($d \ge 2$), submultiplicativity and existence of $\lim_{n \to \infty} M_n^{1/n} = d - 1$
  are proved above.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Topology

/-! ### 1. Metric Balls, Spheres, and Growth Rate -/

section SpheresAndGrowth

variable {V : Type*}

/-- On a connected simple graph `G`, membership in the closed metric ball `G.metricBall o n` is
equivalent to `G.dist o x ≤ n`. -/
theorem mem_metricBall_iff_dist_le {G : SimpleGraph V} (hconn : G.Connected) {o x : V} {n : ℕ} :
    x ∈ G.metricBall o n ↔ G.dist o x ≤ n := by
  rw [mem_metricBall_iff, ← (hconn o x).coe_dist_eq_edist, Nat.cast_le]

/-- On a connected simple graph `G`, membership in the metric sphere `G.metricSphere o n` is
equivalent to `G.dist o x = n`. -/
theorem mem_metricSphere_iff_dist_eq {G : SimpleGraph V} (hconn : G.Connected) {o x : V} {n : ℕ} :
    x ∈ G.metricSphere o n ↔ G.dist o x = n := by
  rw [mem_metricSphere_iff, ← (hconn o x).coe_dist_eq_edist, Nat.cast_inj]

/-- The **growth rate** $\mathrm{gr}(G) = \liminf_{n \to \infty} |\partial B_G(n)|^{1/n}$ of a
rooted simple graph `(G, o)`. -/
noncomputable def graphGrowthRate (G : SimpleGraph V) (o : V) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ ((G.metricSphere o n).ncard : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop

/-- Definitional expansion of `Papers.arxiv_2207_06685.graphGrowthRate`. -/
theorem graphGrowthRate_def (G : SimpleGraph V) (o : V) :
    graphGrowthRate G o =
      Filter.liminf (fun n : ℕ ↦ ((G.metricSphere o n).ncard : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop := rfl

/-- The growth rate `graphGrowthRate G o` is unconditionally nonnegative. -/
@[simp]
theorem graphGrowthRate_nonneg (G : SimpleGraph V) (o : V) : 0 ≤ graphGrowthRate G o := by
  rw [graphGrowthRate_def, Filter.liminf_eq]
  exact Real.sSup_nonneg' ⟨0, Filter.Eventually.of_forall fun _ ↦
    Real.rpow_nonneg (Nat.cast_nonneg _) _, le_rfl⟩

private lemma card_childrenFinset_of_isRegularOfDegree_root {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {d : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree d) (o : V) :
    (hTree.childrenFinset o o).card = d := by
  have hch : hTree.childrenFinset o o = T.neighborFinset o := by
    ext w
    simp [hTree.mem_childrenFinset_iff, hTree.isChild_def]
  rw [hch, T.card_neighborFinset_eq_degree, hReg o]

private lemma card_childrenFinset_of_isRegularOfDegree_ne {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {q : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1))
    {o u : V} (hu : u ≠ o) :
    (hTree.childrenFinset o u).card = q := by
  classical
  have hdeg := (T.card_neighborFinset_eq_degree u).trans (hReg u)
  have hpar_not : hTree.treeParent o u ∉ hTree.childrenFinset o u := fun hc ↦
    (hTree.isChild_treeParent hu).ne <| hTree.isAncestor_antisymm
      (hTree.isChild_treeParent hu).isAncestor (hTree.mem_childrenFinset_iff.mp hc).isAncestor
  have hunion : T.neighborFinset u = insert (hTree.treeParent o u) (hTree.childrenFinset o u) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, hTree.mem_childrenFinset_iff]
    exact ⟨fun hadj ↦ ((hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj).elim Or.inr
      fun hp ↦ Or.inl (hTree.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hTree.adj_treeParent hu).symm) IsTree.IsChild.adj⟩
  rw [hunion, Finset.card_insert_of_notMem hpar_not] at hdeg
  omega

private lemma card_levelFinset_of_isTree_isRegularOfDegree {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {q : ℕ} (hTree : T.IsTree) (hReg : T.IsRegularOfDegree (q + 1))
    (o : V) (n : ℕ) :
    (hTree.levelFinset o n).card = if n = 0 then 1 else (q + 1) * q ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero =>
      rw [hTree.card_levelFinset_succ, hTree.levelFinset_zero, Finset.sum_singleton,
        card_childrenFinset_of_isRegularOfDegree_root hTree hReg o]
      simp
    | succ m =>
      rw [hTree.card_levelFinset_succ, Finset.sum_congr rfl fun w hw ↦
        card_childrenFinset_of_isRegularOfDegree_ne hTree hReg fun h ↦ by
          have hd := hTree.mem_levelFinset_iff.mp hw
          rw [h, dist_self] at hd
          omega]
      simp [ih, pow_succ, mul_assoc]

/-- Exact cardinality of the metric sphere of radius `n` around `o` in any locally finite
`d`-regular tree (`2 ≤ d`). -/
theorem ncard_metricSphere_of_isTree_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) (n : ℕ) :
    (T.metricSphere o n).ncard = if n = 0 then 1 else d * (d - 1) ^ (n - 1) := by
  have hq : d = (d - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hReg' : T.IsRegularOfDegree ((d - 1) + 1) := hq ▸ hReg
  have hset : T.metricSphere o n = (hTree.levelFinset o n : Set V) := by
    ext x
    rw [Finset.mem_coe, hTree.mem_levelFinset_iff, mem_metricSphere_iff_dist_eq hTree.connected]
  rw [hset, Set.ncard_coe_finset, card_levelFinset_of_isTree_isRegularOfDegree hTree hReg' o n,
    ← hq]

/-- Submultiplicativity of sphere cardinalities $M_{m + n} \le M_m M_n$ on any locally finite
`d`-regular tree (`2 ≤ d`). -/
theorem ncard_metricSphere_mul_le_of_isTree_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) (m n : ℕ) :
    (T.metricSphere o (m + n)).ncard ≤
      (T.metricSphere o m).ncard * (T.metricSphere o n).ncard := by
  rw [ncard_metricSphere_of_isTree_isRegularOfDegree hTree hReg hd o (m + n),
    ncard_metricSphere_of_isTree_isRegularOfDegree hTree hReg hd o m,
    ncard_metricSphere_of_isTree_isRegularOfDegree hTree hReg hd o n]
  rcases m with _ | m
  · simp
  · rcases n with _ | n
    · simp
    · have hexp : m + 1 + (n + 1) - 1 = m + n + 1 := by omega
      simp only [Nat.add_eq_zero_iff, Nat.succ_ne_zero, false_and, ↓reduceIte,
        Nat.add_sub_cancel, hexp]
      have hpow : (d - 1) ^ (m + n + 1) = (d - 1) * (d - 1) ^ m * (d - 1) ^ n := by
        rw [pow_add, pow_succ, mul_assoc]
        ring
      rw [hpow]
      calc d * ((d - 1) * (d - 1) ^ m * (d - 1) ^ n)
          = (d * (d - 1)) * (d - 1) ^ m * (d - 1) ^ n := by ring
        _ ≤ (d * d) * (d - 1) ^ m * (d - 1) ^ n := by
          gcongr
          omega
        _ = d * (d - 1) ^ m * (d * (d - 1) ^ n) := by ring

/-- Convergence of the $n$-th roots $|\partial B_T(n)|^{1/n} \to d - 1$ on any locally finite
`d`-regular tree (`2 ≤ d`). -/
theorem tendsto_ncard_metricSphere_rpow_of_isTree_isRegularOfDegree {T : SimpleGraph V}
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    (o : V) :
    Filter.Tendsto (fun n : ℕ ↦ ((T.metricSphere o n).ncard : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((d - 1 : ℕ) : ℝ)) := by
  let q : ℝ := ((d - 1 : ℕ) : ℝ)
  let c : ℝ := (d : ℝ) / q
  have hq : 0 < q := Nat.cast_pos.mpr (by omega)
  have hc : 0 < c := div_pos (Nat.cast_pos.mpr (by omega)) hq
  have hconst : Filter.Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹) * q) Filter.atTop (nhds q) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hpow : Filter.Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds (c ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hc.ne').tendsto.comp hinv
    simpa [Real.rpow_zero] using hpow.mul_const q
  refine Filter.Tendsto.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩) hconst
  dsimp only
  have hn0 : n ≠ 0 := by omega
  rw [ncard_metricSphere_of_isTree_isRegularOfDegree hTree hReg hd o n,
    ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
  push_cast
  have hmul : (d : ℝ) * q ^ (n - 1) = c * q ^ n := by
    have hpow : q ^ n = q * q ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
    rw [hpow]
    dsimp only [c]
    field_simp [hq.ne']
  rw [hmul, Real.mul_rpow hc.le (pow_nonneg hq.le n), ← Real.rpow_natCast q n,
    ← Real.rpow_mul hq.le, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), Real.rpow_one]

/-- The growth rate of any locally finite `d`-regular tree (`2 ≤ d`) equals `d - 1`. -/
theorem graphGrowthRate_of_isTree_isRegularOfDegree {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) :
    graphGrowthRate T o = (d - 1 : ℝ) := by
  rw [graphGrowthRate_def,
    (tendsto_ncard_metricSphere_rpow_of_isTree_isRegularOfDegree hTree hReg hd o).liminf_eq,
    Nat.cast_sub (by omega), Nat.cast_one]

end SpheresAndGrowth


open SimpleGraph

/-! ### 2. Biased Conductances, Rayleigh Monotonicity, and Markov Kernel -/

section BiasedConductance

variable {V : Type*}

/-- The **$\lambda$-biased conductance** on a rooted simple graph `(G, o)`, assigning conductance
$\lambda^{-\min(|x|, |y|)}$ to every edge `G.Adj x y` and `0` to non-edges. -/
noncomputable def biasedConductance (G : SimpleGraph V) (o : V) (lam : ℝ) (x y : V) : ℝ≥0 := by
  classical
  exact if G.Adj x y then
    Real.toNNReal (lam ^ (-((min (G.dist o x) (G.dist o y) : ℕ) : ℤ)))
  else 0

/-- Definitional expansion of `Papers.arxiv_2207_06685.biasedConductance`. -/
theorem biasedConductance_def (G : SimpleGraph V) (o : V) (lam : ℝ) (x y : V) :
    biasedConductance G o lam x y =
      @ite ℝ≥0 (G.Adj x y) (Classical.propDecidable (G.Adj x y))
        (Real.toNNReal (lam ^ (-((min (G.dist o x) (G.dist o y) : ℕ) : ℤ)))) 0 := rfl

/-- Evaluation of `biasedConductance` on an adjacent pair `G.Adj x y`. -/
@[simp, grind =]
theorem biasedConductance_apply_of_adj {G : SimpleGraph V} {o : V} {lam : ℝ} {x y : V}
    (hadj : G.Adj x y) :
    biasedConductance G o lam x y =
      Real.toNNReal (lam ^ (-((min (G.dist o x) (G.dist o y) : ℕ) : ℤ))) := by
  classical
  exact (biasedConductance_def G o lam x y).trans (ite_eq_left_iff.mpr fun h ↦ absurd hadj h)

/-- Evaluation of `biasedConductance` on a non-adjacent pair `¬ G.Adj x y`. -/
@[simp, grind =]
theorem biasedConductance_apply_of_not_adj {G : SimpleGraph V} {o : V} {lam : ℝ} {x y : V}
    (hadj : ¬ G.Adj x y) :
    biasedConductance G o lam x y = 0 := by
  classical
  exact (biasedConductance_def G o lam x y).trans (ite_eq_right_iff.mpr fun h ↦ absurd h hadj)

/-- Real-valued formula for `biasedConductance` on an adjacent pair when `0 < lam`. -/
theorem biasedConductance_coe_of_adj {G : SimpleGraph V} {o : V} {lam : ℝ} (hlam : 0 < lam)
    {x y : V} (hadj : G.Adj x y) :
    (biasedConductance G o lam x y : ℝ) =
      lam ^ (-((min (G.dist o x) (G.dist o y) : ℕ) : ℤ)) := by
  rw [biasedConductance_apply_of_adj hadj, Real.coe_toNNReal _ (zpow_nonneg hlam.le _)]

/-- For any `G`, `o`, and `lam`, `biasedConductance G o lam` is a symmetric conductance network. -/
theorem isConductanceNetwork_biasedConductance (G : SimpleGraph V) (o : V) (lam : ℝ) :
    IsConductanceNetwork (biasedConductance G o lam) := by
  rw [isConductanceNetwork_iff]
  intro x y
  by_cases h : G.Adj x y
  · rw [biasedConductance_apply_of_adj h, biasedConductance_apply_of_adj h.symm, min_comm]
  · rw [biasedConductance_apply_of_not_adj h,
      biasedConductance_apply_of_not_adj fun hyx ↦ h hyx.symm]

/-- On any locally finite simple graph `G`, `biasedConductance G o lam` is a locally finite
conductance network. -/
theorem isLocallyFiniteConductance_biasedConductance (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) (lam : ℝ) :
    IsLocallyFiniteConductance (biasedConductance G o lam) := by
  rw [isLocallyFiniteConductance_iff]
  refine ⟨isConductanceNetwork_biasedConductance G o lam, fun x ↦ ?_⟩
  refine (G.neighborFinset x).finite_toSet.subset fun y hy ↦ ?_
  rw [Finset.mem_coe, mem_neighborFinset]
  by_contra hnot
  exact hy (by simp [biasedConductance_apply_of_not_adj hnot])

/-- For `0 < lam`, the support graph of `biasedConductance G o lam` is `G`. -/
theorem conductanceSupportGraph_biasedConductance (G : SimpleGraph V) (o : V) {lam : ℝ}
    (hlam : 0 < lam) :
    conductanceSupportGraph (biasedConductance G o lam) = G := by
  ext x y
  rw [conductanceSupportGraph_adj]
  constructor
  · rintro ⟨_, hpos⟩
    by_contra hnot
    rcases hpos with hxy | hyx
    · rw [biasedConductance_apply_of_not_adj hnot] at hxy
      exact lt_irrefl _ hxy
    · rw [biasedConductance_apply_of_not_adj (fun h ↦ hnot h.symm)] at hyx
      exact lt_irrefl _ hyx
  · intro hadj
    refine ⟨hadj.ne, Or.inl ?_⟩
    rw [← NNReal.coe_pos, biasedConductance_coe_of_adj hlam hadj]
    exact zpow_pos hlam _

/-- Edgewise antitonicity of `biasedConductance G o lam` in `lam > 0`. -/
theorem biasedConductance_antitone (G : SimpleGraph V) (o : V) {lam₁ lam₂ : ℝ} (hlam1 : 0 < lam₁)
    (hlam : lam₁ ≤ lam₂) (x y : V) :
    biasedConductance G o lam₂ x y ≤ biasedConductance G o lam₁ x y := by
  by_cases hadj : G.Adj x y
  · rw [← NNReal.coe_le_coe, biasedConductance_coe_of_adj (hlam1.trans_le hlam) hadj,
      biasedConductance_coe_of_adj hlam1 hadj]
    simp only [zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hlam1 _) (pow_le_pow_left₀ hlam1.le hlam _)
  · rw [biasedConductance_apply_of_not_adj hadj, biasedConductance_apply_of_not_adj hadj]

/-- **Rayleigh monotonicity** for effective conductance to infinity: if `c₁ ≤ c₂` edgewise and
`c₂` is locally finite, then `effectiveConductanceInf c₁ a ≤ effectiveConductanceInf c₂ a`. -/
theorem effectiveConductanceInf_mono {c₁ c₂ : V → V → ℝ≥0} (hc₂ : IsLocallyFiniteConductance c₂)
    (hle : ∀ x y, c₁ x y ≤ c₂ x y) (a : V) :
    effectiveConductanceInf c₁ a ≤ effectiveConductanceInf c₂ a := by
  classical
  have hne : {e : ℝ | ∃ f : V → ℝ, f a = 1 ∧ (Function.support f).Finite ∧
      e = infNetworkEnergy c₂ f}.Nonempty := by
    refine ⟨_, fun x ↦ if x = a then 1 else 0, by simp, (Set.finite_singleton a).subset ?_, rfl⟩
    intro x hx
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hx
    exact Set.mem_singleton_iff.mpr hx
  conv_rhs => rw [effectiveConductanceInf_def]
  refine le_csInf hne ?_
  rintro _ ⟨f, hfa, hf_fin, rfl⟩
  refine (effectiveConductanceInf_le_infNetworkEnergy c₁ hfa hf_fin).trans ?_
  let S : Finset V := hf_fin.toFinset ∪ hf_fin.toFinset.biUnion fun x ↦
    (hc₂.finite_support x).toFinset
  have hS : Function.support f ⊆ (S : Set V) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr hx))
  have hnb : ∀ x ∈ Function.support f, Function.support (c₂ x) ⊆ (S : Set V) := fun x hx y hy ↦
    Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨x, hf_fin.mem_toFinset.mpr hx,
        (hc₂.finite_support x).mem_toFinset.mpr hy⟩))
  have hzero₁ : ∀ x y : V, x ∉ S ∨ y ∉ S → (c₁ x y : ℝ) * (f x - f y) ^ 2 = 0 := by
    intro x y hxy
    by_cases hfx : f x = 0
    · by_cases hfy : f y = 0
      · simp [hfx, hfy]
      · have hyf : y ∈ Function.support f := by simpa [Function.mem_support] using hfy
        have hc₂0 : c₂ y x = 0 := by
          by_contra hne'
          exact hxy.resolve_right (not_not.mpr (hS hyf))
            (hnb y hyf (by simpa [Function.mem_support] using hne'))
        simp [le_antisymm ((hle x y).trans (by rw [hc₂.symm, hc₂0])) zero_le]
    · have hxf : x ∈ Function.support f := by simpa [Function.mem_support] using hfx
      have hc₂0 : c₂ x y = 0 := by
        by_contra hne'
        exact hxy.resolve_left (not_not.mpr (hS hxf))
          (hnb x hxf (by simpa [Function.mem_support] using hne'))
      simp [le_antisymm ((hle x y).trans (by rw [hc₂0])) zero_le]
  have hE₁ : infNetworkEnergy c₁ f =
      (1 / 2 : ℝ) * ∑ x ∈ S, ∑ y ∈ S, (c₁ x y : ℝ) * (f x - f y) ^ 2 := by
    rw [infNetworkEnergy_def]
    congr 1
    have hinner : ∀ x : V, (∑ᶠ y : V, (c₁ x y : ℝ) * (f x - f y) ^ 2) =
        if x ∈ S then ∑ y ∈ S, (c₁ x y : ℝ) * (f x - f y) ^ 2 else 0 := fun x ↦ by
      split_ifs with hxS
      · exact finsum_eq_sum_of_support_subset _ fun y hy ↦ by
          by_contra hyS; exact hy (hzero₁ x y (Or.inr hyS))
      · exact finsum_eq_zero_of_forall_eq_zero fun y ↦ hzero₁ x y (Or.inl hxS)
    simp_rw [hinner]
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun x hx ↦ by
      by_contra hxS
      exact hx (ite_eq_right_iff.mpr fun h ↦ absurd h (fun h' ↦ hxS (Finset.mem_coe.mpr h')))]
    exact Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h
  rw [hE₁, infNetworkEnergy_eq_half_sum_of_support_subset hc₂ hS hnb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hle x y)) (sq_nonneg _)

/-- Rayleigh monotonicity for `biasedConductance`:
`effectiveConductanceInf (biasedConductance G o lam) a` is antitone in `lam > 0`. -/
theorem effectiveConductanceInf_biasedConductance_antitone (G : SimpleGraph V) [G.LocallyFinite]
    (o : V) {lam₁ lam₂ : ℝ} (hlam1 : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (a : V) :
    effectiveConductanceInf (biasedConductance G o lam₂) a ≤
      effectiveConductanceInf (biasedConductance G o lam₁) a :=
  effectiveConductanceInf_mono (isLocallyFiniteConductance_biasedConductance G o lam₁)
    (biasedConductance_antitone G o hlam1 hlam) a

private lemma infVertexConductance_biasedConductance_pos_of_adj {G : SimpleGraph V}
    [G.LocallyFinite] (o : V) {lam : ℝ} (hlam : 0 < lam) {x y : V} (hadj : G.Adj x y) :
    0 < infVertexConductance (biasedConductance G o lam) x := by
  have hcpos : 0 < (biasedConductance G o lam x y : ℝ) := by
    rw [biasedConductance_coe_of_adj hlam hadj]
    exact zpow_pos hlam _
  exact hcpos.trans_le (le_infVertexConductance (biasedConductance G o lam)
    ((isLocallyFiniteConductance_biasedConductance G o lam).finite_support x) y)

end BiasedConductance

section BiasedKernel

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The **$\lambda$-biased random walk Markov kernel** $\mathrm{RW}_\lambda$ on a countable
measurable graph `(G, o)`, defined as `infConductanceKernel (biasedConductance G o lam)`. -/
noncomputable def biasedWalkKernel (G : SimpleGraph V) (o : V) (lam : ℝ) : Kernel V V :=
  infConductanceKernel (biasedConductance G o lam)

/-- Definitional expansion of `Papers.arxiv_2207_06685.biasedWalkKernel`. -/
theorem biasedWalkKernel_def (G : SimpleGraph V) (o : V) (lam : ℝ) :
    biasedWalkKernel G o lam = infConductanceKernel (biasedConductance G o lam) := rfl

/-- `biasedWalkKernel G o lam` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelBiasedWalkKernel (G : SimpleGraph V) (o : V) (lam : ℝ) :
    IsMarkovKernel (biasedWalkKernel G o lam) := by
  rw [biasedWalkKernel_def]
  infer_instance

/-- **Irreducibility of $\mathrm{RW}_\lambda$**: on any locally finite connected graph `G`, for
every `lam > 0`, `biasedWalkKernel G o lam` is irreducible with respect to `Measure.count`. -/
theorem isIrreducible_biasedWalkKernel {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (o : V) {lam : ℝ} (hlam : 0 < lam) :
    Kernel.IsIrreducible Measure.count (biasedWalkKernel G o lam) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  obtain ⟨p⟩ := hconn x y
  rw [biasedWalkKernel_def]
  induction p with
  | nil => exact Kernel.Reaches.refl _
  | @cons u v w huv _ ih =>
    refine Kernel.Reaches.trans ?_ ih
    apply Kernel.reaches_of_pos
    have hfin := (isLocallyFiniteConductance_biasedConductance G o lam).finite_support u
    have hpos := infVertexConductance_biasedConductance_pos_of_adj o hlam huv
    rw [infConductanceKernel_apply_singleton_of_pos hfin hpos]
    refine ENNReal.ofReal_pos.mpr (div_pos ?_ hpos)
    rw [biasedConductance_coe_of_adj hlam huv]
    exact zpow_pos hlam _

end BiasedKernel

/-! ### 3. Explicit Transition Probabilities `(1.1)` on $d$-Regular Trees -/

section RegularTreeFormula

private lemma biasedConductance_root_eq_one {V : Type*} {T : SimpleGraph V} {o u : V}
    {lam : ℝ} (hlam : 0 < lam) (hadj : T.Adj o u) :
    (biasedConductance T o lam o u : ℝ) = 1 := by
  rw [biasedConductance_coe_of_adj hlam hadj, dist_self, Nat.zero_min, Nat.cast_zero, neg_zero,
    zpow_zero]

private lemma biasedConductance_treeParent_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o v : V} (hv : v ≠ o) {lam : ℝ} (hlam : 0 < lam) :
    (biasedConductance T o lam v (hTree.treeParent o v) : ℝ) =
      lam * lam ^ (-(T.dist o v : ℤ)) := by
  have hchild := hTree.isChild_treeParent hv
  have hadj : T.Adj v (hTree.treeParent o v) := hchild.adj.symm
  have hdist := (hTree.isChild_iff_adj_and_dist_eq.mp hchild).2
  have hmin :
      min (T.dist o v) (T.dist o (hTree.treeParent o v)) = T.dist o (hTree.treeParent o v) :=
    min_eq_right (by omega)
  rw [biasedConductance_coe_of_adj hlam hadj, hmin]
  have hexp : -(T.dist o (hTree.treeParent o v) : ℤ) = 1 + -(T.dist o v : ℤ) := by
    omega
  rw [hexp, zpow_add₀ hlam.ne', zpow_one]

private lemma biasedConductance_child_eq {V : Type*} {T : SimpleGraph V} (hTree : T.IsTree)
    {o v u : V} (hchild : hTree.IsChild o v u) {lam : ℝ} (hlam : 0 < lam) :
    (biasedConductance T o lam v u : ℝ) = lam ^ (-(T.dist o v : ℤ)) := by
  have hdist := (hTree.isChild_iff_adj_and_dist_eq.mp hchild).2
  have hmin : min (T.dist o v) (T.dist o u) = T.dist o v := min_eq_left (by omega)
  rw [biasedConductance_coe_of_adj hlam hchild.adj, hmin]

/-- Root vertex conductance $\pi_\lambda(o) = d$ at the root `o` of any locally finite
`d`-regular graph (`0 < lam`). -/
theorem infVertexConductance_biasedConductance_root {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V) {lam : ℝ} (hlam : 0 < lam) :
    infVertexConductance (biasedConductance T o lam) o = d := by
  have hsupp : Function.support (biasedConductance T o lam o) ⊆ (T.neighborFinset o : Set V) := by
    intro u hu
    rw [Finset.mem_coe, mem_neighborFinset]
    by_contra hnot
    exact hu (by simp [biasedConductance_apply_of_not_adj hnot])
  rw [infVertexConductance_eq_sum _ o hsupp]
  calc ∑ u ∈ T.neighborFinset o, (biasedConductance T o lam o u : ℝ)
      = ∑ _u ∈ T.neighborFinset o, (1 : ℝ) :=
        Finset.sum_congr rfl fun u hu ↦
          biasedConductance_root_eq_one hlam ((mem_neighborFinset ..).mp hu)
    _ = ((T.neighborFinset o).card : ℝ) := by simp
    _ = d := by rw [T.card_neighborFinset_eq_degree o, hReg o]

/-- Non-root vertex conductance $\pi_\lambda(v) = (d + \lambda - 1) \lambda^{-|v|}$ on a
locally finite $d$-regular tree (`0 < lam`). -/
theorem infVertexConductance_biasedConductance_ne_root {V : Type*} {T : SimpleGraph V}
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {v : V} (hv : v ≠ o) :
    infVertexConductance (biasedConductance T o lam) v =
      ((d : ℝ) + lam - 1) * lam ^ (-(T.dist o v : ℤ)) := by
  classical
  have hsupp : Function.support (biasedConductance T o lam v) ⊆ (T.neighborFinset v : Set V) := by
    intro u hu
    rw [Finset.mem_coe, mem_neighborFinset]
    by_contra hnot
    exact hu (by simp [biasedConductance_apply_of_not_adj hnot])
  let p := hTree.treeParent o v
  have hp_mem : p ∈ T.neighborFinset v := (mem_neighborFinset ..).mpr (hTree.adj_treeParent hv).symm
  have hd_pos : 1 ≤ d := by
    have hcard : 1 ≤ (T.neighborFinset v).card := Finset.card_pos.mpr ⟨p, hp_mem⟩
    rwa [T.card_neighborFinset_eq_degree v, hReg v] at hcard
  have hsplit := Finset.add_sum_erase (T.neighborFinset v)
    (fun u ↦ (biasedConductance T o lam v u : ℝ)) hp_mem
  have hchildren : ∑ u ∈ (T.neighborFinset v).erase p, (biasedConductance T o lam v u : ℝ) =
      ((d - 1 : ℕ) : ℝ) * lam ^ (-(T.dist o v : ℤ)) := by
    have hterm : ∀ u ∈ (T.neighborFinset v).erase p,
        (biasedConductance T o lam v u : ℝ) = lam ^ (-(T.dist o v : ℤ)) := by
      intro u hu
      obtain ⟨hne, hadj⟩ := Finset.mem_erase.mp hu
      have hadj' := (mem_neighborFinset ..).mp hadj
      rcases (hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj' with hchild | hpar
      · exact biasedConductance_child_eq hTree hchild hlam
      · exfalso
        exact hne ((hTree.treeParent_eq_iff hv).mpr hpar).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem hp_mem, T.card_neighborFinset_eq_degree v, hReg v]
  rw [infVertexConductance_eq_sum _ v hsupp, ← hsplit, hchildren,
    biasedConductance_treeParent_eq hTree hv hlam, Nat.cast_sub hd_pos, Nat.cast_one]
  ring

/-- Transition probability eq. `(1.1)` of `biasedWalkKernel` at the root `o`. -/
theorem biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_root {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V}
    [T.LocallyFinite] {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {u : V} (hadj : T.Adj o u) :
    (biasedWalkKernel T o lam o).real {u} = 1 / (d : ℝ) := by
  have hfin := (isLocallyFiniteConductance_biasedConductance T o lam).finite_support o
  have hpos := infVertexConductance_biasedConductance_pos_of_adj o hlam hadj
  rw [biasedWalkKernel_def, infConductanceKernel_real_singleton_of_pos hfin hpos,
    biasedConductance_root_eq_one hlam hadj,
    infVertexConductance_biasedConductance_root hReg o hlam]

/-- Transition probability eq. `(1.1)` of `biasedWalkKernel` toward the root from `v ≠ o`. -/
theorem biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_parent {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V}
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {v u : V} (hv : v ≠ o) (hadj : T.Adj v u)
    (hsph : u ∈ T.metricSphere o (T.dist o v - 1)) :
    (biasedWalkKernel T o lam v).real {u} = lam / ((d : ℝ) + lam - 1) := by
  have hdist_u : T.dist o u = T.dist o v - 1 :=
    (mem_metricSphere_iff_dist_eq hTree.connected).mp hsph
  have hpar_eq : u = hTree.treeParent o v := by
    rcases (hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj with hchild | hpar
    · have hdist_c := (hTree.isChild_iff_adj_and_dist_eq.mp hchild).2
      omega
    · exact ((hTree.treeParent_eq_iff hv).mpr hpar).symm
  subst hpar_eq
  have hfin := (isLocallyFiniteConductance_biasedConductance T o lam).finite_support v
  have hpos := infVertexConductance_biasedConductance_pos_of_adj o hlam hadj
  have hpow_ne : lam ^ (-(T.dist o v : ℤ)) ≠ 0 := (zpow_pos hlam _).ne'
  rw [biasedWalkKernel_def, infConductanceKernel_real_singleton_of_pos hfin hpos,
    biasedConductance_treeParent_eq hTree hv hlam,
    infVertexConductance_biasedConductance_ne_root hTree hReg o hlam hv]
  field_simp [hpow_ne]

/-- Transition probability eq. `(1.1)` of `biasedWalkKernel` away from the root at `v ≠ o`. -/
theorem biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_child {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V}
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {v u : V} (hv : v ≠ o) (hadj : T.Adj v u)
    (hsph : u ∉ T.metricSphere o (T.dist o v - 1)) :
    (biasedWalkKernel T o lam v).real {u} = 1 / ((d : ℝ) + lam - 1) := by
  have hdist_u : T.dist o u ≠ T.dist o v - 1 := by
    rwa [mem_metricSphere_iff_dist_eq hTree.connected] at hsph
  have hchild : hTree.IsChild o v u := by
    rcases (hTree.adj_iff_isChild_or_isChild (o := o)).mp hadj with hchild | hpar
    · exact hchild
    · exfalso
      have hdist_p := (hTree.isChild_iff_adj_and_dist_eq.mp hpar).2
      have hpos_v : 0 < T.dist o v := hTree.connected.pos_dist_of_ne hv.symm
      exact hdist_u (by omega)
  have hfin := (isLocallyFiniteConductance_biasedConductance T o lam).finite_support v
  have hpos := infVertexConductance_biasedConductance_pos_of_adj o hlam hadj
  have hpow_ne : lam ^ (-(T.dist o v : ℤ)) ≠ 0 := (zpow_pos hlam _).ne'
  rw [biasedWalkKernel_def, infConductanceKernel_real_singleton_of_pos hfin hpos,
    biasedConductance_child_eq hTree hchild hlam,
    infVertexConductance_biasedConductance_ne_root hTree hReg o hlam hv]
  field_simp [hpow_ne]

/-- **Transition probabilities eq. `(1.1)`** of $\mathrm{RW}_\lambda$ on any
locally finite $d$-regular tree (`0 < lam`). -/
theorem biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V}
    [T.LocallyFinite] (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d)
    (o : V) {lam : ℝ} (hlam : 0 < lam) {v u : V} (hadj : T.Adj v u) :
    (biasedWalkKernel T o lam v).real {u} =
      @ite ℝ (v = o) (Classical.propDecidable _) (1 / (d : ℝ))
        (@ite ℝ (u ∈ T.metricSphere o (T.dist o v - 1)) (Classical.propDecidable _)
          (lam / ((d : ℝ) + lam - 1)) (1 / ((d : ℝ) + lam - 1))) := by
  classical
  by_cases hvo : v = o
  · subst hvo
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    exact biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_root hReg v hlam hadj
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvo]
    by_cases hsph : u ∈ T.metricSphere o (T.dist o v - 1)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hsph h]
      exact biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_parent
        hTree hReg o hlam hvo hadj hsph
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsph]
      exact biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree_child
        hTree hReg o hlam hvo hadj hsph

/-- Non-adjacent pairs have transition probability `0` under `biasedWalkKernel G o lam` whenever
`0 < lam` and `0 < G.degree v`. -/
theorem biasedWalkKernel_real_singleton_of_not_adj {V : Type*}
    [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V}
    [G.LocallyFinite] (o : V) {lam : ℝ} (hlam : 0 < lam) {v u : V}
    (hdeg : 0 < G.degree v) (hadj : ¬ G.Adj v u) :
    (biasedWalkKernel G o lam v).real {u} = 0 := by
  rw [← G.card_neighborFinset_eq_degree, Finset.card_pos] at hdeg
  obtain ⟨w, hw⟩ := hdeg
  have hfin := (isLocallyFiniteConductance_biasedConductance G o lam).finite_support v
  have hpos :=
    infVertexConductance_biasedConductance_pos_of_adj o hlam ((mem_neighborFinset ..).mp hw)
  rw [biasedWalkKernel_def, infConductanceKernel_real_singleton_of_pos hfin hpos,
    biasedConductance_apply_of_not_adj hadj, NNReal.coe_zero, zero_div]

/-- At `lam = 1`, `biasedWalkKernel G o 1` agrees with the simple random walk on `G`, assigning
probability `1 / G.degree v` to every neighbor `u` of `v`. -/
theorem biasedWalkKernel_one_real_singleton {V : Type*} [Countable V] [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} [G.LocallyFinite] (o : V) {v u : V}
    (hadj : G.Adj v u) :
    (biasedWalkKernel G o 1 v).real {u} = 1 / (G.degree v : ℝ) := by
  have hsupp : Function.support (biasedConductance G o 1 v) ⊆ (G.neighborFinset v : Set V) := by
    intro w hw
    rw [Finset.mem_coe, mem_neighborFinset]
    by_contra hnot
    exact hw (by simp [biasedConductance_apply_of_not_adj hnot])
  have hpi : infVertexConductance (biasedConductance G o 1) v = (G.degree v : ℝ) := by
    rw [infVertexConductance_eq_sum _ v hsupp]
    calc ∑ w ∈ G.neighborFinset v, (biasedConductance G o 1 v w : ℝ)
        = ∑ _w ∈ G.neighborFinset v, (1 : ℝ) :=
          Finset.sum_congr rfl fun w hw ↦ by
            rw [biasedConductance_coe_of_adj zero_lt_one ((mem_neighborFinset ..).mp hw), one_zpow]
      _ = ((G.neighborFinset v).card : ℝ) := by simp
      _ = (G.degree v : ℝ) := by rw [G.card_neighborFinset_eq_degree v]
  have hfin := (isLocallyFiniteConductance_biasedConductance G o 1).finite_support v
  have hpos := infVertexConductance_biasedConductance_pos_of_adj o zero_lt_one hadj
  rw [biasedWalkKernel_def, infConductanceKernel_real_singleton_of_pos hfin hpos,
    biasedConductance_coe_of_adj zero_lt_one hadj, one_zpow, hpi]

end RegularTreeFormula

/-! ### 4. Critical Parameter $\lambda_c(G) \in (0, \infty]$ and Phase Separation -/

section CriticalParameter

private lemma exists_adj_dist_add_one_of_ne {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (o : V) {v : V} (hv : v ≠ o) :
    ∃ u : V, G.Adj u v ∧ G.dist o u + 1 = G.dist o v := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist o v
  have hp_not_nil : ¬ p.reverse.Nil := Walk.not_nil_of_ne hv
  let u : V := p.reverse.snd
  have hadj : G.Adj v u := p.reverse.adj_snd hp_not_nil
  refine ⟨u, hadj.symm, ?_⟩
  have hlen : p.reverse.tail.length + 1 = G.dist o v := by
    rw [p.reverse.length_tail_add_one hp_not_nil, Walk.length_reverse, hp]
  have hdu : G.dist o u ≤ p.reverse.tail.length := by
    rw [← Walk.length_reverse]
    exact G.dist_le p.reverse.tail.reverse
  have htri : G.dist o v ≤ G.dist o u + G.dist u v := hconn.dist_triangle
  rw [G.dist_eq_one_iff_adj.mpr hadj.symm] at htri
  omega

private noncomputable def bfsParent {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (o v : V) : V := by
  classical
  exact if hv : v = o then o else Classical.choose (exists_adj_dist_add_one_of_ne hconn o hv)

private lemma bfsParent_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (o : V) {v : V}
    (hv : v ≠ o) :
    G.Adj (bfsParent hconn o v) v ∧ G.dist o (bfsParent hconn o v) + 1 = G.dist o v := by
  classical
  simpa [bfsParent, hv] using Classical.choose_spec (exists_adj_dist_add_one_of_ne hconn o hv)

private def bfsSpanningGraph {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    SimpleGraph V where
  Adj u v := (v ≠ o ∧ u = bfsParent hconn o v) ∨ (u ≠ o ∧ v = bfsParent hconn o u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
    · have h1 := (bfsParent_adj hconn o hu).1
      rw [← heq] at h1
      exact h1.ne rfl
    · have h1 := (bfsParent_adj hconn o hu).1
      rw [← heq] at h1
      exact h1.ne rfl⟩

private lemma bfsSpanningGraph_le {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) (o : V) :
    bfsSpanningGraph hconn o ≤ G := by
  intro u v huv
  rcases huv with ⟨hv, rfl⟩ | ⟨hu, rfl⟩
  · exact (bfsParent_adj hconn o hv).1
  · exact (bfsParent_adj hconn o hu).1.symm

private lemma connected_bfsSpanningGraph {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (o : V) :
    (bfsSpanningGraph hconn o).Connected := by
  have hreach : ∀ n : ℕ, ∀ v : V, G.dist o v = n →
      (bfsSpanningGraph hconn o).Reachable o v := by
    intro n
    induction n with
    | zero =>
      intro v hv
      rw [hconn.dist_eq_zero_iff.mp hv]
    | succ n ih =>
      intro v hv
      have hvo : v ≠ o := fun h ↦ by rw [h, SimpleGraph.dist_self] at hv; omega
      have hpar := (bfsParent_adj hconn o hvo).2
      have hreach_par := ih (bfsParent hconn o v) (by omega)
      exact hreach_par.trans (Adj.reachable (Or.inl ⟨hvo, rfl⟩))
  have _ : Nonempty V := hconn.nonempty
  exact ⟨fun u v ↦ (hreach _ u rfl).symm.trans (hreach _ v rfl)⟩

private lemma exists_geodesic_tail_ray {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) [Infinite V] (o : V) :
    ∃ r : ℕ → V, G.IsRay r ∧ ∀ n : ℕ, G.dist o (r n) = G.dist o (r 0) + n := by
  have _ : (bfsSpanningGraph hconn o).LocallyFinite := fun v ↦
    ((Set.toFinite (G.neighborSet v)).subset fun _ hw ↦ bfsSpanningGraph_le hconn o hw).fintype
  have hconnB := connected_bfsSpanningGraph hconn o
  rcases hconnB.exists_infinite_neighborSet_or_exists_isRay with ⟨v, hv⟩ | ⟨r, hr⟩
  · exact absurd (Set.toFinite ((bfsSpanningGraph hconn o).neighborSet v)) hv
  · have hne : (Set.range fun k : ℕ ↦ G.dist o (r k)).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨N, hN⟩ := Nat.sInf_mem hne
    dsimp only at hN
    have hmin : ∀ k : ℕ, G.dist o (r N) ≤ G.dist o (r k) := fun k ↦ by
      rw [hN]
      exact Nat.sInf_le ⟨k, rfl⟩
    have hstep : ∀ k : ℕ, G.dist o (r (N + k)) = G.dist o (r N) + k ∧
        (0 < k → r (N + k) ≠ o ∧ bfsParent hconn o (r (N + k)) = r (N + (k - 1))) := by
      intro k
      induction k with
      | zero => exact ⟨by simp, fun h ↦ absurd h (Nat.lt_irrefl 0)⟩
      | succ k ih =>
        have hadj := hr.2 (N + k)
        change (bfsSpanningGraph hconn o).Adj (r (N + k)) (r (N + (k + 1))) at hadj
        rcases hadj with ⟨hne_o, hpar_eq⟩ | ⟨hne_o, hpar_eq⟩
        · have hdist := (bfsParent_adj hconn o hne_o).2
          rw [← hpar_eq, ih.1] at hdist
          exact ⟨by omega, fun _ ↦ ⟨hne_o, hpar_eq.symm⟩⟩
        · exfalso
          have hdist := (bfsParent_adj hconn o hne_o).2
          rw [← hpar_eq] at hdist
          cases k with
          | zero =>
            have hle := hmin (N + 1)
            simp only [Nat.add_zero, Nat.zero_add] at hdist
            omega
          | succ m =>
            have hprev := (ih.2 (Nat.succ_pos m)).2
            have heq : r (N + (m + 2)) = r (N + m) := hpar_eq.trans hprev
            have := hr.1 heq
            omega
    refine ⟨fun n ↦ r (N + n), ⟨hr.1.comp (add_right_injective N), fun n ↦ ?_⟩, fun n ↦ ?_⟩
    · exact bfsSpanningGraph_le hconn o (by simpa [Nat.add_assoc] using hr.2 (N + n))
    · simpa using (hstep n).1

variable {V : Type*} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- The **critical parameter** $\lambda_c(G)$ of the $\lambda$-biased random walk on `(G, o)`,
defined as the supremum of all $\lambda > 0$ at which $\mathrm{RW}_\lambda$ is transient at `o`. -/
noncomputable def biasedCriticalParam (G : SimpleGraph V) (o : V) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ r = ENNReal.ofReal lam ∧
    (biasedWalkKernel G o lam).IsTransient o}

/-- Definitional expansion of `Papers.arxiv_2207_06685.biasedCriticalParam`. -/
theorem biasedCriticalParam_def (G : SimpleGraph V) (o : V) :
    biasedCriticalParam G o =
      sSup {r : ℝ≥0∞ | ∃ lam : ℝ, 0 < lam ∧ r = ENNReal.ofReal lam ∧
        (biasedWalkKernel G o lam).IsTransient o} := rfl

private theorem isTransient_biasedWalkKernel_of_lt_one {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) [Infinite V] (o : V) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    (biasedWalkKernel G o lam).IsTransient o := by
  obtain ⟨r, hr, hdist⟩ := exists_geodesic_tail_ray hconn o
  have hc := isLocallyFiniteConductance_biasedConductance G o lam
  have hconn_c : (conductanceSupportGraph (biasedConductance G o lam)).Connected := by
    rwa [conductanceSupportGraph_biasedConductance G o hlam0]
  have hcpos : ∀ n : ℕ, 0 < biasedConductance G o lam (r n) (r (n + 1)) := fun n ↦ by
    rw [← NNReal.coe_pos, biasedConductance_coe_of_adj hlam0 (hr.2 n)]
    exact zpow_pos hlam0 _
  have hres_eq : ∀ n : ℕ,
      ((biasedConductance G o lam (r n) (r (n + 1)) : ℝ))⁻¹ =
        lam ^ (G.dist o (r 0) + n) := fun n ↦ by
    rw [biasedConductance_coe_of_adj hlam0 (hr.2 n)]
    have hmin : min (G.dist o (r n)) (G.dist o (r (n + 1))) = G.dist o (r 0) + n := by
      rw [hdist n, hdist (n + 1)]
      exact min_eq_left (by omega)
    rw [hmin, zpow_neg, zpow_natCast, inv_inv]
  have hsumm : Summable fun n : ℕ ↦ ((biasedConductance G o lam (r n) (r (n + 1)) : ℝ))⁻¹ := by
    simp_rw [hres_eq, pow_add]
    exact (summable_geometric_of_lt_one hlam0.le hlam1).mul_left _
  have htrans_r0 : (biasedWalkKernel G o lam).IsTransient (r 0) := by
    exact isTransient_infConductanceKernel_of_ray_summable hc hconn_c hr.1 rfl hcpos hsumm
  have hcomm : (biasedWalkKernel G o lam).Communicates (r 0) o :=
    (Kernel.isIrreducible_count_iff_forall_communicates.mp
      (isIrreducible_biasedWalkKernel hconn o hlam0)) (r 0) o
  exact hcomm.isTransient_iff.mp htrans_r0

/-- On every locally finite connected infinite rooted graph `(G, o)`, the critical parameter
satisfies `1 ≤ biasedCriticalParam G o`. -/
theorem one_le_biasedCriticalParam {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    [Infinite V] (o : V) :
    1 ≤ biasedCriticalParam G o := by
  by_contra hnot
  have hlt : biasedCriticalParam G o < 1 := lt_of_not_ge hnot
  have hne_top : biasedCriticalParam G o ≠ ⊤ := hlt.ne_top
  have htoReal : (biasedCriticalParam G o).toReal < 1 := by
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt
  set lam : ℝ := ((biasedCriticalParam G o).toReal + 1) / 2
  have hlam0 : 0 < lam := by
    have : 0 ≤ (biasedCriticalParam G o).toReal := ENNReal.toReal_nonneg
    dsimp only [lam]
    linarith
  have hlam1 : lam < 1 := by
    dsimp only [lam]
    linarith
  have hmem : ENNReal.ofReal lam ≤ biasedCriticalParam G o := by
    rw [biasedCriticalParam_def]
    exact le_sSup ⟨lam, hlam0, rfl, isTransient_biasedWalkKernel_of_lt_one hconn o hlam0 hlam1⟩
  have hlt_lam : biasedCriticalParam G o < ENNReal.ofReal lam := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hlam0).mpr (by dsimp only [lam]; linarith)
  exact not_lt_of_ge hmem hlt_lam

/-- On every locally finite connected infinite rooted graph `(G, o)`, the critical parameter is
strictly positive: `0 < biasedCriticalParam G o`. -/
theorem biasedCriticalParam_pos {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected)
    [Infinite V] (o : V) :
    0 < biasedCriticalParam G o :=
  lt_of_lt_of_le zero_lt_one (one_le_biasedCriticalParam hconn o)

private lemma nontrivial_of_isTransient_biasedWalkKernel {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (o : V) {lam : ℝ} (hlam : 0 < lam)
    (htrans : (biasedWalkKernel G o lam).IsTransient o) :
    Nontrivial V := by
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have _ : Kernel.IsIrreducible Measure.count (biasedWalkKernel G o lam) :=
    isIrreducible_biasedWalkKernel hconn o hlam
  exact Kernel.isTransient_iff.mp htrans (Kernel.isRecurrent_of_finite o)

/-- Below the critical parameter (`0 < lam` and `ENNReal.ofReal lam < biasedCriticalParam G o`),
$\mathrm{RW}_\lambda$ is transient at every vertex `x : V`. -/
theorem isTransient_biasedWalkKernel_of_lt_criticalParam {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (o : V) {lam : ℝ} (hlam : 0 < lam)
    (hlt : ENNReal.ofReal lam < biasedCriticalParam G o) (x : V) :
    (biasedWalkKernel G o lam).IsTransient x := by
  rw [biasedCriticalParam_def] at hlt
  obtain ⟨r, ⟨lam', hlam'0, rfl, htrans'⟩, hlt_r⟩ := lt_sSup_iff.mp hlt
  have hle_lam : lam ≤ lam' :=
    ((ENNReal.ofReal_lt_ofReal_iff hlam'0).mp hlt_r).le
  have _ : Nontrivial V := nontrivial_of_isTransient_biasedWalkKernel hconn o hlam'0 htrans'
  have hc := isLocallyFiniteConductance_biasedConductance G o lam
  have hc' := isLocallyFiniteConductance_biasedConductance G o lam'
  have hconn_c : (conductanceSupportGraph (biasedConductance G o lam)).Connected := by
    rwa [conductanceSupportGraph_biasedConductance G o hlam]
  have hconn_c' : (conductanceSupportGraph (biasedConductance G o lam')).Connected := by
    rwa [conductanceSupportGraph_biasedConductance G o hlam'0]
  have heff' : 0 < effectiveConductanceInf (biasedConductance G o lam') o := by
    rw [← isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos hc' hconn_c' o]
    exact htrans'
  have heff : 0 < effectiveConductanceInf (biasedConductance G o lam) o :=
    lt_of_lt_of_le heff'
      (effectiveConductanceInf_biasedConductance_antitone G o hlam hle_lam o)
  have htrans_o : (biasedWalkKernel G o lam).IsTransient o :=
    (isTransient_infConductanceKernel_iff_effectiveConductanceInf_pos hc hconn_c o).mpr heff
  have hcomm : (biasedWalkKernel G o lam).Communicates o x :=
    (Kernel.isIrreducible_count_iff_forall_communicates.mp
      (isIrreducible_biasedWalkKernel hconn o hlam)) o x
  exact hcomm.isTransient_iff.mp htrans_o

/-- Above the critical parameter (`biasedCriticalParam G o < ENNReal.ofReal lam` with `0 < lam`),
$\mathrm{RW}_\lambda$ is recurrent at every vertex `x : V`. -/
theorem isRecurrent_biasedWalkKernel_of_criticalParam_lt {G : SimpleGraph V} [G.LocallyFinite]
    (hconn : G.Connected) (o : V) {lam : ℝ} (hlam : 0 < lam)
    (hlt : biasedCriticalParam G o < ENNReal.ofReal lam) (x : V) :
    (biasedWalkKernel G o lam).IsRecurrent x := by
  have hrec_o : (biasedWalkKernel G o lam).IsRecurrent o := by
    by_contra hnot
    have htrans_o : (biasedWalkKernel G o lam).IsTransient o := Kernel.isTransient_iff.mpr hnot
    have hle : ENNReal.ofReal lam ≤ biasedCriticalParam G o := by
      rw [biasedCriticalParam_def]
      exact le_sSup ⟨lam, hlam, rfl, htrans_o⟩
    exact not_lt_of_ge hle hlt
  have _ : Kernel.IsIrreducible Measure.count (biasedWalkKernel G o lam) :=
    isIrreducible_biasedWalkKernel hconn o hlam
  exact (Kernel.isRecurrent_iff_isRecurrent o x).mp hrec_o

end CriticalParameter

/-! ### 5. Concrete Witness on `SimpleGraph.regularTreeGraph 3` -/

section ConcreteWitness

/-- Concrete witness on the canonical $3$-regular tree `SimpleGraph.regularTreeGraph 3`:
verifies irreducibility of `biasedWalkKernel (regularTreeGraph 3) (regularTreeRoot 3) 1`,
explicit `(1.1)` transition values both at `lam = 1` and for general `0 < lam`, growth rate `2`,
and `1 ≤ biasedCriticalParam (regularTreeGraph 3) (regularTreeRoot 3)`. -/
theorem biasedWalkKernel_regularTreeGraph_three_witness :
    let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
    let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
    Kernel.IsIrreducible Measure.count
        (biasedWalkKernel (regularTreeGraph 3) (regularTreeRoot 3) 1) ∧
      (∀ v u : RegularTreeVertex 3,
        (regularTreeGraph 3).Adj v u →
        (biasedWalkKernel (regularTreeGraph 3) (regularTreeRoot 3) 1 v).real {u} = 1 / 3) ∧
      (∀ {lam : ℝ}, 0 < lam →
        ∀ v u : RegularTreeVertex 3, (regularTreeGraph 3).Adj v u →
          (biasedWalkKernel (regularTreeGraph 3) (regularTreeRoot 3) lam v).real {u} =
            @ite ℝ (v = regularTreeRoot 3) (Classical.propDecidable _) (1 / 3)
              (@ite ℝ (u ∈ (regularTreeGraph 3).metricSphere (regularTreeRoot 3)
                  ((regularTreeGraph 3).dist (regularTreeRoot 3) v - 1))
                (Classical.propDecidable _)
                (lam / (2 + lam)) (1 / (2 + lam)))) ∧
      graphGrowthRate (regularTreeGraph 3) (regularTreeRoot 3) = 2 ∧
      1 ≤ biasedCriticalParam (regularTreeGraph 3) (regularTreeRoot 3) := by
  let _ : MeasurableSpace (RegularTreeVertex 3) := ⊤
  let _ : MeasurableSingletonClass (RegularTreeVertex 3) := ⟨fun _ ↦ trivial⟩
  have hTree : (regularTreeGraph 3).IsTree := isTree_regularTreeGraph 3
  have hReg : (regularTreeGraph 3).IsRegularOfDegree 3 := isRegularOfDegree_regularTreeGraph 3
  have hInf : Infinite (RegularTreeVertex 3) := infinite_regularTreeVertex (by decide : 2 ≤ 3)
  refine ⟨isIrreducible_biasedWalkKernel hTree.connected (regularTreeRoot 3) zero_lt_one,
    fun v u hadj ↦ ?_, fun {lam} hlam v u hadj ↦ ?_, ?_,
    one_le_biasedCriticalParam hTree.connected (regularTreeRoot 3)⟩
  · rw [biasedWalkKernel_one_real_singleton (regularTreeRoot 3) hadj, hReg v]; norm_num
  · have h := biasedWalkKernel_real_singleton_of_isTree_isRegularOfDegree
      hTree hReg (regularTreeRoot 3) hlam hadj
    rw [show ((3 : ℕ) : ℝ) + lam - 1 = 2 + lam by norm_num; ring] at h
    norm_num at h ⊢; exact h
  · rw [graphGrowthRate_of_isTree_isRegularOfDegree hTree hReg (by decide : 2 ≤ 3)]; norm_num

end ConcreteWitness

end Papers.arxiv_2207_06685

end
