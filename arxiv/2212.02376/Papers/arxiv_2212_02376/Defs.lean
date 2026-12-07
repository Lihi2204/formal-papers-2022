module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v4), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.MetropolisConsensus
public import PaperLib.Optimization.Bilevel.NeumannSmoothness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Decentralized Bilevel Problem Formulation and Assumptions (`arXiv:2212.02376v4`)

Consensus network carriers, `m`-agent decentralized bilevel optimization objectives, stationarity
and complexity definitions, and smoothness/variance assumptions for `arXiv:2212.02376v4`, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.StackVec`, `Papers.arxiv_2212_02376.ConsensusNetwork`,
  `Papers.arxiv_2212_02376.metropolisConsensusNetwork`, `Papers.arxiv_2212_02376.IsConsensus`.
* `Papers.arxiv_2212_02376.lowerArgMin`,
  `Papers.arxiv_2212_02376.DecentralizedBilevelProblem`,
  `Papers.arxiv_2212_02376.consensusErrorAvg`,
  `Papers.arxiv_2212_02376.diamondSamplesPerNode`,
  `Papers.arxiv_2212_02376.diamondCommRounds`,
  `Papers.arxiv_2212_02376.sampleComplexity`,
  `Papers.arxiv_2212_02376.commComplexity`.
* `Papers.arxiv_2212_02376.BilevelParams`,
  `Papers.arxiv_2212_02376.UpperLevelAssumption`,
  `Papers.arxiv_2212_02376.LowerLevelAssumption`,
  `Papers.arxiv_2212_02376.LowerLevelAssumptionVerbatim`,
  `Papers.arxiv_2212_02376.StochasticBilevelOracle`,
  `Papers.arxiv_2212_02376.StochasticObjAssumption`,
  `Papers.arxiv_2212_02376.biasVec`,
  `Papers.arxiv_2212_02376.StochasticGradAssumption`.

## Source correspondence

Anchored to compiled `arXiv:2212.02376v4`:

* `Sec1_Introduction_New.tex:13-21` and
  `Sec3_Preliminary.tex:17-26`:
  `DecentralizedBilevelProblem`, `lowerArgMin`, `DecentralizedBilevelProblem.yStar`,
  `DecentralizedBilevelProblem.localUpperObj`, `DecentralizedBilevelProblem.globalUpperObj`,
  `DecentralizedBilevelProblem.consensusUpperObj`, `IsConsensus`,
  `isConsensus_iff_eq_consensusMean`,
  `DecentralizedBilevelProblem.consensusUpperObj_eq_globalUpperObj`.
* `Sec3_Preliminary.tex:35-53` (Definitions 1–3):
  `DecentralizedBilevelProblem.stationarityError`,
  `DecentralizedBilevelProblem.lowerLevelError`, `consensusErrorAvg`,
  `DecentralizedBilevelProblem.stationaryPointMetric`,
  `DecentralizedBilevelProblem.IsEpsStationaryPoint`,
  `diamondSamplesPerNode`, `diamondCommRounds`, `sampleComplexity`, `commComplexity`.
* `Sec4_Algorithm.tex:9-25`: `ConsensusNetwork`, `ConsensusNetwork.kronIdMap_apply_neighbors`,
  `ConsensusNetwork.lam`, `metropolisConsensusNetwork`, `metropolisConsensusNetwork_lam_lt_one`.
* `Sec5_ConvergenceAnalysis.tex:47-97`:
  `DecentralizedBilevelProblem.convMetric`, `BilevelParams`, `UpperLevelAssumption`,
  `LowerLevelAssumption`, `LowerLevelAssumptionVerbatim`, `StochasticBilevelOracle`,
  `StochasticObjAssumption`, `biasVec`, `StochasticGradAssumption`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:80` (Assumption 2 item 5): printed `‖∇²_{xy} g_i(x, y)‖² ≤
  C_{g_{xy}}` is recorded in `LowerLevelAssumptionVerbatim`, while `LowerLevelAssumption` uses the
  unsquared operator-norm bound `‖∇²_{xy} g_i(x, y)‖ ≤ C_{g_{xy}}` required by Lemmas 1 and 3.
* `Sec5_ConvergenceAnalysis.tex:124`: printed `L_K` is the squared
  second-moment constant `BilevelParams.L_K_sq`, while `BilevelParams.L_K = √(L_K_sq)` is the
  expected-norm Lipschitz constant.
-/

public section

open MeasureTheory Set Optimization.Bilevel
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

/-! ### 1. Stacked Agent Space and Consensus Communication Network -/

/-- Stacked multi-agent vector space `PiLp 2 (fun _ : ι ↦ V)` equipped with the `ℓ²` Hilbert norm
`‖x‖² = ∑ i, ‖x i‖²`. -/
abbrev StackVec (ι V : Type*) : Type _ :=
  PiLp 2 fun _ : ι ↦ V

/-- Peer-to-peer communication network `(G, M)` with symmetric doubly stochastic consensus weight
matrix `M` and graph-aligned off-diagonal sparsity. -/
structure ConsensusNetwork (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying undirected simple communication graph. -/
  G : SimpleGraph ι
  /-- Consensus weight matrix across agents. -/
  M : Matrix ι ι ℝ
  /-- Doubly stochastic condition: nonnegative entries with row and column sums equal to `1`. -/
  doubly_stochastic : M ∈ doublyStochastic ℝ ι
  /-- Symmetry condition `M_{ij} = M_{ji}`. -/
  symm : M.IsSymm
  /-- Off-diagonal entries are strictly positive if and only if the pair forms a graph edge. -/
  network_sparse : ∀ i j : ι, i ≠ j → (0 < M i j ↔ G.Adj i j)

section NetworkAPI

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every symmetric consensus matrix in `ConsensusNetwork` is Hermitian. -/
theorem ConsensusNetwork.isHermitian (net : ConsensusNetwork ι) : net.M.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr net.symm

/-- Every entry of `net.M` is nonnegative. -/
theorem ConsensusNetwork.entry_nonneg (net : ConsensusNetwork ι) (i j : ι) : 0 ≤ net.M i j :=
  nonneg_of_mem_doublyStochastic net.doubly_stochastic

/-- Distinct non-adjacent agents have zero consensus weight `M_{ij} = 0`. -/
theorem ConsensusNetwork.entry_eq_zero_of_not_adj (net : ConsensusNetwork ι) {i j : ι}
    (hne : i ≠ j) (hnadj : ¬ net.G.Adj i j) : net.M i j = 0 := by
  by_contra hne0
  have hpos : 0 < net.M i j := lt_of_le_of_ne (net.entry_nonneg i j) (Ne.symm hne0)
  exact hnadj ((net.network_sparse i j hne).mp hpos)

/-- Local neighbor-sum representation of Kronecker consensus averaging `(M ⊗ I) x` at agent `i`. -/
theorem ConsensusNetwork.kronIdMap_apply_neighbors {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (net : ConsensusNetwork ι) [DecidableRel net.G.Adj]
    (x : StackVec ι V) (i : ι) :
    Matrix.kronIdMap net.M x i =
      net.M i i • x i + ∑ j ∈ net.G.neighborFinset i, net.M i j • x j := by
  rw [Matrix.kronIdMap_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (net.G.Adj i)]
  have hzero : ∑ j ∈ (Finset.univ.erase i).filter (fun j ↦ ¬ net.G.Adj i j),
      net.M i j • x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase] at hj
      rw [net.entry_eq_zero_of_not_adj (Ne.symm hj.1.1) hj.2, zero_smul]
  rw [hzero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    SimpleGraph.mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- Disagreement spectral norm `λ = max {|λ₂(M)|, |λ_m(M)|}` (`0` when `card ι ≤ 1`). -/
noncomputable def ConsensusNetwork.lam (net : ConsensusNetwork ι) : ℝ :=
  if hcard : 2 ≤ Fintype.card ι then
    Matrix.secondEigenvalueNorm net.isHermitian hcard
  else 0

theorem ConsensusNetwork.lam_def (net : ConsensusNetwork ι) :
    net.lam = if hcard : 2 ≤ Fintype.card ι then
      Matrix.secondEigenvalueNorm net.isHermitian hcard
    else 0 := by rfl

/-- When at least two agents are present, `net.lam` equals `Matrix.secondEigenvalueNorm`. -/
theorem ConsensusNetwork.lam_of_two_le_card (net : ConsensusNetwork ι)
    (hcard : 2 ≤ Fintype.card ι) :
    net.lam = Matrix.secondEigenvalueNorm net.isHermitian hcard := by
  rw [ConsensusNetwork.lam_def net]
  split_ifs
  rfl

/-- The disagreement spectral norm `net.lam` is nonnegative. -/
theorem ConsensusNetwork.lam_nonneg (net : ConsensusNetwork ι) : 0 ≤ net.lam := by
  rw [ConsensusNetwork.lam_def]
  split_ifs with hcard
  · exact Matrix.secondEigenvalueNorm_nonneg net.isHermitian hcard
  · exact le_rfl

/-- The disagreement spectral norm `net.lam` is bounded above by `1`. -/
theorem ConsensusNetwork.lam_le_one (net : ConsensusNetwork ι) : net.lam ≤ 1 := by
  rw [ConsensusNetwork.lam_def]
  split_ifs with hcard
  · exact Matrix.secondEigenvalueNorm_le_one net.doubly_stochastic net.isHermitian hcard
  · exact zero_le_one

/-- Squared disagreement contraction `‖(M ⊗ I) x - 1 ⊗ x̄‖² ≤ λ² ‖x - 1 ⊗ x̄‖²`. -/
theorem ConsensusNetwork.norm_kronIdMap_sub_consensusBroadcast_sq_le {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (net : ConsensusNetwork ι)
    (x : StackVec ι V) :
    ‖Matrix.kronIdMap net.M x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 ≤
      net.lam ^ 2 * ‖x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 :=
  Matrix.norm_kronIdMap_sub_consensusBroadcast_sq_le_of_bound
    net.doubly_stochastic net.isHermitian net.lam_nonneg
    (fun hcard ↦ le_of_eq (net.lam_of_two_le_card hcard).symm) x

/-- Canonical Metropolis–Hastings consensus network built from a finite simple graph `G`. -/
noncomputable def metropolisConsensusNetwork (G : SimpleGraph ι) : ConsensusNetwork ι where
  G := G
  M := G.metropolisConsensusMatrix
  doubly_stochastic := G.metropolisConsensusMatrix_mem_doublyStochastic
  symm := G.isSymm_metropolisConsensusMatrix
  network_sparse i j hne := by
    rw [G.metropolisConsensusMatrix_pos_iff]
    exact ⟨fun h ↦ h.resolve_left hne, Or.inr⟩

@[simp]
theorem metropolisConsensusNetwork_G (G : SimpleGraph ι) :
    (metropolisConsensusNetwork G).G = G := by rfl

@[simp]
theorem metropolisConsensusNetwork_M (G : SimpleGraph ι) :
    (metropolisConsensusNetwork G).M = G.metropolisConsensusMatrix := by rfl

/-- On any connected finite graph `G`, the Metropolis consensus network satisfies `λ < 1`. -/
theorem metropolisConsensusNetwork_lam_lt_one {G : SimpleGraph ι} (hconn : G.Connected) :
    (metropolisConsensusNetwork G).lam < 1 := by
  rw [ConsensusNetwork.lam_def]
  split_ifs with hcard
  · exact G.secondEigenvalueNorm_metropolisConsensusMatrix_lt_one hconn hcard
  · exact zero_lt_one

end NetworkAPI

section ConsensusConstraint

variable {ι V : Type*}

/-- Edgewise consensus constraint requiring `x i = x j` across every edge of `G`. -/
def IsConsensus (G : SimpleGraph ι) (x : StackVec ι V) : Prop :=
  ∀ i j : ι, G.Adj i j → x i = x j

@[simp]
theorem isConsensus_iff (G : SimpleGraph ι) (x : StackVec ι V) :
    IsConsensus G x ↔ ∀ i j : ι, G.Adj i j → x i = x j := by rfl

/-- On a connected finite graph, edgewise consensus holds if and only if every local copy equals
the empirical consensus mean `Matrix.consensusMean x`. -/
theorem isConsensus_iff_eq_consensusMean [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : SimpleGraph ι} (hconn : G.Connected) (x : StackVec ι V) :
    IsConsensus G x ↔ ∀ i : ι, x i = Matrix.consensusMean x := by
  have : Nonempty ι := hconn.nonempty
  refine ⟨fun hcons i ↦ ?_, fun hall i j _ ↦ (hall i).trans (hall j).symm⟩
  have hall_eq : ∀ j : ι, x j = x i := fun j ↦ by
    have hreach : Relation.ReflTransGen G.Adj j i :=
      (G.reachable_iff_reflTransGen j i).mp (hconn j i)
    induction hreach with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hcons _ _ hab)
  have hbc : x = Matrix.consensusBroadcast (x i) := by
    ext j; simp [hall_eq j]
  rw [hbc, Matrix.consensusMean_consensusBroadcast, Matrix.consensusBroadcast_apply]

end ConsensusConstraint

/-! ### 2. Decentralized Bilevel Optimization Problem and Stationarity Metrics -/

/-- Canonical lower-level global minimizer selector `y_i*(x) ∈ argmin_y g_i(x, y)`, returning `0`
if no global minimizer exists (uniquely determined whenever `g_i(x, ·)` is strongly convex). -/
noncomputable def lowerArgMin {E F : Type*} [Zero F] (g_i : E → F → ℝ) (x : E) : F := by
  classical
  exact if h : ∃ y : F, IsMinOn (g_i x) univ y then Classical.choose h else 0

theorem lowerArgMin_def {E F : Type*} [Zero F] (g_i : E → F → ℝ) (x : E) :
    lowerArgMin g_i x = by
      classical
      exact if h : ∃ y : F, IsMinOn (g_i x) univ y then Classical.choose h else 0 := by
  rfl

/-- Multi-agent decentralized bilevel optimization problem over upper-level space `E` and
lower-level space `F`. -/
structure DecentralizedBilevelProblem (ι E F : Type*) where
  /-- Local expected upper-level objective `f_i : E → F → ℝ` at agent `i`. -/
  f : ι → E → F → ℝ
  /-- Local expected lower-level objective `g_i : E → F → ℝ` at agent `i`. -/
  g : ι → E → F → ℝ

section ProblemObjectives

variable {ι E F : Type*}

/-- Optimal lower-level response `y_i*(x)` of agent `i` at upper-level parameter `x`. -/
noncomputable def DecentralizedBilevelProblem.yStar [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (i : ι) (x : E) : F :=
  lowerArgMin (P.g i) x

theorem DecentralizedBilevelProblem.yStar_def [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (i : ι) (x : E) :
    P.yStar i x = lowerArgMin (P.g i) x := by rfl

/-- Stacked lower-level optimal response vector `[y_1*(x_1), ..., y_m*(x_m)]`. -/
noncomputable def DecentralizedBilevelProblem.yStarStack [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) : StackVec ι F :=
  WithLp.toLp 2 fun i ↦ P.yStar i (x i)

@[simp]
theorem DecentralizedBilevelProblem.yStarStack_apply [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (i : ι) :
    P.yStarStack x i = P.yStar i (x i) := by rfl

/-- Local reduced upper-level objective `l_i(x) = f_i(x, y_i*(x))` at agent `i`. -/
noncomputable def DecentralizedBilevelProblem.localUpperObj [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (i : ι) (x : E) : ℝ :=
  P.f i x (P.yStar i x)

@[simp]
theorem DecentralizedBilevelProblem.localUpperObj_apply [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (i : ι) (x : E) :
    P.localUpperObj i x = P.f i x (P.yStar i x) := by rfl

/-- Global reduced upper-level objective `l(x) = (1 / m) ∑_{i=1}^m l_i(x)`. -/
noncomputable def DecentralizedBilevelProblem.globalUpperObj [Fintype ι] [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (x : E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, P.localUpperObj i x

theorem DecentralizedBilevelProblem.globalUpperObj_def [Fintype ι] [Zero F]
    (P : DecentralizedBilevelProblem ι E F) :
    P.globalUpperObj = fun x ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, P.localUpperObj i x := by rfl

@[simp]
theorem DecentralizedBilevelProblem.globalUpperObj_apply [Fintype ι] [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (x : E) :
    P.globalUpperObj x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, P.localUpperObj i x := by rfl

/-- Consensus-reformulated objective `(1 / m) ∑_{i=1}^m l_i(x_i)` over stacked local copies. -/
noncomputable def DecentralizedBilevelProblem.consensusUpperObj [Fintype ι] [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, P.localUpperObj i (x i)

@[simp]
theorem DecentralizedBilevelProblem.consensusUpperObj_apply [Fintype ι] [Zero F]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) :
    P.consensusUpperObj x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, P.localUpperObj i (x i) := by rfl

/-- On a connected graph, any stacked vector satisfying `IsConsensus` has consensus objective equal
to `P.globalUpperObj (Matrix.consensusMean x)`. -/
theorem DecentralizedBilevelProblem.consensusUpperObj_eq_globalUpperObj [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Zero F]
    (P : DecentralizedBilevelProblem ι E F) {G : SimpleGraph ι} (hconn : G.Connected)
    {x : StackVec ι E} (hx : IsConsensus G x) :
    P.consensusUpperObj x = P.globalUpperObj (Matrix.consensusMean x) := by
  have hall := (isConsensus_iff_eq_consensusMean hconn x).mp hx
  simp only [consensusUpperObj_apply, globalUpperObj_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hall i]

end ProblemObjectives

section StationarityAndComplexity

variable {ι E F : Type*} [Fintype ι]

/-- Per-agent average consensus error `(1 / m) ∑_{i=1}^m ‖x_i - x̄‖²`. -/
noncomputable def consensusErrorAvg [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : StackVec ι E) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖x i - Matrix.consensusMean x‖ ^ 2

@[simp]
theorem consensusErrorAvg_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : StackVec ι E) :
    consensusErrorAvg x =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖x i - Matrix.consensusMean x‖ ^ 2 := by rfl

/-- Expresses `consensusErrorAvg x` via the `PiLp 2` disagreement norm `‖x - 1 ⊗ x̄‖²`. -/
theorem consensusErrorAvg_eq_norm_sq [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : StackVec ι E) :
    consensusErrorAvg x =
      (Fintype.card ι : ℝ)⁻¹ * ‖x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 := by
  rw [consensusErrorAvg_apply, PiLp.norm_sq_eq_of_L2]
  simp only [PiLp.sub_apply, Matrix.consensusBroadcast_apply]

/-- Lower-level optimality gap `‖y*(x) - y‖²`. -/
noncomputable def DecentralizedBilevelProblem.lowerLevelError [NormedAddCommGroup F]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) : ℝ :=
  ‖P.yStarStack x - y‖ ^ 2

@[simp]
theorem DecentralizedBilevelProblem.lowerLevelError_apply [NormedAddCommGroup F]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) :
    P.lowerLevelError x y = ‖P.yStarStack x - y‖ ^ 2 := by rfl

section UpperHilbert

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]

/-- Upper-level stationarity error `‖∇ l(x̄)‖²` evaluated at the consensus mean `x̄`. -/
noncomputable def DecentralizedBilevelProblem.stationarityError
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) : ℝ :=
  ‖gradient P.globalUpperObj (Matrix.consensusMean x)‖ ^ 2

@[simp]
theorem DecentralizedBilevelProblem.stationarityError_apply
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) :
    P.stationarityError x = ‖gradient P.globalUpperObj (Matrix.consensusMean x)‖ ^ 2 := by rfl

/-- Combined stationarity, lower-level, and per-agent consensus metric
`‖∇ l(x̄)‖² + ‖y*(x) - y‖² + (1 / m) ∑_i ‖x_i - x̄‖²`. -/
noncomputable def DecentralizedBilevelProblem.stationaryPointMetric
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) : ℝ :=
  P.stationarityError x + P.lowerLevelError x y + consensusErrorAvg x

@[simp]
theorem DecentralizedBilevelProblem.stationaryPointMetric_apply
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) :
    P.stationaryPointMetric x y =
      ‖gradient P.globalUpperObj (Matrix.consensusMean x)‖ ^ 2 +
        ‖P.yStarStack x - y‖ ^ 2 +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖x i - Matrix.consensusMean x‖ ^ 2 := by rfl

/-- Random iterate `(x, y)` on `(Ω, μ)` is an `ε`-stationary point if its combined stationarity
metric is Bochner integrable with expectation at most `ε`. -/
def DecentralizedBilevelProblem.IsEpsStationaryPoint {Ω : Type*} [MeasurableSpace Ω]
    (P : DecentralizedBilevelProblem ι E F) (μ : Measure Ω)
    (x : Ω → StackVec ι E) (y : Ω → StackVec ι F) (ε : ℝ) : Prop :=
  Integrable (fun ω ↦ P.stationaryPointMetric (x ω) (y ω)) μ ∧
    (∫ ω, P.stationaryPointMetric (x ω) (y ω) ∂μ) ≤ ε

@[simp]
theorem DecentralizedBilevelProblem.isEpsStationaryPoint_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : DecentralizedBilevelProblem ι E F) (μ : Measure Ω)
    (x : Ω → StackVec ι E) (y : Ω → StackVec ι F) (ε : ℝ) :
    P.IsEpsStationaryPoint μ x y ε ↔
      Integrable (fun ω ↦ P.stationaryPointMetric (x ω) (y ω)) μ ∧
        (∫ ω, P.stationaryPointMetric (x ω) (y ω) ∂μ) ≤ ε := by rfl

/-- Unnormalized convergence metric `𝔐(x, y) = ‖∇ l(x̄)‖² + ‖x - 1 ⊗ x̄‖² + ‖y*(x) - y‖²`. -/
noncomputable def DecentralizedBilevelProblem.convMetric
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) : ℝ :=
  ‖gradient P.globalUpperObj (Matrix.consensusMean x)‖ ^ 2 +
    ‖x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 +
    ‖P.yStarStack x - y‖ ^ 2

@[simp]
theorem DecentralizedBilevelProblem.convMetric_apply
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) :
    P.convMetric x y =
      ‖gradient P.globalUpperObj (Matrix.consensusMean x)‖ ^ 2 +
        ‖x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 +
        ‖P.yStarStack x - y‖ ^ 2 := by rfl

/-- On any nonempty finite agent set, `stationaryPointMetric` is bounded above by `convMetric`. -/
theorem DecentralizedBilevelProblem.stationaryPointMetric_le_convMetric [Nonempty ι]
    (P : DecentralizedBilevelProblem ι E F) (x : StackVec ι E) (y : StackVec ι F) :
    P.stationaryPointMetric x y ≤ P.convMetric x y := by
  have hm1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hinv : (Fintype.card ι : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm1
  have hcons : consensusErrorAvg x ≤
      ‖x - Matrix.consensusBroadcast (Matrix.consensusMean x)‖ ^ 2 := by
    rw [consensusErrorAvg_eq_norm_sq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
  rw [stationaryPointMetric_apply, convMetric_apply, ← consensusErrorAvg_apply]
  linarith

end UpperHilbert

end StationarityAndComplexity

/-- Total fresh stochastic samples `(K + 3) * T` collected per node over `T` iterations with
Neumann truncation parameter `K`. -/
def diamondSamplesPerNode (K T : ℕ) : ℕ :=
  (K + 3) * T

@[simp]
theorem diamondSamplesPerNode_apply (K T : ℕ) :
    diamondSamplesPerNode K T = (K + 3) * T := by rfl

/-- Total communication rounds `T` over `T` iterations of single-loop consensus tracking. -/
def diamondCommRounds (T : ℕ) : ℕ :=
  T

@[simp]
theorem diamondCommRounds_apply (T : ℕ) : diamondCommRounds T = T := by rfl

/-- Sample complexity: minimum per-node oracle cost `cost T` across horizons `T ≥ 1` attaining an
`ε`-stationary point (`reaches T ε`). -/
noncomputable def sampleComplexity (cost : ℕ → ℕ) (reaches : ℕ → ℝ → Prop) (ε : ℝ) : ℕ :=
  sInf { c : ℕ | ∃ T : ℕ, 1 ≤ T ∧ reaches T ε ∧ cost T = c }

theorem sampleComplexity_def (cost : ℕ → ℕ) (reaches : ℕ → ℝ → Prop) (ε : ℝ) :
    sampleComplexity cost reaches ε =
      sInf { c : ℕ | ∃ T : ℕ, 1 ≤ T ∧ reaches T ε ∧ cost T = c } := by rfl

/-- Communication complexity: minimum communication rounds `rounds T` across horizons `T ≥ 1`
attaining an `ε`-stationary point (`reaches T ε`). -/
noncomputable def commComplexity (rounds : ℕ → ℕ) (reaches : ℕ → ℝ → Prop) (ε : ℝ) : ℕ :=
  sInf { r : ℕ | ∃ T : ℕ, 1 ≤ T ∧ reaches T ε ∧ rounds T = r }

theorem commComplexity_def (rounds : ℕ → ℕ) (reaches : ℕ → ℝ → Prop) (ε : ℝ) :
    commComplexity rounds reaches ε =
      sInf { r : ℕ | ∃ T : ℕ, 1 ≤ T ∧ reaches T ε ∧ rounds T = r } := by rfl

/-! ### 3. Problem Regularity Parameters and Smoothness / Variance Assumptions -/

/-- Smoothness, strong-convexity, norm-bound, and variance constants of a decentralized stochastic
bilevel problem. -/
structure BilevelParams where
  /-- Lipschitz constant `L_{f_x}` of `∇_x f_i`. -/
  L_fx : ℝ
  /-- Lipschitz constant `L_{f_y}` of `∇_y f_i`. -/
  L_fy : ℝ
  /-- Uniform norm bound `C_{f_y}` on `∇_y f_i`. -/
  C_fy : ℝ
  /-- Strong convexity modulus `μ_g` of `y ↦ g_i(x, y)`. -/
  μ_g : ℝ
  /-- Lipschitz constant `L_g` of `∇_y g_i`. -/
  L_g : ℝ
  /-- Lipschitz constant `L_{g_{xy}}` of `∇²_{xy} g_i`. -/
  L_gxy : ℝ
  /-- Lipschitz constant `L_{g_{yy}}` of `∇²_{yy} g_i`. -/
  L_gyy : ℝ
  /-- Uniform operator-norm bound `C_{g_{xy}}` on `∇²_{xy} g_i`. -/
  C_gxy : ℝ
  /-- Upper-level estimator variance parameter `σ_f`. -/
  σ_f : ℝ
  /-- Lower-level stochastic gradient variance parameter `σ_g`. -/
  σ_g : ℝ

attribute [nolint defsWithUnderscore]
  BilevelParams.L_fx BilevelParams.L_fy BilevelParams.C_fy BilevelParams.μ_g BilevelParams.L_g
  BilevelParams.L_gxy BilevelParams.L_gyy BilevelParams.C_gxy BilevelParams.σ_f BilevelParams.σ_g

/-- Surrogate hypergradient Lipschitz constant `L_f`. -/
@[nolint defsWithUnderscore]
noncomputable def BilevelParams.L_f (pm : BilevelParams) : ℝ :=
  surrogateLipConst pm.L_fx pm.L_fy pm.C_fy pm.μ_g pm.L_gxy pm.L_gyy pm.C_gxy

theorem BilevelParams.L_f_def (pm : BilevelParams) :
    pm.L_f = surrogateLipConst pm.L_fx pm.L_fy pm.C_fy pm.μ_g pm.L_gxy pm.L_gyy pm.C_gxy := by rfl

/-- Lower-level minimizer Lipschitz constant `L_y = C_{g_{xy}} / μ_g`. -/
@[nolint defsWithUnderscore]
noncomputable def BilevelParams.L_y (pm : BilevelParams) : ℝ :=
  argMinLipConst pm.C_gxy pm.μ_g

theorem BilevelParams.L_y_def (pm : BilevelParams) :
    pm.L_y = argMinLipConst pm.C_gxy pm.μ_g := by rfl

/-- Reduced hypergradient Lipschitz constant `L_l = L_f + L_f C_{g_{xy}} / μ_g`. -/
@[nolint defsWithUnderscore]
noncomputable def BilevelParams.L_l (pm : BilevelParams) : ℝ :=
  hypergradLipConst pm.L_fx pm.L_fy pm.C_fy pm.μ_g pm.L_gxy pm.L_gyy pm.C_gxy

theorem BilevelParams.L_l_def (pm : BilevelParams) :
    pm.L_l = hypergradLipConst pm.L_fx pm.L_fy pm.C_fy pm.μ_g pm.L_gxy pm.L_gyy pm.C_gxy := by rfl

/-- Squared second-moment smoothness constant `L_K²` of the `K`-truncated Neumann estimator. -/
@[nolint defsWithUnderscore]
noncomputable def BilevelParams.L_K_sq (pm : BilevelParams) (K : ℕ) : ℝ :=
  neumannLipSqConst pm.L_fx pm.L_fy pm.C_fy pm.μ_g pm.L_g pm.L_gxy pm.L_gyy pm.C_gxy K

theorem BilevelParams.L_K_sq_def (pm : BilevelParams) (K : ℕ) :
    pm.L_K_sq K =
      neumannLipSqConst pm.L_fx pm.L_fy pm.C_fy pm.μ_g pm.L_g pm.L_gxy pm.L_gyy pm.C_gxy K :=
  by rfl

/-- Expected-norm smoothness constant `L_K = √(L_K²)` of the `K`-truncated Neumann estimator. -/
@[nolint defsWithUnderscore]
noncomputable def BilevelParams.L_K (pm : BilevelParams) (K : ℕ) : ℝ :=
  Real.sqrt (pm.L_K_sq K)

theorem BilevelParams.L_K_def (pm : BilevelParams) (K : ℕ) :
    pm.L_K K = Real.sqrt (pm.L_K_sq K) := by rfl

/-- Nesterov strong-convexity coercivity constant `L_{μ_g} = μ_g L_g / (μ_g + L_g)`. -/
@[nolint defsWithUnderscore]
noncomputable def BilevelParams.L_mu_g (pm : BilevelParams) : ℝ :=
  pm.μ_g * pm.L_g / (pm.μ_g + pm.L_g)

theorem BilevelParams.L_mu_g_def (pm : BilevelParams) :
    pm.L_mu_g = pm.μ_g * pm.L_g / (pm.μ_g + pm.L_g) := by rfl

/-- Upper-level smoothness and gradient-boundedness assumptions on `f_i`. -/
structure UpperLevelAssumption {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (f : ι → E → F → ℝ) (pm : BilevelParams) : Prop where
  /-- Nonnegativity of `L_{f_x}`. -/
  L_fx_nonneg : 0 ≤ pm.L_fx
  /-- Nonnegativity of `L_{f_y}`. -/
  L_fy_nonneg : 0 ≤ pm.L_fy
  /-- Nonnegativity of `C_{f_y}`. -/
  C_fy_nonneg : 0 ≤ pm.C_fy
  /-- Continuous Fréchet differentiability of `(x, y) ↦ f_i(x, y)`. -/
  contDiff_f : ∀ i : ι, ContDiff ℝ 1 (fun z : WithLp 2 (E × F) ↦ f i z.fst z.snd)
  /-- Joint `L_{f_x}`-Lipschitzness of `∇_x f_i` on `(E × F, ‖·‖_2)`. -/
  lip_gradX : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialGradX (f i) x₁ y₁ - partialGradX (f i) x₂ y₂‖ ≤
      pm.L_fx * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Joint `L_{f_y}`-Lipschitzness of `∇_y f_i` on `(E × F, ‖·‖_2)`. -/
  lip_gradY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialGradY (f i) x₁ y₁ - partialGradY (f i) x₂ y₂‖ ≤
      pm.L_fy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Uniform norm bound `‖∇_y f_i(x, y)‖ ≤ C_{f_y}`. -/
  bound_gradY : ∀ (i : ι) (x : E) (y : F), ‖partialGradY (f i) x y‖ ≤ pm.C_fy

/-- Lower-level `C²`, `μ_g`-strong convexity, Hessian-Lipschitzness, and mixed-Hessian norm-bound
assumptions on `g_i` (`‖∇²_{xy} g_i(x, y)‖ ≤ C_{g_{xy}}`). -/
structure LowerLevelAssumption {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (g : ι → E → F → ℝ) (pm : BilevelParams) : Prop where
  /-- Strict positivity `0 < μ_g`. -/
  μ_g_pos : 0 < pm.μ_g
  /-- Nonnegativity `0 ≤ L_g`. -/
  L_g_nonneg : 0 ≤ pm.L_g
  /-- Nonnegativity `0 ≤ L_{g_{xy}}`. -/
  L_gxy_nonneg : 0 ≤ pm.L_gxy
  /-- Nonnegativity `0 ≤ L_{g_{yy}}`. -/
  L_gyy_nonneg : 0 ≤ pm.L_gyy
  /-- Strict positivity `0 < C_{g_{xy}}`. -/
  C_gxy_pos : 0 < pm.C_gxy
  /-- Joint `C²` regularity of `(x, y) ↦ g_i(x, y)`. -/
  contDiff_g : ∀ i : ι, ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g i z.fst z.snd)
  /-- Joint `L_g`-Lipschitzness of `∇_y g_i` on `(E × F, ‖·‖_2)`. -/
  lip_gradY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialGradY (g i) x₁ y₁ - partialGradY (g i) x₂ y₂‖ ≤
      pm.L_g * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Uniform `μ_g`-strong convexity of `y ↦ g_i(x, y)`. -/
  strongConvex_y : ∀ (i : ι) (x : E), StrongConvexOn univ pm.μ_g (g i x)
  /-- Joint `L_{g_{xy}}`-Lipschitzness of `∇²_{xy} g_i`. -/
  lip_hessXY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialHessXY (g i) x₁ y₁ - partialHessXY (g i) x₂ y₂‖ ≤
      pm.L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Joint `L_{g_{yy}}`-Lipschitzness of `∇²_{yy} g_i`. -/
  lip_hessYY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialHessYY (g i) x₁ y₁ - partialHessYY (g i) x₂ y₂‖ ≤
      pm.L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Uniform operator-norm bound `‖∇²_{xy} g_i(x, y)‖ ≤ C_{g_{xy}}`. -/
  bound_hessXY : ∀ (i : ι) (x : E) (y : F), ‖partialHessXY (g i) x y‖ ≤ pm.C_gxy

/-- Verbatim lower-level assumption bundle with squared mixed-Hessian bound
`‖∇²_{xy} g_i(x, y)‖² ≤ C_{g_{xy}}`. -/
structure LowerLevelAssumptionVerbatim {ι E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (g : ι → E → F → ℝ) (pm : BilevelParams) : Prop where
  /-- Strict positivity `0 < μ_g`. -/
  μ_g_pos : 0 < pm.μ_g
  /-- Nonnegativity `0 ≤ L_g`. -/
  L_g_nonneg : 0 ≤ pm.L_g
  /-- Nonnegativity `0 ≤ L_{g_{xy}}`. -/
  L_gxy_nonneg : 0 ≤ pm.L_gxy
  /-- Nonnegativity `0 ≤ L_{g_{yy}}`. -/
  L_gyy_nonneg : 0 ≤ pm.L_gyy
  /-- Strict positivity `0 < C_{g_{xy}}`. -/
  C_gxy_pos : 0 < pm.C_gxy
  /-- Joint `C²` regularity of `(x, y) ↦ g_i(x, y)`. -/
  contDiff_g : ∀ i : ι, ContDiff ℝ 2 (fun z : WithLp 2 (E × F) ↦ g i z.fst z.snd)
  /-- Joint `L_g`-Lipschitzness of `∇_y g_i` on `(E × F, ‖·‖_2)`. -/
  lip_gradY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialGradY (g i) x₁ y₁ - partialGradY (g i) x₂ y₂‖ ≤
      pm.L_g * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Uniform `μ_g`-strong convexity of `y ↦ g_i(x, y)`. -/
  strongConvex_y : ∀ (i : ι) (x : E), StrongConvexOn univ pm.μ_g (g i x)
  /-- Joint `L_{g_{xy}}`-Lipschitzness of `∇²_{xy} g_i`. -/
  lip_hessXY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialHessXY (g i) x₁ y₁ - partialHessXY (g i) x₂ y₂‖ ≤
      pm.L_gxy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Joint `L_{g_{yy}}`-Lipschitzness of `∇²_{yy} g_i`. -/
  lip_hessYY : ∀ (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F),
    ‖partialHessYY (g i) x₁ y₁ - partialHessYY (g i) x₂ y₂‖ ≤
      pm.L_gyy * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖
  /-- Verbatim squared operator-norm bound `‖∇²_{xy} g_i(x, y)‖² ≤ C_{g_{xy}}`. -/
  bound_hessXY_sq : ∀ (i : ι) (x : E) (y : F), ‖partialHessXY (g i) x y‖ ^ 2 ≤ pm.C_gxy

/-- Unbiased stochastic first- and second-order oracle model linking samplewise realizations
`fStoch i ξ` and `gStoch i ζ` under `(π_f i, π_g i)` to the local objectives `(P.f i, P.g i)`. -/
structure StochasticBilevelOracle {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ) : Prop where
  /-- Each upper-level sample distribution `π_f i` is a probability measure. -/
  prob_f : ∀ i : ι, IsProbabilityMeasure (π_f i)
  /-- Each lower-level sample distribution `π_g i` is a probability measure. -/
  prob_g : ∀ i : ι, IsProbabilityMeasure (π_g i)
  /-- Bochner integrability of `ξ ↦ ∇_x f_i(x, y; ξ)`. -/
  integrable_gradX_f : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun ξ ↦ partialGradX (fStoch i ξ) x y) (π_f i)
  /-- Bochner integrability of `ξ ↦ ∇_y f_i(x, y; ξ)`. -/
  integrable_gradY_f : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun ξ ↦ partialGradY (fStoch i ξ) x y) (π_f i)
  /-- Bochner integrability of `ζ ↦ ∇_y g_i(x, y; ζ)`. -/
  integrable_gradY_g : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun ζ ↦ partialGradY (gStoch i ζ) x y) (π_g i)
  /-- Bochner integrability of `ζ ↦ ∇²_{xy} g_i(x, y; ζ)`. -/
  integrable_hessXY_g : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun ζ ↦ partialHessXY (gStoch i ζ) x y) (π_g i)
  /-- Bochner integrability of `ζ ↦ ∇²_{yy} g_i(x, y; ζ)`. -/
  integrable_hessYY_g : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun ζ ↦ partialHessYY (gStoch i ζ) x y) (π_g i)
  /-- Unbiasedness of `∇_x f_i(x, y; ξ)`. -/
  integral_gradX_f : ∀ (i : ι) (x : E) (y : F),
    (∫ ξ, partialGradX (fStoch i ξ) x y ∂π_f i) = partialGradX (P.f i) x y
  /-- Unbiasedness of `∇_y f_i(x, y; ξ)`. -/
  integral_gradY_f : ∀ (i : ι) (x : E) (y : F),
    (∫ ξ, partialGradY (fStoch i ξ) x y ∂π_f i) = partialGradY (P.f i) x y
  /-- Unbiasedness of `∇_y g_i(x, y; ζ)`. -/
  integral_gradY_g : ∀ (i : ι) (x : E) (y : F),
    (∫ ζ, partialGradY (gStoch i ζ) x y ∂π_g i) = partialGradY (P.g i) x y
  /-- Unbiasedness of `∇²_{xy} g_i(x, y; ζ)`. -/
  integral_hessXY_g : ∀ (i : ι) (x : E) (y : F),
    (∫ ζ, partialHessXY (gStoch i ζ) x y ∂π_g i) = partialHessXY (P.g i) x y
  /-- Unbiasedness of `∇²_{yy} g_i(x, y; ζ)`. -/
  integral_hessYY_g : ∀ (i : ι) (x : E) (y : F),
    (∫ ζ, partialHessYY (gStoch i ζ) x y ∂π_g i) = partialHessYY (P.g i) x y

/-- Samplewise smoothness and strong-convexity assumption on `fStoch` and `gStoch`. -/
structure StochasticObjAssumption {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ) (pm : BilevelParams) : Prop where
  /-- Samplewise upper-level smoothness and boundedness for every `ξ : Ξ`. -/
  sample_upper : ∀ ξ : Ξ, UpperLevelAssumption (fun i ↦ fStoch i ξ) pm
  /-- Samplewise lower-level strong convexity and smoothness for every `ζ : Ζ`. -/
  sample_lower : ∀ ζ : Ζ, LowerLevelAssumption (fun i ↦ gStoch i ζ) pm

/-- Bias vector `b_i(x, y) = 𝔼_{ξ̄_i}[∇̂ f_i(x, y; ξ̄_i)] - ∇̄ f_i(x, y)` of the `K`-truncated
Neumann hypergradient estimator. -/
noncomputable def biasVec {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (i : ι) (x : E) (y : F) : E :=
  (∫ s, neumannHypergradEst (fStoch i) (gStoch i) L_g K x y s
    ∂neumannSampleMeasure (π_f i) (π_g i) K) -
    surrogateHypergrad (P.f i) (P.g i) x y

@[simp]
theorem biasVec_apply {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (i : ι) (x : E) (y : F) :
    biasVec P π_f π_g fStoch gStoch L_g K i x y =
      (∫ s, neumannHypergradEst (fStoch i) (gStoch i) L_g K x y s
        ∂neumannSampleMeasure (π_f i) (π_g i) K) -
        surrogateHypergrad (P.f i) (P.g i) x y := by rfl

/-- Bounded centered variance assumptions `(σ_f², σ_g²)` on the Neumann hypergradient estimator and
the lower-level stochastic partial gradient, paired with Bochner integrability of the squared
deviations. -/
structure StochasticGradAssumption {ι E F Ξ Ζ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (P : DecentralizedBilevelProblem ι E F)
    (π_f : ι → Measure Ξ) (π_g : ι → Measure Ζ)
    (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (pm : BilevelParams) (K : ℕ) : Prop where
  /-- Nonnegativity `0 ≤ σ_f`. -/
  σ_f_nonneg : 0 ≤ pm.σ_f
  /-- Nonnegativity `0 ≤ σ_g`. -/
  σ_g_nonneg : 0 ≤ pm.σ_g
  /-- Bochner integrability of the squared centered upper-level estimator noise. -/
  integrable_var_f : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun s ↦
      ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s -
        surrogateHypergrad (P.f i) (P.g i) x y -
        biasVec P π_f π_g fStoch gStoch pm.L_g K i x y‖ ^ 2)
      (neumannSampleMeasure (π_f i) (π_g i) K)
  /-- Upper-level estimator centered variance bound `≤ σ_f²`. -/
  var_f_le : ∀ (i : ι) (x : E) (y : F),
    (∫ s, ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s -
        surrogateHypergrad (P.f i) (P.g i) x y -
        biasVec P π_f π_g fStoch gStoch pm.L_g K i x y‖ ^ 2
        ∂neumannSampleMeasure (π_f i) (π_g i) K) ≤ pm.σ_f ^ 2
  /-- Bochner integrability of the squared lower-level stochastic gradient noise. -/
  integrable_var_g : ∀ (i : ι) (x : E) (y : F),
    Integrable (fun ζ ↦ ‖partialGradY (gStoch i ζ) x y - partialGradY (P.g i) x y‖ ^ 2) (π_g i)
  /-- Lower-level stochastic gradient variance bound `≤ σ_g²`. -/
  var_g_le : ∀ (i : ι) (x : E) (y : F),
    (∫ ζ, ‖partialGradY (gStoch i ζ) x y - partialGradY (P.g i) x y‖ ^ 2 ∂π_g i) ≤ pm.σ_g ^ 2

end Papers.arxiv_2212_02376
