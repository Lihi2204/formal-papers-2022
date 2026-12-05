module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2205_03370.EnvelopeRider
public import Papers.arxiv_2205_03370.TighteningScreening

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Joint Chance-Constrained Optimal Power Flow and Rank-One SAA Reformulation

This module formalizes Section 3 of Porras, Domínguez, Morales, and Pineda (`arXiv:2205.03370`,
`arXiv.tex` lines 388–512), covering the DC Optimal Power Flow network and uncertainty model,
the universal power-balance equivalence under affine generation control, the probability-theoretic
derivation of the expected quadratic generation cost, the joint chance-constrained OPF formulation
`\eqref{eq:JCC-OPF}`, its Sample Average Approximation Big-$M$ mixed-integer quadratic program
`\eqref{eq:BigM-OPF}`, and its exact embedding into `RankOneJCCPProblem` (`|I| = 2|G|`,
`|J| = 2|G| + 2|L|`) with direct transfer of iterative Big-$M$ tightening/screening and
`(p + 1)`-upper-envelope valid inequalities. (The illustrative three-bus system and rescaled
Gaussian demand covariance matrix appear in `OptimalPowerFlowCaseStudy.lean`.)

## Source correspondence

- Directed power network $G(\mathcal{N}, \mathcal{L})$, generator-bus mapping $\mathcal{G}_n$,
  uncertain nodal net loads $\tilde{d}_n = d_n - \omega_n$, system-wise aggregated forecast error
  $\Omega = \sum_{n \in \mathcal{N}} \omega_n$, and affine control policy
  $\tilde{p}_g = p_g - \beta_g \Omega$ (`arXiv.tex`, lines 391–434): `PowerSystemData`,
  `PowerSystemData.gensAtBus`, `PowerSystemData.nodalGen`, `PowerSystemData.sum_nodalGen`,
  `PowerSystemData.nodalNetLoad`, `aggForecastError`, `affineGenPolicy`.
- Power balance identity and universal realization equivalence (`arXiv.tex`, lines 435–445):
  `PowerSystemData.powerBalance_eq`, `PowerSystemData.forall_powerBalance_eq_zero_iff`.
- Quadratic generation cost and expected cost identity under zero-mean square-integrable forecast
  errors (`arXiv.tex`, lines 447–458, `\eqref{eq:OPF_objective}`):
  `PowerSystemData.realizedProdCost`, `PowerSystemData.opfObjective`,
  `PowerSystemData.opfObjectiveVec`, `PowerSystemData.integral_realizedProdCost_eq_opfObjective`,
  `PowerSystemData.convexOn_opfObjectiveVec`.
- Joint chance-constrained OPF `\eqref{eq:JCC-OPF}`, SAA Big-$M$ MIP `\eqref{eq:BigM-OPF}`,
  compactness and convexity of the deterministic dispatch polyhedron, exact rank-one JCCP
  embedding (`|I| = 2|G|`, `|J| = 2|G| + 2|L|`, `card_opfDecisionIndex`, `card_opfRowIndex`), and
  transfer of Section 2 tightening/screening and `(p + 1)`-upper-envelope valid inequalities
  (`arXiv.tex`, lines 461–512):
  `PowerSystemData.opfDeterministicSet`, `PowerSystemData.convex_opfDeterministicSet`,
  `PowerSystemData.isClosed_opfDeterministicSet`, `PowerSystemData.isCompact_opfDeterministicSet`,
  `PowerSystemData.IsJCCOPFFeasible`, `PowerSystemData.IsBigMOPFFeasible`,
  `PowerSystemData.toRankOneJCCPProblem`, `combineOPFBigM`,
  `PowerSystemData.isJCCOPFFeasible_iff_isJCCPFeasible`,
  `PowerSystemData.isBigMOPFFeasible_iff_rankOneIsMIPFeasible`,
  `PowerSystemData.isJCCOPFFeasible_saa_iff_exists_isBigMOPFFeasible`,
  `PowerSystemData.opf_mipProjX_tunedBigMWithCuts_eq_feasibleRegion`,
  `PowerSystemData.opf_screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion`,
  `PowerSystemData.opf_screenedMIPProjXWithCuts_strict_eq_feasibleRegion`,
  `PowerSystemData.upperEnvelope_valid_of_isBigMOPFFeasible`,
  `PowerSystemData.genLower_upperEnvelope_valid_of_isBigMOPFFeasible`,
  `PowerSystemData.genUpper_upperEnvelope_valid_of_isBigMOPFFeasible`,
  `PowerSystemData.flowLower_upperEnvelope_valid_of_isBigMOPFFeasible`,
  `PowerSystemData.flowUpper_upperEnvelope_valid_of_isBigMOPFFeasible`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

open scoped ENNReal

/-! ### Private integration and convexity helpers -/

private lemma memLp_finset_sum_local {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {μ : MeasureTheory.Measure Ω₀} {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω₀ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.MemLp (f i) p μ) :
    MeasureTheory.MemLp (fun ω₀ ↦ ∑ i ∈ s, f i ω₀) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfun : (fun ω₀ ↦ ∑ i ∈ insert a s, f i ω₀) =
          fun ω₀ ↦ f a ω₀ + ∑ i ∈ s, f i ω₀ := by ext ω₀; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_local {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {μ : MeasureTheory.Measure Ω₀} (s : Finset ι) {f : ι → Ω₀ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun ω₀ ↦ ∑ i ∈ s, f i ω₀) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hfun : (fun ω₀ ↦ ∑ i ∈ insert a s, f i ω₀) =
          fun ω₀ ↦ f a ω₀ + ∑ i ∈ s, f i ω₀ := by ext ω₀; exact Finset.sum_insert ha
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {μ : MeasureTheory.Measure Ω₀} (s : Finset ι) {f : ι → Ω₀ → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ ω₀, (∑ i ∈ s, f i ω₀) ∂μ = ∑ i ∈ s, ∫ ω₀, f i ω₀ ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hs := integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun ω₀ ↦ ∑ i ∈ insert a s, f i ω₀) =
          fun ω₀ ↦ f a ω₀ + ∑ i ∈ s, f i ω₀ := by ext ω₀; exact Finset.sum_insert ha
      rw [hfun, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hs,
        Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma convex_sq_comb {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1) (a b : ℝ) :
    (u * a + v * b) ^ 2 ≤ u * a ^ 2 + v * b ^ 2 := by
  have hdiff : u * a ^ 2 + v * b ^ 2 - (u * a + v * b) ^ 2 =
      u * v * (a - b) ^ 2 + (1 - (u + v)) * (u * a ^ 2 + v * b ^ 2) := by ring
  rw [huv, sub_self, zero_mul, add_zero] at hdiff
  linarith [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (a - b))]

/-! ### 1. Power System Network, Nodal Injections, Affine Policy, and Power Balance -/

/-- Power system network and economic dispatch parameters over bus index type `N`, directed
transmission line index type `L`, and generating unit index type `G`. -/
@[ext]
structure PowerSystemData (N L G : Type*) where
  /-- Sending-end bus of each directed transmission line `l : L`. -/
  lineSrc : L → N
  /-- Receiving-end bus of each directed transmission line `l : L`. -/
  lineDst : L → N
  /-- Bus hosting each generating unit `g : G`. -/
  busOf : G → N
  /-- Predicted electricity net demand `d_n` at each bus `n : N`. -/
  demand : N → ℝ
  /-- Minimum generation capacity `p̲_g` of unit `g : G`. -/
  pMin : G → ℝ
  /-- Maximum generation capacity `p̅_g` of unit `g : G`. -/
  pMax : G → ℝ
  /-- Power transfer distribution factor (PTDF) matrix `B_{ln}`. -/
  ptdf : Matrix L N ℝ
  /-- Maximum transmission capacity `f̅_l` of line `l : L`. -/
  fMax : L → ℝ
  /-- Quadratic production cost coefficient `C_{2,g}` of unit `g : G`. -/
  c2 : G → ℝ
  /-- Linear production cost coefficient `C_{1,g}` of unit `g : G`. -/
  c1 : G → ℝ
  /-- Constant production cost coefficient `C_{0,g}` of unit `g : G`. -/
  c0 : G → ℝ

/-- Aggregated system-wise net-load forecast error `Ω = ∑ n, ω n`. -/
def aggForecastError {N : Type*} [Fintype N] (ω : N → ℝ) : ℝ := ∑ n : N, ω n

theorem aggForecastError_def {N : Type*} [Fintype N] :
    aggForecastError (N := N) = fun ω ↦ ∑ n : N, ω n := by rfl

@[simp, grind =]
theorem aggForecastError_apply {N : Type*} [Fintype N] (ω : N → ℝ) :
    aggForecastError ω = ∑ n : N, ω n := by rfl

theorem aggForecastError_zero {N : Type*} [Fintype N] : aggForecastError (0 : N → ℝ) = 0 := by
  simp

theorem aggForecastError_add {N : Type*} [Fintype N] (ω₁ ω₂ : N → ℝ) :
    aggForecastError (ω₁ + ω₂) = aggForecastError ω₁ + aggForecastError ω₂ :=
  Finset.sum_add_distrib

/-- Affine automatic generation control policy `p̃_g = p_g - β_g * Ω` adjusting generator dispatch
`p` via participation factors `β` in response to aggregated forecast error `Ω`. -/
def affineGenPolicy {N G : Type*} [Fintype N] (p β : G → ℝ) (ω : N → ℝ) (g : G) : ℝ :=
  p g - β g * aggForecastError ω

theorem affineGenPolicy_def {N G : Type*} [Fintype N] (p β : G → ℝ) :
    affineGenPolicy p β = fun (ω : N → ℝ) g ↦ p g - β g * aggForecastError ω := by rfl

@[simp, grind =]
theorem affineGenPolicy_apply {N G : Type*} [Fintype N] (p β : G → ℝ) (ω : N → ℝ) (g : G) :
    affineGenPolicy p β ω g = p g - β g * aggForecastError ω := by rfl

@[simp]
theorem affineGenPolicy_zero {N G : Type*} [Fintype N] (p β : G → ℝ) :
    affineGenPolicy p β (0 : N → ℝ) = p := by ext g; simp

/-- Cardinality of the continuous OPF decision index `G ⊕ G` equals `2 * Fintype.card G`. -/
theorem card_opfDecisionIndex (G : Type*) [Fintype G] :
    Fintype.card (G ⊕ G) = 2 * Fintype.card G := by rw [Fintype.card_sum, two_mul]

/-- Cardinality of the joint chance-constraint row index `(G ⊕ G) ⊕ (L ⊕ L)` equals
`2 * Fintype.card G + 2 * Fintype.card L`. -/
theorem card_opfRowIndex (G L : Type*) [Fintype G] [Fintype L] :
    Fintype.card ((G ⊕ G) ⊕ (L ⊕ L)) = 2 * Fintype.card G + 2 * Fintype.card L := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, two_mul, two_mul]

/-- Packs the four OPF Big-$M$ coefficient families `(M1, M2, M3, M4)` into a single row-indexed
matrix `((G ⊕ G) ⊕ (L ⊕ L)) → S → ℝ`. -/
def combineOPFBigM {G L S : Type*} (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ) :
    ((G ⊕ G) ⊕ (L ⊕ L)) → S → ℝ :=
  Sum.elim (Sum.elim M1 M2) (Sum.elim M3 M4)

theorem combineOPFBigM_def {G L S : Type*} (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ) :
    combineOPFBigM M1 M2 M3 M4 = Sum.elim (Sum.elim M1 M2) (Sum.elim M3 M4) := by rfl

@[simp, grind =]
theorem combineOPFBigM_genLB {G L S : Type*} (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ)
    (g : G) (s : S) : combineOPFBigM M1 M2 M3 M4 (Sum.inl (Sum.inl g)) s = M1 g s := by rfl

@[simp, grind =]
theorem combineOPFBigM_genUB {G L S : Type*} (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ)
    (g : G) (s : S) : combineOPFBigM M1 M2 M3 M4 (Sum.inl (Sum.inr g)) s = M2 g s := by rfl

@[simp, grind =]
theorem combineOPFBigM_flowLB {G L S : Type*} (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ)
    (l : L) (s : S) : combineOPFBigM M1 M2 M3 M4 (Sum.inr (Sum.inl l)) s = M3 l s := by rfl

@[simp, grind =]
theorem combineOPFBigM_flowUB {G L S : Type*} (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ)
    (l : L) (s : S) : combineOPFBigM M1 M2 M3 M4 (Sum.inr (Sum.inr l)) s = M4 l s := by rfl

namespace PowerSystemData

section NetworkAndBalance
variable {N L G : Type*}

/-- Subset `𝒢_n` of generating units located at bus `n`. -/
def gensAtBus (sys : PowerSystemData N L G) (n : N) : Set G := {g : G | sys.busOf g = n}

theorem gensAtBus_def (sys : PowerSystemData N L G) :
    sys.gensAtBus = fun n ↦ {g : G | sys.busOf g = n} := by rfl

@[simp, grind =]
theorem mem_gensAtBus_iff (sys : PowerSystemData N L G) (n : N) (g : G) :
    g ∈ sys.gensAtBus n ↔ sys.busOf g = n := by rfl

/-- Total power `∑_{g ∈ 𝒢_n} p_g` injected by generators located at bus `n`. -/
noncomputable def nodalGen [Fintype G] (sys : PowerSystemData N L G) (p : G → ℝ) (n : N) : ℝ :=
  ∑ g : G, (sys.gensAtBus n).indicator p g

theorem nodalGen_def [Fintype G] (sys : PowerSystemData N L G) :
    sys.nodalGen = fun p n ↦ ∑ g : G, (sys.gensAtBus n).indicator p g := by rfl

@[simp, grind =]
theorem nodalGen_apply [Fintype G] (sys : PowerSystemData N L G) (p : G → ℝ) (n : N) :
    sys.nodalGen p n = ∑ g : G, (sys.gensAtBus n).indicator p g := by rfl

theorem nodalGen_eq_sum_filter [Fintype G] [DecidableEq N] (sys : PowerSystemData N L G)
    (p : G → ℝ) (n : N) :
    sys.nodalGen p n = ∑ g ∈ Finset.univ.filter (fun g ↦ sys.busOf g = n), p g := by
  rw [nodalGen_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases h : sys.busOf g = n
  · simp [h, mem_gensAtBus_iff]
  · simp [h, mem_gensAtBus_iff]

theorem nodalGen_zero [Fintype G] (sys : PowerSystemData N L G) (n : N) :
    sys.nodalGen 0 n = 0 := by simp [nodalGen_apply]

theorem nodalGen_add [Fintype G] (sys : PowerSystemData N L G) (p₁ p₂ : G → ℝ) (n : N) :
    sys.nodalGen (p₁ + p₂) n = sys.nodalGen p₁ n + sys.nodalGen p₂ n := by
  classical
  simp only [nodalGen_apply, Set.indicator_apply, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem nodalGen_sub [Fintype G] (sys : PowerSystemData N L G) (p₁ p₂ : G → ℝ) (n : N) :
    sys.nodalGen (p₁ - p₂) n = sys.nodalGen p₁ n - sys.nodalGen p₂ n := by
  classical
  simp only [nodalGen_apply, Set.indicator_apply, Pi.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem nodalGen_smul [Fintype G] (sys : PowerSystemData N L G) (c : ℝ) (p : G → ℝ) (n : N) :
    sys.nodalGen (c • p) n = c * sys.nodalGen p n := by
  classical
  simp only [nodalGen_apply, Set.indicator_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem nodalGen_affineGenPolicy [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (ω : N → ℝ) (n : N) :
    sys.nodalGen (affineGenPolicy p β ω) n =
      sys.nodalGen p n - aggForecastError ω * sys.nodalGen β n := by
  have hpol : affineGenPolicy p β ω = p - aggForecastError ω • β := by
    ext g; simp [affineGenPolicy_apply, mul_comm]
  rw [hpol, sys.nodalGen_sub, sys.nodalGen_smul]

/-- Summing nodal generation injections over all buses recovers total system generation. -/
theorem sum_nodalGen [Fintype N] [Fintype G] (sys : PowerSystemData N L G) (p : G → ℝ) :
    ∑ n : N, sys.nodalGen p n = ∑ g : G, p g := by
  simp_rw [nodalGen_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single (sys.busOf g)]
  · exact Set.indicator_of_mem ((sys.mem_gensAtBus_iff (sys.busOf g) g).mpr rfl) p
  · intro n _ hne
    exact Set.indicator_of_notMem (fun h ↦ hne ((sys.mem_gensAtBus_iff n g).mp h).symm) p
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Weighted PTDF sum of nodal generation equals the generator-indexed PTDF sum. -/
theorem sum_ptdf_mul_nodalGen [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p : G → ℝ) (l : L) :
    ∑ n : N, sys.ptdf l n * sys.nodalGen p n = ∑ g : G, sys.ptdf l (sys.busOf g) * p g := by
  simp_rw [nodalGen_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Finset.sum_eq_single (sys.busOf g)]
  · rw [Set.indicator_of_mem ((sys.mem_gensAtBus_iff (sys.busOf g) g).mpr rfl) p]
  · intro n _ hne
    rw [Set.indicator_of_notMem (fun h ↦ hne ((sys.mem_gensAtBus_iff n g).mp h).symm) p, mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Realized uncertain electricity net demand `d̃_n = d_n - ω_n` at bus `n`. -/
def nodalNetLoad (sys : PowerSystemData N L G) (ω : N → ℝ) (n : N) : ℝ := sys.demand n - ω n

theorem nodalNetLoad_def (sys : PowerSystemData N L G) :
    sys.nodalNetLoad = fun ω n ↦ sys.demand n - ω n := by rfl

@[simp, grind =]
theorem nodalNetLoad_apply (sys : PowerSystemData N L G) (ω : N → ℝ) (n : N) :
    sys.nodalNetLoad ω n = sys.demand n - ω n := by rfl

@[simp]
theorem nodalNetLoad_zero (sys : PowerSystemData N L G) :
    sys.nodalNetLoad 0 = sys.demand := by ext n; simp

/-- Algebraic decomposition of the system-wise power balance mismatch under affine generation
control for any forecast error realization `ω`. -/
theorem powerBalance_eq [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (ω : N → ℝ) :
    (∑ g : G, affineGenPolicy p β ω g) - (∑ n : N, sys.nodalNetLoad ω n) =
      ((∑ g : G, p g) - (∑ n : N, sys.demand n)) + (1 - ∑ g : G, β g) * aggForecastError ω := by
  have hgen : ∑ g : G, affineGenPolicy p β ω g =
      (∑ g : G, p g) - (∑ g : G, β g) * aggForecastError ω := by
    simp only [affineGenPolicy_apply, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hload : ∑ n : N, sys.nodalNetLoad ω n = (∑ n : N, sys.demand n) - aggForecastError ω := by
    simp only [nodalNetLoad_apply, Finset.sum_sub_distrib, aggForecastError_apply]
  rw [hgen, hload]; ring

/-- Universal power-balance characterization: the affine generation policy balances uncertain
nodal net loads for every forecast error realization `ω : N → ℝ` if and only if nominal generation
matches nominal demand and the participation factors sum to `1`. -/
theorem forall_powerBalance_eq_zero_iff [Fintype N] [Nonempty N] [Fintype G]
    (sys : PowerSystemData N L G) (p β : G → ℝ) :
    (∀ ω : N → ℝ, (∑ g : G, affineGenPolicy p β ω g) - (∑ n : N, sys.nodalNetLoad ω n) = 0) ↔
      ((∑ g : G, p g) - (∑ n : N, sys.demand n) = 0 ∧ ∑ g : G, β g = 1) := by
  classical
  constructor
  · intro h
    have h0 := h 0
    rw [sys.powerBalance_eq, aggForecastError_zero, mul_zero, add_zero] at h0
    obtain ⟨n₀⟩ := ‹Nonempty N›
    let ω₁ : N → ℝ := fun n ↦ if n = n₀ then 1 else 0
    have hΩ₁ : aggForecastError ω₁ = 1 := by simp [aggForecastError_apply, ω₁]
    have h1 := h ω₁
    rw [sys.powerBalance_eq, h0, zero_add, hΩ₁, mul_one] at h1
    exact ⟨h0, by linarith⟩
  · rintro ⟨hp, hβ⟩ ω
    rw [sys.powerBalance_eq, hp, hβ, sub_self, zero_mul, add_zero]

end NetworkAndBalance

/-! ### 2. Realized and Expected Quadratic Production Cost -/

section ProductionCost
variable {N L G : Type*}

/-- Realized total quadratic generation cost across all units under forecast error `ω`. -/
def realizedProdCost [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (ω : N → ℝ) : ℝ :=
  ∑ g : G, (sys.c2 g * (p g - aggForecastError ω * β g) ^ 2 +
    sys.c1 g * (p g - aggForecastError ω * β g) + sys.c0 g)

theorem realizedProdCost_def [Fintype N] [Fintype G] (sys : PowerSystemData N L G) :
    sys.realizedProdCost = fun p β ω ↦
      ∑ g : G, (sys.c2 g * (p g - aggForecastError ω * β g) ^ 2 +
        sys.c1 g * (p g - aggForecastError ω * β g) + sys.c0 g) := by rfl

@[simp, grind =]
theorem realizedProdCost_apply [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (ω : N → ℝ) :
    sys.realizedProdCost p β ω =
      ∑ g : G, (sys.c2 g * (p g - aggForecastError ω * β g) ^ 2 +
        sys.c1 g * (p g - aggForecastError ω * β g) + sys.c0 g) := by rfl

theorem realizedProdCost_eq_sum_affineGenPolicy [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (p β : G → ℝ) (ω : N → ℝ) :
    sys.realizedProdCost p β ω =
      ∑ g : G, (sys.c2 g * (affineGenPolicy p β ω g) ^ 2 +
        sys.c1 g * affineGenPolicy p β ω g + sys.c0 g) := by
  rw [realizedProdCost_apply]
  exact Finset.sum_congr rfl fun g _ ↦ by simp only [affineGenPolicy_apply]; ring

/-- Deterministic expected quadratic generation cost objective parameterized by `varOmega`, the
variance (or sample variance) of the aggregated forecast error `Ω`. -/
def opfObjective [Fintype G] (sys : PowerSystemData N L G) (varOmega : ℝ) (p β : G → ℝ) : ℝ :=
  ∑ g : G, (sys.c2 g * (p g) ^ 2 + sys.c1 g * p g + sys.c0 g + varOmega * sys.c2 g * (β g) ^ 2)

theorem opfObjective_def [Fintype G] (sys : PowerSystemData N L G) :
    sys.opfObjective = fun varOmega p β ↦
      ∑ g : G, (sys.c2 g * (p g) ^ 2 + sys.c1 g * p g + sys.c0 g +
        varOmega * sys.c2 g * (β g) ^ 2) := by rfl

@[simp, grind =]
theorem opfObjective_apply [Fintype G] (sys : PowerSystemData N L G)
    (varOmega : ℝ) (p β : G → ℝ) :
    sys.opfObjective varOmega p β =
      ∑ g : G, (sys.c2 g * (p g) ^ 2 + sys.c1 g * p g + sys.c0 g +
        varOmega * sys.c2 g * (β g) ^ 2) := by rfl

/-- Decision-vector form of `opfObjective` on `(G ⊕ G) → ℝ`, reading `p = x ∘ Sum.inl` and
`β = x ∘ Sum.inr`. -/
def opfObjectiveVec [Fintype G] (sys : PowerSystemData N L G)
    (varOmega : ℝ) (x : (G ⊕ G) → ℝ) : ℝ :=
  sys.opfObjective varOmega (x ∘ Sum.inl) (x ∘ Sum.inr)

theorem opfObjectiveVec_def [Fintype G] (sys : PowerSystemData N L G) (varOmega : ℝ) :
    sys.opfObjectiveVec varOmega = fun x ↦
      sys.opfObjective varOmega (x ∘ Sum.inl) (x ∘ Sum.inr) := by rfl

@[simp, grind =]
theorem opfObjectiveVec_apply [Fintype G] (sys : PowerSystemData N L G)
    (varOmega : ℝ) (x : (G ⊕ G) → ℝ) :
    sys.opfObjectiveVec varOmega x =
      sys.opfObjective varOmega (x ∘ Sum.inl) (x ∘ Sum.inr) := by rfl

theorem opfObjectiveVec_sumElim [Fintype G] (sys : PowerSystemData N L G)
    (varOmega : ℝ) (p β : G → ℝ) :
    sys.opfObjectiveVec varOmega (Sum.elim p β) = sys.opfObjective varOmega p β := by rfl

/-- Expected quadratic generation cost identity: when each nodal forecast error `ω · n` is
square-integrable and zero-mean on a probability space `(Ω₀, μ)`, the Bochner expectation of
`realizedProdCost` equals `opfObjective` evaluated at `ProbabilityTheory.variance (Ω ∘ ω) μ`. -/
theorem integral_realizedProdCost_eq_opfObjective {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) [MeasureTheory.IsProbabilityMeasure μ]
    [Fintype N] [Fintype G] (sys : PowerSystemData N L G) (p β : G → ℝ) {ω : Ω₀ → N → ℝ}
    (hL2 : ∀ n : N, MeasureTheory.MemLp (fun ω₀ ↦ ω ω₀ n) 2 μ)
    (hmean : ∀ n : N, ∫ ω₀, ω ω₀ n ∂μ = 0) :
    ∫ ω₀, sys.realizedProdCost p β (ω ω₀) ∂μ =
      sys.opfObjective (ProbabilityTheory.variance (fun ω₀ ↦ aggForecastError (ω ω₀)) μ) p β := by
  let Ωrv : Ω₀ → ℝ := fun ω₀ ↦ aggForecastError (ω ω₀)
  have hΩ_L2 : MeasureTheory.MemLp Ωrv 2 μ := memLp_finset_sum_local Finset.univ fun n _ ↦ hL2 n
  have hω_int : ∀ n : N, MeasureTheory.Integrable (fun ω₀ ↦ ω ω₀ n) μ :=
    fun n ↦ (hL2 n).integrable one_le_two
  have hΩ_int : MeasureTheory.Integrable Ωrv μ := hΩ_L2.integrable one_le_two
  have hΩ_sq_int : MeasureTheory.Integrable (fun ω₀ ↦ Ωrv ω₀ ^ 2) μ := hΩ_L2.integrable_sq
  have hΩ_mean : ∫ ω₀, Ωrv ω₀ ∂μ = 0 := by
    change ∫ ω₀, (∑ n : N, ω ω₀ n) ∂μ = 0
    rw [integral_finset_sum_local Finset.univ fun n _ ↦ hω_int n]; simp [hmean]
  have hΩ_var : ProbabilityTheory.variance Ωrv μ = ∫ ω₀, Ωrv ω₀ ^ 2 ∂μ := by
    rw [ProbabilityTheory.variance_eq_integral hΩ_L2.aemeasurable]; simp [hΩ_mean]
  let f1 : G → Ω₀ → ℝ := fun g _ ↦ sys.c2 g * (p g) ^ 2 + sys.c1 g * p g + sys.c0 g
  let f2 : G → Ω₀ → ℝ := fun g ω₀ ↦ (-(2 * sys.c2 g * p g * β g + sys.c1 g * β g)) * Ωrv ω₀
  let f3 : G → Ω₀ → ℝ := fun g ω₀ ↦ (sys.c2 g * (β g) ^ 2) * (Ωrv ω₀ ^ 2)
  have hf1 : ∀ g, MeasureTheory.Integrable (f1 g) μ := fun _ ↦ MeasureTheory.integrable_const _
  have hf2 : ∀ g, MeasureTheory.Integrable (f2 g) μ := fun _ ↦ hΩ_int.const_mul _
  have hf3 : ∀ g, MeasureTheory.Integrable (f3 g) μ := fun _ ↦ hΩ_sq_int.const_mul _
  have hrew : (fun ω₀ ↦ sys.realizedProdCost p β (ω ω₀)) =
      fun ω₀ ↦ ∑ g : G, (f1 g + f2 g + f3 g) ω₀ := by
    ext ω₀; rw [realizedProdCost_apply]
    exact Finset.sum_congr rfl fun g _ ↦ by dsimp [f1, f2, f3, Ωrv]; ring
  rw [hrew, integral_finset_sum_local Finset.univ fun g _ ↦ ((hf1 g).add (hf2 g)).add (hf3 g),
    opfObjective_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  change ∫ ω₀, (f1 g + f2 g) ω₀ + f3 g ω₀ ∂μ = _
  rw [MeasureTheory.integral_add ((hf1 g).add (hf2 g)) (hf3 g)]
  change (∫ ω₀, f1 g ω₀ + f2 g ω₀ ∂μ) + (∫ ω₀, f3 g ω₀ ∂μ) = _
  rw [MeasureTheory.integral_add (hf1 g) (hf2 g)]
  dsimp only [f1, f2, f3]
  rw [MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, hΩ_mean, ← hΩ_var]
  dsimp only [Ωrv]
  simp only [MeasureTheory.probReal_univ, one_smul, mul_zero, add_zero]
  ring

end ProductionCost

/-! ### 3. JCC-OPF, SAA Big-M OPF, and Exact Rank-One JCCP Embedding -/

section FormulationsAndEmbedding
variable {N L G : Type*}

/-- Deterministic polyhedron of error-free OPF dispatch vectors `x : (G ⊕ G) → ℝ`, encoding
nonnegativity `p_g ≥ 0, β_g ≥ 0`, participation-factor normalization `∑_g β_g = 1`, nominal power
balance `∑_g p_g - ∑_n d_n = 0`, generator limits `p̲_g ≤ p_g ≤ p̅_g`, and PTDF line limits. -/
def opfDeterministicSet [Fintype N] [Fintype G] (sys : PowerSystemData N L G) :
    Set ((G ⊕ G) → ℝ) :=
  {x : (G ⊕ G) → ℝ |
    (∀ g : G, 0 ≤ x (Sum.inl g)) ∧ (∀ g : G, 0 ≤ x (Sum.inr g)) ∧
    (∑ g : G, x (Sum.inr g) = 1) ∧ ((∑ g : G, x (Sum.inl g)) - (∑ n : N, sys.demand n) = 0) ∧
    (∀ g : G, sys.pMin g ≤ x (Sum.inl g) ∧ x (Sum.inl g) ≤ sys.pMax g) ∧
    (∀ l : L,
      -sys.fMax l ≤ ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n) ∧
      ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n) ≤ sys.fMax l)}

theorem opfDeterministicSet_def [Fintype N] [Fintype G] (sys : PowerSystemData N L G) :
    sys.opfDeterministicSet = {x : (G ⊕ G) → ℝ |
      (∀ g : G, 0 ≤ x (Sum.inl g)) ∧ (∀ g : G, 0 ≤ x (Sum.inr g)) ∧
      (∑ g : G, x (Sum.inr g) = 1) ∧ ((∑ g : G, x (Sum.inl g)) - (∑ n : N, sys.demand n) = 0) ∧
      (∀ g : G, sys.pMin g ≤ x (Sum.inl g) ∧ x (Sum.inl g) ≤ sys.pMax g) ∧
      (∀ l : L, -sys.fMax l ≤
          ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n) ∧
        ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n) ≤ sys.fMax l)} := by
  rfl

@[simp, grind =]
theorem mem_opfDeterministicSet_iff [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (x : (G ⊕ G) → ℝ) :
    x ∈ sys.opfDeterministicSet ↔
      (∀ g : G, 0 ≤ x (Sum.inl g)) ∧ (∀ g : G, 0 ≤ x (Sum.inr g)) ∧
      (∑ g : G, x (Sum.inr g) = 1) ∧ ((∑ g : G, x (Sum.inl g)) - (∑ n : N, sys.demand n) = 0) ∧
      (∀ g : G, sys.pMin g ≤ x (Sum.inl g) ∧ x (Sum.inl g) ≤ sys.pMax g) ∧
      (∀ l : L, -sys.fMax l ≤
          ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n) ∧
        ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n) ≤ sys.fMax l) := by
  rfl

theorem mem_opfDeterministicSet_sumElim_iff [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) :
    Sum.elim p β ∈ sys.opfDeterministicSet ↔
      (∀ g : G, 0 ≤ p g) ∧ (∀ g : G, 0 ≤ β g) ∧
      (∑ g : G, β g = 1) ∧ ((∑ g : G, p g) - (∑ n : N, sys.demand n) = 0) ∧
      (∀ g : G, sys.pMin g ≤ p g ∧ p g ≤ sys.pMax g) ∧
      (∀ l : L, -sys.fMax l ≤ ∑ n : N, sys.ptdf l n * (sys.nodalGen p n - sys.demand n) ∧
        ∑ n : N, sys.ptdf l n * (sys.nodalGen p n - sys.demand n) ≤ sys.fMax l) := by rfl

/-- Convexity of the deterministic OPF polyhedron `opfDeterministicSet`. -/
theorem convex_opfDeterministicSet [Fintype N] [Fintype G] (sys : PowerSystemData N L G) :
    Convex ℝ sys.opfDeterministicSet := by
  intro x hx y hy u v hu hv huv
  rw [mem_opfDeterministicSet_iff] at hx hy ⊢
  rcases hx with ⟨hpx, hβx, hsumβx, hbalx, hlimx, hflowx⟩
  rcases hy with ⟨hpy, hβy, hsumβy, hbaly, hlimy, hflowy⟩
  refine ⟨fun g ↦ add_nonneg (mul_nonneg hu (hpx g)) (mul_nonneg hv (hpy g)),
    fun g ↦ add_nonneg (mul_nonneg hu (hβx g)) (mul_nonneg hv (hβy g)), ?_, ?_, ?_, ?_⟩
  · change ∑ g : G, (u * x (Sum.inr g) + v * y (Sum.inr g)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsumβx, hsumβy]; linarith
  · change (∑ g : G, (u * x (Sum.inl g) + v * y (Sum.inl g))) - (∑ n : N, sys.demand n) = 0
    have hx0 : ∑ g : G, x (Sum.inl g) = ∑ n : N, sys.demand n := sub_eq_zero.mp hbalx
    have hy0 : ∑ g : G, y (Sum.inl g) = ∑ n : N, sys.demand n := sub_eq_zero.mp hbaly
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hx0, hy0]
    have hd : (u + v) * (∑ n : N, sys.demand n) = ∑ n : N, sys.demand n := by rw [huv, one_mul]
    linarith
  · intro g
    change sys.pMin g ≤ u * x (Sum.inl g) + v * y (Sum.inl g) ∧
      u * x (Sum.inl g) + v * y (Sum.inl g) ≤ sys.pMax g
    have hmin : (u + v) * sys.pMin g = sys.pMin g := by rw [huv, one_mul]
    have hmax : (u + v) * sys.pMax g = sys.pMax g := by rw [huv, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hlimx g).1 hu,
        mul_le_mul_of_nonneg_left (hlimy g).1 hv],
      by linarith [mul_le_mul_of_nonneg_left (hlimx g).2 hu,
        mul_le_mul_of_nonneg_left (hlimy g).2 hv]⟩
  · intro l
    have hcomb : ((u • x + v • y) ∘ Sum.inl) = u • (x ∘ Sum.inl) + v • (y ∘ Sum.inl) := rfl
    have hlin : (∑ n : N, sys.ptdf l n *
          (sys.nodalGen ((u • x + v • y) ∘ Sum.inl) n - sys.demand n)) =
        u * (∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n)) +
          v * (∑ n : N, sys.ptdf l n * (sys.nodalGen (y ∘ Sum.inl) n - sys.demand n)) := by
      rw [hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [sys.nodalGen_add, sys.nodalGen_smul, sys.nodalGen_smul]
      have hd : sys.demand n = (u + v) * sys.demand n := by rw [huv, one_mul]
      nth_rw 1 [hd]; ring
    rw [hlin]
    have hf : (u + v) * sys.fMax l = sys.fMax l := by rw [huv, one_mul]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (hflowx l).1 hu,
        mul_le_mul_of_nonneg_left (hflowy l).1 hv],
      by linarith [mul_le_mul_of_nonneg_left (hflowx l).2 hu,
        mul_le_mul_of_nonneg_left (hflowy l).2 hv]⟩

private lemma continuous_nominalLineFlow [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (l : L) :
    Continuous (fun x : (G ⊕ G) → ℝ ↦
      ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n)) := by
  have hrew : (fun x : (G ⊕ G) → ℝ ↦
      ∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n)) =
      fun x : (G ⊕ G) → ℝ ↦
        (∑ g : G, sys.ptdf l (sys.busOf g) * x (Sum.inl g)) -
          ∑ n : N, sys.ptdf l n * sys.demand n := by
    ext x; simp_rw [mul_sub, Finset.sum_sub_distrib, sys.sum_ptdf_mul_nodalGen]; rfl
  rw [hrew]; fun_prop

/-- Closedness of the deterministic OPF polyhedron `opfDeterministicSet`. -/
theorem isClosed_opfDeterministicSet [Fintype N] [Fintype G] (sys : PowerSystemData N L G) :
    IsClosed sys.opfDeterministicSet := by
  have hEq : sys.opfDeterministicSet =
      (⋂ g : G, {x : (G ⊕ G) → ℝ | 0 ≤ x (Sum.inl g)}) ∩
      (⋂ g : G, {x : (G ⊕ G) → ℝ | 0 ≤ x (Sum.inr g)}) ∩
      {x : (G ⊕ G) → ℝ | ∑ g : G, x (Sum.inr g) = 1} ∩
      {x : (G ⊕ G) → ℝ | (∑ g : G, x (Sum.inl g)) - (∑ n : N, sys.demand n) = 0} ∩
      (⋂ g : G, {x : (G ⊕ G) → ℝ | x (Sum.inl g) ∈ Set.Icc (sys.pMin g) (sys.pMax g)}) ∩
      (⋂ l : L, {x : (G ⊕ G) → ℝ |
        (∑ n : N, sys.ptdf l n * (sys.nodalGen (x ∘ Sum.inl) n - sys.demand n)) ∈
          Set.Icc (-sys.fMax l) (sys.fMax l)}) := by
    ext x; simp [mem_opfDeterministicSet_iff, Set.mem_Icc, and_assoc]
  rw [hEq]
  exact ((((((isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _)).inter
    (isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_apply _))).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun _ ↦ isClosed_Icc.preimage (continuous_apply _))).inter
    (isClosed_iInter fun l ↦ isClosed_Icc.preimage (sys.continuous_nominalLineFlow l)))

/-- Compactness of the deterministic OPF polyhedron `opfDeterministicSet`: generator dispatches
lie in `[p̲_g, p̅_g]` and nonnegative participation factors summing to `1` lie in `[0, 1]`. -/
theorem isCompact_opfDeterministicSet [Fintype N] [Fintype G] (sys : PowerSystemData N L G) :
    IsCompact sys.opfDeterministicSet := by
  let box : (G ⊕ G) → Set ℝ :=
    Sum.elim (fun g ↦ Set.Icc (sys.pMin g) (sys.pMax g)) (fun _ ↦ Set.Icc (0 : ℝ) 1)
  have hbox : IsCompact (Set.pi Set.univ box) := isCompact_univ_pi fun i ↦ by
    cases i <;> exact isCompact_Icc
  refine hbox.of_isClosed_subset sys.isClosed_opfDeterministicSet fun x hx i _ ↦ ?_
  rcases (sys.mem_opfDeterministicSet_iff x).mp hx with ⟨_, hβ, hsumβ, _, hlim, _⟩
  cases i with
  | inl g => exact hlim g
  | inr g =>
      exact ⟨hβ g, (Finset.single_le_sum (fun g' _ ↦ hβ g') (Finset.mem_univ g)).trans_eq hsumβ⟩

/-- Convexity of `opfObjectiveVec` on `(G ⊕ G) → ℝ` when `C_{2,g} ≥ 0` and `varOmega ≥ 0`. -/
theorem convexOn_univ_opfObjectiveVec [Fintype G] (sys : PowerSystemData N L G)
    {varOmega : ℝ} (hc2 : ∀ g : G, 0 ≤ sys.c2 g) (hvar : 0 ≤ varOmega) :
    ConvexOn ℝ Set.univ (sys.opfObjectiveVec varOmega) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  simp only [opfObjectiveVec_apply, opfObjective_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ ↦ ?_
  change sys.c2 g * (u * x (Sum.inl g) + v * y (Sum.inl g)) ^ 2 +
      sys.c1 g * (u * x (Sum.inl g) + v * y (Sum.inl g)) + sys.c0 g +
      varOmega * sys.c2 g * (u * x (Sum.inr g) + v * y (Sum.inr g)) ^ 2 ≤
    u * (sys.c2 g * x (Sum.inl g) ^ 2 + sys.c1 g * x (Sum.inl g) + sys.c0 g +
        varOmega * sys.c2 g * x (Sum.inr g) ^ 2) +
      v * (sys.c2 g * y (Sum.inl g) ^ 2 + sys.c1 g * y (Sum.inl g) + sys.c0 g +
        varOmega * sys.c2 g * y (Sum.inr g) ^ 2)
  have hm1 := mul_le_mul_of_nonneg_left
    (convex_sq_comb hu hv huv (x (Sum.inl g)) (y (Sum.inl g))) (hc2 g)
  have hm2 := mul_le_mul_of_nonneg_left
    (convex_sq_comb hu hv huv (x (Sum.inr g)) (y (Sum.inr g))) (mul_nonneg hvar (hc2 g))
  have hc0 : (u + v) * sys.c0 g = sys.c0 g := by rw [huv, one_mul]
  linarith

/-- Convexity of `opfObjectiveVec` on `opfDeterministicSet` when `C_{2,g} ≥ 0` and `varOmega ≥ 0`.
-/
theorem convexOn_opfObjectiveVec [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    {varOmega : ℝ} (hc2 : ∀ g : G, 0 ≤ sys.c2 g) (hvar : 0 ≤ varOmega) :
    ConvexOn ℝ sys.opfDeterministicSet (sys.opfObjectiveVec varOmega) :=
  (sys.convexOn_univ_opfObjectiveVec hc2 hvar).subset (Set.subset_univ _)
    sys.convex_opfDeterministicSet

/-- Feasibility of `(p, β)` for the joint chance-constrained DC Optimal Power Flow problem with
risk tolerance `ε` under forecast error distribution `(Ω₀, μ, ω)`. -/
def IsJCCOPFFeasible {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : MeasureTheory.Measure Ω₀)
    [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (ε : ℝ) (p β : G → ℝ) : Prop :=
  Sum.elim p β ∈ sys.opfDeterministicSet ∧
    ENNReal.ofReal (1 - ε) ≤ μ {ω₀ : Ω₀ |
      (∀ g : G, sys.pMin g ≤ p g - aggForecastError (ω ω₀) * β g ∧
        p g - aggForecastError (ω ω₀) * β g ≤ sys.pMax g) ∧
      (∀ l : L,
        -sys.fMax l ≤ ∑ n : N, sys.ptdf l n *
          (sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ∧
        ∑ n : N, sys.ptdf l n * (sys.nodalGen
          (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ≤ sys.fMax l)}

theorem isJCCOPFFeasible_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : MeasureTheory.Measure Ω₀)
    [Fintype N] [Fintype G] (sys : PowerSystemData N L G) (ω : Ω₀ → N → ℝ) (ε : ℝ) :
    sys.IsJCCOPFFeasible μ ω ε = fun p β ↦
      Sum.elim p β ∈ sys.opfDeterministicSet ∧
        ENNReal.ofReal (1 - ε) ≤ μ {ω₀ : Ω₀ |
          (∀ g : G, sys.pMin g ≤ p g - aggForecastError (ω ω₀) * β g ∧
            p g - aggForecastError (ω ω₀) * β g ≤ sys.pMax g) ∧
          (∀ l : L, -sys.fMax l ≤ ∑ n : N, sys.ptdf l n * (sys.nodalGen
              (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ∧
            ∑ n : N, sys.ptdf l n * (sys.nodalGen
              (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ≤
              sys.fMax l)} := by rfl

@[simp, grind =]
theorem isJCCOPFFeasible_iff {Ω₀ : Type*} [MeasurableSpace Ω₀] (μ : MeasureTheory.Measure Ω₀)
    [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (ε : ℝ) (p β : G → ℝ) :
    sys.IsJCCOPFFeasible μ ω ε p β ↔
      Sum.elim p β ∈ sys.opfDeterministicSet ∧
        ENNReal.ofReal (1 - ε) ≤ μ {ω₀ : Ω₀ |
          (∀ g : G, sys.pMin g ≤ p g - aggForecastError (ω ω₀) * β g ∧
            p g - aggForecastError (ω ω₀) * β g ≤ sys.pMax g) ∧
          (∀ l : L, -sys.fMax l ≤ ∑ n : N, sys.ptdf l n * (sys.nodalGen
              (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ∧
            ∑ n : N, sys.ptdf l n * (sys.nodalGen
              (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ≤
              sys.fMax l)} := by rfl

/-- Error-free scenario consistency: any dispatch `(p, β)` in `opfDeterministicSet` satisfies all
realized generation and PTDF line-flow constraints when the forecast error vector is `ω = 0`. -/
theorem zero_error_constraints_of_mem_opfDeterministicSet [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) {p β : G → ℝ} (hx : Sum.elim p β ∈ sys.opfDeterministicSet) :
    (∀ g : G, sys.pMin g ≤ p g - aggForecastError (0 : N → ℝ) * β g ∧
      p g - aggForecastError (0 : N → ℝ) * β g ≤ sys.pMax g) ∧
    (∀ l : L,
      -sys.fMax l ≤ ∑ n : N, sys.ptdf l n *
        (sys.nodalGen (fun g ↦ p g - aggForecastError (0 : N → ℝ) * β g) n +
          (0 : N → ℝ) n - sys.demand n) ∧
      ∑ n : N, sys.ptdf l n *
        (sys.nodalGen (fun g ↦ p g - aggForecastError (0 : N → ℝ) * β g) n +
          (0 : N → ℝ) n - sys.demand n) ≤ sys.fMax l) := by
  rcases (sys.mem_opfDeterministicSet_sumElim_iff p β).mp hx with ⟨_, _, _, _, hlim, hflow⟩
  simp only [aggForecastError_zero, zero_mul, sub_zero, Pi.zero_apply, add_zero]
  exact ⟨hlim, hflow⟩

/-- Feasibility of `(p, β, y)` for the Sample Average Approximation Big-$M$ mixed-integer OPF
formulation over finite scenario set `S` with violation budget `pBudget` and Big-$M$ constants
`(M1, M2, M3, M4)`. -/
def IsBigMOPFFeasible {S : Type*} [Fintype N] [Fintype G] [Fintype S]
    (sys : PowerSystemData N L G) (ωS : S → N → ℝ) (pBudget : ℕ)
    (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ) (p β : G → ℝ) (y : S → ℝ) : Prop :=
  Sum.elim p β ∈ sys.opfDeterministicSet ∧
    (∀ g s, sys.pMin g - y s * M1 g s ≤ p g - aggForecastError (ωS s) * β g) ∧
    (∀ g s, p g - aggForecastError (ωS s) * β g ≤ sys.pMax g + y s * M2 g s) ∧
    (∀ l s, -sys.fMax l - y s * M3 l s ≤ ∑ n : N, sys.ptdf l n *
      (sys.nodalGen (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n)) ∧
    (∀ l s, ∑ n : N, sys.ptdf l n *
      (sys.nodalGen (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n) ≤
      sys.fMax l + y s * M4 l s) ∧
    (∑ s : S, y s ≤ (pBudget : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isBigMOPFFeasible_def {S : Type*} [Fintype N] [Fintype G] [Fintype S]
    (sys : PowerSystemData N L G) (ωS : S → N → ℝ) (pBudget : ℕ)
    (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ) :
    sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 = fun p β y ↦
      Sum.elim p β ∈ sys.opfDeterministicSet ∧
        (∀ g s, sys.pMin g - y s * M1 g s ≤ p g - aggForecastError (ωS s) * β g) ∧
        (∀ g s, p g - aggForecastError (ωS s) * β g ≤ sys.pMax g + y s * M2 g s) ∧
        (∀ l s, -sys.fMax l - y s * M3 l s ≤ ∑ n : N, sys.ptdf l n * (sys.nodalGen
          (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n)) ∧
        (∀ l s, ∑ n : N, sys.ptdf l n * (sys.nodalGen
          (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n) ≤
          sys.fMax l + y s * M4 l s) ∧
        (∑ s : S, y s ≤ (pBudget : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isBigMOPFFeasible_iff {S : Type*} [Fintype N] [Fintype G] [Fintype S]
    (sys : PowerSystemData N L G) (ωS : S → N → ℝ) (pBudget : ℕ)
    (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ) (p β : G → ℝ) (y : S → ℝ) :
    sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y ↔
      Sum.elim p β ∈ sys.opfDeterministicSet ∧
        (∀ g s, sys.pMin g - y s * M1 g s ≤ p g - aggForecastError (ωS s) * β g) ∧
        (∀ g s, p g - aggForecastError (ωS s) * β g ≤ sys.pMax g + y s * M2 g s) ∧
        (∀ l s, -sys.fMax l - y s * M3 l s ≤ ∑ n : N, sys.ptdf l n * (sys.nodalGen
          (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n)) ∧
        (∀ l s, ∑ n : N, sys.ptdf l n * (sys.nodalGen
          (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n) ≤
          sys.fMax l + y s * M4 l s) ∧
        (∑ s : S, y s ≤ (pBudget : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

/-- Deterministic baseline row vector `a_j^0 : (G ⊕ G) → ℝ` of the rank-one JCCP encoding of OPF
for row index `j : (G ⊕ G) ⊕ (L ⊕ L)`. -/
noncomputable def opfRowZero (sys : PowerSystemData N L G) :
    ((G ⊕ G) ⊕ (L ⊕ L)) → (G ⊕ G) → ℝ
  | Sum.inl (Sum.inl g) => Sum.elim (({g} : Set G).indicator (fun _ ↦ (-1 : ℝ))) 0
  | Sum.inl (Sum.inr g) => Sum.elim (({g} : Set G).indicator (fun _ ↦ (1 : ℝ))) 0
  | Sum.inr (Sum.inl l) => Sum.elim (fun g ↦ -sys.ptdf l (sys.busOf g)) 0
  | Sum.inr (Sum.inr l) => Sum.elim (fun g ↦ sys.ptdf l (sys.busOf g)) 0

/-- Forecast-error direction row vector `â_j : (G ⊕ G) → ℝ` of the rank-one JCCP encoding of OPF
for row index `j : (G ⊕ G) ⊕ (L ⊕ L)`. -/
noncomputable def opfRowHat (sys : PowerSystemData N L G) :
    ((G ⊕ G) ⊕ (L ⊕ L)) → (G ⊕ G) → ℝ
  | Sum.inl (Sum.inl g) => Sum.elim 0 (({g} : Set G).indicator (fun _ ↦ (1 : ℝ)))
  | Sum.inl (Sum.inr g) => Sum.elim 0 (({g} : Set G).indicator (fun _ ↦ (-1 : ℝ)))
  | Sum.inr (Sum.inl l) => Sum.elim 0 (fun g ↦ sys.ptdf l (sys.busOf g))
  | Sum.inr (Sum.inr l) => Sum.elim 0 (fun g ↦ -sys.ptdf l (sys.busOf g))

/-- Right-hand side scalar `b_j(ω)` of the rank-one JCCP encoding of OPF under forecast error
realization `ω : N → ℝ`. -/
def opfRHS [Fintype N] (sys : PowerSystemData N L G) (ω : N → ℝ) :
    ((G ⊕ G) ⊕ (L ⊕ L)) → ℝ
  | Sum.inl (Sum.inl g) => -sys.pMin g
  | Sum.inl (Sum.inr g) => sys.pMax g
  | Sum.inr (Sum.inl l) => sys.fMax l + ∑ n : N, sys.ptdf l n * (ω n - sys.demand n)
  | Sum.inr (Sum.inr l) => sys.fMax l + ∑ n : N, sys.ptdf l n * (sys.demand n - ω n)

@[simp, grind =]
theorem opfRHS_genLB [Fintype N] (sys : PowerSystemData N L G) (ω : N → ℝ) (g : G) :
    sys.opfRHS ω (Sum.inl (Sum.inl g)) = -sys.pMin g := by rfl

@[simp, grind =]
theorem opfRHS_genUB [Fintype N] (sys : PowerSystemData N L G) (ω : N → ℝ) (g : G) :
    sys.opfRHS ω (Sum.inl (Sum.inr g)) = sys.pMax g := by rfl

@[simp, grind =]
theorem opfRHS_flowLB [Fintype N] (sys : PowerSystemData N L G) (ω : N → ℝ) (l : L) :
    sys.opfRHS ω (Sum.inr (Sum.inl l)) =
      sys.fMax l + ∑ n : N, sys.ptdf l n * (ω n - sys.demand n) := by rfl

@[simp, grind =]
theorem opfRHS_flowUB [Fintype N] (sys : PowerSystemData N L G) (ω : N → ℝ) (l : L) :
    sys.opfRHS ω (Sum.inr (Sum.inr l)) =
      sys.fMax l + ∑ n : N, sys.ptdf l n * (sys.demand n - ω n) := by rfl

/-- Random technology-matrix row `a_j(ω(ω₀)) = a_j^0 + Ω(ω(ω₀)) • â_j` for the probabilistic
JCC-OPF formulation. -/
noncomputable def opfRandomRow {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (j : (G ⊕ G) ⊕ (L ⊕ L)) (ω₀ : Ω₀) : (G ⊕ G) → ℝ :=
  sys.opfRowZero j + aggForecastError (ω ω₀) • sys.opfRowHat j

theorem opfRandomRow_def {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G) (ω : Ω₀ → N → ℝ) :
    sys.opfRandomRow ω = fun j ω₀ ↦
      sys.opfRowZero j + aggForecastError (ω ω₀) • sys.opfRowHat j := by rfl

@[simp, grind =]
theorem opfRandomRow_apply {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (j : (G ⊕ G) ⊕ (L ⊕ L)) (ω₀ : Ω₀) (i : G ⊕ G) :
    sys.opfRandomRow ω j ω₀ i =
      sys.opfRowZero j i + aggForecastError (ω ω₀) * sys.opfRowHat j i := by rfl

theorem opfRandomRow_eq {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (j : (G ⊕ G) ⊕ (L ⊕ L)) (ω₀ : Ω₀) :
    sys.opfRandomRow ω j ω₀ =
      sys.opfRowZero j + aggForecastError (ω ω₀) • sys.opfRowHat j := by rfl

/-- Random right-hand side `b_j(ω(ω₀))` for the probabilistic JCC-OPF formulation. -/
def opfRandomRHS {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (j : (G ⊕ G) ⊕ (L ⊕ L)) (ω₀ : Ω₀) : ℝ := sys.opfRHS (ω ω₀) j

theorem opfRandomRHS_def {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G) (ω : Ω₀ → N → ℝ) :
    sys.opfRandomRHS ω = fun j ω₀ ↦ sys.opfRHS (ω ω₀) j := by rfl

@[simp, grind =]
theorem opfRandomRHS_apply {Ω₀ : Type*} [Fintype N] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (j : (G ⊕ G) ⊕ (L ⊕ L)) (ω₀ : Ω₀) :
    sys.opfRandomRHS ω j ω₀ = sys.opfRHS (ω ω₀) j := by rfl

/-- Canonical embedding of the Sample Average Approximation JCC-OPF problem into
`RankOneJCCPProblem (G ⊕ G) ((G ⊕ G) ⊕ (L ⊕ L)) S`, with `|I| = 2|G|` continuous variables and
`|J| = 2|G| + 2|L|` chance-constrained inequalities. -/
noncomputable def toRankOneJCCPProblem {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    RankOneJCCPProblem (G ⊕ G) ((G ⊕ G) ⊕ (L ⊕ L)) S where
  f := sys.opfObjectiveVec varOmegaHat
  X := sys.opfDeterministicSet
  aZero := sys.opfRowZero
  aHat := sys.opfRowHat
  Ω := fun _ s ↦ aggForecastError (ωS s)
  b := fun j s ↦ sys.opfRHS (ωS s) j
  p := pBudget

theorem toRankOneJCCPProblem_def {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    sys.toRankOneJCCPProblem varOmegaHat ωS pBudget =
      ⟨sys.opfObjectiveVec varOmegaHat, sys.opfDeterministicSet, sys.opfRowZero, sys.opfRowHat,
        fun _ s ↦ aggForecastError (ωS s), fun j s ↦ sys.opfRHS (ωS s) j, pBudget⟩ := by rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_f {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).f = sys.opfObjectiveVec varOmegaHat := by
  rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_X {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).X = sys.opfDeterministicSet := by rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_aZero {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).aZero = sys.opfRowZero := by rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_aHat {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).aHat = sys.opfRowHat := by rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_Ω {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ)
    (j : (G ⊕ G) ⊕ (L ⊕ L)) (s : S) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).Ω j s = aggForecastError (ωS s) := by rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_b {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ)
    (j : (G ⊕ G) ⊕ (L ⊕ L)) (s : S) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).b j s = sys.opfRHS (ωS s) j := by rfl

@[simp, grind =]
theorem toRankOneJCCPProblem_p {S : Type*} [Fintype N] [Fintype G]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ) :
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).p = pBudget := by rfl

@[simp]
theorem opfRowZero_dotProduct_sumElim_genLB [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (g : G) :
    Sum.elim p β ⬝ᵥ sys.opfRowZero (Sum.inl (Sum.inl g)) = -p g := by
  simp only [opfRowZero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hne; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  · intro hg; exact absurd (Finset.mem_univ g) hg

@[simp]
theorem opfRowZero_dotProduct_sumElim_genUB [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (g : G) :
    Sum.elim p β ⬝ᵥ sys.opfRowZero (Sum.inl (Sum.inr g)) = p g := by
  simp only [opfRowZero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hne; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  · intro hg; exact absurd (Finset.mem_univ g) hg

@[simp]
theorem opfRowZero_dotProduct_sumElim_flowLB [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (l : L) :
    Sum.elim p β ⬝ᵥ sys.opfRowZero (Sum.inr (Sum.inl l)) =
      -∑ n : N, sys.ptdf l n * sys.nodalGen p n := by
  rw [sys.sum_ptdf_mul_nodalGen]
  simp only [opfRowZero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem opfRowZero_dotProduct_sumElim_flowUB [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (l : L) :
    Sum.elim p β ⬝ᵥ sys.opfRowZero (Sum.inr (Sum.inr l)) =
      ∑ n : N, sys.ptdf l n * sys.nodalGen p n := by
  rw [sys.sum_ptdf_mul_nodalGen]
  simp only [opfRowZero, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem opfRowHat_dotProduct_sumElim_genLB [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (g : G) :
    sys.opfRowHat (Sum.inl (Sum.inl g)) ⬝ᵥ Sum.elim p β = β g := by
  simp only [opfRowHat, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hne; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  · intro hg; exact absurd (Finset.mem_univ g) hg

@[simp]
theorem opfRowHat_dotProduct_sumElim_genUB [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (g : G) :
    sys.opfRowHat (Sum.inl (Sum.inr g)) ⬝ᵥ Sum.elim p β = -β g := by
  simp only [opfRowHat, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hne; simp [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)]
  · intro hg; exact absurd (Finset.mem_univ g) hg

@[simp]
theorem opfRowHat_dotProduct_sumElim_flowLB [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (l : L) :
    sys.opfRowHat (Sum.inr (Sum.inl l)) ⬝ᵥ Sum.elim p β =
      ∑ n : N, sys.ptdf l n * sys.nodalGen β n := by
  rw [sys.sum_ptdf_mul_nodalGen]; simp [opfRowHat, dotProduct]

@[simp]
theorem opfRowHat_dotProduct_sumElim_flowUB [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (l : L) :
    sys.opfRowHat (Sum.inr (Sum.inr l)) ⬝ᵥ Sum.elim p β =
      -∑ n : N, sys.ptdf l n * sys.nodalGen β n := by
  rw [sys.sum_ptdf_mul_nodalGen]
  simp only [opfRowHat, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma realizedLineFlow_decomp [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (p β : G → ℝ) (ω : N → ℝ) (l : L) :
    (∑ n : N, sys.ptdf l n *
        (sys.nodalGen (fun g ↦ p g - aggForecastError ω * β g) n - sys.demand n + ω n)) =
      (∑ n : N, sys.ptdf l n * sys.nodalGen p n) -
        aggForecastError ω * (∑ n : N, sys.ptdf l n * sys.nodalGen β n) +
        ∑ n : N, sys.ptdf l n * (ω n - sys.demand n) := by
  have hpol : (fun g ↦ p g - aggForecastError ω * β g) = affineGenPolicy p β ω := by
    ext g; simp [affineGenPolicy_apply, mul_comm]
  simp_rw [hpol, sys.nodalGen_affineGenPolicy]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma opfRow_slack_iff [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (ω : N → ℝ) (p β : G → ℝ) (r : ((G ⊕ G) ⊕ (L ⊕ L)) → ℝ) :
    (∀ j : (G ⊕ G) ⊕ (L ⊕ L),
        aggForecastError ω * (sys.opfRowHat j ⬝ᵥ Sum.elim p β) - sys.opfRHS ω j +
          (Sum.elim p β ⬝ᵥ sys.opfRowZero j) ≤ r j) ↔
      (∀ g : G, sys.pMin g - r (Sum.inl (Sum.inl g)) ≤ p g - aggForecastError ω * β g) ∧
      (∀ g : G, p g - aggForecastError ω * β g ≤ sys.pMax g + r (Sum.inl (Sum.inr g))) ∧
      (∀ l : L, -sys.fMax l - r (Sum.inr (Sum.inl l)) ≤ ∑ n : N, sys.ptdf l n *
        (sys.nodalGen (fun g ↦ p g - aggForecastError ω * β g) n - sys.demand n + ω n)) ∧
      (∀ l : L, ∑ n : N, sys.ptdf l n *
        (sys.nodalGen (fun g ↦ p g - aggForecastError ω * β g) n - sys.demand n + ω n) ≤
        sys.fMax l + r (Sum.inr (Sum.inr l))) := by
  have hneg : ∀ l : L, (∑ n : N, sys.ptdf l n * (sys.demand n - ω n)) =
      -(∑ n : N, sys.ptdf l n * (ω n - sys.demand n)) := fun l ↦ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [Sum.forall]
  refine ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨fun g ↦ ?_, fun g ↦ ?_, fun l ↦ ?_, fun l ↦ ?_⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨fun g ↦ ?_, fun g ↦ ?_⟩, ⟨fun l ↦ ?_, fun l ↦ ?_⟩⟩⟩
  · have hg := h1 g; simp only [opfRowHat_dotProduct_sumElim_genLB, opfRHS_genLB,
      opfRowZero_dotProduct_sumElim_genLB] at hg; linarith
  · have hg := h2 g; simp only [opfRowHat_dotProduct_sumElim_genUB, opfRHS_genUB,
      opfRowZero_dotProduct_sumElim_genUB] at hg; linarith
  · have hl := h3 l; simp only [opfRowHat_dotProduct_sumElim_flowLB, opfRHS_flowLB,
      opfRowZero_dotProduct_sumElim_flowLB] at hl
    rw [sys.realizedLineFlow_decomp p β ω l]; linarith
  · have hl := h4 l; simp only [opfRowHat_dotProduct_sumElim_flowUB, opfRHS_flowUB,
      opfRowZero_dotProduct_sumElim_flowUB, hneg l] at hl
    rw [sys.realizedLineFlow_decomp p β ω l]; linarith
  · simp only [opfRowHat_dotProduct_sumElim_genLB, opfRHS_genLB,
      opfRowZero_dotProduct_sumElim_genLB]; linarith [h1 g]
  · simp only [opfRowHat_dotProduct_sumElim_genUB, opfRHS_genUB,
      opfRowZero_dotProduct_sumElim_genUB]; linarith [h2 g]
  · simp only [opfRowHat_dotProduct_sumElim_flowLB, opfRHS_flowLB,
      opfRowZero_dotProduct_sumElim_flowLB]
    have hl := h3 l; rw [sys.realizedLineFlow_decomp p β ω l] at hl; linarith
  · simp only [opfRowHat_dotProduct_sumElim_flowUB, opfRHS_flowUB,
      opfRowZero_dotProduct_sumElim_flowUB, hneg l]
    have hl := h4 l; rw [sys.realizedLineFlow_decomp p β ω l] at hl; linarith

/-- Exact equivalence between probabilistic JCC-OPF feasibility and general linear JCCP
feasibility `IsJCCPFeasible` with decision vector `Sum.elim p β`, deterministic set
`opfDeterministicSet`, random rows `opfRandomRow`, and random right-hand sides `opfRandomRHS`. -/
theorem isJCCOPFFeasible_iff_isJCCPFeasible {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : MeasureTheory.Measure Ω₀) [Fintype N] [Fintype G] (sys : PowerSystemData N L G)
    (ω : Ω₀ → N → ℝ) (ε : ℝ) (p β : G → ℝ) :
    sys.IsJCCOPFFeasible μ ω ε p β ↔
      IsJCCPFeasible μ sys.opfDeterministicSet
        (sys.opfRandomRow ω) (sys.opfRandomRHS ω) ε (Sum.elim p β) := by
  rw [isJCCOPFFeasible_iff, isJCCPFeasible_iff]
  refine and_congr_right fun _ ↦ ?_
  suffices hset :
      {ω₀ : Ω₀ |
        (∀ g : G, sys.pMin g ≤ p g - aggForecastError (ω ω₀) * β g ∧
          p g - aggForecastError (ω ω₀) * β g ≤ sys.pMax g) ∧
        (∀ l : L, -sys.fMax l ≤ ∑ n : N, sys.ptdf l n *
            (sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n -
              sys.demand n) ∧
          ∑ n : N, sys.ptdf l n *
            (sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n -
              sys.demand n) ≤ sys.fMax l)} =
      {ω₀ : Ω₀ | ∀ j : (G ⊕ G) ⊕ (L ⊕ L),
        sys.opfRandomRow ω j ω₀ ⬝ᵥ Sum.elim p β ≤ sys.opfRandomRHS ω j ω₀} by
    rw [hset]
  ext ω₀
  change ((∀ g : G, sys.pMin g ≤ p g - aggForecastError (ω ω₀) * β g ∧
        p g - aggForecastError (ω ω₀) * β g ≤ sys.pMax g) ∧
      (∀ l : L, -sys.fMax l ≤ ∑ n : N, sys.ptdf l n *
          (sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ∧
        ∑ n : N, sys.ptdf l n *
          (sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n) ≤
          sys.fMax l)) ↔
    (∀ j : (G ⊕ G) ⊕ (L ⊕ L), sys.opfRandomRow ω j ω₀ ⬝ᵥ Sum.elim p β ≤ sys.opfRandomRHS ω j ω₀)
  have hrow : (∀ j : (G ⊕ G) ⊕ (L ⊕ L),
      sys.opfRandomRow ω j ω₀ ⬝ᵥ Sum.elim p β ≤ sys.opfRandomRHS ω j ω₀) ↔
      (∀ j : (G ⊕ G) ⊕ (L ⊕ L),
        aggForecastError (ω ω₀) * (sys.opfRowHat j ⬝ᵥ Sum.elim p β) - sys.opfRHS (ω ω₀) j +
          (Sum.elim p β ⬝ᵥ sys.opfRowZero j) ≤ (fun _ ↦ (0 : ℝ)) j) := by
    refine forall_congr' fun j ↦ ?_
    simp only [opfRandomRow_eq, opfRandomRHS_apply, add_dotProduct, smul_dotProduct,
      smul_eq_mul, dotProduct_comm (sys.opfRowZero j) (Sum.elim p β)]
    constructor <;> intro h <;> linarith
  rw [hrow, sys.opfRow_slack_iff (ω ω₀) p β (fun _ ↦ 0)]
  have hadd_sub : ∀ n : N,
      sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n + ω ω₀ n - sys.demand n =
      sys.nodalGen (fun g ↦ p g - aggForecastError (ω ω₀) * β g) n - sys.demand n + ω ω₀ n :=
    fun _ ↦ by ring
  simp only [sub_zero, add_zero, forall_and, hadd_sub, and_assoc]

/-- Exact equivalence between the SAA Big-$M$ OPF formulation `IsBigMOPFFeasible` and rank-one
Big-$M$ MIP feasibility `(sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).IsMIPFeasible`. -/
theorem isBigMOPFFeasible_iff_rankOneIsMIPFeasible {S : Type*} [Fintype N] [Fintype G] [Fintype S]
    (sys : PowerSystemData N L G) (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ)
    (M1 M2 : G → S → ℝ) (M3 M4 : L → S → ℝ) (p β : G → ℝ) (y : S → ℝ) :
    sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y ↔
      (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).IsMIPFeasible
        (combineOPFBigM M1 M2 M3 M4) (Sum.elim p β) y := by
  rw [isBigMOPFFeasible_iff, RankOneJCCPProblem.isMIPFeasible_iff]
  simp only [toRankOneJCCPProblem_X, toRankOneJCCPProblem_Ω, toRankOneJCCPProblem_aHat,
    toRankOneJCCPProblem_b, toRankOneJCCPProblem_aZero, toRankOneJCCPProblem_p]
  refine and_congr_right fun _ ↦ ?_
  have hswap : (∀ j s,
      aggForecastError (ωS s) * (sys.opfRowHat j ⬝ᵥ Sum.elim p β) - sys.opfRHS (ωS s) j +
        (Sum.elim p β ⬝ᵥ sys.opfRowZero j) ≤ combineOPFBigM M1 M2 M3 M4 j s * y s) ↔
      (∀ s : S,
        (∀ g : G, sys.pMin g - y s * M1 g s ≤ p g - aggForecastError (ωS s) * β g) ∧
        (∀ g : G, p g - aggForecastError (ωS s) * β g ≤ sys.pMax g + y s * M2 g s) ∧
        (∀ l : L, -sys.fMax l - y s * M3 l s ≤ ∑ n : N, sys.ptdf l n *
          (sys.nodalGen (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n)) ∧
        (∀ l : L, ∑ n : N, sys.ptdf l n *
          (sys.nodalGen (fun g ↦ p g - aggForecastError (ωS s) * β g) n - sys.demand n + ωS s n) ≤
          sys.fMax l + y s * M4 l s)) := by
    rw [forall_comm]
    refine forall_congr' fun s ↦ ?_
    have hr := sys.opfRow_slack_iff (ωS s) p β (fun j ↦ y s * combineOPFBigM M1 M2 M3 M4 j s)
    simp only [mul_comm (combineOPFBigM M1 M2 M3 M4 _ s) (y s)]
    simpa [combineOPFBigM_genLB, combineOPFBigM_genUB, combineOPFBigM_flowLB,
      combineOPFBigM_flowUB] using hr
  rw [hswap]
  constructor
  · rintro ⟨h1, h2, h3, h4, hs, hb⟩
    exact ⟨fun s ↦ ⟨fun g ↦ h1 g s, fun g ↦ h2 g s, fun l ↦ h3 l s, fun l ↦ h4 l s⟩, hs, hb⟩
  · rintro ⟨hall, hs, hb⟩
    exact ⟨fun g s ↦ (hall s).1 g, fun g s ↦ (hall s).2.1 g,
      fun l s ↦ (hall s).2.2.1 l, fun l s ↦ (hall s).2.2.2 l, hs, hb⟩

/-- Under a uniform discrete distribution over nonempty finite sample space `S` with
`pBudget = violationBudget ε (Fintype.card S)` (`0 ≤ ε`) and valid Big-$M$ constants, probabilistic
JCC-OPF feasibility is equivalent to existence of binary scenario indicators `y` feasible for the
Big-$M$ OPF MIP. -/
theorem isJCCOPFFeasible_saa_iff_exists_isBigMOPFFeasible {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (sys : PowerSystemData N L G)
    (μ : MeasureTheory.Measure S) (hμ : ∀ s : S, μ {s} = (Fintype.card S : ℝ≥0∞)⁻¹)
    (varOmegaHat : ℝ) (ωS : S → N → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    {pBudget : ℕ} (hp : pBudget = violationBudget ε (Fintype.card S))
    {M1 M2 : G → S → ℝ} {M3 M4 : L → S → ℝ}
    (hM : (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).IsValidBigM
      (combineOPFBigM M1 M2 M3 M4))
    (p β : G → ℝ) :
    sys.IsJCCOPFFeasible μ ωS ε p β ↔
      ∃ y : S → ℝ, sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y := by
  let P := sys.toRankOneJCCPProblem varOmegaHat ωS pBudget
  have ha : sys.opfRandomRow ωS = P.toSAAMIPProblem.a := by ext j s i; simp [P]
  have hb : sys.opfRandomRHS ωS = P.toSAAMIPProblem.b := by ext j s; simp [P]
  have hX : sys.opfDeterministicSet = P.toSAAMIPProblem.X := by simp [P]
  have hp' : P.toSAAMIPProblem.p = violationBudget ε (Fintype.card S) := by simpa [P] using hp
  rw [sys.isJCCOPFFeasible_iff_isJCCPFeasible, hX, ha, hb,
    P.toSAAMIPProblem.isJCCPFeasible_iff_mem_feasibleRegion μ hμ hε hp',
    P.toSAAMIPProblem_feasibleRegion, ← P.mipProjX_eq_feasibleRegion hM, P.mem_mipProjX_iff]
  exact exists_congr fun y ↦
    (sys.isBigMOPFFeasible_iff_rankOneIsMIPFeasible varOmegaHat ωS pBudget M1 M2 M3 M4 p β y).symm

/-! ### Direct Transfer of Section 2 Tightening, Screening, and Envelope Valid Inequalities -/

/-- Exactness of Iterative Coefficient Strengthening `T(κ)` (`κ ≥ 1`) with valid cuts `V` applied
directly to the JCC-OPF SAA formulation: compactness of `opfDeterministicSet` holds automatically
without external boundedness hypotheses. -/
theorem opf_mipProjX_tunedBigMWithCuts_eq_feasibleRegion {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ)
    {V : Set ((G ⊕ G) → ℝ)}
    (hV : ∀ x ∈ (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion, x ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    let P := (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem
    P.mipProjX (P.tunedBigMWithCuts V κ) =
      (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion := by
  let P := (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem
  have hXc : IsCompact P.X := by simpa [P] using sys.isCompact_opfDeterministicSet
  have hVp : ∀ x ∈ P.feasibleRegion, x ∈ V := by simpa [P] using hV
  change P.mipProjX (P.tunedBigMWithCuts V κ) =
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion
  rw [P.mipProjX_tunedBigMWithCuts_eq_feasibleRegion hXc hVp hκ]
  exact RankOneJCCPProblem.toSAAMIPProblem_feasibleRegion _

/-- Exactness of single-iteration Tightening and Screening `TS(1)` / `TS+V(1)` under weak
nonpositivity screening `M^1_{js} ≤ 0` applied directly to the JCC-OPF SAA formulation. -/
theorem opf_screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ)
    {V : Set ((G ⊕ G) → ℝ)}
    (hV : ∀ x ∈ (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion, x ∈ V) :
    let P := (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem
    P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V 1)
        {q | 0 < P.tunedBigMWithCuts V 1 q.1 q.2} =
      (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion := by
  let P := (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem
  have hXc : IsCompact P.X := by simpa [P] using sys.isCompact_opfDeterministicSet
  have hVp : ∀ x ∈ P.feasibleRegion, x ∈ V := by simpa [P] using hV
  change P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V 1)
      {q | 0 < P.tunedBigMWithCuts V 1 q.1 q.2} =
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion
  rw [P.screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion hXc hVp]
  exact RankOneJCCPProblem.toSAAMIPProblem_feasibleRegion _

/-- Exactness of multi-iteration Tightening and Screening `TS(κ)` / `TS+V(κ)` (`κ ≥ 1`) under
strict negativity screening `M^κ_{js} < 0` applied directly to the JCC-OPF SAA formulation: both
compactness and convexity of `opfDeterministicSet` hold automatically. -/
theorem opf_screenedMIPProjXWithCuts_strict_eq_feasibleRegion {S : Type*}
    [Fintype N] [Finite L] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (varOmegaHat : ℝ) (ωS : S → N → ℝ) (pBudget : ℕ)
    {V : Set ((G ⊕ G) → ℝ)} (hVconv : Convex ℝ V)
    (hV : ∀ x ∈ (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion, x ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hne : (((sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem).relMIPSetWithCuts
      V (((sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem).iteratedBigMWithCuts
        V (κ - 1))).Nonempty) :
    let P := (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem
    P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V κ)
        {q | 0 ≤ P.tunedBigMWithCuts V κ q.1 q.2} =
      (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion := by
  let P := (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).toSAAMIPProblem
  have hXc : IsCompact P.X := by simpa [P] using sys.isCompact_opfDeterministicSet
  have hXconv : Convex ℝ P.X := by simpa [P] using sys.convex_opfDeterministicSet
  have hVp : ∀ x ∈ P.feasibleRegion, x ∈ V := by simpa [P] using hV
  change P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V κ)
      {q | 0 ≤ P.tunedBigMWithCuts V κ q.1 q.2} =
    (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).feasibleRegion
  rw [P.screenedMIPProjXWithCuts_strict_eq_feasibleRegion hXc hXconv hVconv hVp hκ hne]
  exact RankOneJCCPProblem.toSAAMIPProblem_feasibleRegion _

/-- Transfer of the `(pBudget + 1)`-upper-envelope valid inequality to every row `j` of any
feasible solution `(p, β, y)` of the SAA Big-$M$ OPF problem (for arbitrary Big-$M$ values). -/
theorem upperEnvelope_valid_of_isBigMOPFFeasible {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (varOmegaHat : ℝ) (ωS : S → N → ℝ) {pBudget : ℕ} (hp : pBudget < Fintype.card S)
    {M1 M2 : G → S → ℝ} {M3 M4 : L → S → ℝ} {p β : G → ℝ} {y : S → ℝ}
    (hfeas : sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y)
    (j : (G ⊕ G) ⊕ (L ⊕ L)) :
    let P := sys.toRankOneJCCPProblem varOmegaHat ωS pBudget
    kUpperEnvelopeFun (P.Ω j) (P.b j) (pBudget + 1) (P.aHat j ⬝ᵥ Sum.elim p β) +
      (Sum.elim p β ⬝ᵥ P.aZero j) ≤ 0 := by
  have hmip := (sys.isBigMOPFFeasible_iff_rankOneIsMIPFeasible varOmegaHat ωS pBudget
    M1 M2 M3 M4 p β y).mp hfeas
  exact (sys.toRankOneJCCPProblem varOmegaHat ωS pBudget).upperEnvelope_valid_of_isMIPFeasible
    j hp hmip

/-- Explicit `(pBudget + 1)`-upper-envelope valid inequality on minimum generation capacity for
unit `g` satisfied by every feasible solution `(p, β, y)` of the Big-$M$ OPF MIP. -/
theorem genLower_upperEnvelope_valid_of_isBigMOPFFeasible {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (ωS : S → N → ℝ) {pBudget : ℕ} (hp : pBudget < Fintype.card S)
    {M1 M2 : G → S → ℝ} {M3 M4 : L → S → ℝ} {p β : G → ℝ} {y : S → ℝ}
    (hfeas : sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y) (g : G) :
    kUpperEnvelopeFun (fun s ↦ aggForecastError (ωS s)) (fun _ ↦ -sys.pMin g)
      (pBudget + 1) (β g) - p g ≤ 0 := by
  have h := sys.upperEnvelope_valid_of_isBigMOPFFeasible 0 ωS hp hfeas (Sum.inl (Sum.inl g))
  dsimp only at h
  have hΩ : (sys.toRankOneJCCPProblem 0 ωS pBudget).Ω (Sum.inl (Sum.inl g)) =
      fun s ↦ aggForecastError (ωS s) := rfl
  have hb : (sys.toRankOneJCCPProblem 0 ωS pBudget).b (Sum.inl (Sum.inl g)) =
      fun _ ↦ -sys.pMin g := rfl
  rw [hΩ, hb, sys.toRankOneJCCPProblem_aHat, sys.toRankOneJCCPProblem_aZero,
    sys.opfRowHat_dotProduct_sumElim_genLB, sys.opfRowZero_dotProduct_sumElim_genLB] at h
  linarith

/-- Explicit `(pBudget + 1)`-upper-envelope valid inequality on maximum generation capacity for
unit `g` satisfied by every feasible solution `(p, β, y)` of the Big-$M$ OPF MIP. -/
theorem genUpper_upperEnvelope_valid_of_isBigMOPFFeasible {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (ωS : S → N → ℝ) {pBudget : ℕ} (hp : pBudget < Fintype.card S)
    {M1 M2 : G → S → ℝ} {M3 M4 : L → S → ℝ} {p β : G → ℝ} {y : S → ℝ}
    (hfeas : sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y) (g : G) :
    kUpperEnvelopeFun (fun s ↦ aggForecastError (ωS s)) (fun _ ↦ sys.pMax g)
      (pBudget + 1) (-β g) + p g ≤ 0 := by
  have h := sys.upperEnvelope_valid_of_isBigMOPFFeasible 0 ωS hp hfeas (Sum.inl (Sum.inr g))
  dsimp only at h
  have hΩ : (sys.toRankOneJCCPProblem 0 ωS pBudget).Ω (Sum.inl (Sum.inr g)) =
      fun s ↦ aggForecastError (ωS s) := rfl
  have hb : (sys.toRankOneJCCPProblem 0 ωS pBudget).b (Sum.inl (Sum.inr g)) =
      fun _ ↦ sys.pMax g := rfl
  rw [hΩ, hb, sys.toRankOneJCCPProblem_aHat, sys.toRankOneJCCPProblem_aZero,
    sys.opfRowHat_dotProduct_sumElim_genUB, sys.opfRowZero_dotProduct_sumElim_genUB] at h
  exact h

/-- Explicit `(pBudget + 1)`-upper-envelope valid inequality on lower PTDF transmission capacity
for line `l` satisfied by every feasible solution `(p, β, y)` of the Big-$M$ OPF MIP. -/
theorem flowLower_upperEnvelope_valid_of_isBigMOPFFeasible {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (ωS : S → N → ℝ) {pBudget : ℕ} (hp : pBudget < Fintype.card S)
    {M1 M2 : G → S → ℝ} {M3 M4 : L → S → ℝ} {p β : G → ℝ} {y : S → ℝ}
    (hfeas : sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y) (l : L) :
    kUpperEnvelopeFun (fun s ↦ aggForecastError (ωS s))
      (fun s ↦ sys.fMax l + ∑ n : N, sys.ptdf l n * (ωS s n - sys.demand n))
      (pBudget + 1) (∑ n : N, sys.ptdf l n * sys.nodalGen β n) -
      (∑ n : N, sys.ptdf l n * sys.nodalGen p n) ≤ 0 := by
  have h := sys.upperEnvelope_valid_of_isBigMOPFFeasible 0 ωS hp hfeas (Sum.inr (Sum.inl l))
  dsimp only at h
  have hΩ : (sys.toRankOneJCCPProblem 0 ωS pBudget).Ω (Sum.inr (Sum.inl l)) =
      fun s ↦ aggForecastError (ωS s) := rfl
  have hb : (sys.toRankOneJCCPProblem 0 ωS pBudget).b (Sum.inr (Sum.inl l)) =
      fun s ↦ sys.fMax l + ∑ n : N, sys.ptdf l n * (ωS s n - sys.demand n) := rfl
  rw [hΩ, hb, sys.toRankOneJCCPProblem_aHat, sys.toRankOneJCCPProblem_aZero,
    sys.opfRowHat_dotProduct_sumElim_flowLB, sys.opfRowZero_dotProduct_sumElim_flowLB] at h
  linarith

/-- Explicit `(pBudget + 1)`-upper-envelope valid inequality on upper PTDF transmission capacity
for line `l` satisfied by every feasible solution `(p, β, y)` of the Big-$M$ OPF MIP. -/
theorem flowUpper_upperEnvelope_valid_of_isBigMOPFFeasible {S : Type*}
    [Fintype N] [Fintype G] [Fintype S] (sys : PowerSystemData N L G)
    (ωS : S → N → ℝ) {pBudget : ℕ} (hp : pBudget < Fintype.card S)
    {M1 M2 : G → S → ℝ} {M3 M4 : L → S → ℝ} {p β : G → ℝ} {y : S → ℝ}
    (hfeas : sys.IsBigMOPFFeasible ωS pBudget M1 M2 M3 M4 p β y) (l : L) :
    kUpperEnvelopeFun (fun s ↦ aggForecastError (ωS s))
      (fun s ↦ sys.fMax l + ∑ n : N, sys.ptdf l n * (sys.demand n - ωS s n))
      (pBudget + 1) (-∑ n : N, sys.ptdf l n * sys.nodalGen β n) +
      (∑ n : N, sys.ptdf l n * sys.nodalGen p n) ≤ 0 := by
  have h := sys.upperEnvelope_valid_of_isBigMOPFFeasible 0 ωS hp hfeas (Sum.inr (Sum.inr l))
  dsimp only at h
  have hΩ : (sys.toRankOneJCCPProblem 0 ωS pBudget).Ω (Sum.inr (Sum.inr l)) =
      fun s ↦ aggForecastError (ωS s) := rfl
  have hb : (sys.toRankOneJCCPProblem 0 ωS pBudget).b (Sum.inr (Sum.inr l)) =
      fun s ↦ sys.fMax l + ∑ n : N, sys.ptdf l n * (sys.demand n - ωS s n) := rfl
  rw [hΩ, hb, sys.toRankOneJCCPProblem_aHat, sys.toRankOneJCCPProblem_aZero,
    sys.opfRowHat_dotProduct_sumElim_flowUB, sys.opfRowZero_dotProduct_sumElim_flowUB] at h
  exact h

end FormulationsAndEmbedding

end PowerSystemData

end Papers.arxiv_2205_03370
