module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacques Bara, Paolo Turrini, Giulia
   Andrighetto, "Enabling Imitation-Based Cooperation in Dynamic Social Networks",
   arXiv:2202.03972 (v1), https://arxiv.org/abs/2202.03972. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2202_03972.FixedStrategy
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Moments

import Mathlib.Probability.Independence.Integration

/-!
# Coevolutionary Equilibria, CClique Intermediate Dynamics, and Appendix A Probability

Formalization of Section 5.2 ("Coevolutionary Process"), Appendix A ("From Variables to
Expectations"), and concrete intended-domain witnesses (`N = 20, C₀ = 15, (b, c) = (100, 50)`)
for *Enabling Imitation-Based Cooperation in Dynamic Social Networks* (`arXiv:2202.03972v1`).

## Main declarations

* `imitatePayoffUpdate_const`, `condCoopProbField_const_zero`, `condCoopProbField_const_one`,
  `pairwiseCompField_const`, `extremePop_pairwiseComp_monomorphic_fixed_points`: Monomorphic
  absorbing equilibria ($C_0 = 0$ and $C_0 = N$) across the behavioural models
  (`main.tex:385, 421`).
* `ccliqueGraph`, `ccliqueStrategy`, `ccliqueCoopPayoff`, `ccliqueDefectorPayoff`,
  `ccliqueGraph_coop_payoff`, `ccliquePayoffDiff_experiment`, `ccliqueFermiProb_experiment`,
  `ccliqueExpectedDefectorDeg_eq`, `errata_cclique_exponent_counterexample`: CClique initial
  network, intermediate-time payoff formulas, $d = 2$ crossing threshold, expected defector
  attachment $d(t) = (1 - e^{-t/\tau_g})(N - C_0)/2$, and discrepancy counterexample
  (`main.tex:327, 425-429`).
* `bernoulli_product_nat_hasLaw`, `bernoulli_product_hasLaw`: Product of independent Bernoulli
  random variables is Bernoulli (`thm:Bernoulli_product`, `main.tex:476-478`).
* `cooperatorCount_hasLaw_poissonBinomial`, `expectation_cooperatorCount`: Law and expectation
  of the total cooperator count $C \sim \mathrm{PB}(\tilde{s})$ (`main.tex:480-482, 488`).
* `errata_pb_product_counterexample`: Counterexample refuting `thm:PB_product` (`main.tex:484-486`)
  on independent $\mathrm{PB}(1/2, 1/2)$ random variables.
* `expectation_sum_mul_eq_of_indepFun`, `expectation_avgPayoff_eq`: Repaired ensemble-mean
  identities for products of sums and random-graph average payoff (`main.tex:488`).
* `experimentCCliqueWitness`: Joint intended-domain witness on `SimpleGraph (Fin 20)` with
  $N = 20, C_0 = 15, b = 100, c = 50, \tau_g = 190$.

## Source correspondence

* `condCoopProbField_const_zero`, `condCoopProbField_const_one`, `pairwiseCompField_const`:
  `main.tex` (Section 5.2, lines 385, 421).
* `ccliqueGraph`, `ccliqueCoopPayoff`, `ccliqueDefectorPayoff`, `ccliqueFermiProb_experiment`,
  `ccliqueExpectedDefectorDeg_eq`: `main.tex` (Section 5, line 327;
  Section 5.2, lines 425–429).
* `bernoulli_product_hasLaw`, `cooperatorCount_hasLaw_poissonBinomial`,
  `errata_pb_product_counterexample`, `expectation_avgPayoff_eq`:
  `main.tex` (`thm:Bernoulli_product`, `thm:PB_product`,
  Appendix A lines 476–488).

## Formalization Notes

1. In Section 5.2 (`main.tex:425-428`), substituting $\pi_i = 50(C_0 - 1 - d)$ and
   $\pi_j = 100 C_0 d / (N - C_0)$ at the experimental parameters $N = 20, C_0 = 15, \beta = 1$
   into `eq:pairwise_comparison` gives $\pi_j - \pi_i = 300 d - (700 - 50 d) = 350(d - 2)$, so
   the sigmoid exponent is $-350(d - 2)$ rather than $-200(d - 2)$ (the threshold $d = 2$ is
   unchanged).
2. In Appendix A (`thm:PB_product`, `main.tex:484-486`), the product $Z = Z_X Z_Y$ of two
   independent Poisson binomial random variables is not in general Poisson binomial: for
   $Z_X, Z_Y \sim \mathrm{PB}(1/2, 1/2)$ independent, $P(Z = 0) > 0$ and $P(Z = 4) > 0$ while
   $P(Z = 3) = 0$, violating the contiguous-support characterization of Poisson binomial laws.
   The downstream expectation formulas in `main.tex:488` follow directly from linearity of
   expectation and pairwise independence (`expectation_sum_mul_eq_of_indepFun`,
   `expectation_avgPayoff_eq`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_03972

open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Topology unitInterval

/-! ## Section 5.2: Monomorphic Absorbing States ($C_0 = 0$ and $C_0 = N$) -/

section MonomorphicEquilibria

variable {V : Type*} [Fintype V]

/-- Under Imitate-Payoff (BM1), any constant strategy profile `fun _ ↦ v` is invariant under
every pairwise comparison. -/
theorem imitatePayoffUpdate_const [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b c v : ℝ) (i j : V) :
    imitatePayoffUpdate G b c (fun _ ↦ v) i j = v := by
  rw [imitatePayoffUpdate_def]
  split_ifs <;> rfl

/-- All-defector absorbing state ($C_0 = 0$) for probabilistic Conditional Cooperation (BM2):
`condCoopProbField` vanishes identically on `s = 0`. -/
theorem condCoopProbField_const_zero (τs : ℝ) (A : Matrix V V ℝ) (i : V) :
    condCoopProbField τs A (fun _ ↦ 0) (fun _ ↦ 0) i = 0 := by
  simp [condCoopProbField_def, condCoopNeighborFrac_def]

/-- All-cooperator absorbing state ($C_0 = N$) for probabilistic Conditional Cooperation (BM2):
when vertex `i` has nonzero mean degree, `condCoopProbField` vanishes at `s = 1`. -/
theorem condCoopProbField_const_one (τs : ℝ) (A : Matrix V V ℝ) {i : V}
    (hk : meanDegree A i ≠ 0) :
    condCoopProbField τs A (fun _ ↦ 1) (fun _ ↦ 1) i = 0 := by
  rw [condCoopProbField_def, condCoopNeighborFrac_def]
  have hsum : ∑ j : V, A i j * (1 : ℝ) = meanDegree A i := by
    simp [meanDegree_def]
  rw [hsum, div_self hk, sub_self, zero_div]

/-- Monomorphic absorbing equilibria ($C_0 = 0$, $C_0 = N$, or any uniform cooperation probability
$\tilde{s}_i = v$) for Pairwise Comparison (BM3): `pairwiseCompField` vanishes identically,
so $dC/dt = \sum_i f^s_i = 0$ (`main.tex:421`). -/
theorem pairwiseCompField_const (τs β : ℝ) (A : Matrix V V ℝ) (π : V → ℝ) (v : ℝ) (i : V) :
    pairwiseCompField τs β A π (fun _ ↦ v) i = 0 := by
  simp [pairwiseCompField_def]

/-- On all-defectors ($s \equiv 0$, $A = 0$) and all-cooperators ($s \equiv 1$, $A = J - I$),
both the Extreme Popularity off-diagonal edge field and Pairwise Comparison strategy field
vanish simultaneously (`main.tex:385, 421`). -/
theorem extremePop_pairwiseComp_monomorphic_fixed_points [DecidableEq V]
    (τg τs β : ℝ) (π : V → ℝ) :
    (∀ i j : V, i ≠ j →
      extremePopField τg (0 : ℝ) 0 ((0 : Matrix V V ℝ) i j) = 0 ∧
      pairwiseCompField τs β (0 : Matrix V V ℝ) π (fun _ ↦ 0) i = 0) ∧
    (∀ i j : V, i ≠ j →
      extremePopField τg (1 : ℝ) 1 ((⊤ : SimpleGraph V).adjMatrix ℝ i j) = 0 ∧
      pairwiseCompField τs β ((⊤ : SimpleGraph V).adjMatrix ℝ) π (fun _ ↦ 1) i = 0) := by
  refine ⟨fun i j _ ↦ ⟨by simp, pairwiseCompField_const τs β 0 π 0 i⟩,
    fun i j hij ↦ ⟨?_, pairwiseCompField_const τs β _ π 1 i⟩⟩
  have hadj : (⊤ : SimpleGraph V).adjMatrix ℝ i j = 1 := by
    simp [SimpleGraph.adjMatrix_apply, hij]
  rw [hadj]
  exact extremePopField_cc_one τg

end MonomorphicEquilibria

/-! ## Section 5.2: Cooperator Clique (`CClique`) Intermediate-Time Analysis -/

section CCliqueAnalysis

/-- The Cooperator Clique (`CClique`) initial simple graph on `Fin N` (`main.tex:327`):
the first `C₀` vertices form a complete clique of cooperators and the remaining vertices are
isolated defectors. -/
def ccliqueGraph (N C₀ : ℕ) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ i.val < C₀ ∧ j.val < C₀
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `ccliqueGraph N C₀`. -/
instance instDecidableRelCcliqueAdj (N C₀ : ℕ) : DecidableRel (ccliqueGraph N C₀).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ i.val < C₀ ∧ j.val < C₀))

/-- Strategy indicator vector on `Fin N` assigning cooperation (`1`) to vertices `< C₀` and
defection (`0`) otherwise. -/
def ccliqueStrategy (N C₀ : ℕ) (i : Fin N) : ℝ :=
  if i.val < C₀ then 1 else 0

theorem ccliqueStrategy_def (N C₀ : ℕ) (i : Fin N) :
    ccliqueStrategy N C₀ i = if i.val < C₀ then 1 else 0 :=
  rfl

theorem ccliqueStrategy_isBinaryVec (N C₀ : ℕ) :
    IsBinaryVec (ccliqueStrategy N C₀) := fun i ↦ by
  simp only [ccliqueStrategy_def]
  split_ifs <;> simp

private lemma card_filter_val_lt {N C₀ : ℕ} (hC : C₀ ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.val < C₀).card = C₀ := by
  have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < C₀).card =
      (Finset.range C₀).card := by
    refine Finset.card_bij (fun i _ ↦ i.val)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ hij ↦ Fin.ext hij)
      (fun m hm ↦ ⟨⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hC⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩)
  rw [hbij, Finset.card_range]

private lemma card_filter_val_ge {N C₀ : ℕ} (hC : C₀ ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ C₀ ≤ i.val).card = N - C₀ := by
  have hcompl : (Finset.univ.filter fun i : Fin N ↦ C₀ ≤ i.val) =
      (Finset.univ.filter fun i : Fin N ↦ i.val < C₀)ᶜ := by
    ext i
    simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, card_filter_val_lt hC]

theorem cooperatorCount_ccliqueStrategy {N C₀ : ℕ} (hC : C₀ ≤ N) :
    cooperatorCount (ccliqueStrategy N C₀) = C₀ := by
  rw [cooperatorCount_def]
  simp only [ccliqueStrategy_def]
  rw [Finset.sum_boole, card_filter_val_lt hC]

/-- Degree of a cooperator (`i.val < C₀`) in `ccliqueGraph N C₀` is `C₀ - 1`. -/
theorem ccliqueGraph_degree_of_lt {N C₀ : ℕ} (hC : C₀ ≤ N) {i : Fin N} (hi : i.val < C₀) :
    (ccliqueGraph N C₀).degree i = C₀ - 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (ccliqueGraph N C₀).neighborFinset i =
      (Finset.univ.filter fun j : Fin N ↦ j.val < C₀).erase i := by
    ext j
    rw [SimpleGraph.mem_neighborFinset]
    simp only [ccliqueGraph, hi, true_and, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      ne_comm]
  have himem : i ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < C₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  rw [hset, Finset.card_erase_of_mem himem, card_filter_val_lt hC]

/-- Degree of an isolated defector (`C₀ ≤ i.val`) in `ccliqueGraph N C₀` is `0`. -/
theorem ccliqueGraph_degree_of_ge {N C₀ : ℕ} {i : Fin N} (hi : C₀ ≤ i.val) :
    (ccliqueGraph N C₀).degree i = 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  intro j hj
  rw [SimpleGraph.mem_neighborFinset] at hj
  exact not_lt_of_ge hi hj.2.1

/-- Payoff of a cooperator in `ccliqueGraph N C₀` is $(C_0 - 1)(b - c)$. -/
theorem ccliqueGraph_coop_payoff {N C₀ : ℕ} (hC : C₀ ≤ N) (b c : ℝ)
    {i : Fin N} (hi : i.val < C₀) :
    payoffVec (ccliqueGraph N C₀) b c (ccliqueStrategy N C₀) i = ((C₀ : ℝ) - 1) * (b - c) := by
  have hsi : ccliqueStrategy N C₀ i = 1 := by simp [ccliqueStrategy_def, hi]
  rw [payoffVec_apply_cooperator _ hsi]
  have hcongr : ∑ j ∈ (ccliqueGraph N C₀).neighborFinset i,
      (b * ccliqueStrategy N C₀ j - c) =
      ∑ _j ∈ (ccliqueGraph N C₀).neighborFinset i, (b - c) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjC : j.val < C₀ := ((SimpleGraph.mem_neighborFinset _ _ _).mp hj).2.2
    simp [ccliqueStrategy_def, hjC]
  have hpos : 1 ≤ C₀ := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt hi)
  rw [hcongr, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    ccliqueGraph_degree_of_lt hC hi, nsmul_eq_mul, Nat.cast_sub hpos, Nat.cast_one]

/-- Expected payoff $\pi_i = (C_0 - 1)(b - c) - c d$ of a cooperator in the CClique core who has
additionally connected to $d$ defectors (`main.tex:425`). -/
def ccliqueCoopPayoff (b c C₀ d : ℝ) : ℝ :=
  (C₀ - 1) * (b - c) - c * d

/-- Expected payoff $\pi_j = b C_0 d / (N - C_0)$ of a defector in CClique when each of the $C_0$
cooperators has on average $d$ defecting partners among the $N - C_0$ defectors (`main.tex:425`).
-/
def ccliqueDefectorPayoff (b N C₀ d : ℝ) : ℝ :=
  b * C₀ * d / (N - C₀)

theorem ccliqueCoopPayoff_def (b c C₀ d : ℝ) :
    ccliqueCoopPayoff b c C₀ d = (C₀ - 1) * (b - c) - c * d :=
  rfl

theorem ccliqueDefectorPayoff_def (b N C₀ d : ℝ) :
    ccliqueDefectorPayoff b N C₀ d = b * C₀ * d / (N - C₀) :=
  rfl

theorem ccliqueCoopPayoff_experiment (C₀ d : ℝ) :
    ccliqueCoopPayoff 100 50 C₀ d = 50 * (C₀ - 1 - d) := by
  rw [ccliqueCoopPayoff_def]
  ring

theorem ccliqueDefectorPayoff_experiment (N C₀ d : ℝ) :
    ccliqueDefectorPayoff 100 N C₀ d = 100 * C₀ * d / (N - C₀) := by
  rw [ccliqueDefectorPayoff_def]

/-- At the experimental parameters $N = 20, C_0 = 15, (b, c) = (100, 50)$ (`main.tex:319, 327`),
the payoff difference between a defector and a cooperator is $\pi_j - \pi_i = 350(d - 2)$,
changing sign at $d = 2$. -/
theorem ccliquePayoffDiff_experiment (d : ℝ) :
    ccliqueDefectorPayoff 100 20 15 d - ccliqueCoopPayoff 100 50 15 d = 350 * (d - 2) := by
  rw [ccliqueDefectorPayoff_def, ccliqueCoopPayoff_def]
  norm_num
  ring

/-- Repaired CClique imitation probability at $N = 20, C_0 = 15, (b, c) = (100, 50), \beta = 1$:
$p_{ij} = (1 + \exp[-350(d - 2)])^{-1}$, exceeding $1/2$ precisely when $d \geq 2$
(`main.tex:425-429`). -/
theorem ccliqueFermiProb_experiment (d : ℝ) :
    fermiProb 1 (ccliqueCoopPayoff 100 50 15 d) (ccliqueDefectorPayoff 100 20 15 d) =
      (1 + Real.exp (-350 * (d - 2)))⁻¹ ∧
    (1 / 2 ≤ fermiProb 1 (ccliqueCoopPayoff 100 50 15 d) (ccliqueDefectorPayoff 100 20 15 d) ↔
      2 ≤ d) := by
  have hprob :
      fermiProb 1 (ccliqueCoopPayoff 100 50 15 d) (ccliqueDefectorPayoff 100 20 15 d) =
        (1 + Real.exp (-350 * (d - 2)))⁻¹ := by
    rw [fermiProb_def, ccliquePayoffDiff_experiment]
    ring_nf
  refine ⟨hprob, ?_⟩
  rw [hprob]
  have hpos : 0 < 1 + Real.exp (-350 * (d - 2)) := by positivity
  rw [one_div, inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) hpos]
  constructor
  · intro hle
    have hexp : Real.exp (-350 * (d - 2)) ≤ 1 := by linarith
    have harg : -350 * (d - 2) ≤ 0 := Real.exp_le_one_iff.mp hexp
    linarith
  · intro hd
    have harg : -350 * (d - 2) ≤ 0 := by linarith
    have hexp : Real.exp (-350 * (d - 2)) ≤ 1 := Real.exp_le_one_iff.mpr harg
    linarith

/-- Exact Extreme Popularity evolution of the expected number $d(t)$ of defecting neighbors of a
cooperator `i` (`i.val < C₀`) starting from `ccliqueGraph N C₀`:
$d(t) = (1 - e^{-t/\tau_g})(N - C_0)/2$, while cooperator-cooperator edges remain fixed at `1`
(`main.tex:429`). -/
theorem ccliqueExpectedDefectorDeg_eq {N C₀ : ℕ} (hC : C₀ ≤ N) (τg t : ℝ)
    {i : Fin N} (hi : i.val < C₀) :
    let A := extremePopAdjSol τg (ccliqueStrategy N C₀)
      ((ccliqueGraph N C₀).adjMatrix ℝ) t
    (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ C₀ ≤ j.val), A i j) =
      (1 - Real.exp (-t / τg)) * ((N - C₀ : ℕ) : ℝ) / 2 ∧
    (∀ j : Fin N, j ≠ i → j.val < C₀ → A i j = 1) := by
  intro A
  refine ⟨?_, fun j hne hj ↦ ?_⟩
  · have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin N ↦ C₀ ≤ j.val),
        A i j = (1 - Real.exp (-t / τg)) / 2 := fun j hj ↦ by
      have hjge : C₀ ≤ j.val := (Finset.mem_filter.mp hj).2
      have hnot : ¬ (ccliqueGraph N C₀).Adj i j := fun hadj ↦ not_lt_of_ge hjge hadj.2.2
      have hadj0 : (ccliqueGraph N C₀).adjMatrix ℝ i j = 0 := by
        simp [SimpleGraph.adjMatrix_apply, hnot]
      have hsi : ccliqueStrategy N C₀ i = 1 := by simp [ccliqueStrategy_def, hi]
      have hsj : ccliqueStrategy N C₀ j = 0 := by
        simp [ccliqueStrategy_def, not_lt_of_ge hjge]
      simp only [A, extremePopAdjSol_apply, hadj0, hsi, hsj]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_filter_val_ge hC, nsmul_eq_mul]
    ring
  · have hadj1 : (ccliqueGraph N C₀).adjMatrix ℝ i j = 1 := by
      have hadj : (ccliqueGraph N C₀).Adj i j := ⟨hne.symm, hi, hj⟩
      simp [SimpleGraph.adjMatrix_apply, hadj]
    have hsi : ccliqueStrategy N C₀ i = 1 := by simp [ccliqueStrategy_def, hi]
    have hsj : ccliqueStrategy N C₀ j = 1 := by simp [ccliqueStrategy_def, hj]
    simp only [A, extremePopAdjSol_apply, hadj1, hsi, hsj]
    ring

/-- Discrepancy counterexample for `main.tex:427`: at $d = 3$ (with $N = 20, C_0 = 15, b = 100,
c = 50, \beta = 1$), $\pi_j - \pi_i = 900 - 550 = 350$, so `fermiProb` equals
$(1 + e^{-350})^{-1}$ rather than $(1 + e^{-200})^{-1}$. -/
theorem errata_cclique_exponent_counterexample :
    ccliqueCoopPayoff 100 50 15 3 = 550 ∧
    ccliqueDefectorPayoff 100 20 15 3 = 900 ∧
    fermiProb 1 (ccliqueCoopPayoff 100 50 15 3) (ccliqueDefectorPayoff 100 20 15 3) =
      (1 + Real.exp (-350))⁻¹ ∧
    (1 + Real.exp (-350 : ℝ))⁻¹ ≠ (1 + Real.exp (-200 : ℝ))⁻¹ := by
  have hcoop : ccliqueCoopPayoff 100 50 15 3 = 550 := by
    norm_num [ccliqueCoopPayoff_def]
  have hdef : ccliqueDefectorPayoff 100 20 15 3 = 900 := by
    norm_num [ccliqueDefectorPayoff_def]
  have hprob :
      fermiProb 1 (ccliqueCoopPayoff 100 50 15 3) (ccliqueDefectorPayoff 100 20 15 3) =
        (1 + Real.exp (-350))⁻¹ := by
    rw [hcoop, hdef, fermiProb_def]
    norm_num
  refine ⟨hcoop, hdef, hprob, fun heq ↦ ?_⟩
  have hinj := inv_injective heq
  have hexp : Real.exp (-350 : ℝ) = Real.exp (-200 : ℝ) := by linarith
  have hnum := Real.exp_injective hexp
  norm_num at hnum

end CCliqueAnalysis

/-! ## Appendix A: Bernoulli Products, Poisson Binomial Law, and Ensemble Expectations -/

section ProbabilityAppendix

/-- Product of two probabilities in `unitInterval`. -/
def unitIntervalMul (p q : I) : I :=
  ⟨(p : ℝ) * (q : ℝ), mul_nonneg p.2.1 q.2.1,
    (mul_le_mul_of_nonneg_right p.2.2 q.2.1).trans (by simpa using q.2.2)⟩

@[simp]
theorem coe_unitIntervalMul (p q : I) :
    ((unitIntervalMul p q : I) : ℝ) = (p : ℝ) * (q : ℝ) :=
  rfl

private lemma map_mul_bernoulli {R : Type*} [Semiring R] [Nontrivial R] [MeasurableSpace R]
    [MeasurableSingletonClass R] [MeasurableMul₂ R] (p q : I) :
    (Ber((1 : R), 0, p).prod Ber((1 : R), 0, q)).map (fun z : R × R ↦ z.1 * z.2) =
      Ber((1 : R), 0, unitIntervalMul p q) := by
  have hm : Measurable (fun z : R × R ↦ z.1 * z.2) := measurable_mul
  have hm1 : MeasurableSet ({1} : Set R) := measurableSet_singleton 1
  have hm0 : MeasurableSet ({0} : Set R) := measurableSet_singleton 0
  have hm10 : MeasurableSet ({1, 0} : Set R) := hm1.union hm0
  have h10ne : (1 : R) ≠ 0 := one_ne_zero
  have h01ne : (0 : R) ≠ 1 := zero_ne_one
  ext s hs
  rw [Measure.map_apply hm hs]
  have hdisj2 : Disjoint (({1} : Set R) ×ˢ ({0} : Set R))
      (({0} : Set R) ×ˢ ({1, 0} : Set R)) := by
    rw [Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha1, _⟩ ⟨ha0, _⟩
    simp only [Set.mem_singleton_iff] at ha1 ha0
    exact h10ne (ha1.symm.trans ha0)
  have hsupp : (Ber((1 : R), 0, p).prod Ber((1 : R), 0, q))
      ((({1, 0} : Set R) ×ˢ ({1, 0} : Set R))ᶜ) = 0 := by
    rw [measure_compl (hm10.prod hm10) (measure_ne_top _ _), Measure.prod_prod,
      bernoulliMeasure_apply_of_mem_of_mem p hm10 (by simp) (by simp),
      bernoulliMeasure_apply_of_mem_of_mem q hm10 (by simp) (by simp)]
    simp
  have hm11 : (Ber((1 : R), 0, p).prod Ber((1 : R), 0, q))
      (({1} : Set R) ×ˢ ({1} : Set R)) = unitInterval.toNNReal (unitIntervalMul p q) := by
    rw [Measure.prod_prod,
      bernoulliMeasure_apply_of_mem_of_notMem p hm1 (by simp) (by simp [h01ne]),
      bernoulliMeasure_apply_of_mem_of_notMem q hm1 (by simp) (by simp [h01ne]),
      ← ENNReal.coe_mul]
    rfl
  have hmRest : (Ber((1 : R), 0, p).prod Ber((1 : R), 0, q))
      ((({1} : Set R) ×ˢ ({0} : Set R)) ∪ (({0} : Set R) ×ˢ ({1, 0} : Set R))) =
      unitInterval.toNNReal (σ (unitIntervalMul p q)) := by
    rw [measure_union hdisj2 (hm0.prod hm10), Measure.prod_prod, Measure.prod_prod,
      bernoulliMeasure_apply_of_mem_of_notMem p hm1 (by simp) (by simp [h01ne]),
      bernoulliMeasure_apply_of_notMem_of_mem q hm0 (by simp [h10ne]) (by simp),
      bernoulliMeasure_apply_of_notMem_of_mem p hm0 (by simp [h10ne]) (by simp),
      bernoulliMeasure_apply_of_mem_of_mem q hm10 (by simp) (by simp),
      mul_one, ← ENNReal.coe_mul, ← ENNReal.coe_add]
    congr 1
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, unitInterval.coe_toNNReal,
      unitInterval.coe_symm_eq, coe_unitIntervalMul]
    ring
  by_cases h1 : (1 : R) ∈ s <;> by_cases h0 : (0 : R) ∈ s
  · rw [bernoulliMeasure_apply_of_mem_of_mem _ hs h1 h0]
    have hsub : ({1, 0} : Set R) ×ˢ ({1, 0} : Set R) ⊆ (fun z : R × R ↦ z.1 * z.2) ⁻¹' s := by
      rintro ⟨a, b⟩ ⟨rfl | rfl, rfl | rfl⟩ <;> simp [h1, h0]
    have hmAll : (Ber((1 : R), 0, p).prod Ber((1 : R), 0, q))
        (({1, 0} : Set R) ×ˢ ({1, 0} : Set R)) = 1 := by
      rw [Measure.prod_prod,
        bernoulliMeasure_apply_of_mem_of_mem p hm10 (by simp) (by simp),
        bernoulliMeasure_apply_of_mem_of_mem q hm10 (by simp) (by simp),
        mul_one]
    exact le_antisymm prob_le_one (hmAll ▸ measure_mono hsub)
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ hs h1 h0, ← hm11]
    refine measure_congr (ae_iff.mpr (measure_mono_null ?_ hsupp))
    rintro ⟨a, b⟩ hz hmem
    rcases hmem with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [h1, h0, h01ne] at hz
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ hs h1 h0, ← hmRest]
    refine measure_congr (ae_iff.mpr (measure_mono_null ?_ hsupp))
    rintro ⟨a, b⟩ hz hmem
    rcases hmem with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [h1, h0, h01ne, h10ne] at hz
  · rw [bernoulliMeasure_apply_of_notMem_of_notMem _ hs h1 h0]
    refine measure_mono_null ?_ hsupp
    rintro ⟨a, b⟩ hz hmem
    rcases hmem with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [h1, h0] at hz

/-- Proposition `thm:Bernoulli_product` (`main.tex:476-478`) on `ℕ`: if $X \sim \mathrm{Bern}(p)$
and $Y \sim \mathrm{Bern}(q)$ are independent `ℕ`-valued Bernoulli variables, then
$X Y \sim \mathrm{Bern}(p q)$. -/
theorem bernoulli_product_nat_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℕ} {p q : I}
    (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X Ber((1 : ℕ), 0, p) P)
    (hY : HasLaw Y Ber((1 : ℕ), 0, q) P) :
    HasLaw (fun ω ↦ X ω * Y ω) Ber((1 : ℕ), 0, unitIntervalMul p q) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) (Ber((1 : ℕ), 0, p).prod Ber((1 : ℕ), 0, q)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmul : HasLaw (fun z : ℕ × ℕ ↦ z.1 * z.2) Ber((1 : ℕ), 0, unitIntervalMul p q)
      (Ber((1 : ℕ), 0, p).prod Ber((1 : ℕ), 0, q)) :=
    ⟨measurable_mul.aemeasurable, map_mul_bernoulli p q⟩
  exact hmul.fun_comp hpair

/-- Proposition `thm:Bernoulli_product` (`main.tex:476-478`) on `ℝ`: if $X \sim \mathrm{Bern}(p)$
and $Y \sim \mathrm{Bern}(q)$ are independent `ℝ`-valued Bernoulli variables, then
$X Y \sim \mathrm{Bern}(p q)$. -/
theorem bernoulli_product_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {p q : I}
    (hXY : X ⟂ᵢ[P] Y)
    (hX : HasLaw X Ber((1 : ℝ), 0, p) P)
    (hY : HasLaw Y Ber((1 : ℝ), 0, q) P) :
    HasLaw (fun ω ↦ X ω * Y ω) Ber((1 : ℝ), 0, unitIntervalMul p q) P := by
  have _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω)) (Ber((1 : ℝ), 0, p).prod Ber((1 : ℝ), 0, q)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hX hY).mp hXY
  have hmul : HasLaw (fun z : ℝ × ℝ ↦ z.1 * z.2) Ber((1 : ℝ), 0, unitIntervalMul p q)
      (Ber((1 : ℝ), 0, p).prod Ber((1 : ℝ), 0, q)) :=
    ⟨measurable_mul.aemeasurable, map_mul_bernoulli p q⟩
  exact hmul.fun_comp hpair

/-- Poisson binomial law of the total cooperator count $C = \sum_{i \in V} s_i \sim
\mathrm{PB}(\tilde{s})$ (`main.tex:480-482, 488`). -/
theorem cooperatorCount_hasLaw_poissonBinomial {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {S : V → Ω → ℕ} {sTilde : V → I}
    (hindep : iIndepFun S P)
    (hS : ∀ i : V, HasLaw (S i) Ber((1 : ℕ), 0, sTilde i) P) :
    HasLaw (fun ω ↦ ∑ i : V, S i ω) (poissonBinomialMeasure sTilde) P ∧
    HasLaw (fun ω ↦ cooperatorCount fun i : V ↦ (S i ω : ℝ))
      ((poissonBinomialMeasure sTilde).map (Nat.cast : ℕ → ℝ)) P := by
  have hnat := hindep.hasLaw_sum_poissonBinomialMeasure hS
  refine ⟨hnat, ?_⟩
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((poissonBinomialMeasure sTilde).map (Nat.cast : ℕ → ℝ))
      (poissonBinomialMeasure sTilde) :=
    hasLaw_map Measurable.of_discrete.aemeasurable
  have hcomp := hcast.fun_comp hnat
  refine hcomp.congr (ae_of_all _ fun ω ↦ ?_)
  simp [cooperatorCount_def]

/-- Ensemble expectation of the total cooperator count $\mathbb{E}[C] = \sum_{i \in V} \tilde{s}_i$
(`main.tex:488`). -/
theorem expectation_cooperatorCount {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {S : V → Ω → ℕ} {sTilde : V → I}
    (hindep : iIndepFun S P)
    (hS : ∀ i : V, HasLaw (S i) Ber((1 : ℕ), 0, sTilde i) P) :
    (∫ ω, cooperatorCount (fun i : V ↦ (S i ω : ℝ)) ∂P) = ∑ i : V, (sTilde i : ℝ) := by
  have hlaw := (cooperatorCount_hasLaw_poissonBinomial hindep hS).2
  rw [hlaw.integral_eq, integral_id_map_cast_poissonBinomialMeasure]

/-- Counterexample refuting Proposition `thm:PB_product` (`main.tex:484-486`):
let $X_1, X_2, Y_1, Y_2$ be four mutually independent $\mathrm{Bern}(1/2)$ random variables, so
$Z_X = X_1 + X_2$ and $Z_Y = Y_1 + Y_2$ are independent $\mathrm{PB}(1/2, 1/2)$ random variables.
Their product $Z = Z_X Z_Y$ satisfies $P(Z = 0) \neq 0$, $P(Z = 4) \neq 0$, and $P(Z = 3) = 0$,
hence `Z` cannot have `poissonBinomialMeasure q` for any finite parameter vector `q`. -/
theorem errata_pb_product_counterexample :
    let pHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩
    let P : Measure (Fin 4 → ℕ) := Measure.pi fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, pHalf)
    let ZX : (Fin 4 → ℕ) → ℕ := fun ω ↦ ω 0 + ω 1
    let ZY : (Fin 4 → ℕ) → ℕ := fun ω ↦ ω 2 + ω 3
    ZX ⟂ᵢ[P] ZY ∧
    HasLaw ZX (poissonBinomialMeasure fun _ : Fin 2 ↦ pHalf) P ∧
    HasLaw ZY (poissonBinomialMeasure fun _ : Fin 2 ↦ pHalf) P ∧
    ∀ {ι : Type*} [Fintype ι] (q : ι → I),
      ¬ HasLaw (fun ω ↦ ZX ω * ZY ω) (poissonBinomialMeasure q) P := by
  intro pHalf P ZX ZY
  have hindepAll : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → ℕ) ↦ ω i) P :=
    iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id
  have hmeasAll : ∀ i : Fin 4, Measurable (fun ω : Fin 4 → ℕ ↦ ω i) := measurable_pi_apply
  have hindepXY : ZX ⟂ᵢ[P] ZY :=
    hindepAll.indepFun_add_add hmeasAll 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
  have hCoordLaw : ∀ i : Fin 4, HasLaw (fun ω : Fin 4 → ℕ ↦ ω i) Ber((1 : ℕ), 0, pHalf) P :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin 4 ↦ Ber((1 : ℕ), 0, pHalf)) i).hasLaw
  have hZX : HasLaw ZX (poissonBinomialMeasure fun _ : Fin 2 ↦ pHalf) P := by
    have embX : Function.Injective (fun j : Fin 2 ↦ (⟨j.val, by omega⟩ : Fin 4)) := by
      intro a b hab
      exact Fin.ext (Fin.mk.inj hab)
    have hindX := hindepAll.precomp embX
    have hsum := hindX.hasLaw_sum_poissonBinomialMeasure fun j ↦ hCoordLaw ⟨j.val, by omega⟩
    refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
    simp [ZX, Fin.sum_univ_two]
  have hZY : HasLaw ZY (poissonBinomialMeasure fun _ : Fin 2 ↦ pHalf) P := by
    have embY : Function.Injective (fun j : Fin 2 ↦ (⟨j.val + 2, by omega⟩ : Fin 4)) := by
      intro a b hab
      have hv := Fin.mk.inj hab
      exact Fin.ext (by omega)
    have hindY := hindepAll.precomp embY
    have hsum := hindY.hasLaw_sum_poissonBinomialMeasure fun j ↦ hCoordLaw ⟨j.val + 2, by omega⟩
    refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
    simp [ZY, Fin.sum_univ_two]
  refine ⟨hindepXY, hZX, hZY, fun {ι} _ q hLaw ↦ ?_⟩
  have hBer0 : Ber((1 : ℕ), 0, pHalf) {0} ≠ 0 := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem pHalf MeasurableSet.of_discrete
      (by simp) (by simp)]
    intro h0
    have hr : ((unitInterval.toNNReal (σ pHalf) : ℝ≥0) : ℝ) = 0 := by
      have hnn : unitInterval.toNNReal (σ pHalf) = 0 := ENNReal.coe_eq_zero.mp h0
      exact_mod_cast hnn
    simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, pHalf] at hr
    norm_num at hr
  have hBer1 : Ber((1 : ℕ), 0, pHalf) {1} ≠ 0 := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem pHalf MeasurableSet.of_discrete
      (by simp) (by simp)]
    intro h1
    have hr : ((unitInterval.toNNReal pHalf : ℝ≥0) : ℝ) = 0 := by
      have hnn : unitInterval.toNNReal pHalf = 0 := ENNReal.coe_eq_zero.mp h1
      exact_mod_cast hnn
    simp only [unitInterval.coe_toNNReal, pHalf] at hr
    norm_num at hr
  have hZ0 : P {ω | ZX ω * ZY ω = 0} ≠ 0 := by
    have hsub : (Set.univ.pi fun _ : Fin 4 ↦ ({0} : Set ℕ)) ⊆ {ω | ZX ω * ZY ω = 0} := by
      intro ω hω
      have h0 : ω 0 = 0 := hω 0 (Set.mem_univ _)
      have h1 : ω 1 = 0 := hω 1 (Set.mem_univ _)
      simp [ZX, h0, h1]
    intro hzero
    have hpi0 : P (Set.univ.pi fun _ : Fin 4 ↦ ({0} : Set ℕ)) = 0 :=
      measure_mono_null hsub hzero
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpi0
    exact pow_ne_zero 4 hBer0 hpi0
  have hZ4 : P {ω | ZX ω * ZY ω = 4} ≠ 0 := by
    have hsub : (Set.univ.pi fun _ : Fin 4 ↦ ({1} : Set ℕ)) ⊆ {ω | ZX ω * ZY ω = 4} := by
      intro ω hω
      have h0 : ω 0 = 1 := hω 0 (Set.mem_univ _)
      have h1 : ω 1 = 1 := hω 1 (Set.mem_univ _)
      have h2 : ω 2 = 1 := hω 2 (Set.mem_univ _)
      have h3 : ω 3 = 1 := hω 3 (Set.mem_univ _)
      simp [ZX, ZY, h0, h1, h2, h3]
    intro hzero
    have hpi1 : P (Set.univ.pi fun _ : Fin 4 ↦ ({1} : Set ℕ)) = 0 :=
      measure_mono_null hsub hzero
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpi1
    exact pow_ne_zero 4 hBer1 hpi1
  have hZ3 : P {ω | ZX ω * ZY ω = 3} = 0 := by
    have hsupp1 : ∀ i : Fin 4, P {ω | ω i ≠ 0 ∧ ω i ≠ 1} = 0 := fun i ↦ by
      have hm := (hCoordLaw i).measure_eq (p := fun n : ℕ ↦ n ≠ 0 ∧ n ≠ 1)
        MeasurableSet.of_discrete
      rw [hm, bernoulliMeasure_apply_of_notMem_of_notMem pHalf MeasurableSet.of_discrete
        (by simp) (by simp)]
    have hunion : {ω : Fin 4 → ℕ | ZX ω * ZY ω = 3} ⊆
        ⋃ i : Fin 4, {ω : Fin 4 → ℕ | ω i ≠ 0 ∧ ω i ≠ 1} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and_or, not_not] at hnot
      rcases hnot 0 with h0 | h0 <;> rcases hnot 1 with h1 | h1 <;>
        rcases hnot 2 with h2 | h2 <;> rcases hnot 3 with h3 | h3 <;>
        simp [ZX, ZY, h0, h1, h2, h3] at hω
    exact measure_mono_null hunion (measure_iUnion_null hsupp1)
  have hq0 : poissonBinomialMeasure q {0} ≠ 0 := by
    have hm := hLaw.measure_eq (p := (· = 0)) MeasurableSet.of_discrete
    rw [Set.ofPred_eq_eq_singleton] at hm
    rwa [← hm]
  have hq4 : poissonBinomialMeasure q {4} ≠ 0 := by
    have hm := hLaw.measure_eq (p := (· = 4)) MeasurableSet.of_discrete
    rw [Set.ofPred_eq_eq_singleton] at hm
    rwa [← hm]
  have hq3 : poissonBinomialMeasure q {3} = 0 := by
    have hm := hLaw.measure_eq (p := (· = 3)) MeasurableSet.of_discrete
    rw [Set.ofPred_eq_eq_singleton] at hm
    exact hm.symm.trans hZ3
  classical
  have hb0 := (poissonBinomialMeasure_singleton_ne_zero_iff q 0).mp hq0
  have hb4 := (poissonBinomialMeasure_singleton_ne_zero_iff q 4).mp hq4
  have hb3 : poissonBinomialMeasure q {3} ≠ 0 :=
    (poissonBinomialMeasure_singleton_ne_zero_iff q 3).mpr ⟨by omega, by omega⟩
  exact hb3 hq3

/-- Repaired expectation identity replacing the appeal to `thm:PB_product` (`main.tex:488`):
for any family of Bernoulli random variables $(X_i)$ and $(Y_j)$ with pairwise independence
$X_i \perp Y_j$, $\mathbb{E}[(\sum_i X_i)(\sum_j Y_j)] = \sum_{i, j} p^X_i p^Y_j$. -/
theorem expectation_sum_mul_eq_of_indepFun {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    {pX : ι → I} {pY : κ → I}
    (hXY : ∀ i j, X i ⟂ᵢ[P] Y j)
    (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, pX i) P)
    (hY : ∀ j, HasLaw (Y j) Ber((1 : ℝ), 0, pY j) P) :
    (∫ ω, (∑ i : ι, X i ω) * (∑ j : κ, Y j ω) ∂P) =
      ∑ i : ι, ∑ j : κ, (pX i : ℝ) * (pY j : ℝ) := by
  have hprodInt : ∀ i j, Integrable (fun ω ↦ X i ω * Y j ω) P := fun i j ↦
    (bernoulli_product_hasLaw (hXY i j) (hX i) (hY j)).integrable
      (integrable_bernoulliMeasure 1 0 _ id)
  have hexpnd : (fun ω ↦ (∑ i : ι, X i ω) * (∑ j : κ, Y j ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : κ, X i ω * Y j ω := by
    ext ω
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
  rw [hexpnd, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hprodInt i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hprodInt i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_of_hasLaw_bernoulliMeasure (bernoulli_product_hasLaw (hXY i j) (hX i) (hY j)),
    coe_unitIntervalMul]

/-- Ensemble expectation of the random-graph average payoff (`main.tex:488`):
if each edge indicator $a_{ij}(\omega) \sim \mathrm{Bern}(\tilde{a}_{ij})$ is independent of
$s_j(\omega) \sim \mathrm{Bern}(\tilde{s}_j)$, then
$\mathbb{E}\big[\frac{b-c}{|V|} \sum_{i,j} a_{ij} s_j\big] =
\frac{b-c}{|V|} \sum_{i,j} \tilde{a}_{ij} \tilde{s}_j = \mathrm{expectedAvgPayoff}$. -/
theorem expectation_avgPayoff_eq {V Ω : Type*} [Fintype V] [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → Matrix V V ℝ} {S : Ω → V → ℝ}
    {aTilde : V → V → I} {sTilde : V → I} (b c : ℝ)
    (hIndep : ∀ i j : V, (fun ω ↦ A ω i j) ⟂ᵢ[P] (fun ω ↦ S ω j))
    (hA : ∀ i j : V, HasLaw (fun ω ↦ A ω i j) Ber((1 : ℝ), 0, aTilde i j) P)
    (hS : ∀ j : V, HasLaw (fun ω ↦ S ω j) Ber((1 : ℝ), 0, sTilde j) P) :
    (∫ ω, expectedAvgPayoff (A ω) b c (S ω) ∂P) =
      expectedAvgPayoff (Matrix.of fun i j ↦ (aTilde i j : ℝ)) b c (fun j ↦ (sTilde j : ℝ)) := by
  have hprodInt : ∀ i j : V, Integrable (fun ω ↦ A ω i j * S ω j) P := fun i j ↦
    (bernoulli_product_hasLaw (hIndep i j) (hA i j) (hS j)).integrable
      (integrable_bernoulliMeasure 1 0 _ id)
  simp only [expectedAvgPayoff_def, Matrix.of_apply]
  rw [integral_const_mul,
    integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hprodInt i j]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hprodInt i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_of_hasLaw_bernoulliMeasure (bernoulli_product_hasLaw (hIndep i j) (hA i j) (hS j)),
    coe_unitIntervalMul]

end ProbabilityAppendix

/-! ## Concrete Intended-Domain Joint Non-Vacuity Witness ($N = 20, C_0 = 15$) -/

section IntendedDomainWitness

/-- Concrete intended-domain verification on `SimpleGraph (Fin 20)` matching the experimental
setup of Section 5 (`main.tex:319-341`): $N = 20$ agents, $C_0 = 15$ cooperators,
$(b, c) = (100, 50)$, dyad timescale $\tau_g = 190$, initial network `ccliqueGraph 20 15`,
initial payoff per capita $\bar{\pi}(0) = 525$, Extreme Popularity steady-state limit
$\bar{\pi}_* = 618.75$, and all-cooperator complete-graph baseline $\bar{\pi}_{\mathrm{base}} =
950$. -/
theorem experimentCCliqueWitness :
    let G₀ : SimpleGraph (Fin 20) := ccliqueGraph 20 15
    let s₀ : Fin 20 → ℝ := ccliqueStrategy 20 15
    IsBinaryVec s₀ ∧
    InUnitIntervalMat (G₀.adjMatrix ℝ) ∧
    IsZeroDiagSymm (G₀.adjMatrix ℝ) ∧
    cooperatorCount s₀ = 15 ∧
    avgPayoff G₀ 100 50 s₀ = 525 ∧
    extremePopSteadyAvgPayoff 20 100 50 (cooperatorCount s₀) = 2475 / 4 ∧
    avgPayoff (⊤ : SimpleGraph (Fin 20)) 100 50 (fun _ ↦ 1) = 950 ∧
    Tendsto (fun t ↦ expectedAvgPayoffOffDiag
      (extremePopAdjSol 190 s₀ (G₀.adjMatrix ℝ) t) 100 50 s₀)
      atTop (𝓝 (2475 / 4)) := by
  intro G₀ s₀
  have hbin : IsBinaryVec s₀ := ccliqueStrategy_isBinaryVec 20 15
  have hC : cooperatorCount s₀ = 15 := by
    simpa [s₀] using cooperatorCount_ccliqueStrategy (N := 20) (C₀ := 15) (by decide)
  have hsteady : extremePopSteadyAvgPayoff 20 100 50 (cooperatorCount s₀) = 2475 / 4 := by
    rw [hC, extremePopSteadyAvgPayoff_def]
    norm_num
  have havg0 : avgPayoff G₀ 100 50 s₀ = 525 := by
    rw [avgPayoff_eq_dotProduct_deg, Fintype.card_fin, dotProduct]
    have hsum : ∑ i : Fin 20, (G₀.degree i : ℝ) * s₀ i = 15 * 14 := by
      have hterm : ∀ i : Fin 20, (G₀.degree i : ℝ) * s₀ i = if i.val < 15 then 14 else 0 :=
        fun i ↦ by
          by_cases hi : i.val < 15
          · have hdeg := ccliqueGraph_degree_of_lt (N := 20) (C₀ := 15) (by decide) hi
            have hsi : s₀ i = 1 := by simp [s₀, ccliqueStrategy_def, hi]
            simp [G₀, hi, hdeg, hsi]
          · have hsi : s₀ i = 0 := by simp [s₀, ccliqueStrategy_def, hi]
            simp [hi, hsi]
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, card_filter_val_lt (by decide), nsmul_eq_mul]
      norm_num
    rw [hsum]
    norm_num
  have hbase : avgPayoff (⊤ : SimpleGraph (Fin 20)) 100 50 (fun _ ↦ 1) = 950 := by
    rw [avgPayoff_eq_dotProduct_deg, Fintype.card_fin, dotProduct]
    have hdeg : ∀ i : Fin 20, ((⊤ : SimpleGraph (Fin 20)).degree i : ℝ) * 1 = 19 := fun i ↦ by
      have hd := (SimpleGraph.IsRegularOfDegree.top (V := Fin 20)).degree_eq i
      simp [hd]
    simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have htend : Tendsto (fun t ↦ expectedAvgPayoffOffDiag
      (extremePopAdjSol 190 s₀ (G₀.adjMatrix ℝ) t) 100 50 s₀)
      atTop (𝓝 (2475 / 4)) := by
    have ht := tendsto_extremePopAvgPayoff (V := Fin 20) (τg := 190) (by norm_num) 100 50
      hbin (G₀.adjMatrix ℝ)
    rwa [Fintype.card_fin, hsteady] at ht
  exact ⟨hbin, inUnitIntervalMat_adjMatrix G₀, isZeroDiagSymm_adjMatrix G₀,
    hC, havg0, hsteady, hbase, htend⟩

end IntendedDomainWitness

end Papers.arxiv_2202_03972
