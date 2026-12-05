module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bezuglyi, Palle E. T. Jorgensen,
   "IFS measures on generalized Bratteli diagrams", arXiv:2210.14059,
   https://arxiv.org/abs/2210.14059. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14059.TailInvariant

/-!
# Markov and Perron–Frobenius Measures on Generalized Bratteli Diagrams

Strict, stationary, and relaxed Markov measures, the stationary 0-1 counterexample to
unconditional strict Markov realization (`pairedBinaryDiagram`), sharp positivity and relaxed
realizations, and stationary Perron–Frobenius tail-invariant measures with concrete infinite
`σ`-finite (`biasedWalkDiagram`) and probability (`summableWalkDiagram`) witnesses from Section 2.2
of `arXiv:2210.14059`, formalized under standard Lean axioms.

## Main declarations

- `MarkovMatrixSeq`, `GenBratteliDiagram.markovMeasure`, `StationaryMarkovMatrix`,
  `StationaryGenBratteli.stationaryMarkovMeasure`, `RelaxedMarkovMatrixSeq`,
  `GenBratteliDiagram.relaxedMarkovMeasure`: strict, stationary, and relaxed Markov measures,
  cylinder product formulas, full topological support, and non-atomicity criteria.
- `pairedBinaryDiagram`, `pairedBinaryBlockZeroMeasure`,
  `not_exists_markovMatrixSeq_pairedBinaryBlockZeroMeasure`,
  `GenBratteliDiagram.tailInvariant_eq_markovMeasure_iff`,
  `GenBratteliDiagram.exists_relaxedMarkovMeasure_of_isTailInvariant`: genuine stationary 0-1
  counterexample to unconditional strict Markov realization and sharp repaired characterizations.
- `StationaryGenBratteli.perronMeasure`, `StationaryGenBratteli.isFiniteMeasure_perronMeasure_iff`,
  `StationaryGenBratteli.perronMeasure_eq_stationaryMarkovMeasure`, `biasedWalkPerronMeasure`,
  `summableWalkDiagram`, `summableWalkPerronMeasure`: stationary Perron–Frobenius tail-invariant
  measures and infinite `σ`-finite and probability witnesses.

## Source correspondence

Corresponds to `IFS.tex` Section 2.2 (`\label{ss_measures}`,
Definition 2.9, Theorems 2.10–2.11, and equations `(2.6)`–`(2.9)`):
- `\label{def Mark meas}`, `\label{defn of P_n}`, `\label{eq m([e])}` ↔
  `MarkovMatrixSeq`, `GenBratteliDiagram.markovMeasure`,
  `GenBratteliDiagram.markovMeasure_cylinder`, `StationaryMarkovMatrix`,
  `StationaryGenBratteli.stationaryMarkovMeasure`.
- `\label{thm inv meas is Markov}` ↔ `pairedBinaryDiagram`, `pairedBinaryBlockZeroMeasure`,
  `not_exists_markovMatrixSeq_pairedBinaryBlockZeroMeasure`,
  `GenBratteliDiagram.tailInvariant_eq_markovMeasure_iff`, `RelaxedMarkovMatrixSeq`,
  `GenBratteliDiagram.exists_relaxedMarkovMeasure_of_isTailInvariant`.
- `\label{thm inv meas stat BD}`, `\label{eq inv meas stat BD}`, eq. `(2.9)` ↔
  `StationaryGenBratteli.perronMeasure`, `StationaryGenBratteli.perronMeasure_cylinder`,
  `StationaryGenBratteli.perronMeasure_vertCylinder`,
  `StationaryGenBratteli.isFiniteMeasure_perronMeasure_iff`,
  `StationaryGenBratteli.perronMeasure_eq_stationaryMarkovMeasure`,
  `biasedWalkPerronMeasure`, `summableWalkDiagram`, `summableWalkPerronMeasure`.
-/

@[expose] public section

open Filter Function MeasureTheory Preorder ProbabilityTheory Set
open scoped Topology BigOperators ENNReal NNReal

universe u v

namespace Papers.arxiv_2210_14059

/-! ### 3. Strict, Stationary, and Relaxed Markov Measures -/

/-- A sequence of non-negative stochastic transition matrices `(q, P_n)` on `B` without strict
positivity constraints on initial weights or outgoing-edge probabilities. -/
structure RelaxedMarkovMatrixSeq (B : GenBratteliDiagram.{u, v}) : Type (max u v) where
  /-- Non-negative initial vertex weights at level `0`. -/
  q : B.V → ℝ≥0
  /-- Non-negative transition weight from vertex `v` along edge `e` at level `n`. -/
  prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0
  /-- Transition entries vanish on edges not outgoing from `v`. -/
  prob_eq_zero_of_ne : ∀ (n : ℕ) (v : B.V) (e : B.E n), B.s n e ≠ v → prob n v e = 0
  /-- Row-stochasticity over outgoing edges from each vertex `v` at level `n`. -/
  tsum_prob_eq_one : ∀ (n : ℕ) (v : B.V), ∑' e : B.outEdges n v, (prob n v e.1 : ℝ≥0∞) = 1

/-- Predicate expressing that the initial distribution `P.q` sums to `1`. -/
def RelaxedMarkovMatrixSeq.IsProbInit {B : GenBratteliDiagram.{u, v}}
    (P : RelaxedMarkovMatrixSeq B) : Prop := ∑' v : B.V, (P.q v : ℝ≥0∞) = 1

/-- Definitional unfolding of `RelaxedMarkovMatrixSeq.IsProbInit`. -/
theorem RelaxedMarkovMatrixSeq.isProbInit_def {B : GenBratteliDiagram.{u, v}}
    (P : RelaxedMarkovMatrixSeq B) : P.IsProbInit = (∑' v : B.V, (P.q v : ℝ≥0∞) = 1) := rfl

/-- Logical characterization of `RelaxedMarkovMatrixSeq.IsProbInit`. -/
@[simp, grind =]
theorem RelaxedMarkovMatrixSeq.isProbInit_iff {B : GenBratteliDiagram.{u, v}}
    {P : RelaxedMarkovMatrixSeq B} : P.IsProbInit ↔ ∑' v : B.V, (P.q v : ℝ≥0∞) = 1 := Iff.rfl

/-- A strict sequence of Markov matrices `(q, P_n)` on `B`, with `q_v > 0` and
`p^{(n)}_{v,e} > 0 ↔ s(e) = v` and `∑_{e : s(e) = v} p^{(n)}_{v,e} = 1`. -/
structure MarkovMatrixSeq (B : GenBratteliDiagram.{u, v}) : Type (max u v) where
  /-- Strictly positive initial vertex weights `q_v` at level `0`. -/
  q : B.V → ℝ≥0
  /-- Strict positivity `0 < q v` for every vertex `v`. -/
  q_pos : ∀ v : B.V, 0 < q v
  /-- Transition entry `p^{(n)}_{v, e}` at level `n`. -/
  prob : ∀ n : ℕ, B.V → B.E n → ℝ≥0
  /-- Support condition `0 < prob n v e ↔ B.s n e = v`. -/
  prob_pos_iff : ∀ (n : ℕ) (v : B.V) (e : B.E n), 0 < prob n v e ↔ B.s n e = v
  /-- Row-stochasticity `∑_{e : s(e) = v} p^{(n)}_{v, e} = 1`. -/
  tsum_prob_eq_one : ∀ (n : ℕ) (v : B.V), ∑' e : B.outEdges n v, (prob n v e.1 : ℝ≥0∞) = 1

namespace MarkovMatrixSeq
variable {B : GenBratteliDiagram.{u, v}} (P : MarkovMatrixSeq B)

/-- Predicate expressing that the initial distribution `P.q` sums to `1`. -/
def IsProbInit : Prop := ∑' v : B.V, (P.q v : ℝ≥0∞) = 1

/-- Definitional unfolding of `MarkovMatrixSeq.IsProbInit`. -/
theorem isProbInit_def : P.IsProbInit = (∑' v : B.V, (P.q v : ℝ≥0∞) = 1) := rfl

/-- Logical characterization of `MarkovMatrixSeq.IsProbInit`. -/
@[simp, grind =]
theorem isProbInit_iff : P.IsProbInit ↔ ∑' v : B.V, (P.q v : ℝ≥0∞) = 1 := Iff.rfl

/-- Transition entries vanish whenever `B.s n e ≠ v`. -/
theorem prob_eq_zero_of_ne {n : ℕ} {v : B.V} {e : B.E n} (hne : B.s n e ≠ v) :
    P.prob n v e = 0 :=
  nonpos_iff_eq_zero.1 (le_of_not_gt fun hpos ↦ hne ((P.prob_pos_iff n v e).1 hpos))

/-- Outgoing-edge entries of `P : MarkovMatrixSeq B` are strictly positive. -/
theorem prob_pos_of_eq {n : ℕ} {v : B.V} {e : B.E n} (hs : B.s n e = v) : 0 < P.prob n v e :=
  (P.prob_pos_iff n v e).2 hs

/-- Each transition entry is bounded above by `1`. -/
theorem prob_le_one (n : ℕ) (v : B.V) (e : B.E n) : P.prob n v e ≤ 1 := by
  by_cases hs : B.s n e = v
  · rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ← P.tsum_prob_eq_one n v]
    exact le_tsum (fun e' : B.outEdges n v ↦ (P.prob n v e'.1 : ℝ≥0∞)) ⟨e, hs⟩
  · rw [P.prob_eq_zero_of_ne hs]; exact zero_le_one

/-- `HasSum` form of row-stochasticity in `ℝ≥0` over `B.outEdges n v`. -/
theorem hasSum_prob (n : ℕ) (v : B.V) : HasSum (fun e : B.outEdges n v ↦ P.prob n v e.1) 1 := by
  have hne : (∑' e : B.outEdges n v, (P.prob n v e.1 : ℝ≥0∞)) ≠ ⊤ := by
    rw [P.tsum_prob_eq_one n v]; exact ENNReal.one_ne_top
  have hsum : Summable (fun e : B.outEdges n v ↦ P.prob n v e.1) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hne
  have htsum : (∑' e : B.outEdges n v, P.prob n v e.1) = 1 := ENNReal.coe_inj.1 <| by
    rw [ENNReal.coe_tsum hsum, ENNReal.coe_one, P.tsum_prob_eq_one n v]
  exact htsum ▸ hsum.hasSum

/-- `tsum` form of row-stochasticity in `ℝ≥0` over `B.outEdges n v`. -/
theorem tsum_prob_nnreal (n : ℕ) (v : B.V) : (∑' e : B.outEdges n v, P.prob n v e.1) = 1 :=
  (P.hasSum_prob n v).tsum_eq

/-- Forget strict positivity to view `P` as a `RelaxedMarkovMatrixSeq B`. -/
def toRelaxedMarkovMatrixSeq : RelaxedMarkovMatrixSeq B where
  q := P.q; prob := P.prob
  prob_eq_zero_of_ne _ _ _ hne := P.prob_eq_zero_of_ne hne
  tsum_prob_eq_one := P.tsum_prob_eq_one

/-- `toRelaxedMarkovMatrixSeq` preserves `q`. -/
@[simp, grind =]
theorem toRelaxedMarkovMatrixSeq_q : P.toRelaxedMarkovMatrixSeq.q = P.q := rfl

/-- `toRelaxedMarkovMatrixSeq` preserves `prob`. -/
@[simp, grind =]
theorem toRelaxedMarkovMatrixSeq_prob : P.toRelaxedMarkovMatrixSeq.prob = P.prob := rfl
end MarkovMatrixSeq

namespace GenBratteliDiagram
section MarkovMeasures
variable (B : GenBratteliDiagram.{u, v})

/-- Borel measure on `B.PathSpace` generated by `P : RelaxedMarkovMatrixSeq B`. -/
noncomputable def relaxedMarkovMeasure (P : RelaxedMarkovMatrixSeq B) : Measure B.PathSpace :=
  B.mkPathMeasure (fun v ↦ P.q v) (fun n w e ↦ P.prob n w e)

/-- Cylinder product formula for `B.relaxedMarkovMeasure P`. -/
@[simp, grind =]
theorem relaxedMarkovMeasure_cylinder (P : RelaxedMarkovMatrixSeq B) {n : ℕ} (p : B.RootPath n) :
    B.relaxedMarkovMeasure P (B.cylinder p) =
      (P.q p.start : ℝ≥0∞) * ∏ k : Fin n, (P.prob k.1 (B.s k.1 (p.edge k)) (p.edge k) : ℝ≥0∞) :=
  mkPathMeasure_cylinder B (fun v ↦ P.q v) (fun n w e ↦ P.prob n w e)
    (fun n w e hne ↦ by simp [P.prob_eq_zero_of_ne n w e hne]) P.tsum_prob_eq_one p

/-- Measure of a level-`0` vertex cylinder under `B.relaxedMarkovMeasure P`. -/
@[simp, grind =]
theorem relaxedMarkovMeasure_vertCylinder_zero (P : RelaxedMarkovMatrixSeq B) (v : B.V) :
    B.relaxedMarkovMeasure P (B.vertCylinder 0 v) = P.q v := by
  rw [← B.cylinder_nil_eq_vertCylinder_zero v, B.relaxedMarkovMeasure_cylinder]; simp

/-- Every cylinder has finite mass under `B.relaxedMarkovMeasure P`. -/
theorem relaxedMarkovMeasure_cylinder_lt_top (P : RelaxedMarkovMatrixSeq B) {n : ℕ}
    (p : B.RootPath n) : B.relaxedMarkovMeasure P (B.cylinder p) < ⊤ :=
  ((B.forall_cylinder_lt_top_iff _).2 fun _ ↦ by simp) n p

/-- `B.relaxedMarkovMeasure P` is `σ`-finite. -/
instance instSigmaFiniteRelaxedMarkovMeasure (P : RelaxedMarkovMatrixSeq B) :
    SigmaFinite (B.relaxedMarkovMeasure P) :=
  B.sigmaFinite_of_forall_vertCylinder_zero_lt_top fun _ ↦ by simp

/-- Total mass of `B.PathSpace` under `B.relaxedMarkovMeasure P`. -/
theorem relaxedMarkovMeasure_univ (P : RelaxedMarkovMatrixSeq B) :
    B.relaxedMarkovMeasure P univ = ∑' v : B.V, (P.q v : ℝ≥0∞) := by
  rw [← B.iUnion_vertCylinder_eq_univ 0,
    measure_iUnion (B.pairwise_disjoint_vertCylinder 0) (B.measurableSet_vertCylinder 0)]; simp

/-- `B.relaxedMarkovMeasure P` is a probability measure iff `∑' v, P.q v = 1`. -/
theorem isProbabilityMeasure_relaxedMarkovMeasure_iff (P : RelaxedMarkovMatrixSeq B) :
    IsProbabilityMeasure (B.relaxedMarkovMeasure P) ↔ ∑' v : B.V, (P.q v : ℝ≥0∞) = 1 := by
  rw [isProbabilityMeasure_iff, B.relaxedMarkovMeasure_univ]

/-- Uniqueness of `B.relaxedMarkovMeasure P` from its cylinder product formula. -/
theorem eq_relaxedMarkovMeasure_of_cylinder (P : RelaxedMarkovMatrixSeq B)
    {μ : Measure B.PathSpace}
    (hcyl : ∀ (n : ℕ) (p : B.RootPath n), μ (B.cylinder p) =
      (P.q p.start : ℝ≥0∞) * ∏ k : Fin n, (P.prob k.1 (B.s k.1 (p.edge k)) (p.edge k) : ℝ≥0∞)) :
    μ = B.relaxedMarkovMeasure P :=
  (B.measure_ext_of_cylinder (fun _ ↦ by simp) fun n p ↦
    (B.relaxedMarkovMeasure_cylinder P p).trans (hcyl n p).symm).symm

/-- Non-atomicity of `B.relaxedMarkovMeasure P` when edge-transition products along every infinite
path tend to `0`. -/
theorem nullSingletonClass_relaxedMarkovMeasure_of_tendsto (P : RelaxedMarkovMatrixSeq B)
    (htend : ∀ x : B.PathSpace, Tendsto
      (fun n : ℕ ↦ ∏ k : Fin n, (P.prob k.1 (B.s k.1 (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))
      atTop (𝓝 0)) :
    NullSingletonClass (B.relaxedMarkovMeasure P) := by
  refine B.nullSingletonClass_of_tendsto_cylinder fun x ↦ ?_
  have hmul : Tendsto (fun n : ℕ ↦ (P.q (x.vert 0) : ℝ≥0∞) *
      ∏ k : Fin n, (P.prob k.1 (B.s k.1 (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))
      atTop (𝓝 ((P.q (x.vert 0) : ℝ≥0∞) * 0)) :=
    ENNReal.Tendsto.const_mul (htend x) (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hmul
  refine hmul.congr fun n ↦ ?_
  symm; exact B.relaxedMarkovMeasure_cylinder P (x.prefixPath n)

/-- Markov Borel measure `m = m(P_n)` on `B.PathSpace` generated by `P : MarkovMatrixSeq B`. -/
noncomputable def markovMeasure (P : MarkovMatrixSeq B) : Measure B.PathSpace :=
  B.relaxedMarkovMeasure P.toRelaxedMarkovMatrixSeq

/-- `B.markovMeasure P` agrees with `B.relaxedMarkovMeasure P.toRelaxedMarkovMatrixSeq`. -/
theorem markovMeasure_eq_relaxedMarkovMeasure (P : MarkovMatrixSeq B) :
    B.markovMeasure P = B.relaxedMarkovMeasure P.toRelaxedMarkovMatrixSeq := rfl

/-- Cylinder product formula for `B.markovMeasure P`. -/
@[simp, grind =]
theorem markovMeasure_cylinder (P : MarkovMatrixSeq B) {n : ℕ} (p : B.RootPath n) :
    B.markovMeasure P (B.cylinder p) =
      (P.q p.start : ℝ≥0∞) * ∏ k : Fin n, (P.prob k.1 (B.s k.1 (p.edge k)) (p.edge k) : ℝ≥0∞) :=
  B.relaxedMarkovMeasure_cylinder P.toRelaxedMarkovMatrixSeq p

/-- Measure of a level-`0` vertex cylinder under `B.markovMeasure P`. -/
@[simp, grind =]
theorem markovMeasure_vertCylinder_zero (P : MarkovMatrixSeq B) (v : B.V) :
    B.markovMeasure P (B.vertCylinder 0 v) = P.q v :=
  B.relaxedMarkovMeasure_vertCylinder_zero P.toRelaxedMarkovMatrixSeq v

/-- Every cylinder set has strictly positive measure under `B.markovMeasure P`. -/
theorem markovMeasure_cylinder_pos (P : MarkovMatrixSeq B) {n : ℕ} (p : B.RootPath n) :
    0 < B.markovMeasure P (B.cylinder p) := by
  rw [B.markovMeasure_cylinder]
  refine ENNReal.mul_pos (ENNReal.coe_pos.2 (P.q_pos p.start)).ne' ?_
  rw [Finset.prod_ne_zero_iff]
  intro k _
  exact (ENNReal.coe_pos.2 (P.prob_pos_of_eq rfl)).ne'

/-- Every cylinder set has finite measure under `B.markovMeasure P`. -/
theorem markovMeasure_cylinder_lt_top (P : MarkovMatrixSeq B) {n : ℕ} (p : B.RootPath n) :
    B.markovMeasure P (B.cylinder p) < ⊤ :=
  B.relaxedMarkovMeasure_cylinder_lt_top P.toRelaxedMarkovMatrixSeq p

/-- Full topological support of `B.markovMeasure P`: every nonempty open set has positive mass. -/
theorem dense_support_markovMeasure (P : MarkovMatrixSeq B) {U : Set B.PathSpace}
    (hU : IsOpen U) (hne : U.Nonempty) : B.markovMeasure P U ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨n, hn⟩ := (B.isOpen_iff_forall_exists_cylinder.1 hU) x hx
  exact ((B.markovMeasure_cylinder_pos P (x.prefixPath n)).trans_le (measure_mono hn)).ne'

/-- `B.markovMeasure P` is `σ`-finite for every `P : MarkovMatrixSeq B`. -/
instance instSigmaFiniteMarkovMeasure (P : MarkovMatrixSeq B) :
    SigmaFinite (B.markovMeasure P) :=
  B.instSigmaFiniteRelaxedMarkovMeasure P.toRelaxedMarkovMatrixSeq

/-- Total mass of `B.PathSpace` under `B.markovMeasure P`. -/
theorem markovMeasure_univ (P : MarkovMatrixSeq B) :
    B.markovMeasure P univ = ∑' v : B.V, (P.q v : ℝ≥0∞) :=
  B.relaxedMarkovMeasure_univ P.toRelaxedMarkovMatrixSeq

/-- `B.markovMeasure P` is a probability measure iff `∑' v, P.q v = 1`. -/
theorem isProbabilityMeasure_markovMeasure_iff (P : MarkovMatrixSeq B) :
    IsProbabilityMeasure (B.markovMeasure P) ↔ ∑' v : B.V, (P.q v : ℝ≥0∞) = 1 :=
  B.isProbabilityMeasure_relaxedMarkovMeasure_iff P.toRelaxedMarkovMatrixSeq

/-- Uniqueness of `B.markovMeasure P` from its cylinder product formula. -/
theorem eq_markovMeasure_of_cylinder (P : MarkovMatrixSeq B) {μ : Measure B.PathSpace}
    (hcyl : ∀ (n : ℕ) (p : B.RootPath n), μ (B.cylinder p) =
      (P.q p.start : ℝ≥0∞) * ∏ k : Fin n, (P.prob k.1 (B.s k.1 (p.edge k)) (p.edge k) : ℝ≥0∞)) :
    μ = B.markovMeasure P :=
  B.eq_relaxedMarkovMeasure_of_cylinder P.toRelaxedMarkovMatrixSeq hcyl

/-- Non-atomicity of `B.markovMeasure P` when transition products along every path tend to `0`. -/
theorem nullSingletonClass_markovMeasure_of_tendsto (P : MarkovMatrixSeq B)
    (htend : ∀ x : B.PathSpace, Tendsto
      (fun n : ℕ ↦ ∏ k : Fin n, (P.prob k.1 (B.s k.1 (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))
      atTop (𝓝 0)) :
    NullSingletonClass (B.markovMeasure P) :=
  B.nullSingletonClass_relaxedMarkovMeasure_of_tendsto P.toRelaxedMarkovMatrixSeq htend

/-- Non-atomicity of `B.markovMeasure P` when transition probabilities are bounded by `c < 1`. -/
theorem nullSingletonClass_markovMeasure_of_le (P : MarkovMatrixSeq B) {c : ℝ≥0∞} (hc : c < 1)
    (hle : ∀ (n : ℕ) (v : B.V) (e : B.E n), (P.prob n v e : ℝ≥0∞) ≤ c) :
    NullSingletonClass (B.markovMeasure P) := by
  refine B.nullSingletonClass_markovMeasure_of_tendsto P fun x ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) (fun _ ↦ bot_le) fun n ↦ ?_
  calc
    (∏ k : Fin n, (P.prob k.1 (B.s k.1 (x.edge k.1)) (x.edge k.1) : ℝ≥0∞))
      ≤ ∏ _ : Fin n, c := Finset.prod_le_prod fun k _ ↦ hle k.1 _ _
    _ = c ^ n := by simp

end MarkovMeasures
end GenBratteliDiagram

/-- A stationary Markov transition matrix `(q, P)` on `B : StationaryGenBratteli`. -/
structure StationaryMarkovMatrix (B : StationaryGenBratteli.{u, v}) : Type (max u v) where
  /-- Strictly positive initial vertex weights `q_v` at level `0`. -/
  q : B.V → ℝ≥0
  /-- Strict positivity `0 < q v` for every vertex `v`. -/
  q_pos : ∀ v : B.V, 0 < q v
  /-- Stationary transition entry `p_{v, e}` from vertex `v` along edge `e`. -/
  prob : B.V → B.E → ℝ≥0
  /-- Support condition `0 < prob v e ↔ B.s e = v`. -/
  prob_pos_iff : ∀ (v : B.V) (e : B.E), 0 < prob v e ↔ B.s e = v
  /-- Row-stochasticity `∑_{e : s(e) = v} p_{v, e} = 1` for every vertex `v`. -/
  tsum_prob_eq_one : ∀ v : B.V,
    ∑' e : B.toGenBratteliDiagram.outEdges 0 v, (prob v e.1 : ℝ≥0∞) = 1

namespace StationaryMarkovMatrix
variable {B : StationaryGenBratteli.{u, v}} (P : StationaryMarkovMatrix B)

/-- Predicate expressing that the initial vector `P.q` sums to `1`. -/
def IsProbInit : Prop := ∑' v : B.V, (P.q v : ℝ≥0∞) = 1

/-- Definitional unfolding of `StationaryMarkovMatrix.IsProbInit`. -/
theorem isProbInit_def : P.IsProbInit = (∑' v : B.V, (P.q v : ℝ≥0∞) = 1) := rfl

/-- Logical characterization of `StationaryMarkovMatrix.IsProbInit`. -/
@[simp, grind =]
theorem isProbInit_iff : P.IsProbInit ↔ ∑' v : B.V, (P.q v : ℝ≥0∞) = 1 := Iff.rfl

/-- View `P` as a constant `MarkovMatrixSeq` on `B.toGenBratteliDiagram`. -/
def toMarkovMatrixSeq : MarkovMatrixSeq B.toGenBratteliDiagram where
  q := P.q; q_pos := P.q_pos; prob _ := P.prob
  prob_pos_iff _ := P.prob_pos_iff; tsum_prob_eq_one _ := P.tsum_prob_eq_one

/-- `toMarkovMatrixSeq` preserves `q`. -/
@[simp, grind =]
theorem toMarkovMatrixSeq_q : P.toMarkovMatrixSeq.q = P.q := rfl

/-- `toMarkovMatrixSeq` evaluates to `P.prob` at every level `n`. -/
@[simp, grind =]
theorem toMarkovMatrixSeq_prob (n : ℕ) : P.toMarkovMatrixSeq.prob n = P.prob := rfl
end StationaryMarkovMatrix

namespace StationaryGenBratteli

/-- Stationary Markov Borel measure `m(P)` generated by `P : StationaryMarkovMatrix B`. -/
noncomputable def stationaryMarkovMeasure (B : StationaryGenBratteli.{u, v})
    (P : StationaryMarkovMatrix B) : Measure B.toGenBratteliDiagram.PathSpace :=
  B.toGenBratteliDiagram.markovMeasure P.toMarkovMatrixSeq

/-- Definitional unfolding of `StationaryGenBratteli.stationaryMarkovMeasure`. -/
theorem stationaryMarkovMeasure_def (B : StationaryGenBratteli.{u, v})
    (P : StationaryMarkovMatrix B) :
    B.stationaryMarkovMeasure P = B.toGenBratteliDiagram.markovMeasure P.toMarkovMatrixSeq := rfl

/-- Cylinder product formula for `B.stationaryMarkovMeasure P`. -/
@[simp, grind =]
theorem stationaryMarkovMeasure_cylinder (B : StationaryGenBratteli.{u, v})
    (P : StationaryMarkovMatrix B) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath n) :
    B.stationaryMarkovMeasure P (B.toGenBratteliDiagram.cylinder p) =
      (P.q p.start : ℝ≥0∞) * ∏ k : Fin n, (P.prob (B.s (p.edge k)) (p.edge k) : ℝ≥0∞) :=
  B.toGenBratteliDiagram.markovMeasure_cylinder P.toMarkovMatrixSeq p

end StationaryGenBratteli

/-! ### 4. Counterexample and Sharp Repaired Characterization for Markov Realization -/

section MarkovRealization

/-- Infinite stationary 0-1 generalized Bratteli diagram `ℕ × Bool` consisting of countably many
disjoint full `2 × 2` binary shifts, forming an infinite stationary 0-1 aperiodic locally compact
diagram without isolated points. -/
def pairedBinaryDiagram : StationaryGenBratteli where
  V := ℕ × Bool
  E := ℕ × Bool × Bool
  countable_V := inferInstance
  nonempty_V := inferInstance
  countable_E := inferInstance
  s e := (e.1, e.2.1)
  r e := (e.1, e.2.2)
  finite_inEdges v := Finite.of_injective
    (f := fun e : {e : ℕ × Bool × Bool // (e.1, e.2.2) = v} ↦ e.1.2.1)
    fun ⟨⟨m₁, b₁, c₁⟩, h₁⟩ ⟨⟨m₂, b₂, c₂⟩, h₂⟩ hb ↦ by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h₁.trans h₂.symm)
      dsimp only at hb; subst hb; rfl
  surjective_s w := ⟨(w.1, w.2, false), rfl⟩
  surjective_r v := ⟨(v.1, false, v.2), rfl⟩

instance instInfinitePairedBinaryDiagramV : Infinite pairedBinaryDiagram.V :=
  inferInstanceAs (Infinite (ℕ × Bool))

/-- `pairedBinaryDiagram` is a 0-1 diagram. -/
theorem pairedBinaryDiagram_isZeroOne : pairedBinaryDiagram.toGenBratteliDiagram.IsZeroOne := by
  rw [GenBratteliDiagram.isZeroOne_iff_injective]; intro _ ⟨m₁, b₁, c₁⟩ ⟨m₂, b₂, c₂⟩ h
  obtain ⟨hs, hr⟩ := Prod.mk.inj h
  change (m₁, b₁) = (m₂, b₂) at hs
  change (m₁, c₁) = (m₂, c₂) at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs; obtain ⟨-, rfl⟩ := Prod.mk.inj hr; rfl

private def pairedBinaryOutEquiv (n : ℕ) (w : ℕ × Bool) :
    pairedBinaryDiagram.toGenBratteliDiagram.outEdges n w ≃ Bool where
  toFun e := e.1.2.2
  invFun b := ⟨(w.1, w.2, b), rfl⟩
  left_inv := fun ⟨⟨m, b₁, b₂⟩, h⟩ ↦ by
    change (m, b₁) = w at h
    cases h; rfl
  right_inv _ := rfl

/-- `pairedBinaryDiagram` has locally compact path space. -/
theorem locallyCompactSpace_pairedBinaryDiagram :
    LocallyCompactSpace pairedBinaryDiagram.toGenBratteliDiagram.PathSpace :=
  GenBratteliDiagram.locallyCompactSpace_of_finite_outEdges _ fun n w ↦
    Finite.of_equiv Bool (pairedBinaryOutEquiv n w).symm

/-- `pairedBinaryDiagram` is aperiodic. -/
theorem pairedBinaryDiagram_isAperiodic :
    pairedBinaryDiagram.toGenBratteliDiagram.IsAperiodic :=
  GenBratteliDiagram.isAperiodic_of_forall_nontrivial_inEdges _ fun _ v ↦
    ⟨⟨⟨(v.1, false, v.2), rfl⟩, ⟨(v.1, true, v.2), rfl⟩, fun h ↦
      Bool.false_ne_true (congrArg (fun x ↦ x.1.2.1) h)⟩⟩

/-- Every point of `pairedBinaryDiagram`'s path space is non-isolated. -/
theorem neBot_nhdsWithin_compl_pairedBinaryDiagram
    (x : pairedBinaryDiagram.toGenBratteliDiagram.PathSpace) : (𝓝[≠] x).NeBot :=
  GenBratteliDiagram.neBot_nhdsWithin_compl_of_forall_nontrivial_outEdges _ (fun _ (w : ℕ × Bool) ↦
    ⟨⟨⟨(w.1, w.2, false), rfl⟩, ⟨(w.1, w.2, true), rfl⟩, fun h ↦
      Bool.false_ne_true (congrArg (fun y ↦ y.1.2.2) h)⟩⟩) x

/-- Level-`n` tail vector `(1/2)^{n+1}` on block `0` and `0` on blocks `m ≥ 1` for
`pairedBinaryDiagram`. -/
noncomputable def pairedBinaryVec (n : ℕ) (v : ℕ × Bool) : ℝ≥0∞ :=
  if v.1 = 0 then ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) else 0

lemma pairedBinaryVec_outEdges (n : ℕ) (w : ℕ × Bool) :
    ∑' e : pairedBinaryDiagram.toGenBratteliDiagram.outEdges n w,
      pairedBinaryVec (n + 1) (pairedBinaryDiagram.r e.1) = pairedBinaryVec n w := by
  rw [← Equiv.tsum_eq (pairedBinaryOutEquiv n w).symm, tsum_fintype, Fintype.sum_bool]
  change pairedBinaryVec (n + 1) (w.1, true) + pairedBinaryVec (n + 1) (w.1, false) =
    pairedBinaryVec n w
  dsimp only [pairedBinaryVec]
  split_ifs with hw
  · rw [pow_succ' ((2 : ℝ≥0∞)⁻¹) (n + 1), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  · simp

lemma pairedBinaryVec_tsum_zero : ∑' v : ℕ × Bool, pairedBinaryVec 0 v = 1 := by
  rw [tsum_prod']
  have hrow : ∀ m : ℕ, (∑' b : Bool, pairedBinaryVec 0 (m, b)) = if m = 0 then 1 else 0 :=
    fun m ↦ by
      rw [tsum_fintype, Fintype.sum_bool]
      dsimp only [pairedBinaryVec]; split_ifs with hm
      · rw [pow_one, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      · simp
  simp_rw [hrow, tsum_ite_eq]

/-- Bernoulli `(1/2, 1/2)` tail-invariant Borel probability measure on `pairedBinaryDiagram`
supported on block `m = 0`. -/
noncomputable def pairedBinaryBlockZeroMeasure :
    Measure pairedBinaryDiagram.toGenBratteliDiagram.PathSpace :=
  (pairedBinaryDiagram.toGenBratteliDiagram.existsUnique_tailInvariant_probMeasure
    (pairedBinaryVec : ℕ → pairedBinaryDiagram.toGenBratteliDiagram.V → ℝ≥0∞)
    ((pairedBinaryDiagram.toGenBratteliDiagram.tsum_outEdges_eq_iff_tsum_incidence_eq
      pairedBinaryVec).1 pairedBinaryVec_outEdges) pairedBinaryVec_tsum_zero).choose

private lemma pairedBinaryBlockZeroMeasure_spec :
    IsProbabilityMeasure pairedBinaryBlockZeroMeasure ∧
      pairedBinaryDiagram.toGenBratteliDiagram.IsTailInvariant pairedBinaryBlockZeroMeasure ∧
      ∀ (n : ℕ) (v : pairedBinaryDiagram.toGenBratteliDiagram.V),
        pairedBinaryDiagram.toGenBratteliDiagram.tailVector pairedBinaryBlockZeroMeasure n v =
          pairedBinaryVec n v := by
  have h := (pairedBinaryDiagram.toGenBratteliDiagram.existsUnique_tailInvariant_probMeasure
    (pairedBinaryVec : ℕ → pairedBinaryDiagram.toGenBratteliDiagram.V → ℝ≥0∞)
    ((pairedBinaryDiagram.toGenBratteliDiagram.tsum_outEdges_eq_iff_tsum_incidence_eq
      pairedBinaryVec).1 pairedBinaryVec_outEdges) pairedBinaryVec_tsum_zero).choose_spec.1
  exact h

/-- `pairedBinaryBlockZeroMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasurePairedBinaryBlockZeroMeasure :
    IsProbabilityMeasure pairedBinaryBlockZeroMeasure :=
  pairedBinaryBlockZeroMeasure_spec.1

/-- `pairedBinaryBlockZeroMeasure` is tail-invariant. -/
theorem isTailInvariant_pairedBinaryBlockZeroMeasure :
    pairedBinaryDiagram.toGenBratteliDiagram.IsTailInvariant pairedBinaryBlockZeroMeasure :=
  pairedBinaryBlockZeroMeasure_spec.2.1

/-- `pairedBinaryBlockZeroMeasure` is non-atomic (`NullSingletonClass`). -/
instance instNullSingletonClassPairedBinaryBlockZeroMeasure :
    NullSingletonClass pairedBinaryBlockZeroMeasure := by
  refine pairedBinaryDiagram.toGenBratteliDiagram.nullSingletonClass_of_tendsto_cylinder fun x ↦ ?_
  have hc : (2 : ℝ≥0∞)⁻¹ < 1 := ENNReal.inv_lt_one.2 (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc) (fun _ ↦ bot_le) fun n ↦ ?_
  rw [isTailInvariant_pairedBinaryBlockZeroMeasure.measure_cylinder_eq_tailVector]
  have htv : pairedBinaryDiagram.toGenBratteliDiagram.tailVector pairedBinaryBlockZeroMeasure n
      (x.prefixPath n).target = pairedBinaryVec n (x.prefixPath n).target :=
    pairedBinaryBlockZeroMeasure_spec.2.2 n (x.prefixPath n).target
  rw [htv]
  dsimp only [pairedBinaryVec]; split_ifs
  · exact pow_le_pow_of_le_one bot_le hc.le (Nat.le_succ n)
  · exact bot_le

/-- `pairedBinaryBlockZeroMeasure` assigns mass `0` to the level-`0` vertex `(1, false)`. -/
theorem pairedBinaryBlockZeroMeasure_vertCylinder_one_false :
    pairedBinaryBlockZeroMeasure
      (pairedBinaryDiagram.toGenBratteliDiagram.vertCylinder 0
        ((1, false) : pairedBinaryDiagram.toGenBratteliDiagram.V)) = 0 := by
  have htv := pairedBinaryBlockZeroMeasure_spec.2.2 0
    ((1, false) : pairedBinaryDiagram.toGenBratteliDiagram.V)
  rw [pairedBinaryDiagram.toGenBratteliDiagram.tailVector_zero
      pairedBinaryBlockZeroMeasure
      ((1, false) : pairedBinaryDiagram.toGenBratteliDiagram.V)] at htv
  exact htv.trans (by simp [pairedBinaryVec])

/-- Counterexample on `pairedBinaryDiagram`: the non-atomic tail-invariant probability measure
`pairedBinaryBlockZeroMeasure` does not equal `markovMeasure P` for any `MarkovMatrixSeq`. -/
theorem not_exists_markovMatrixSeq_pairedBinaryBlockZeroMeasure :
    ¬ ∃ P : MarkovMatrixSeq pairedBinaryDiagram.toGenBratteliDiagram,
      pairedBinaryBlockZeroMeasure = pairedBinaryDiagram.toGenBratteliDiagram.markovMeasure P := by
  rintro ⟨P, hP⟩
  have h0 := pairedBinaryBlockZeroMeasure_vertCylinder_one_false
  have hc : pairedBinaryDiagram.toGenBratteliDiagram.vertCylinder 0
      ((1, false) : pairedBinaryDiagram.toGenBratteliDiagram.V) =
      pairedBinaryDiagram.toGenBratteliDiagram.cylinder
        (GenBratteliDiagram.RootPath.nil _ ((1, false) : ℕ × Bool)) :=
    (pairedBinaryDiagram.toGenBratteliDiagram.cylinder_nil_eq_vertCylinder_zero _).symm
  rw [hP, hc] at h0
  exact (pairedBinaryDiagram.toGenBratteliDiagram.markovMeasure_cylinder_pos P _).ne' h0

namespace GenBratteliDiagram

/-- Sharp characterization of strict Markov realization for tail-invariant measures with finite
level-`0` vertex-cylinder masses: `ν = B.markovMeasure P` for some `P : MarkovMatrixSeq B` iff
`0 < B.tailVector ν n v` for all `n` and `v`. -/
theorem tailInvariant_eq_markovMeasure_iff_of_lt_top (B : GenBratteliDiagram.{u, v})
    {ν : Measure B.PathSpace} (hν : B.IsTailInvariant ν)
    (hfin : ∀ v : B.V, ν (B.vertCylinder 0 v) < ⊤) :
    (∃ P : MarkovMatrixSeq B, ν = B.markovMeasure P) ↔
      ∀ (n : ℕ) (v : B.V), 0 < B.tailVector ν n v := by
  refine ⟨?_, fun hpos ↦ ?_⟩
  · rintro ⟨P, rfl⟩ n v
    exact B.markovMeasure_cylinder_pos P (Classical.choice (B.instNonemptyFinPath n v)).1
  · have htv_fin : ∀ (n : ℕ) (v : B.V), B.tailVector ν n v < ⊤ := fun n v ↦
      ((B.forall_cylinder_lt_top_iff ν).2 hfin) n (Classical.choice (B.instNonemptyFinPath n v)).1
    classical
    let P : MarkovMatrixSeq B :=
      { q := fun v ↦ (B.tailVector ν 0 v).toNNReal
        q_pos := fun v ↦ ENNReal.toNNReal_pos (hpos 0 v).ne' (htv_fin 0 v).ne
        prob := fun n v e ↦
          if B.s n e = v then
            (B.tailVector ν (n + 1) (B.r n e) / B.tailVector ν n v).toNNReal
          else 0
        prob_pos_iff := fun n v e ↦ by
          split_ifs with hs
          · simp only [hs, iff_true]
            exact ENNReal.toNNReal_pos
              (ENNReal.div_pos (hpos (n + 1) (B.r n e)).ne' (htv_fin n v).ne).ne'
              (ENNReal.div_lt_top (htv_fin (n + 1) (B.r n e)).ne (hpos n v).ne').ne
          · simp [hs]
        tsum_prob_eq_one := fun n v ↦ by
          have hterm : ∀ e : B.outEdges n v,
              ((if B.s n e.1 = v then
                (B.tailVector ν (n + 1) (B.r n e.1) / B.tailVector ν n v).toNNReal else 0 : ℝ≥0) :
                ℝ≥0∞) = B.tailVector ν (n + 1) (B.r n e.1) * (B.tailVector ν n v)⁻¹ := fun e ↦ by
            rw [ite_eq_left e.2, ENNReal.coe_toNNReal
              (ENNReal.div_lt_top (htv_fin (n + 1) (B.r n e.1)).ne (hpos n v).ne').ne,
              div_eq_mul_inv]
          simp_rw [hterm]
          rw [ENNReal.tsum_mul_right, hν.tsum_tailVector_outEdges n v,
            ENNReal.mul_inv_cancel (hpos n v).ne' (htv_fin n v).ne] }
    refine ⟨P, B.eq_markovMeasure_of_cylinder P fun n p ↦ ?_⟩
    rw [hν.measure_cylinder_eq_tailVector p]
    induction n with
    | zero =>
      simp only [P, p.target_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        ENNReal.coe_toNNReal (htv_fin 0 p.start).ne]
    | succ m ih =>
      let e := p.edge (Fin.last m)
      have hprod : (∏ k : Fin (m + 1), (P.prob k.1 (B.s k.1 (p.edge k)) (p.edge k) : ℝ≥0∞)) =
          (∏ k : Fin m, (P.prob k.1 (B.s k.1 (p.init.edge k)) (p.init.edge k) : ℝ≥0∞)) *
            (P.prob m (B.s m e) e : ℝ≥0∞) := by rw [Fin.prod_univ_castSucc]; rfl
      rw [hprod, ← mul_assoc, ← p.init_start, ← ih p.init, p.init_target, p.target_succ]
      have hlast : (P.prob m (B.s m e) e : ℝ≥0∞) =
          B.tailVector ν (m + 1) (B.r m e) / B.tailVector ν m (B.s m e) := by
        dsimp only [P]; rw [ite_eq_left rfl, ENNReal.coe_toNNReal
          (ENNReal.div_lt_top (htv_fin (m + 1) (B.r m e)).ne (hpos m (B.s m e)).ne').ne]
      rw [hlast, ENNReal.mul_div_cancel (hpos m (B.s m e)).ne' (htv_fin m (B.s m e)).ne]

/-- Sharp repaired criterion for tail-invariant Borel probability measures: `ν = B.markovMeasure P`
for some strict `P : MarkovMatrixSeq B` if and only if `0 < B.tailVector ν n v` for all `n, v`. -/
theorem tailInvariant_eq_markovMeasure_iff (B : GenBratteliDiagram.{u, v})
    {ν : Measure B.PathSpace} [IsProbabilityMeasure ν] (hν : B.IsTailInvariant ν) :
    (∃ P : MarkovMatrixSeq B, ν = B.markovMeasure P) ↔
      ∀ (n : ℕ) (v : B.V), 0 < B.tailVector ν n v :=
  B.tailInvariant_eq_markovMeasure_iff_of_lt_top hν fun _ ↦ measure_lt_top ν _

/-- Unconditional relaxed Markov realization for any tail-invariant Borel measure with finite
level-`0` vertex-cylinder masses. -/
theorem exists_relaxedMarkovMeasure_of_isTailInvariant_of_lt_top (B : GenBratteliDiagram.{u, v})
    {ν : Measure B.PathSpace} (hν : B.IsTailInvariant ν)
    (hfin : ∀ v : B.V, ν (B.vertCylinder 0 v) < ⊤) :
    ∃ P : RelaxedMarkovMatrixSeq B, ν = B.relaxedMarkovMeasure P := by
  have htv_fin : ∀ (n : ℕ) (v : B.V), B.tailVector ν n v < ⊤ := fun n v ↦
    ((B.forall_cylinder_lt_top_iff ν).2 hfin) n (Classical.choice (B.instNonemptyFinPath n v)).1
  have hprob_lt : ∀ (n : ℕ) (w : B.V) (e : B.E n),
      tailVecProb B (B.tailVector ν) n w e < ⊤ := tailVecProb_lt_top B htv_fin
  let P : RelaxedMarkovMatrixSeq B :=
    { q := fun v ↦ (B.tailVector ν 0 v).toNNReal
      prob := fun n w e ↦ (tailVecProb B (B.tailVector ν) n w e).toNNReal
      prob_eq_zero_of_ne := fun n w e hne ↦ by
        rw [tailVecProb_zero_of_ne B (B.tailVector ν) n w e hne, ENNReal.toNNReal_zero]
      tsum_prob_eq_one := fun n w ↦ by
        have hcoe : ∀ e : B.outEdges n w,
            ((tailVecProb B (B.tailVector ν) n w e.1).toNNReal : ℝ≥0∞) =
              tailVecProb B (B.tailVector ν) n w e.1 := fun e ↦
          ENNReal.coe_toNNReal (hprob_lt n w e.1).ne
        simp_rw [hcoe]
        exact tailVecProb_tsum_eq_one B htv_fin hν.tsum_tailVector_outEdges n w }
  refine ⟨P, B.eq_relaxedMarkovMeasure_of_cylinder P fun n p ↦ ?_⟩
  have h1 : (P.q p.start : ℝ≥0∞) = B.tailVector ν 0 p.start :=
    ENNReal.coe_toNNReal (htv_fin 0 p.start).ne
  have h2 : ∀ k : Fin n, (P.prob k.1 (B.s k.1 (p.edge k)) (p.edge k) : ℝ≥0∞) =
      tailVecProb B (B.tailVector ν) k.1 (B.s k.1 (p.edge k)) (p.edge k) := fun k ↦
    ENNReal.coe_toNNReal (hprob_lt k.1 _ _).ne
  simp_rw [h1, h2]
  have hmc := measureOfTailVector_cylinder B htv_fin hν.tsum_tailVector_outEdges p
  rw [measureOfTailVector_def, mkPathMeasure_cylinder B (B.tailVector ν 0)
    (tailVecProb B (B.tailVector ν)) (tailVecProb_zero_of_ne B _)
    (tailVecProb_tsum_eq_one B htv_fin hν.tsum_tailVector_outEdges) p] at hmc
  rw [hmc, hν.measure_cylinder_eq_tailVector p]

/-- Every tail-invariant Borel probability measure on any generalized Bratteli diagram is
unconditionally realized as `B.relaxedMarkovMeasure P` for some `P : RelaxedMarkovMatrixSeq B`. -/
theorem exists_relaxedMarkovMeasure_of_isTailInvariant (B : GenBratteliDiagram.{u, v})
    {ν : Measure B.PathSpace} [IsProbabilityMeasure ν] (hν : B.IsTailInvariant ν) :
    ∃ P : RelaxedMarkovMatrixSeq B, ν = B.relaxedMarkovMeasure P :=
  B.exists_relaxedMarkovMeasure_of_isTailInvariant_of_lt_top hν fun _ ↦ measure_lt_top ν _

end GenBratteliDiagram
end MarkovRealization

/-! ### 5. Stationary Perron–Frobenius Tail-Invariant Measures and Infinite Witnesses -/

namespace StationaryGenBratteli
section PerronFrobenius
variable (B : StationaryGenBratteli.{u, v})

/-- Equivalence between outgoing-edge eigenrelation and transposed-incidence eigenrelation
`A t = λ t` on a stationary generalized Bratteli diagram. -/
theorem tsum_outEdges_eq_lam_mul_iff (t : B.V → ℝ≥0) (lam : ℝ≥0) :
    (∀ w : B.V, ∑' e : B.toGenBratteliDiagram.outEdges 0 w, (t (B.r e.1) : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) ↔
      ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
        (lam : ℝ≥0∞) * (t w : ℝ≥0∞) :=
  forall_congr' fun w ↦ by
    simpa [B.toGenBratteliDiagram_r 0] using
      congrArg (· = (lam : ℝ≥0∞) * (t w : ℝ≥0∞))
        (B.toGenBratteliDiagram.tsum_outEdges_eq_tsum_incidence 0 w fun v ↦ (t v : ℝ≥0∞))

/-- Level-`n` Perron–Frobenius tail vector `t_v / λ^n` associated with a right eigenvector `t`
for eigenvalue `λ > 0`. -/
noncomputable def perronVec (t : B.V → ℝ≥0) (lam : ℝ≥0) (n : ℕ) (v : B.V) : ℝ≥0∞ :=
  (t v : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n

lemma perronVec_lt_top (t : B.V → ℝ≥0) {lam : ℝ≥0} (hlam : 0 < lam) (n : ℕ) (v : B.V) :
    perronVec B t lam n v < ⊤ :=
  ENNReal.div_lt_top ENNReal.coe_ne_top (pow_ne_zero n (ENNReal.coe_pos.2 hlam).ne')

lemma perronVec_inv (t : B.V → ℝ≥0) {lam : ℝ≥0} (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) (n : ℕ) (w : B.V) :
    ∑' v : B.V, (B.toGenBratteliDiagram.incidence n v w : ℝ≥0∞) * perronVec B t lam (n + 1) v =
      perronVec B t lam n w := by
  have hinc : ∀ v : B.V, B.toGenBratteliDiagram.incidence n v w =
      B.toGenBratteliDiagram.incidence 0 v w := fun _ ↦ rfl
  have hterm : ∀ v : B.V,
      (B.toGenBratteliDiagram.incidence n v w : ℝ≥0∞) * perronVec B t lam (n + 1) v =
        ((B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞)) *
          ((lam : ℝ≥0∞) ^ (n + 1))⁻¹ := fun v ↦ by
    rw [hinc v, perronVec, div_eq_mul_inv, mul_assoc]
  simp_rw [hterm]
  rw [ENNReal.tsum_mul_right, ht w, pow_succ',
    ENNReal.mul_inv (Or.inl (ENNReal.coe_pos.2 hlam).ne') (Or.inl ENNReal.coe_ne_top)]
  have hc : (lam : ℝ≥0∞) * (t w : ℝ≥0∞) * ((lam : ℝ≥0∞)⁻¹ * ((lam : ℝ≥0∞) ^ n)⁻¹) =
      ((lam : ℝ≥0∞) * (lam : ℝ≥0∞)⁻¹) * ((t w : ℝ≥0∞) * ((lam : ℝ≥0∞) ^ n)⁻¹) := by ring
  rw [hc, ENNReal.mul_inv_cancel (ENNReal.coe_pos.2 hlam).ne' ENNReal.coe_ne_top, one_mul,
    ← div_eq_mul_inv, perronVec]

/-- Stationary Perron–Frobenius tail-invariant Borel measure on `B.toGenBratteliDiagram.PathSpace`
associated with a right eigenvector `t` of `A = F^T` for eigenvalue `lam > 0`. -/
noncomputable def perronMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) : Measure B.toGenBratteliDiagram.PathSpace :=
  (B.toGenBratteliDiagram.existsUnique_tailInvariant_measure (perronVec B t lam)
    (perronVec_lt_top B t hlam) (perronVec_inv B t hlam ht)).choose

private lemma perronMeasure_spec (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    B.toGenBratteliDiagram.IsTailInvariant (B.perronMeasure t lam hlam ht) ∧
      (∀ (n : ℕ) (v : B.toGenBratteliDiagram.V),
        B.toGenBratteliDiagram.tailVector (B.perronMeasure t lam hlam ht) n v =
          (t v : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n) ∧
      SigmaFinite (B.perronMeasure t lam hlam ht) ∧
      B.perronMeasure t lam hlam ht univ = ∑' v : B.V, (t v : ℝ≥0∞) := by
  have h := (B.toGenBratteliDiagram.existsUnique_tailInvariant_measure (perronVec B t lam)
    (perronVec_lt_top B t hlam) (perronVec_inv B t hlam ht)).choose_spec.1
  refine ⟨h.1, fun n v ↦ ?_, h.2.2.1, h.2.2.2.trans ?_⟩
  · exact h.2.1 n v
  · exact tsum_congr fun v ↦ by simp [perronVec]

/-- `B.perronMeasure t lam hlam ht` is tail-invariant. -/
theorem isTailInvariant_perronMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    B.toGenBratteliDiagram.IsTailInvariant (B.perronMeasure t lam hlam ht) :=
  (B.perronMeasure_spec t lam hlam ht).1

/-- `B.perronMeasure t lam hlam ht` is `σ`-finite. -/
instance instSigmaFinitePerronMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    SigmaFinite (B.perronMeasure t lam hlam ht) :=
  (B.perronMeasure_spec t lam hlam ht).2.2.1

/-- Level-`n` tail vector of `B.perronMeasure`: `μ^{(n)}_v = t_v / λ^n`. -/
@[simp, grind =]
theorem perronMeasure_tailVector (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) (n : ℕ) (v : B.toGenBratteliDiagram.V) :
    B.toGenBratteliDiagram.tailVector (B.perronMeasure t lam hlam ht) n v =
      (t v : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n :=
  (B.perronMeasure_spec t lam hlam ht).2.1 n v

/-- Cylinder formula for `B.perronMeasure`: `μ([p]) = t_{r(p)} / λ^n`. -/
@[simp, grind =]
theorem perronMeasure_cylinder (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) {n : ℕ} (p : B.toGenBratteliDiagram.RootPath n) :
    B.perronMeasure t lam hlam ht (B.toGenBratteliDiagram.cylinder p) =
      (t p.target : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n := by
  rw [(B.isTailInvariant_perronMeasure t lam hlam ht).measure_cylinder_eq_tailVector p,
    B.perronMeasure_tailVector]

/-- Level-`0` vertex-cylinder formula: `μ(X_w^{(0)}) = t_w`. -/
@[simp, grind =]
theorem perronMeasure_vertCylinder_zero (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) (w : B.toGenBratteliDiagram.V) :
    B.perronMeasure t lam hlam ht (B.toGenBratteliDiagram.vertCylinder 0 w) = t w := by
  rw [← B.toGenBratteliDiagram.tailVector_zero, B.perronMeasure_tailVector]; simp

/-- Level-`n` vertex-cylinder formula: `μ(X_v^{(n)}) = H_v^{(n)} t_v / λ^n`. -/
theorem perronMeasure_vertCylinder (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) (n : ℕ) (v : B.toGenBratteliDiagram.V) :
    B.perronMeasure t lam hlam ht (B.toGenBratteliDiagram.vertCylinder n v) =
      (B.toGenBratteliDiagram.dim n v : ℝ≥0∞) * (t v : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n := by
  rw [(B.isTailInvariant_perronMeasure t lam hlam ht).measure_vertCylinder,
    B.perronMeasure_tailVector, mul_div_assoc]

/-- Uniqueness of `B.perronMeasure` from its cylinder values `t_{r(p)} / λ^n`. -/
theorem eq_perronMeasure_of_cylinder (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) {μ : Measure B.toGenBratteliDiagram.PathSpace}
    (hcyl : ∀ (n : ℕ) (p : B.toGenBratteliDiagram.RootPath n),
      μ (B.toGenBratteliDiagram.cylinder p) = (t p.target : ℝ≥0∞) / (lam : ℝ≥0∞) ^ n) :
    μ = B.perronMeasure t lam hlam ht :=
  (B.toGenBratteliDiagram.measure_ext_of_cylinder
    (fun w ↦ by rw [B.perronMeasure_vertCylinder_zero]; exact ENNReal.coe_lt_top) fun n p ↦
    (B.perronMeasure_cylinder t lam hlam ht p).trans (hcyl n p).symm).symm

/-- Total mass of `B.perronMeasure`: `μ(X_B) = ∑' v, t_v`. -/
theorem perronMeasure_univ (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    B.perronMeasure t lam hlam ht univ = ∑' v : B.V, (t v : ℝ≥0∞) :=
  (B.perronMeasure_spec t lam hlam ht).2.2.2

/-- `B.perronMeasure` is finite if and only if the right eigenvector `t` is summable. -/
theorem isFiniteMeasure_perronMeasure_iff (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    IsFiniteMeasure (B.perronMeasure t lam hlam ht) ↔ Summable (fun v : B.V ↦ (t v : ℝ)) := by
  rw [isFiniteMeasure_iff, B.perronMeasure_univ, lt_top_iff_ne_top,
    ENNReal.tsum_coe_ne_top_iff_summable, NNReal.summable_coe]

/-- `B.perronMeasure` is a probability measure if and only if `∑' v, t_v = 1`. -/
theorem isProbabilityMeasure_perronMeasure_iff (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    IsProbabilityMeasure (B.perronMeasure t lam hlam ht) ↔ ∑' v : B.V, (t v : ℝ≥0∞) = 1 := by
  rw [isProbabilityMeasure_iff, B.perronMeasure_univ]

/-- Stationary Markov matrix associated with a strictly positive Perron eigenvector `t > 0`, with
entries `p_{w, e} = t_{r(e)} / (λ t_w)` for `s(e) = w`. -/
noncomputable def perronMarkovMatrix (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht_pos : ∀ v : B.V, 0 < t v)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) : StationaryMarkovMatrix B where
  q := t
  q_pos := ht_pos
  prob w e := by classical exact if B.s e = w then t (B.r e) / (lam * t w) else 0
  prob_pos_iff w e := by
    classical split_ifs with hs
    · simp [hs, div_pos (ht_pos (B.r e)) (mul_pos hlam (ht_pos w))]
    · simp [hs]
  tsum_prob_eq_one w := by
    classical
    have hout := (B.tsum_outEdges_eq_lam_mul_iff t lam).2 ht w
    have hden_ne : ((lam : ℝ≥0∞) * (t w : ℝ≥0∞)) ≠ 0 :=
      (ENNReal.mul_pos (ENNReal.coe_pos.2 hlam).ne' (ENNReal.coe_pos.2 (ht_pos w)).ne').ne'
    have hden_top : ((lam : ℝ≥0∞) * (t w : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top
    have hterm : ∀ e : B.toGenBratteliDiagram.outEdges 0 w,
        ((if B.s e.1 = w then t (B.r e.1) / (lam * t w) else 0 : ℝ≥0) : ℝ≥0∞) =
          (t (B.r e.1) : ℝ≥0∞) * ((lam : ℝ≥0∞) * (t w : ℝ≥0∞))⁻¹ := fun e ↦ by
      have hs : B.s e.1 = w := e.2
      rw [ite_eq_left hs, ENNReal.coe_div (mul_pos hlam (ht_pos w)).ne', ENNReal.coe_mul,
        div_eq_mul_inv]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, hout, ENNReal.mul_inv_cancel hden_ne hden_top]

/-- When `t` is strictly positive everywhere, `B.perronMeasure` coincides with the stationary
Markov measure `B.stationaryMarkovMeasure (B.perronMarkovMatrix ...)`. -/
theorem perronMeasure_eq_stationaryMarkovMeasure (t : B.V → ℝ≥0) (lam : ℝ≥0) (hlam : 0 < lam)
    (ht_pos : ∀ v : B.V, 0 < t v)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞)) :
    B.perronMeasure t lam hlam ht =
      B.stationaryMarkovMeasure (B.perronMarkovMatrix t lam hlam ht_pos ht) := by
  symm
  refine B.eq_perronMeasure_of_cylinder t lam hlam ht fun n p ↦ ?_
  rw [B.stationaryMarkovMeasure_cylinder]
  induction n with
  | zero => simp [perronMarkovMatrix]
  | succ m ih =>
    let e := p.edge (Fin.last m)
    have hprod : (∏ k : Fin (m + 1),
        ((B.perronMarkovMatrix t lam hlam ht_pos ht).prob (B.s (p.edge k)) (p.edge k) : ℝ≥0∞)) =
        (∏ k : Fin m, ((B.perronMarkovMatrix t lam hlam ht_pos ht).prob
          (B.s (p.init.edge k)) (p.init.edge k) : ℝ≥0∞)) *
          ((B.perronMarkovMatrix t lam hlam ht_pos ht).prob (B.s e) e : ℝ≥0∞) := by
      rw [Fin.prod_univ_castSucc]; rfl
    have hp_init := ih p.init
    rw [hprod, ← mul_assoc, ← p.init_start, hp_init, p.init_target, p.target_succ]
    have hlast : ((B.perronMarkovMatrix t lam hlam ht_pos ht).prob (B.s e) e : ℝ≥0∞) =
        (t (B.r e) : ℝ≥0∞) / ((lam : ℝ≥0∞) * (t (B.s e) : ℝ≥0∞)) := by
      classical
      dsimp only [perronMarkovMatrix]
      rw [ite_eq_left rfl, ENNReal.coe_div (mul_pos hlam (ht_pos (B.s e))).ne', ENNReal.coe_mul]
    have hts_ne : (t (B.s e) : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 (ht_pos (B.s e))).ne'
    have hlam_ne : (lam : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.2 hlam).ne'
    have hmul : (t (B.s e) : ℝ≥0∞) / (lam : ℝ≥0∞) ^ m *
        ((t (B.r e) : ℝ≥0∞) / ((lam : ℝ≥0∞) * (t (B.s e) : ℝ≥0∞))) =
        ((t (B.s e) : ℝ≥0∞) * (t (B.s e) : ℝ≥0∞)⁻¹) *
          ((t (B.r e) : ℝ≥0∞) * (((lam : ℝ≥0∞) ^ m)⁻¹ * (lam : ℝ≥0∞)⁻¹)) := by
      rw [div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl hlam_ne) (Or.inl ENNReal.coe_ne_top)]
      ring
    have hpow : (t (B.r e) : ℝ≥0∞) / (lam : ℝ≥0∞) ^ (m + 1) =
        (t (B.r e) : ℝ≥0∞) * (((lam : ℝ≥0∞) ^ m)⁻¹ * (lam : ℝ≥0∞)⁻¹) := by
      rw [div_eq_mul_inv, pow_succ,
        ENNReal.mul_inv (Or.inl (pow_ne_zero m hlam_ne)) (Or.inl ENNReal.coe_ne_top)]
    have hsr : B.r e = B.toGenBratteliDiagram.r m (p.edge (Fin.last m)) := rfl
    have hss : B.s e = B.toGenBratteliDiagram.s m (p.edge (Fin.last m)) := rfl
    rw [hlast, ← hss, hmul, ENNReal.mul_inv_cancel hts_ne ENNReal.coe_ne_top, one_mul, ← hpow, hsr]

/-- Non-atomicity of `B.perronMeasure` whenever `1 < lam` and the eigenvector `t` is bounded. -/
theorem nullSingletonClass_perronMeasure_of_one_lt_of_bdd (t : B.V → ℝ≥0) (lam : ℝ≥0)
    (hlam : 0 < lam)
    (ht : ∀ w : B.V, ∑' v : B.V, (B.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * (t v : ℝ≥0∞) =
      (lam : ℝ≥0∞) * (t w : ℝ≥0∞))
    (h1 : 1 < lam) (hbdd : ∃ M : ℝ≥0, ∀ v : B.V, t v ≤ M) :
    NullSingletonClass (B.perronMeasure t lam hlam ht) := by
  obtain ⟨M, hM⟩ := hbdd
  refine B.toGenBratteliDiagram.nullSingletonClass_of_tendsto_cylinder fun x ↦ ?_
  have hinv_lt : (lam : ℝ≥0∞)⁻¹ < 1 := by
    rw [ENNReal.inv_lt_one]; exact ENNReal.one_lt_coe_iff.2 h1
  have htend0 : Tendsto (fun n : ℕ ↦ (M : ℝ≥0∞) * ((lam : ℝ≥0∞)⁻¹) ^ n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hinv_lt) (Or.inr ENNReal.coe_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend0
    (fun _ ↦ bot_le) fun n ↦ ?_
  rw [B.perronMeasure_cylinder, div_eq_mul_inv, ← ENNReal.inv_pow]
  exact mul_le_mul_left (ENNReal.coe_le_coe.2 (hM _)) _

end PerronFrobenius
end StationaryGenBratteli

/-! ### Concrete Infinite Stationary Perron–Frobenius Witnesses -/

section PerronWitnesses

private def biasedWalkOutEquiv (w : ℕ) :
    biasedWalkDiagram.toGenBratteliDiagram.outEdges 0 w ≃ Bool where
  toFun e := e.1.outTag
  invFun b := match w, b with
    | 0, false => ⟨.loopZero, rfl⟩
    | 0, true => ⟨.up 0, rfl⟩
    | m + 1, false => ⟨.down m, rfl⟩
    | m + 1, true => ⟨.up (m + 1), rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    change WalkEdge.src e = w at he
    cases e with
    | up m => subst he; cases m <;> rfl
    | down m => subst he; rfl
    | loopZero => subst he; rfl
  right_inv b := by cases w <;> cases b <;> rfl

lemma biasedWalk_eigen :
    ∀ w : biasedWalkDiagram.V,
      ∑' v : biasedWalkDiagram.V,
        (biasedWalkDiagram.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) =
          ((2 : ℝ≥0) : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) := by
  rw [← biasedWalkDiagram.tsum_outEdges_eq_lam_mul_iff (fun _ ↦ 1) 2]
  intro w
  rw [← Equiv.tsum_eq (biasedWalkOutEquiv w).symm, tsum_fintype, Fintype.sum_bool]
  norm_num

/-- Infinite `σ`-finite stationary Perron–Frobenius measure on `biasedWalkDiagram` for the
constant eigenvector `t ≡ 1` and eigenvalue `λ = 2`. -/
noncomputable def biasedWalkPerronMeasure :
    Measure biasedWalkDiagram.toGenBratteliDiagram.PathSpace :=
  biasedWalkDiagram.perronMeasure (fun _ ↦ 1) 2 zero_lt_two biasedWalk_eigen

/-- `biasedWalkPerronMeasure` is tail-invariant. -/
theorem isTailInvariant_biasedWalkPerronMeasure :
    biasedWalkDiagram.toGenBratteliDiagram.IsTailInvariant biasedWalkPerronMeasure :=
  biasedWalkDiagram.isTailInvariant_perronMeasure _ _ _ _

/-- `biasedWalkPerronMeasure` is `σ`-finite. -/
instance instSigmaFiniteBiasedWalkPerronMeasure : SigmaFinite biasedWalkPerronMeasure :=
  biasedWalkDiagram.instSigmaFinitePerronMeasure _ _ _ _

/-- `biasedWalkPerronMeasure` is non-atomic. -/
instance instNullSingletonClassBiasedWalkPerronMeasure :
    NullSingletonClass biasedWalkPerronMeasure :=
  biasedWalkDiagram.nullSingletonClass_perronMeasure_of_one_lt_of_bdd _ _ _ _ one_lt_two
    ⟨1, fun _ ↦ le_rfl⟩

/-- `biasedWalkPerronMeasure` is an infinite (`¬ IsFiniteMeasure`) measure on an infinite vertex
diagram. -/
theorem not_isFiniteMeasure_biasedWalkPerronMeasure :
    ¬ IsFiniteMeasure biasedWalkPerronMeasure := by
  rw [biasedWalkPerronMeasure, biasedWalkDiagram.isFiniteMeasure_perronMeasure_iff]
  intro hsum
  exact one_ne_zero
    (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hsum.tendsto_atTop_zero)

/-- Edge type for `summableWalkDiagram` on `ℕ`: vertices `0` and `1` connect to `{0, 1, 2}`, and
each vertex `m + 2` connects to `m + 1` and `m + 3`. -/
inductive SummableWalkEdge : Type
  /-- Edge from `0` (`false`) or `1` (`true`) to `j ∈ {0, 1, 2}`. -/
  | low (b : Bool) (j : Fin 3)
  /-- Downward edge `(m + 2) → (m + 1)`. -/
  | stepDown (m : ℕ)
  /-- Upward edge `(m + 2) → (m + 3)`. -/
  | stepUp (m : ℕ)
  deriving DecidableEq

/-- Source vertex of a `SummableWalkEdge`. -/
def SummableWalkEdge.src : SummableWalkEdge → ℕ
  | .low false _ => 0
  | .low true _ => 1
  | .stepDown m => m + 2
  | .stepUp m => m + 2

/-- Range vertex of a `SummableWalkEdge`. -/
def SummableWalkEdge.tgt : SummableWalkEdge → ℕ
  | .low _ j => j.1
  | .stepDown m => m + 1
  | .stepUp m => m + 3

instance instCountableSummableWalkEdge : Countable SummableWalkEdge :=
  Function.Injective.countable (β := (Bool × Fin 3) ⊕ (ℕ ⊕ ℕ))
    (f := fun
      | .low b j => .inl (b, j)
      | .stepDown m => .inr (.inl m)
      | .stepUp m => .inr (.inr m))
    fun e₁ e₂ h ↦ by cases e₁ <;> cases e₂ <;> simp_all

/-- Compact incoming-edge discriminator proving finiteness of incoming edges. -/
def SummableWalkEdge.inCode : SummableWalkEdge → (Bool × Fin 3) ⊕ Bool
  | .low b j => .inl (b, j)
  | .stepDown _ => .inr false
  | .stepUp _ => .inr true

theorem SummableWalkEdge.inj_tgt {v : ℕ} {e₁ e₂ : SummableWalkEdge}
    (h₁ : e₁.tgt = v) (h₂ : e₂.tgt = v) (hc : e₁.inCode = e₂.inCode) : e₁ = e₂ := by
  cases e₁ <;> cases e₂ <;> dsimp only [SummableWalkEdge.tgt, SummableWalkEdge.inCode] at h₁ h₂ hc
  all_goals first
    | cases hc; rfl
    | exact congrArg SummableWalkEdge.stepDown (by omega)
    | exact congrArg SummableWalkEdge.stepUp (by omega)
    | cases hc

/-- Infinite stationary irreducible aperiodic 0-1 generalized Bratteli diagram on `ℕ` admitting a
summable Perron–Frobenius probability eigenvector with eigenvalue `5 / 2`. -/
def summableWalkDiagram : StationaryGenBratteli where
  V := ℕ
  E := SummableWalkEdge
  countable_V := inferInstance
  nonempty_V := inferInstance
  countable_E := inferInstance
  s := SummableWalkEdge.src
  r := SummableWalkEdge.tgt
  finite_inEdges _ := Finite.of_injective (fun e ↦ e.1.inCode) fun ⟨_, h₁⟩ ⟨_, h₂⟩ hc ↦
    Subtype.ext (SummableWalkEdge.inj_tgt h₁ h₂ hc)
  surjective_s
    | 0 => ⟨.low false 0, rfl⟩
    | 1 => ⟨.low true 0, rfl⟩
    | m + 2 => ⟨.stepDown m, rfl⟩
  surjective_r
    | 0 => ⟨.low false 0, rfl⟩
    | 1 => ⟨.low false 1, rfl⟩
    | 2 => ⟨.low false 2, rfl⟩
    | m + 3 => ⟨.stepUp m, rfl⟩

instance instInfiniteSummableWalkDiagramV : Infinite summableWalkDiagram.V :=
  inferInstanceAs (Infinite ℕ)

/-- `summableWalkDiagram` is a 0-1 diagram. -/
theorem summableWalkDiagram_isZeroOne : summableWalkDiagram.toGenBratteliDiagram.IsZeroOne := by
  rw [GenBratteliDiagram.isZeroOne_iff_injective]; intro _ e₁ e₂ h
  obtain ⟨hs, hr⟩ := Prod.mk.inj h
  change SummableWalkEdge.src e₁ = SummableWalkEdge.src e₂ at hs
  change SummableWalkEdge.tgt e₁ = SummableWalkEdge.tgt e₂ at hr
  cases e₁ with
  | low b₁ j₁ =>
    cases e₂ with
    | low b₂ j₂ =>
      cases b₁ <;> cases b₂ <;> dsimp only [SummableWalkEdge.src, SummableWalkEdge.tgt] at hs hr
      all_goals first | exact absurd hs (by omega) | exact congrArg _ (Fin.ext hr)
    | stepDown _ => cases b₁ <;> dsimp only [SummableWalkEdge.src] at hs <;> omega
    | stepUp _ => cases b₁ <;> dsimp only [SummableWalkEdge.src] at hs <;> omega
  | stepDown m₁ =>
    cases e₂ with
    | low b₂ _ => cases b₂ <;> dsimp only [SummableWalkEdge.src] at hs <;> omega
    | stepDown m₂ => dsimp only [SummableWalkEdge.src] at hs; exact congrArg _ (by omega)
    | stepUp m₂ => dsimp only [SummableWalkEdge.src, SummableWalkEdge.tgt] at hs hr; omega
  | stepUp m₁ =>
    cases e₂ with
    | low b₂ _ => cases b₂ <;> dsimp only [SummableWalkEdge.src] at hs <;> omega
    | stepDown m₂ => dsimp only [SummableWalkEdge.src, SummableWalkEdge.tgt] at hs hr; omega
    | stepUp m₂ => dsimp only [SummableWalkEdge.src] at hs; exact congrArg _ (by omega)

private def summableOutZeroFun (n : ℕ)
    (e : summableWalkDiagram.toGenBratteliDiagram.outEdges n (0 : ℕ)) : Fin 3 :=
  match he : e.1 with
  | .low false j => j
  | .low true _ => False.elim (by have h := e.2; cases he ▸ h)
  | .stepDown _ => False.elim (by have h := e.2; cases he ▸ h)
  | .stepUp _ => False.elim (by have h := e.2; cases he ▸ h)

private def summableOutZeroEquiv (n : ℕ) :
    summableWalkDiagram.toGenBratteliDiagram.outEdges n (0 : ℕ) ≃ Fin 3 where
  toFun := summableOutZeroFun n
  invFun j := ⟨SummableWalkEdge.low false j, rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ by
    change SummableWalkEdge.src e = 0 at he
    cases e with
    | low b j =>
      cases b
      · rfl
      · cases he
    | stepDown _ => cases he
    | stepUp _ => cases he
  right_inv _ := rfl

private def summableOutOneFun (n : ℕ)
    (e : summableWalkDiagram.toGenBratteliDiagram.outEdges n (1 : ℕ)) : Fin 3 :=
  match he : e.1 with
  | .low true j => j
  | .low false _ => False.elim (by have h := e.2; cases he ▸ h)
  | .stepDown _ => False.elim (by have h := e.2; cases he ▸ h)
  | .stepUp _ => False.elim (by have h := e.2; cases he ▸ h)

private def summableOutOneEquiv (n : ℕ) :
    summableWalkDiagram.toGenBratteliDiagram.outEdges n (1 : ℕ) ≃ Fin 3 where
  toFun := summableOutOneFun n
  invFun j := ⟨SummableWalkEdge.low true j, rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ by
    change SummableWalkEdge.src e = 1 at he
    cases e with
    | low b j =>
      cases b
      · cases he
      · rfl
    | stepDown _ => cases he
    | stepUp _ => cases he
  right_inv _ := rfl

private def summableOutHighEquiv (n m : ℕ) :
    summableWalkDiagram.toGenBratteliDiagram.outEdges n (m + 2 : ℕ) ≃ Bool where
  toFun e := by
    have hsrc : SummableWalkEdge.src e.1 = m + 2 := e.2
    cases he : e.1 with
    | low b _ => cases b <;> simp [he, SummableWalkEdge.src] at hsrc
    | stepDown _ => exact false
    | stepUp _ => exact true
  invFun b := if b then ⟨SummableWalkEdge.stepUp m, rfl⟩ else ⟨SummableWalkEdge.stepDown m, rfl⟩
  left_inv := fun ⟨e, he⟩ ↦ by
    change SummableWalkEdge.src e = m + 2 at he
    cases e with
    | low b _ => cases b <;> cases he
    | stepDown k =>
      dsimp only [SummableWalkEdge.src] at he
      exact Subtype.ext (congrArg SummableWalkEdge.stepDown (by omega))
    | stepUp k =>
      dsimp only [SummableWalkEdge.src] at he
      exact Subtype.ext (congrArg SummableWalkEdge.stepUp (by omega))
  right_inv b := by cases b <;> rfl

/-- `summableWalkDiagram` has locally compact path space. -/
theorem locallyCompactSpace_summableWalkDiagram :
    LocallyCompactSpace summableWalkDiagram.toGenBratteliDiagram.PathSpace :=
  GenBratteliDiagram.locallyCompactSpace_of_finite_outEdges _ fun n w ↦ by
    let w' : ℕ := w
    change Finite (summableWalkDiagram.toGenBratteliDiagram.outEdges n w')
    match w' with
    | 0 => exact Finite.of_equiv (Fin 3) (summableOutZeroEquiv n).symm
    | 1 => exact Finite.of_equiv (Fin 3) (summableOutOneEquiv n).symm
    | m + 2 => exact Finite.of_equiv Bool (summableOutHighEquiv n m).symm

/-- `summableWalkDiagram` is aperiodic. -/
theorem summableWalkDiagram_isAperiodic :
    summableWalkDiagram.toGenBratteliDiagram.IsAperiodic :=
  GenBratteliDiagram.isAperiodic_of_forall_nontrivial_inEdges _ fun n v ↦ by
    let v' : ℕ := v
    change Nontrivial (summableWalkDiagram.toGenBratteliDiagram.inEdges n v')
    match v' with
    | 0 =>
      exact ⟨⟨⟨SummableWalkEdge.low false 0, rfl⟩, ⟨SummableWalkEdge.low true 0, rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩
    | 1 =>
      exact ⟨⟨⟨SummableWalkEdge.low false 1, rfl⟩, ⟨SummableWalkEdge.low true 1, rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩
    | 2 =>
      exact ⟨⟨⟨SummableWalkEdge.low false 2, rfl⟩, ⟨SummableWalkEdge.low true 2, rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩
    | m + 3 =>
      exact ⟨⟨⟨SummableWalkEdge.stepUp m, rfl⟩, ⟨SummableWalkEdge.stepDown (m + 2), rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩

/-- Every point of `summableWalkDiagram`'s path space is non-isolated. -/
theorem neBot_nhdsWithin_compl_summableWalkDiagram
    (x : summableWalkDiagram.toGenBratteliDiagram.PathSpace) : (𝓝[≠] x).NeBot :=
  GenBratteliDiagram.neBot_nhdsWithin_compl_of_forall_nontrivial_outEdges _ (fun n w ↦ by
    let w' : ℕ := w
    change Nontrivial (summableWalkDiagram.toGenBratteliDiagram.outEdges n w')
    match w' with
    | 0 =>
      exact ⟨⟨⟨SummableWalkEdge.low false 0, rfl⟩, ⟨SummableWalkEdge.low false 1, rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩
    | 1 =>
      exact ⟨⟨⟨SummableWalkEdge.low true 0, rfl⟩, ⟨SummableWalkEdge.low true 1, rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩
    | m + 2 =>
      exact ⟨⟨⟨SummableWalkEdge.stepDown m, rfl⟩, ⟨SummableWalkEdge.stepUp m, rfl⟩,
        fun h ↦ by cases congrArg Subtype.val h⟩⟩) x

private lemma summableWalk_reaches_zero :
    ∀ w : ℕ, ∃ k : ℕ, 0 < k ∧
      summableWalkDiagram.toGenBratteliDiagram.Reaches 0 k (w : ℕ) (0 : ℕ)
  | 0 => ⟨1, Nat.zero_lt_one,
      (GenBratteliDiagram.Reaches.refl (B := summableWalkDiagram.toGenBratteliDiagram) (0 : ℕ)).step
        (SummableWalkEdge.low false 0) rfl⟩
  | 1 => ⟨1, Nat.zero_lt_one,
      (GenBratteliDiagram.Reaches.refl (B := summableWalkDiagram.toGenBratteliDiagram) (1 : ℕ)).step
        (SummableWalkEdge.low true 0) rfl⟩
  | m + 2 => by
    obtain ⟨k, _, hr⟩ := summableWalk_reaches_zero (m + 1)
    have hstep : summableWalkDiagram.toGenBratteliDiagram.Reaches 0 1 (m + 2 : ℕ) (m + 1 : ℕ) :=
      (GenBratteliDiagram.Reaches.refl
        (B := summableWalkDiagram.toGenBratteliDiagram) (m + 2 : ℕ)).step
        (SummableWalkEdge.stepDown m) rfl
    have hshift : ∀ {a b : ℕ} {u v : summableWalkDiagram.toGenBratteliDiagram.V},
        summableWalkDiagram.toGenBratteliDiagram.Reaches a b u v →
          summableWalkDiagram.toGenBratteliDiagram.Reaches (1 + a) (1 + b) u v := fun h ↦ by
      induction h with
      | refl => exact .refl _
      | step _ e he ih => exact ih.step e he
    exact ⟨1 + k, by omega, hstep.trans (hshift hr)⟩

private lemma summableWalk_reaches_from_zero (n : ℕ) :
    ∀ v : ℕ, summableWalkDiagram.toGenBratteliDiagram.Reaches n (n + v) (0 : ℕ) (v : ℕ)
  | 0 => GenBratteliDiagram.Reaches.refl (B := summableWalkDiagram.toGenBratteliDiagram) (0 : ℕ)
  | 1 => (GenBratteliDiagram.Reaches.refl
      (B := summableWalkDiagram.toGenBratteliDiagram) (0 : ℕ)).step
        (SummableWalkEdge.low false 1) rfl
  | 2 => ((GenBratteliDiagram.Reaches.refl
      (B := summableWalkDiagram.toGenBratteliDiagram) (0 : ℕ)).step
        (SummableWalkEdge.low false 1) rfl).step (SummableWalkEdge.low true 2) rfl
  | m + 3 => (summableWalk_reaches_from_zero n (m + 2)).step (SummableWalkEdge.stepUp m) rfl

/-- `summableWalkDiagram` is irreducible. -/
theorem summableWalkDiagram_isIrreducible :
    summableWalkDiagram.toGenBratteliDiagram.IsIrreducible := by
  rw [summableWalkDiagram.isIrreducible_iff_stationary]
  intro w v
  let w' : ℕ := w; let v' : ℕ := v
  obtain ⟨k, hk, hr0⟩ := summableWalk_reaches_zero w'
  exact ⟨k + v', Nat.add_pos_left hk v', hr0.trans (summableWalk_reaches_from_zero k v')⟩

/-- Normalized Perron right eigenvector `t_0 = 1/3`, `t_{w+1} = (2/3) (1/2)^{w+1}` on
`summableWalkDiagram` for eigenvalue `λ = 5/2`. -/
noncomputable def summableWalkEigenvec : ℕ → ℝ≥0
  | 0 => 1 / 3
  | w + 1 => (2 / 3) * (1 / 2) ^ (w + 1)

/-- Strict positivity of `summableWalkEigenvec` at every vertex. -/
theorem summableWalkEigenvec_pos (w : ℕ) : 0 < summableWalkEigenvec w := by
  cases w with
  | zero => dsimp only [summableWalkEigenvec]; positivity
  | succ _ => dsimp only [summableWalkEigenvec]; positivity

lemma summableWalkEigenvec_eigen :
    ∀ w : summableWalkDiagram.V,
      ∑' v : summableWalkDiagram.V,
        (summableWalkDiagram.toGenBratteliDiagram.incidence 0 v w : ℝ≥0∞) *
          (summableWalkEigenvec v : ℝ≥0∞) =
          ((5 / 2 : ℝ≥0) : ℝ≥0∞) * (summableWalkEigenvec w : ℝ≥0∞) := by
  rw [← summableWalkDiagram.tsum_outEdges_eq_lam_mul_iff summableWalkEigenvec (5 / 2)]
  intro w; let w' : ℕ := w
  change ∑' e : summableWalkDiagram.toGenBratteliDiagram.outEdges 0 w',
      (summableWalkEigenvec (summableWalkDiagram.r e.1) : ℝ≥0∞) =
    ((5 / 2 : ℝ≥0) : ℝ≥0∞) * (summableWalkEigenvec w' : ℝ≥0∞)
  match w' with
  | 0 =>
    rw [← Equiv.tsum_eq (summableOutZeroEquiv 0).symm, tsum_fintype, Fin.sum_univ_three]
    change (summableWalkEigenvec 0 : ℝ≥0∞) + (summableWalkEigenvec 1 : ℝ≥0∞) +
        (summableWalkEigenvec 2 : ℝ≥0∞) =
      ((5 / 2 : ℝ≥0) : ℝ≥0∞) * (summableWalkEigenvec 0 : ℝ≥0∞)
    dsimp only [summableWalkEigenvec]; norm_cast; norm_num
  | 1 =>
    rw [← Equiv.tsum_eq (summableOutOneEquiv 0).symm, tsum_fintype, Fin.sum_univ_three]
    change (summableWalkEigenvec 0 : ℝ≥0∞) + (summableWalkEigenvec 1 : ℝ≥0∞) +
        (summableWalkEigenvec 2 : ℝ≥0∞) =
      ((5 / 2 : ℝ≥0) : ℝ≥0∞) * (summableWalkEigenvec 1 : ℝ≥0∞)
    dsimp only [summableWalkEigenvec]; norm_cast; norm_num
  | m + 2 =>
    rw [← Equiv.tsum_eq (summableOutHighEquiv 0 m).symm, tsum_fintype, Fintype.sum_bool]
    have hnn : summableWalkEigenvec (m + 3) + summableWalkEigenvec (m + 1) =
        (5 / 2 : ℝ≥0) * summableWalkEigenvec (m + 2) := by
      dsimp only [summableWalkEigenvec]; apply NNReal.coe_inj.1; push_cast; ring
    change (summableWalkEigenvec (m + 3) : ℝ≥0∞) + (summableWalkEigenvec (m + 1) : ℝ≥0∞) =
      ((5 / 2 : ℝ≥0) : ℝ≥0∞) * (summableWalkEigenvec (m + 2) : ℝ≥0∞)
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, hnn]

private lemma summableWalkEigenvec_tsum_eq_one :
    ∑' w : ℕ, (summableWalkEigenvec w : ℝ≥0∞) = 1 := by
  have hreal : HasSum (fun m : ℕ ↦ ((summableWalkEigenvec (m + 1) : ℝ≥0) : ℝ)) (2 / 3) := by
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ m)
        ((1 / 3 : ℝ) * (1 - 1 / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 3)
    have hval : (1 / 3 : ℝ) * (1 - 1 / 2)⁻¹ = 2 / 3 := by norm_num
    rw [hval] at hgeom
    refine hgeom.congr_fun fun m ↦ ?_
    dsimp only [summableWalkEigenvec]; push_cast; ring
  have hsum_pos : HasSum (fun w : ℕ ↦ ((summableWalkEigenvec w : ℝ≥0) : ℝ))
      (summableWalkEigenvec 0 + (2 / 3 : ℝ)) :=
    (hasSum_nat_add_iff' 1).1 (by simpa [Finset.sum_range_one] using hreal)
  have h1 : (summableWalkEigenvec 0 : ℝ) + (2 / 3 : ℝ) = 1 := by
    dsimp only [summableWalkEigenvec]; norm_num
  rw [h1] at hsum_pos
  have hnn : HasSum summableWalkEigenvec 1 := NNReal.hasSum_coe.1 (by simpa using hsum_pos)
  rw [ENNReal.tsum_coe_eq hnn, ENNReal.coe_one]

/-- Stationary Perron–Frobenius Borel probability measure on `summableWalkDiagram` for eigenvalue
`λ = 5 / 2`. -/
noncomputable def summableWalkPerronMeasure :
    Measure summableWalkDiagram.toGenBratteliDiagram.PathSpace :=
  summableWalkDiagram.perronMeasure summableWalkEigenvec (5 / 2) (by norm_num)
    summableWalkEigenvec_eigen

/-- `summableWalkPerronMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureSummableWalkPerronMeasure :
    IsProbabilityMeasure summableWalkPerronMeasure :=
  (summableWalkDiagram.isProbabilityMeasure_perronMeasure_iff _ _ _ _).2
    summableWalkEigenvec_tsum_eq_one

/-- `summableWalkPerronMeasure` is tail-invariant. -/
theorem isTailInvariant_summableWalkPerronMeasure :
    summableWalkDiagram.toGenBratteliDiagram.IsTailInvariant summableWalkPerronMeasure :=
  summableWalkDiagram.isTailInvariant_perronMeasure _ _ _ _

/-- `summableWalkPerronMeasure` is non-atomic. -/
instance instNullSingletonClassSummableWalkPerronMeasure :
    NullSingletonClass summableWalkPerronMeasure :=
  summableWalkDiagram.nullSingletonClass_perronMeasure_of_one_lt_of_bdd _ _ _ _ (by norm_num)
    ⟨1, fun w ↦ by
      have hle := le_tsum (fun v : ℕ ↦ (summableWalkEigenvec v : ℝ≥0∞)) w
      rw [summableWalkEigenvec_tsum_eq_one] at hle
      exact ENNReal.coe_le_one_iff.1 hle⟩

/-- `summableWalkPerronMeasure` equals its associated stationary Markov measure. -/
theorem summableWalkPerronMeasure_eq_stationaryMarkovMeasure :
    summableWalkPerronMeasure = summableWalkDiagram.stationaryMarkovMeasure
      (summableWalkDiagram.perronMarkovMatrix (summableWalkEigenvec : summableWalkDiagram.V → ℝ≥0)
        (5 / 2) (by norm_num) summableWalkEigenvec_pos summableWalkEigenvec_eigen) :=
  summableWalkDiagram.perronMeasure_eq_stationaryMarkovMeasure _ _ _ _ _

end PerronWitnesses

end Papers.arxiv_2210_14059
