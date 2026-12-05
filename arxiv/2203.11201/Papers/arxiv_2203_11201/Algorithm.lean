module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoze Wu, Aleksandar Zeljić, Guy Katz,
   Clark Barrett, "Efficient Neural Network Analysis with Sum-of-Infeasibilities",
   arXiv:2203.11201 (v1), https://arxiv.org/abs/2203.11201. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11201.MCMC
public import Mathlib.Topology.Order.Compact

/-!
# DeepSoI Algorithm and Pseudo-Impact Branching Heuristic

Formalizes Algorithm 2 (`DeepSoI`), existence of linear phase-pattern minimizers on compact
feasible relaxations, and the exponential-moving-average (EMA) pseudo-impact branching heuristic
(Section 5.2). See `CompleteSearch.lean` for ReLU branching, bound refinement, and Algorithm 1
(`completeSearch`).

## Main declarations

- `DeepSoIOutcome`, `DeepSoIIter`, `DeepSoIInvariant`, `deepSoIStep`, `deepSoIRun`,
  `deepSoIFinalize`, `deepSoISolve`: two-phase `DeepSoI` procedure (Algorithm 2) with exact
  loop-invariant preservation and `SAT`/`UNSAT` soundness (`deepSoISolve_sound`).
- `continuous_phaseCostFun`, `exists_isMinOn_phaseCostFun_of_isCompact`, `compactOptSat`:
  continuity of `phaseCostFun` and existence of `optSat` minimizers on nonempty compact Planet
  feasible sets.
- `emaUpdate`, `emaSequence`, `pseudoImpactStep`, `pseudoImpactRun`, `selectPseudoImpactRelu`,
  `selectBranchRelu`: EMA pseudo-impact updates (`γ * v + (1 - γ) * Δ`), nonnegativity and range
  bounds, argmax selection over unfixed ReLUs, and shallow-depth static fallback.

## Source correspondence

From `arXiv:2203.11201v1`, Section 5 (`32complete.tex`):
- `32complete.tex:16-104` (Algorithm 2, ): `DeepSoIOutcome`, `DeepSoIIter`,
  `DeepSoIInvariant`, `deepSoIStep`, `deepSoIRun`, `deepSoIFinalize`, `deepSoISolve`,
  `deepSoISolve_sound`.
- `32complete.tex:192-213` (Section 5.2): `emaUpdate`, `emaSequence`, `pseudoImpactStep`,
  `selectPseudoImpactRelu`, `selectBranchRelu`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open scoped BigOperators
open VerificationQuery

/-! ### 1. Algorithm 2 (`DeepSoI`): Phase I, Phase II Loop, and Soundness -/

/-- Possible return outcomes of the `DeepSoI` node procedure: a satisfying counterexample
assignment, an unsatisfiability verdict, or an inconclusive (`unknown`) result. -/
inductive DeepSoIOutcome {N : Type*} (net : ReluNetwork N) : Type _
  | sat (assign : Assignment net) : DeepSoIOutcome net
  | unsat : DeepSoIOutcome net
  | unknown : DeepSoIOutcome net

/-- Iteration state of Phase II of `DeepSoI`: current phase pattern `f`, feasible minimizer `α`,
cost `c`, visited phase patterns, and cumulative rejection counter `k`. -/
structure DeepSoIIter {N : Type*} (net : ReluNetwork N) : Type _ where
  /-- Current active/inactive phase pattern `f_π`. -/
  pattern : ActivationPattern net
  /-- Current Planet-feasible assignment `α` returned by `optSat`. -/
  assign : Assignment net
  /-- Current objective value `c = patternCost net q b π`. -/
  cost : ℝ
  /-- Set of phase patterns visited so far during Phase II. -/
  visited : Finset (ActivationPattern net)
  /-- Count `k` of rejected proposals encountered so far. -/
  rejects : ℕ

section DeepSoIAlgorithm

variable {N : Type*} [Fintype N] {net : ReluNetwork N}

/-- Loop invariant preserved throughout Phase II of `DeepSoI`:
1. `iter.assign` satisfies the Planet relaxation `PlanetModels q b`;
2. `iter.cost` equals `phaseCostFun net iter.pattern iter.assign`;
3. `iter.cost` equals the optimal pattern cost `patternCost net q b iter.pattern`;
4. `iter.pattern ∈ iter.visited`;
5. Whenever `0 < iter.cost`, every previously visited pattern has strictly positive optimal cost. -/
def DeepSoIInvariant (q : VerificationQuery net) (b : NeuronBounds net)
    (iter : DeepSoIIter net) : Prop :=
  PlanetModels q b iter.assign ∧
    iter.cost = phaseCostFun net iter.pattern iter.assign ∧
    iter.cost = patternCost net q b iter.pattern ∧
    iter.pattern ∈ iter.visited ∧
    (0 < iter.cost → ∀ π ∈ iter.visited, 0 < patternCost net q b π)

lemma deepSoIInvariant_def (q : VerificationQuery net) (b : NeuronBounds net)
    (iter : DeepSoIIter net) :
    DeepSoIInvariant q b iter =
      (PlanetModels q b iter.assign ∧
        iter.cost = phaseCostFun net iter.pattern iter.assign ∧
        iter.cost = patternCost net q b iter.pattern ∧
        iter.pattern ∈ iter.visited ∧
        (0 < iter.cost → ∀ π ∈ iter.visited, 0 < patternCost net q b π)) :=
  rfl

/-- Initialize Phase II of `DeepSoI` from pattern `π₀` and optimal `(α, c)` returned by `optSat` on
the Planet relaxation. -/
def deepSoIInit (π₀ : ActivationPattern net) (α : Assignment net) (c : ℝ) :
    DeepSoIIter net where
  pattern := π₀
  assign := α
  cost := c
  visited := {π₀}
  rejects := 0

/-- Initialization establishes `DeepSoIInvariant` whenever `(α, c)` is a Planet-feasible
minimizer for `π₀`. -/
theorem deepSoIInit_invariant {q : VerificationQuery net} {b : NeuronBounds net}
    {π₀ : ActivationPattern net} {α : Assignment net} {c : ℝ}
    (hp : PlanetModels q b α) (hval : c = phaseCostFun net π₀ α)
    (hopt : c = patternCost net q b π₀) :
    DeepSoIInvariant q b (deepSoIInit π₀ α c) := by
  refine ⟨hp, hval, hopt, Finset.mem_singleton_self π₀, ?_⟩
  intro hc π hπ
  dsimp [deepSoIInit] at hc hπ
  rw [Finset.mem_singleton] at hπ
  subst hπ
  exact hopt ▸ hc

/-- Single Phase II transition of `DeepSoI`: records the proposed pattern `π'` in `visited`,
updates `(pattern, assign, cost)` on acceptance, and increments `rejects` on rejection. -/
def deepSoIStep (iter : DeepSoIIter net) (π' : ActivationPattern net)
    (α' : Assignment net) (c' : ℝ) (accept : Bool) : DeepSoIIter net :=
  if accept then
    { pattern := π'
      assign := α'
      cost := c'
      visited := insert π' iter.visited
      rejects := iter.rejects }
  else
    { iter with
      visited := insert π' iter.visited
      rejects := iter.rejects + 1 }

/-- A single `deepSoIStep` taken from a positive-cost state (`0 < iter.cost`) preserves
`DeepSoIInvariant` whenever `(α', c')` minimizes `π'` on the Planet relaxation and `accept` obeys
greedy acceptance of non-increasing costs (`c' ≤ c → accept`, satisfied with probability `1` by
`boltzmannAcceptProb_eq_one_of_le` when `0 ≤ β`). -/
theorem deepSoIStep_invariant {q : VerificationQuery net} {b : NeuronBounds net}
    {iter : DeepSoIIter net} (hinv : DeepSoIInvariant q b iter) (hc_pos : 0 < iter.cost)
    {π' : ActivationPattern net} {α' : Assignment net} {c' : ℝ} {accept : Bool}
    (hp' : PlanetModels q b α') (hval' : c' = phaseCostFun net π' α')
    (hopt' : c' = patternCost net q b π')
    (hgreedy : c' ≤ iter.cost → accept = true) :
    DeepSoIInvariant q b (deepSoIStep iter π' α' c' accept) := by
  rcases hinv with ⟨hp, hval, hopt, hmem, hpos⟩
  by_cases hacc : accept = true
  · simp only [deepSoIStep, hacc, ↓reduceIte]
    refine ⟨hp', hval', hopt', Finset.mem_insert_self π' iter.visited, ?_⟩
    intro hc' π hπ
    rcases Finset.mem_insert.mp hπ with rfl | hmem'
    · exact hopt' ▸ hc'
    · exact hpos hc_pos π hmem'
  · have hfalse : accept = false := Bool.eq_false_iff.mpr hacc
    simp only [deepSoIStep, hfalse, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hp, hval, hopt, Finset.mem_insert_of_mem hmem, ?_⟩
    intro hc π hπ
    rcases Finset.mem_insert.mp hπ with rfl | hmem'
    · have hgt : iter.cost < c' := lt_of_not_ge fun hle ↦ hacc (hgreedy hle)
      exact hopt' ▸ lt_trans hc hgt
    · exact hpos hc π hmem'

/-- If a zero-cost proposal `π'` is sampled under greedy acceptance, the stepped state reaches
`cost = 0` immediately. -/
theorem deepSoIStep_zero_cost_accepts {q : VerificationQuery net}
    {b : NeuronBounds net} {iter : DeepSoIIter net} (hinv : DeepSoIInvariant q b iter)
    {π' : ActivationPattern net} {α' : Assignment net} {c' : ℝ} {accept : Bool}
    (hc' : c' = 0) (hgreedy : c' ≤ iter.cost → accept = true) :
    (deepSoIStep iter π' α' c' accept).cost = 0 := by
  have hnonneg : 0 ≤ iter.cost := hinv.2.2.1 ▸ costOf_nonneg_of_planet net ⟨iter.assign, hinv.1⟩ _
  have hacc : accept = true := hgreedy (hc' ▸ hnonneg)
  simp [deepSoIStep, hacc, hc']

/-- Bounded-trace execution of the Phase II search loop (`0 < c ∧ visited ≠ univ ∧ rejects < T`)
along a sequence of proposed patterns and acceptance decisions. -/
noncomputable def deepSoIRun [DecidableEq N] (T : ℕ)
    (optSat : ActivationPattern net → Assignment net × ℝ) :
    List (ActivationPattern net × (ℝ → ℝ → Bool)) → DeepSoIIter net → DeepSoIIter net
  | [], iter => iter
  | (π', accFn) :: rest, iter =>
    if 0 < iter.cost ∧ iter.visited ≠ Finset.univ ∧ iter.rejects < T then
      let res := optSat π'
      let next := deepSoIStep iter π' res.1 res.2 (accFn iter.cost res.2)
      deepSoIRun T optSat rest next
    else iter

/-- `deepSoIRun` preserves `DeepSoIInvariant` along arbitrary proposal-acceptance traces. -/
theorem deepSoIRun_invariant [DecidableEq N] {q : VerificationQuery net} {b : NeuronBounds net}
    (T : ℕ) {optSat : ActivationPattern net → Assignment net × ℝ}
    (hopt : ∀ π,
      PlanetModels q b (optSat π).1 ∧
      (optSat π).2 = phaseCostFun net π (optSat π).1 ∧
      (optSat π).2 = patternCost net q b π)
    (steps : List (ActivationPattern net × (ℝ → ℝ → Bool)))
    (hgreedy : ∀ p ∈ steps, ∀ c c' : ℝ, c' ≤ c → p.2 c c' = true)
    {iter : DeepSoIIter net} (hinv : DeepSoIInvariant q b iter) :
    DeepSoIInvariant q b (deepSoIRun T optSat steps iter) := by
  induction steps generalizing iter with
  | nil => exact hinv
  | cons hd tl ih =>
    rcases hd with ⟨π', accFn⟩
    dsimp [deepSoIRun]
    split_ifs with hguard
    · refine ih (fun p hp ↦ hgreedy p (List.mem_cons_of_mem _ hp)) ?_
      have hs := hopt π'
      exact deepSoIStep_invariant hinv hguard.1 hs.1 hs.2.1 hs.2.2
        (hgreedy (π', accFn) (List.mem_cons_self ..) iter.cost (optSat π').2)
    · exact hinv

/-- Final verdict of `DeepSoI` after leaving the Phase II loop. -/
noncomputable def deepSoIFinalize [DecidableEq N] (iter : DeepSoIIter net) :
    DeepSoIOutcome net :=
  if iter.cost = 0 then .sat iter.assign
  else if iter.visited = Finset.univ then .unsat
  else .unknown

/-- Soundness of `deepSoIFinalize` under `DeepSoIInvariant`: a `.sat` outcome yields an exact
satisfying assignment of `q`, and a `.unsat` outcome (under `SoundBounds q b`) proves `q.IsUnsat`
and `q.prop.Holds`. -/
theorem deepSoIFinalize_sound [DecidableEq N] {q : VerificationQuery net} {b : NeuronBounds net}
    {iter : DeepSoIIter net} (hinv : DeepSoIInvariant q b iter) :
    (∀ α, deepSoIFinalize iter = .sat α → q.Models α ∧ q.IsSat ∧ ¬ q.prop.Holds) ∧
    (SoundBounds q b → deepSoIFinalize iter = .unsat → q.IsUnsat ∧ q.prop.Holds) := by
  rcases hinv with ⟨hp, hval, hopt, _, hpos⟩
  constructor
  · intro α hres
    dsimp [deepSoIFinalize] at hres
    split_ifs at hres with hzero hall
    have heq : α = iter.assign := by
      cases hres
      rfl
    subst heq
    exact isSat_of_attained_costOf_eq_zero net hp (hval.symm.trans hopt) (hopt.symm.trans hzero)
  · intro hb hres
    dsimp [deepSoIFinalize] at hres
    split_ifs at hres with hzero hall
    have hc_pos : 0 < iter.cost :=
      lt_of_le_of_ne (hopt ▸ costOf_nonneg_of_planet net ⟨iter.assign, hp⟩ _) (Ne.symm hzero)
    have hunsat : q.IsUnsat := by
      intro hsat
      obtain ⟨π_opt, hzero_opt⟩ := exists_costOf_eq_zero_of_isSat net hb hsat
      have hmem : π_opt ∈ iter.visited := hall ▸ Finset.mem_univ π_opt
      exact (hpos hc_pos π_opt hmem).ne' hzero_opt
    exact ⟨hunsat, (isUnsat_iff_holds q).mp hunsat⟩

/-- Full two-phase `DeepSoI` verification procedure: Phase I checks feasibility of the Planet
relaxation `PlanetModels q b` (returning `.unsat` if infeasible or `.sat α₀` if `α₀` already
satisfies `ReluHolds`), and Phase II runs `deepSoIRun` initialized at `activationPatternOf net α₀`
followed by `deepSoIFinalize`. -/
noncomputable def deepSoISolve [DecidableEq N] (q : VerificationQuery net) (b : NeuronBounds net)
    (T : ℕ) (optSat : ActivationPattern net → Assignment net × ℝ)
    (steps : List (ActivationPattern net × (ℝ → ℝ → Bool))) : DeepSoIOutcome net :=
  @dite _ (∃ α : Assignment net, PlanetModels q b α) (Classical.propDecidable _)
    (fun hsat ↦
      let α₀ := Classical.choose hsat
      @ite _ (ReluHolds net α₀) (Classical.propDecidable _)
        (.sat α₀)
        (let π₀ := activationPatternOf net α₀
        let res₀ := optSat π₀
        deepSoIFinalize (deepSoIRun T optSat steps (deepSoIInit π₀ res₀.1 res₀.2))))
    (fun _ ↦ .unsat)

/-- Soundness of full `DeepSoI` (`deepSoISolve`): whenever `deepSoISolve` returns `.sat α`, `α`
solves `q` and falsifies `q.prop`; whenever it returns `.unsat` under `SoundBounds q b`, `q` is
unsatisfiable and `q.prop` holds. The `optSat` specification is required only when the Planet
relaxation is feasible (`PlanetSat q b`). -/
theorem deepSoISolve_sound [DecidableEq N] {q : VerificationQuery net} {b : NeuronBounds net}
    (hb : SoundBounds q b) (T : ℕ) {optSat : ActivationPattern net → Assignment net × ℝ}
    (hopt : PlanetSat q b → ∀ π,
      PlanetModels q b (optSat π).1 ∧
      (optSat π).2 = phaseCostFun net π (optSat π).1 ∧
      (optSat π).2 = patternCost net q b π)
    (steps : List (ActivationPattern net × (ℝ → ℝ → Bool)))
    (hgreedy : ∀ p ∈ steps, ∀ c c' : ℝ, c' ≤ c → p.2 c c' = true) :
    (∀ α, deepSoISolve q b T optSat steps = .sat α →
      q.Models α ∧ q.IsSat ∧ ¬ q.prop.Holds) ∧
    (deepSoISolve q b T optSat steps = .unsat → q.IsUnsat ∧ q.prop.Holds) := by
  dsimp [deepSoISolve]
  by_cases hsat : ∃ α : Assignment net, PlanetModels q b α
  · rw [dite_eq_left hsat]
    by_cases hrelu : ReluHolds net (Classical.choose hsat)
    · rw [ite_eq_left hrelu]
      have hα₀ : PlanetModels q b (Classical.choose hsat) := Classical.choose_spec hsat
      refine ⟨fun α h ↦ ?_, fun h ↦ absurd h (by simp)⟩
      cases h
      exact ⟨⟨hα₀.1, hrelu, hα₀.2.2⟩, ⟨_, ⟨hα₀.1, hrelu, hα₀.2.2⟩⟩,
        (isSat_iff_not_holds q).mp ⟨_, ⟨hα₀.1, hrelu, hα₀.2.2⟩⟩⟩
    · rw [ite_eq_right hrelu]
      let π₀ := activationPatternOf net (Classical.choose hsat)
      have h0 := hopt hsat π₀
      have hinit : DeepSoIInvariant q b (deepSoIInit π₀ (optSat π₀).1 (optSat π₀).2) :=
        deepSoIInit_invariant h0.1 h0.2.1 h0.2.2
      have hrun := deepSoIRun_invariant T (hopt hsat) steps hgreedy hinit
      have hfin := deepSoIFinalize_sound hrun
      exact ⟨hfin.1, hfin.2 hb⟩
  · rw [dite_eq_right hsat]
    exact ⟨fun _ h ↦ absurd h (by simp), fun _ ↦ planetRelaxation_sound_unsat hb hsat⟩

end DeepSoIAlgorithm

/-! ### 2. Continuity and Existence of Minimizers on Compact Relaxations -/

section CompactMinimizers

variable {N : Type*} (net : ReluNetwork N)

/-- Continuity of `α ↦ postVal net α n` in the product topology on `Assignment net`. -/
theorem continuous_postVal (n : N) : Continuous fun α : Assignment net ↦ postVal net α n := by
  by_cases hn : net.IsOutputNeuron n
  · simp_rw [postVal_of_isOutput net _ hn]
    exact continuous_apply _
  · simp_rw [postVal_of_not_isOutput net _ hn]
    exact continuous_apply _

/-- Continuity of `α ↦ preVal net α n hn` in the product topology on `Assignment net`. -/
theorem continuous_preVal (n : N) (hn : ¬ net.IsInputNeuron n) :
    Continuous fun α : Assignment net ↦ preVal net α n hn :=
  continuous_apply _

/-- Continuity of each linear phase term `α ↦ phaseTerm net π r α`. -/
theorem continuous_phaseTerm (π : ActivationPattern net) (r : net.ReluNeuron) :
    Continuous fun α : Assignment net ↦ phaseTerm net π r α := by
  cases hp : π r with
  | active =>
    simp_rw [phaseTerm_active net π r _ hp]
    exact (continuous_postVal net r.1).sub (continuous_preVal net r.1 r.2.not_isInput)
  | inactive =>
    simp_rw [phaseTerm_inactive net π r _ hp]
    exact continuous_postVal net r.1

/-- Continuity of every linear phase-pattern cost function `phaseCostFun net π` on
`Assignment net`. -/
theorem continuous_phaseCostFun [Fintype N] (π : ActivationPattern net) :
    Continuous (phaseCostFun net π) := by
  classical
  change Continuous fun α : Assignment net ↦ phaseCostFun net π α
  simp_rw [phaseCostFun_def]
  have hsum : ∀ s : Finset net.ReluNeuron,
      Continuous fun α : Assignment net ↦ ∑ r ∈ s, phaseTerm net π r α := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert r t hrt ih =>
      have hadd : Continuous fun α ↦ phaseTerm net π r α + ∑ x ∈ t, phaseTerm net π x α :=
        (continuous_phaseTerm net π r).add ih
      simpa only [Finset.sum_insert hrt] using hadd
  exact hsum Finset.univ

/-- Whenever the Planet feasible region `{α | PlanetModels q b α}` is nonempty and compact, every
linear phase pattern `phaseCostFun net π` attains its exact minimum `patternCost net q b π`. -/
theorem exists_isMinOn_phaseCostFun_of_isCompact [Fintype N] {q : VerificationQuery net}
    {b : NeuronBounds net} (hcomp : IsCompact {α : Assignment net | PlanetModels q b α})
    (hne : {α : Assignment net | PlanetModels q b α}.Nonempty) (π : ActivationPattern net) :
    ∃ α : Assignment net,
      PlanetModels q b α ∧ phaseCostFun net π α = patternCost net q b π := by
  obtain ⟨α, hα, hmin⟩ :=
    hcomp.exists_isMinOn hne (continuous_phaseCostFun net π).continuousOn
  refine ⟨α, hα, le_antisymm ?_ ?_⟩
  · refine le_csInf ⟨phaseCostFun net π α, Set.mem_image_of_mem _ hα⟩ ?_
    rintro _ ⟨α', hα', rfl⟩
    exact hmin hα'
  · exact csInf_le (bddBelow_phaseCostFun_on_planetModels net q b π)
      (Set.mem_image_of_mem _ hα)

/-- Noncomputable LP solver `optSat` realizing `exists_isMinOn_phaseCostFun_of_isCompact` on
compact Planet relaxations (defaulting to `(0, 0)` when the relaxation is infeasible). -/
noncomputable def compactOptSat [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net)
    (hcomp : IsCompact {α : Assignment net | PlanetModels q b α})
    (π : ActivationPattern net) : Assignment net × ℝ :=
  @dite _ ({α : Assignment net | PlanetModels q b α}.Nonempty) (Classical.propDecidable _)
    (fun hne ↦
      let α := Classical.choose (exists_isMinOn_phaseCostFun_of_isCompact net hcomp hne π)
      (α, phaseCostFun net π α))
    (fun _ ↦ (0, 0))

/-- Specification of `compactOptSat`: whenever `PlanetSat q b` holds, it returns a Planet-feasible
minimizer attaining `patternCost net q b π`. -/
theorem compactOptSat_spec [Fintype N] {q : VerificationQuery net} {b : NeuronBounds net}
    (hcomp : IsCompact {α : Assignment net | PlanetModels q b α})
    (hsat : PlanetSat q b) (π : ActivationPattern net) :
    PlanetModels q b (compactOptSat net q b hcomp π).1 ∧
      (compactOptSat net q b hcomp π).2 =
        phaseCostFun net π (compactOptSat net q b hcomp π).1 ∧
      (compactOptSat net q b hcomp π).2 = patternCost net q b π := by
  have hne : {α : Assignment net | PlanetModels q b α}.Nonempty := hsat
  dsimp [compactOptSat]
  rw [dite_eq_left hne]
  have hspec := Classical.choose_spec (exists_isMinOn_phaseCostFun_of_isCompact net hcomp hne π)
  exact ⟨hspec.1, rfl, hspec.2⟩

end CompactMinimizers

/-! ### 3. Pseudo-Impact EMA Branching Heuristic (Section 5.2) -/

section PseudoImpactHeuristic

/-- Exponential moving average (EMA) update rule `emaUpdate γ v Δ = γ * v + (1 - γ) * Δ`. -/
def emaUpdate (γ v Δ : ℝ) : ℝ :=
  γ * v + (1 - γ) * Δ

lemma emaUpdate_def (γ v Δ : ℝ) : emaUpdate γ v Δ = γ * v + (1 - γ) * Δ :=
  rfl

/-- Nonnegativity of `emaUpdate` for discount factor `γ ∈ [0, 1]` and nonnegative inputs. -/
theorem emaUpdate_nonneg {γ v Δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hv : 0 ≤ v) (hΔ : 0 ≤ Δ) : 0 ≤ emaUpdate γ v Δ := by
  rw [emaUpdate_def]
  exact add_nonneg (mul_nonneg hγ₀ hv) (mul_nonneg (sub_nonneg.mpr hγ₁) hΔ)

/-- Convexity upper bound: `emaUpdate γ v Δ ≤ max v Δ` when `γ ∈ [0, 1]`. -/
theorem emaUpdate_le_max {γ v Δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    emaUpdate γ v Δ ≤ max v Δ := by
  rw [emaUpdate_def]
  have h1 : γ * v ≤ γ * max v Δ := mul_le_mul_of_nonneg_left (le_max_left v Δ) hγ₀
  have h2 : (1 - γ) * Δ ≤ (1 - γ) * max v Δ :=
    mul_le_mul_of_nonneg_left (le_max_right v Δ) (sub_nonneg.mpr hγ₁)
  linarith

/-- Convexity lower bound: `min v Δ ≤ emaUpdate γ v Δ` when `γ ∈ [0, 1]`. -/
theorem min_le_emaUpdate {γ v Δ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    min v Δ ≤ emaUpdate γ v Δ := by
  rw [emaUpdate_def]
  have h1 : γ * min v Δ ≤ γ * v := mul_le_mul_of_nonneg_left (min_le_left v Δ) hγ₀
  have h2 : (1 - γ) * min v Δ ≤ (1 - γ) * Δ :=
    mul_le_mul_of_nonneg_left (min_le_right v Δ) (sub_nonneg.mpr hγ₁)
  linarith

/-- Iterated EMA update along a list of observed local cost changes `Δ₁, ..., Δ_m`. -/
def emaSequence (γ v₀ : ℝ) : List ℝ → ℝ
  | [] => v₀
  | Δ :: rest => emaSequence γ (emaUpdate γ v₀ Δ) rest

/-- Iterated EMA remains nonnegative whenever `γ ∈ [0, 1]`, `0 ≤ v₀`, and all observations are
nonnegative. -/
theorem emaSequence_nonneg {γ v₀ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hv₀ : 0 ≤ v₀) :
    ∀ ds : List ℝ, (∀ Δ ∈ ds, 0 ≤ Δ) → 0 ≤ emaSequence γ v₀ ds
  | [], _ => hv₀
  | Δ :: rest, hds =>
    emaSequence_nonneg hγ₀ hγ₁
      (emaUpdate_nonneg hγ₀ hγ₁ hv₀ (hds Δ (List.mem_cons_self ..))) rest
      fun d hd ↦ hds d (List.mem_cons_of_mem _ hd)

/-- Iterated EMA stays bounded by `M` whenever `γ ∈ [0, 1]`, `v₀ ≤ M`, and every `Δ ≤ M`. -/
theorem emaSequence_le {γ v₀ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hv₀ : v₀ ≤ M) :
    ∀ ds : List ℝ, (∀ Δ ∈ ds, Δ ≤ M) → emaSequence γ v₀ ds ≤ M
  | [], _ => hv₀
  | Δ :: rest, hds =>
    emaSequence_le hγ₀ hγ₁
      ((emaUpdate_le_max hγ₀ hγ₁).trans
        (max_le hv₀ (hds Δ (List.mem_cons_self ..)))) rest
      fun d hd ↦ hds d (List.mem_cons_of_mem _ hd)

variable {N : Type*} (net : ReluNetwork N)

/-- Initial pseudo-impact map: `pseudo(r) = 0` for all intermediate ReLU neurons. -/
def initPseudoImpact : net.ReluNeuron → ℝ := fun _ ↦ 0

@[simp]
lemma initPseudoImpact_apply (r : net.ReluNeuron) : initPseudoImpact net r = 0 :=
  rfl

/-- Single-step EMA pseudo-impact update upon flipping ReLU `r` with local cost difference
`Δ = |c - c'|`. -/
def pseudoImpactStep [DecidableEq N] (γ : ℝ) (scores : net.ReluNeuron → ℝ)
    (r : net.ReluNeuron) (c c' : ℝ) : net.ReluNeuron → ℝ :=
  Function.update scores r (emaUpdate γ (scores r) |c - c'|)

lemma pseudoImpactStep_apply [DecidableEq N] (γ : ℝ) (scores : net.ReluNeuron → ℝ)
    (r s : net.ReluNeuron) (c c' : ℝ) :
    pseudoImpactStep net γ scores r c c' s =
      Function.update scores r (emaUpdate γ (scores r) |c - c'|) s :=
  rfl

/-- Iterated pseudo-impact update along a list of flipped neurons and `(c, c')` observations. -/
def pseudoImpactRun [DecidableEq N] (γ : ℝ) (scores : net.ReluNeuron → ℝ) :
    List (net.ReluNeuron × ℝ × ℝ) → (net.ReluNeuron → ℝ)
  | [] => scores
  | (r, c, c') :: rest => pseudoImpactRun γ (pseudoImpactStep net γ scores r c c') rest

@[simp]
lemma pseudoImpactRun_nil [DecidableEq N] (γ : ℝ) (scores : net.ReluNeuron → ℝ) :
    pseudoImpactRun net γ scores [] = scores :=
  rfl

@[simp]
lemma pseudoImpactRun_cons [DecidableEq N] (γ : ℝ) (scores : net.ReluNeuron → ℝ)
    (r : net.ReluNeuron) (c c' : ℝ) (rest : List (net.ReluNeuron × ℝ × ℝ)) :
    pseudoImpactRun net γ scores ((r, c, c') :: rest) =
      pseudoImpactRun net γ (pseudoImpactStep net γ scores r c c') rest :=
  rfl

/-- Pseudo-impact scores remain nonnegative throughout any sequence of flips when `γ ∈ [0, 1]`. -/
theorem pseudoImpactRun_nonneg [DecidableEq N] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∀ (obs : List (net.ReluNeuron × ℝ × ℝ)) (scores : net.ReluNeuron → ℝ),
      (∀ r, 0 ≤ scores r) → ∀ r, 0 ≤ pseudoImpactRun net γ scores obs r
  | [], _, hsc, r => hsc r
  | (r₀, c, c') :: rest, scores, hsc, r => by
    refine pseudoImpactRun_nonneg hγ₀ hγ₁ rest (pseudoImpactStep net γ scores r₀ c c') ?_ r
    intro s
    dsimp [pseudoImpactStep]
    by_cases hs : s = r₀
    · subst hs
      rw [Function.update_self]
      exact emaUpdate_nonneg hγ₀ hγ₁ (hsc s) (abs_nonneg _)
    · rw [Function.update_of_ne hs]
      exact hsc s

/-- Existence of an unfixed ReLU neuron maximizing pseudo-impact score whenever at least one
unfixed neuron exists under `b`. -/
theorem exists_max_pseudoImpact [Finite N] (b : NeuronBounds net)
    (scores : net.ReluNeuron → ℝ) (hne : ∃ r : net.ReluNeuron, b.IsUnfixed r) :
    ∃ r : { r : net.ReluNeuron // b.IsUnfixed r },
      ∀ s : net.ReluNeuron, b.IsUnfixed s → scores s ≤ scores r.1 := by
  obtain ⟨r₀, hr₀⟩ := hne
  have : Nonempty { r : net.ReluNeuron // b.IsUnfixed r } := ⟨⟨r₀, hr₀⟩⟩
  obtain ⟨r_max, hspec⟩ :=
    Finite.exists_max fun r : { r : net.ReluNeuron // b.IsUnfixed r } ↦ scores r.1
  exact ⟨r_max, fun s hs ↦ hspec ⟨s, hs⟩⟩

/-- Argmax selection of an unfixed ReLU neuron maximizing `scores`. -/
noncomputable def selectPseudoImpactRelu [Finite N]
    (b : NeuronBounds net) (scores : net.ReluNeuron → ℝ)
    (hne : ∃ r : net.ReluNeuron, b.IsUnfixed r) :
    { r : net.ReluNeuron // b.IsUnfixed r } :=
  Classical.choose (exists_max_pseudoImpact net b scores hne)

/-- Optimality of `selectPseudoImpactRelu`: the returned unfixed ReLU maximizes `scores` among
all unfixed ReLU neurons under `b`. -/
theorem selectPseudoImpactRelu_spec [Finite N]
    (b : NeuronBounds net) (scores : net.ReluNeuron → ℝ)
    (hne : ∃ r : net.ReluNeuron, b.IsUnfixed r) :
    ∀ r : net.ReluNeuron, b.IsUnfixed r →
      scores r ≤ scores (selectPseudoImpactRelu net b scores hne).1 :=
  Classical.choose_spec (exists_max_pseudoImpact net b scores hne)

/-- Depth-switched branching heuristic: uses a static branching order while search-tree depth
`< threshold` and switches to `selectPseudoImpactRelu` at deeper nodes. -/
noncomputable def selectBranchRelu [Finite N]
    (b : NeuronBounds net) (scores : net.ReluNeuron → ℝ)
    (staticPick : (b' : NeuronBounds net) →
      (∃ r : net.ReluNeuron, b'.IsUnfixed r) → { r : net.ReluNeuron // b'.IsUnfixed r })
    (depth threshold : ℕ) (hne : ∃ r : net.ReluNeuron, b.IsUnfixed r) :
    { r : net.ReluNeuron // b.IsUnfixed r } :=
  if depth < threshold then staticPick b hne
  else selectPseudoImpactRelu net b scores hne

lemma selectBranchRelu_of_le [Finite N]
    (b : NeuronBounds net) (scores : net.ReluNeuron → ℝ)
    (staticPick : (b' : NeuronBounds net) →
      (∃ r : net.ReluNeuron, b'.IsUnfixed r) → { r : net.ReluNeuron // b'.IsUnfixed r })
    {depth threshold : ℕ} (hge : threshold ≤ depth) (hne : ∃ r : net.ReluNeuron, b.IsUnfixed r) :
    selectBranchRelu net b scores staticPick depth threshold hne =
      selectPseudoImpactRelu net b scores hne :=
  ite_eq_right (Nat.not_lt.mpr hge)

end PseudoImpactHeuristic

end Papers.arxiv_2203_11201
