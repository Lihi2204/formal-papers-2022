module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2202_03872.LayerDecomp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Forward Primal-Dual Phase (Algorithm 1 Lines 1–16, Lemma 3.2(ii), and Lemma 3.3)

Formalizes the deterministic parallel primal-dual forward phase of Algorithm 1
(`ParaMinSC-SNC`, `main.tex:232-257`) together with:

* Geometric dual increments `α_{k,1} = q_k` and `α_{k,t} = q_k ε (1 + ε)^{t-2}` for `t ≥ 2`
  (`main.tex:247, 255, 521-523, 536`).
* Dual feasibility `∑_{e ∈ S ∩ X} y(e) ≤ w(S)` for all `S ∈ S` and near-tightness
  `(1 - ε) w(S) ≤ ∑_{e ∈ S ∩ X} y(e) ≤ w(S)` for all picked sets `S ∈ A` (Lemma 3.2(ii),
  `lem11`, `main.tex:370, 491-527`).
* Epoch round bound `T_k ≤ log_{1+ε}(n w_max / (ε w_min)) + 1` (Lemma 3.3, `lem2`,
  `main.tex:529-540`), as well as the `1`-round bound when all weights are zero.
* Structural properties consumed by the deletion phase (`Delete`, Algorithm 2):
  coverage of `X`, disjointness of `F^k` from `C_j` for `j < k`, support of `y > 0` inside
  `⋃_k F^k`, and the equality `Q_0 = X` for the coverage targets `Q_k` (`eq0115-1`).

## Main definitions

* `Papers.arxiv_2202_03872.residualWeight`, `alphaStep`, `ForwardState`, `epochInitialStep`,
  `forwardStep`, `epochIter`, `epochRounds`, `runEpoch`, `ForwardTrace`, `runForward`:
  Algorithm 1 forward phase.
* `Papers.arxiv_2202_03872.layerCoverTarget`: the set `Q_k` of `eq0115-1` (`main.tex:269`).

## Main results

* `Papers.arxiv_2202_03872.forward_spec`: complete invariant bundle for `runForward`,
  including Lemma 3.2(ii) (`lem11`).
* `Papers.arxiv_2202_03872.lemma_lem2_epochRounds_le`: Lemma 3.3 (`lem2`).
* `Papers.arxiv_2202_03872.forward_totalRounds_le`: total forward-phase round bound.
-/

public section

namespace Papers.arxiv_2202_03872

open scoped BigOperators

section GeometricStep

/-- Geometric dual step size (`main.tex:247, 255, 536`): `α_{k,1} = q` (at `t = 0`) and
`α_{k,t+1} = q ε (1 + ε)^{t-1}` (at `t ≥ 1`). -/
def alphaStep (q ε : ℝ) : ℕ → ℝ
  | 0 => q
  | t + 1 => q * ε * (1 + ε) ^ t

@[simp]
theorem alphaStep_zero (q ε : ℝ) : alphaStep q ε 0 = q := by
  unfold alphaStep
  rfl

@[simp]
theorem alphaStep_succ (q ε : ℝ) (t : ℕ) : alphaStep q ε (t + 1) = q * ε * (1 + ε) ^ t := by
  unfold alphaStep
  rfl

/-- Nonnegativity of `alphaStep` when `0 ≤ q` and `0 ≤ ε`. -/
theorem alphaStep_nonneg {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) (t : ℕ) :
    0 ≤ alphaStep q ε t := by
  cases t with
  | zero => rw [alphaStep_zero]; exact hq
  | succ t' => rw [alphaStep_succ]; positivity

/-- Cumulative geometric dual increase (`main.tex:522, 536`):
`∑_{i=0}^{T} alphaStep q ε i = q * (1 + ε)^T`. -/
theorem sum_alphaStep (q ε : ℝ) (T : ℕ) :
    ∑ i ∈ Finset.range (T + 1), alphaStep q ε i = q * (1 + ε) ^ T := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ih, alphaStep_succ]
    ring

/-- Key identity connecting step `t + 1` to the cumulative sum through step `t`
(`main.tex:521-523`): `alphaStep q ε (t + 1) = ε * ∑_{i=0}^{t} alphaStep q ε i`. -/
theorem alphaStep_succ_eq_mul_sum (q ε : ℝ) (t : ℕ) :
    alphaStep q ε (t + 1) = ε * ∑ i ∈ Finset.range (t + 1), alphaStep q ε i := by
  rw [sum_alphaStep, alphaStep_succ]
  ring

end GeometricStep

section ForwardDefinitions

variable {α : Type*} [DecidableEq α]

/-- Residual weight `w'(S) = w(S) - ∑_{e ∈ S ∩ X} y(e)` (`main.tex:230, 251`). -/
def residualWeight (G : WeightedSetSystem α) (y : α → ℝ) (S : Finset α) : ℝ :=
  G.weight S - ∑ e ∈ S ∩ G.ground, y e

/-- State of Algorithm 1 during the forward phase (`main.tex:242-256`). -/
@[ext]
structure ForwardState (α : Type*) where
  /-- Currently picked collection `A`. -/
  picked : Finset (Finset α)
  /-- Currently uncovered ground elements `X'`. -/
  uncovered : Finset α
  /-- Currently unpicked sets `S'`. -/
  remaining : Finset (Finset α)
  /-- Current dual assignment `y`. -/
  dual : α → ℝ

/-- Initial forward state before epoch `1` (`main.tex:242-243`). -/
def initForwardState (G : WeightedSetSystem α) : ForwardState α where
  picked := ∅
  uncovered := G.ground
  remaining := G.sets
  dual := fun _ => 0

/-- Initial epoch step `q_k = min_{S ∈ S', S ∩ X' ∩ Z_k ≠ ∅} w'(S) / |S ∩ X' ∩ Z_k|`
(`main.tex:247`, returning `0` if no remaining set meets `X' ∩ Z_k`). -/
noncomputable def epochInitialStep (G : WeightedSetSystem α) (Z : Finset α)
    (st : ForwardState α) : ℝ :=
  let F := st.uncovered ∩ Z
  let active := st.remaining.filter fun S => (S ∩ F).Nonempty
  if h : active.Nonempty then
    active.inf' h fun S => residualWeight G st.dual S / ((S ∩ F).card : ℝ)
  else 0

/-- Dual update of a single forward while-loop iteration (`main.tex:250`). -/
def stepDual (Z : Finset α) (q ε : ℝ) (t : ℕ) (st : ForwardState α) (e : α) : ℝ :=
  if e ∈ st.uncovered ∩ Z then st.dual e + alphaStep q ε t else st.dual e

/-- Nearly tight set selection `C'` of a single forward while-loop iteration (`main.tex:252`). -/
noncomputable def stepPicked (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ) (t : ℕ)
    (st : ForwardState α) : Finset (Finset α) := by
  classical
  exact st.remaining.filter fun S => residualWeight G (stepDual Z q ε t st) S ≤ ε * G.weight S

/-- One while-loop iteration of Algorithm 1 (`main.tex:250-255`). -/
noncomputable def forwardStep (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ) (t : ℕ)
    (st : ForwardState α) : ForwardState α where
  picked := st.picked ∪ stepPicked G Z q ε t st
  uncovered := st.uncovered \ coverUnion (stepPicked G Z q ε t st)
  remaining := st.remaining \ stepPicked G Z q ε t st
  dual := stepDual Z q ε t st

/-- Executing up to `t` iterations of the while loop of an epoch (stationary once `X' ∩ Z = ∅`). -/
noncomputable def epochIter (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ) :
    ℕ → ForwardState α → ForwardState α
  | 0, st => st
  | t + 1, st =>
    let st' := epochIter G Z q ε t st
    if (st'.uncovered ∩ Z).Nonempty then forwardStep G Z q ε t st' else st'

@[simp]
theorem epochIter_zero (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ)
    (st : ForwardState α) : epochIter G Z q ε 0 st = st := by
  unfold epochIter
  rfl

theorem epochIter_succ (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ)
    (t : ℕ) (st : ForwardState α) :
    epochIter G Z q ε (t + 1) st =
      if ((epochIter G Z q ε t st).uncovered ∩ Z).Nonempty then
        forwardStep G Z q ε t (epochIter G Z q ε t st)
      else epochIter G Z q ε t st := by
  rw [epochIter]

/-- Exact number of while-loop rounds `T_k` executed in an epoch (`main.tex:248-256`). -/
noncomputable def epochRounds (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ)
    (st : ForwardState α) : ℕ := by
  classical
  exact if h : ∃ T, ¬ ((epochIter G Z q ε T st).uncovered ∩ Z).Nonempty then Nat.find h else 0

/-- Output of a single forward epoch (`k`-th iteration of the `for` loop, `main.tex:245-257`). -/
structure EpochResult (α : Type*) where
  /-- State after the epoch completes. -/
  state : ForwardState α
  /-- Sets `C_k` newly added during the epoch. -/
  pickedSets : Finset (Finset α)
  /-- Frontier `F^k = X' ∩ Z_k` of elements in layer `k` uncovered at the start of the epoch. -/
  frontier : Finset α
  /-- Number of while-loop rounds `T_k` taken by the epoch. -/
  rounds : ℕ

/-- Runs one epoch of the forward phase on layer `Z` (`main.tex:246-256`). -/
noncomputable def runEpoch (G : WeightedSetSystem α) (ε : ℝ) (Z : Finset α)
    (st : ForwardState α) : EpochResult α :=
  let q := epochInitialStep G Z st
  let T := epochRounds G Z q ε st
  let stEnd := epochIter G Z q ε T st
  { state := stEnd
    pickedSets := stEnd.picked \ st.picked
    frontier := st.uncovered ∩ Z
    rounds := T }

/-- Complete output of the forward phase across all `L` layers (`main.tex:242-257`). -/
structure ForwardTrace (α : Type*) where
  /-- Final forward state `(A, X', S', y)`. -/
  finalState : ForwardState α
  /-- Per-epoch picked collections `[C_1, ..., C_L]`. -/
  epochSets : List (Finset (Finset α))
  /-- Per-epoch frontiers `[F^1, ..., F^L]`. -/
  frontiers : List (Finset α)
  /-- Per-epoch round counts `[T_1, ..., T_L]`. -/
  epochRoundCounts : List ℕ

/-- Runs the forward epochs sequentially across a list of layers. -/
noncomputable def runForwardAux (G : WeightedSetSystem α) (ε : ℝ) :
    List (Finset α) → ForwardState α → ForwardTrace α
  | [], st => ⟨st, [], [], []⟩
  | Z :: rest, st =>
    let res := runEpoch G ε Z st
    let tail := runForwardAux G ε rest res.state
    ⟨tail.finalState, res.pickedSets :: tail.epochSets, res.frontier :: tail.frontiers,
      res.rounds :: tail.epochRoundCounts⟩

/-- Length of `epochSets` returned by `runForwardAux`. -/
@[simp]
theorem runForwardAux_epochSets_length (G : WeightedSetSystem α) (ε : ℝ)
    (layers : List (Finset α)) (st : ForwardState α) :
    (runForwardAux G ε layers st).epochSets.length = layers.length := by
  induction layers generalizing st with
  | nil => simp [runForwardAux]
  | cons Z rest ih => simp [runForwardAux, ih]

/-- Length of `frontiers` returned by `runForwardAux`. -/
@[simp]
theorem runForwardAux_frontiers_length (G : WeightedSetSystem α) (ε : ℝ)
    (layers : List (Finset α)) (st : ForwardState α) :
    (runForwardAux G ε layers st).frontiers.length = layers.length := by
  induction layers generalizing st with
  | nil => simp [runForwardAux]
  | cons Z rest ih => simp [runForwardAux, ih]

/-- Length of `epochRoundCounts` returned by `runForwardAux`. -/
@[simp]
theorem runForwardAux_epochRoundCounts_length (G : WeightedSetSystem α) (ε : ℝ)
    (layers : List (Finset α)) (st : ForwardState α) :
    (runForwardAux G ε layers st).epochRoundCounts.length = layers.length := by
  induction layers generalizing st with
  | nil => simp [runForwardAux]
  | cons Z rest ih => simp [runForwardAux, ih]

/-- Full forward phase of Algorithm 1 (`ParaMinSC-SNC`, Lines 1–16, `main.tex:240-257`). -/
noncomputable def runForward (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) : ForwardTrace α :=
  runForwardAux G ε (layerDecomp G.toSetSystem τ) (initForwardState G)

/-- Length of `epochSets` returned by `runForward`. -/
@[simp]
theorem runForward_epochSets_length (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) :
    (runForward G τ ε).epochSets.length = (layerDecomp G.toSetSystem τ).length :=
  runForwardAux_epochSets_length G ε _ _

/-- Length of `frontiers` returned by `runForward`. -/
@[simp]
theorem runForward_frontiers_length (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) :
    (runForward G τ ε).frontiers.length = (layerDecomp G.toSetSystem τ).length :=
  runForwardAux_frontiers_length G ε _ _

/-- Length of `epochRoundCounts` returned by `runForward`. -/
@[simp]
theorem runForward_epochRoundCounts_length (G : WeightedSetSystem α) (τ : ℕ) (ε : ℝ) :
    (runForward G τ ε).epochRoundCounts.length = (layerDecomp G.toSetSystem τ).length :=
  runForwardAux_epochRoundCounts_length G ε _ _

/-- Total forward rounds `∑_{k=1}^L T_k` across all epochs. -/
def ForwardTrace.totalRounds (tr : ForwardTrace α) : ℕ :=
  tr.epochRoundCounts.sum

omit [DecidableEq α] in
/-- Sum formula for `ForwardTrace.totalRounds`. -/
theorem ForwardTrace.totalRounds_eq_sum (tr : ForwardTrace α) :
    tr.totalRounds = tr.epochRoundCounts.sum := by
  unfold totalRounds
  rfl

/-- Coverage target `Q_k = ⋃_{j ≥ k} (U(C_j) ∩ ⋃_{i ≥ j} Z_i)` (`eq0115-1`, `main.tex:269`). -/
def layerCoverTarget (layers : List (Finset α)) (C : List (Finset (Finset α))) (k : ℕ) :
    Finset α :=
  ((List.finRange (min layers.length C.length)).drop k).foldr
    (fun j acc => (coverUnion C[j.1] ∩ upperUnion layers j.1) ∪ acc) ∅

/-- Membership characterization for `layerCoverTarget`. -/
theorem mem_layerCoverTarget_iff {layers : List (Finset α)} {C : List (Finset (Finset α))}
    {k : ℕ} {e : α} :
    e ∈ layerCoverTarget layers C k ↔
      ∃ j : Fin (min layers.length C.length),
        k ≤ j.1 ∧ e ∈ coverUnion C[j.1] ∧ e ∈ upperUnion layers j.1 := by
  unfold layerCoverTarget
  have hfold : ∀ (l : List (Fin (min layers.length C.length))),
      e ∈ l.foldr (fun j acc => (coverUnion C[j.1] ∩ upperUnion layers j.1) ∪ acc) ∅ ↔
        ∃ j ∈ l, e ∈ coverUnion C[j.1] ∧ e ∈ upperUnion layers j.1 := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldr_cons, Finset.mem_union, Finset.mem_inter, ih, List.mem_cons]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
        · exact ⟨a, Or.inl rfl, h1, h2⟩
        · exact ⟨j, Or.inr hj, h1, h2⟩
      · rintro ⟨j, rfl | hj, h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨j, hj, h1, h2⟩
  rw [hfold]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    have hidx : k ≤ j.1 := by
      have hmem := (List.mem_iff_getElem).mp hj
      obtain ⟨i, hi, heq⟩ := hmem
      rw [List.getElem_drop, List.getElem_finRange] at heq
      have hval : j.1 = k + i := congrArg Fin.val heq.symm
      omega
    exact ⟨j, hidx, h1, h2⟩
  · rintro ⟨j, hj, h1, h2⟩
    refine ⟨j, ?_, h1, h2⟩
    rw [List.mem_iff_getElem]
    refine ⟨j.1 - k, ?_, ?_⟩
    · rw [List.length_drop, List.length_finRange]
      omega
    · rw [List.getElem_drop, List.getElem_finRange]
      ext
      simp only [Fin.val_cast]
      omega

end ForwardDefinitions

section ForwardAnalysis

variable {α : Type*} [DecidableEq α]

/-- Loop invariant maintained throughout the forward phase of Algorithm 1. -/
structure ForwardInv (G : WeightedSetSystem α) (ε : ℝ) (st : ForwardState α) : Prop where
  /-- Picked sets form a subcollection of `G.sets`. -/
  picked_subset : st.picked ⊆ G.sets
  /-- `X'` is the set of elements not yet covered by `A`. -/
  uncovered_eq : st.uncovered = G.ground \ coverUnion st.picked
  /-- `S'` is the set of unpicked sets. -/
  remaining_eq : st.remaining = G.sets \ st.picked
  /-- Dual variables are nonnegative everywhere. -/
  dual_nonneg : ∀ e, 0 ≤ st.dual e
  /-- Dual variables vanish outside `G.ground`. -/
  dual_zero_outside : ∀ e, e ∉ G.ground → st.dual e = 0
  /-- Every picked set is nearly tight: `(1 - ε) w(S) ≤ ∑_{e ∈ S ∩ X} y(e)`. -/
  dual_lower_picked : ∀ S ∈ st.picked, (1 - ε) * G.weight S ≤ ∑ e ∈ S ∩ G.ground, st.dual e
  /-- Dual feasibility holds for every set in `G.sets`: `∑_{e ∈ S ∩ X} y(e) ≤ w(S)`. -/
  dual_upper_all : ∀ S ∈ G.sets, ∑ e ∈ S ∩ G.ground, st.dual e ≤ G.weight S
  /-- Every remaining positive-weight set still has residual weight strictly above `ε w(S)`. -/
  remaining_strict : ∀ S ∈ st.remaining, 0 < G.weight S →
    ε * G.weight S < residualWeight G st.dual S

/-- The initial state satisfies `ForwardInv` whenever weights are nonnegative and `ε < 1`. -/
theorem forwardInv_init (G : WeightedSetSystem α) {ε : ℝ} (hε1 : ε < 1)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) :
    ForwardInv G ε (initForwardState G) where
  picked_subset := Finset.empty_subset _
  uncovered_eq := by simp [initForwardState]
  remaining_eq := by simp [initForwardState]
  dual_nonneg := fun _ => le_rfl
  dual_zero_outside := fun _ _ => rfl
  dual_lower_picked := fun _ h => absurd h (Finset.notMem_empty _)
  dual_upper_all := fun S hS => by simpa [initForwardState] using hw S hS
  remaining_strict := fun S _ hpos => by
    simp only [initForwardState, residualWeight, Finset.sum_const_zero, sub_zero]
    nlinarith

private theorem residualWeight_add_on (G : WeightedSetSystem α) (y : α → ℝ) (U : Finset α)
    (hU : U ⊆ G.ground) (δ : ℝ) (S : Finset α) :
    residualWeight G (fun e => if e ∈ U then y e + δ else y e) S =
      residualWeight G y S - δ * ((S ∩ U).card : ℝ) := by
  unfold residualWeight
  have hsum : ∑ e ∈ S ∩ G.ground, (if e ∈ U then y e + δ else y e) =
      (∑ e ∈ S ∩ G.ground, y e) + δ * ((S ∩ U).card : ℝ) := by
    have hsplit : ∀ e ∈ S ∩ G.ground,
        (if e ∈ U then y e + δ else y e) = y e + (if e ∈ U then δ else 0) := by
      intro e _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfilt : (S ∩ G.ground).filter (· ∈ U) = S ∩ U := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨⟨heS, _⟩, heU⟩ => ⟨heS, heU⟩, fun ⟨heS, heU⟩ => ⟨⟨heS, hU heU⟩, heU⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hsum]
  ring

private theorem epochInitialStep_nonneg {G : WeightedSetSystem α} {ε : ℝ} {Z : Finset α}
    {st : ForwardState α} (hinv : ForwardInv G ε st) :
    0 ≤ epochInitialStep G Z st := by
  unfold epochInitialStep
  dsimp only
  split_ifs with hne
  · rw [Finset.le_inf'_iff]
    intro S hS
    have hSrem : S ∈ st.remaining := (Finset.mem_filter.mp hS).1
    have hSG : S ∈ G.sets := by
      rw [hinv.remaining_eq] at hSrem
      exact (Finset.mem_sdiff.mp hSrem).1
    have hrw : 0 ≤ residualWeight G st.dual S := sub_nonneg.mpr (hinv.dual_upper_all S hSG)
    exact div_nonneg hrw (Nat.cast_nonneg _)
  · exact le_rfl

private theorem epochInitialStep_gt {G : WeightedSetSystem α} {ε wMin : ℝ} {Z : Finset α}
    {st : ForwardState α} (hcov : G.Coverable) (hZ : Z ⊆ G.ground) (hinv : ForwardInv G ε st)
    (hε0 : 0 < ε) (hwMin : 0 < wMin) (hw : ∀ S ∈ G.sets, wMin ≤ G.weight S)
    (hneF : (st.uncovered ∩ Z).Nonempty) :
    ε * wMin / (G.ground.card : ℝ) < epochInitialStep G Z st := by
  obtain ⟨e₀, he₀⟩ := hneF
  have he₀Unc : e₀ ∈ st.uncovered := (Finset.mem_inter.mp he₀).1
  have he₀G : e₀ ∈ G.ground := hZ (Finset.mem_inter.mp he₀).2
  obtain ⟨S₀, hS₀G, he₀S₀⟩ := mem_coverUnion_iff.mp ((G.toSetSystem.coverable_iff).mp hcov he₀G)
  have hS₀notP : S₀ ∉ st.picked := by
    intro hP
    rw [hinv.uncovered_eq] at he₀Unc
    exact (Finset.mem_sdiff.mp he₀Unc).2 (mem_coverUnion_iff.mpr ⟨S₀, hP, he₀S₀⟩)
  have hS₀rem : S₀ ∈ st.remaining := by
    rw [hinv.remaining_eq]
    exact Finset.mem_sdiff.mpr ⟨hS₀G, hS₀notP⟩
  have hactive : (st.remaining.filter fun S => (S ∩ (st.uncovered ∩ Z)).Nonempty).Nonempty :=
    ⟨S₀, Finset.mem_filter.mpr ⟨hS₀rem, ⟨e₀, Finset.mem_inter.mpr ⟨he₀S₀, he₀⟩⟩⟩⟩
  unfold epochInitialStep
  simp only [hactive, ↓reduceDIte, Finset.lt_inf'_iff]
  intro S hS
  have hSrem : S ∈ st.remaining := (Finset.mem_filter.mp hS).1
  have hSne : (S ∩ (st.uncovered ∩ Z)).Nonempty := (Finset.mem_filter.mp hS).2
  have hSG : S ∈ G.sets := by
    rw [hinv.remaining_eq] at hSrem
    exact (Finset.mem_sdiff.mp hSrem).1
  have hwS : wMin ≤ G.weight S := hw S hSG
  have hstr : ε * G.weight S < residualWeight G st.dual S :=
    hinv.remaining_strict S hSrem (lt_of_lt_of_le hwMin hwS)
  have hnum : ε * wMin < residualWeight G st.dual S :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hwS hε0.le) hstr
  have hcardPos : (0 : ℝ) < ((S ∩ (st.uncovered ∩ Z)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
  have hcardLe : ((S ∩ (st.uncovered ∩ Z)).card : ℝ) ≤ (G.ground.card : ℝ) := by
    exact_mod_cast Finset.card_le_card
      ((Finset.inter_subset_right).trans ((Finset.inter_subset_right).trans hZ))
  calc ε * wMin / (G.ground.card : ℝ)
      ≤ ε * wMin / ((S ∩ (st.uncovered ∩ Z)).card : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hcardPos hcardLe
    _ < residualWeight G st.dual S / ((S ∩ (st.uncovered ∩ Z)).card : ℝ) :=
        div_lt_div_of_pos_right hnum hcardPos

private theorem epochIter_picked_mono (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ)
    (st : ForwardState α) {a b : ℕ} (hab : a ≤ b) :
    (epochIter G Z q ε a st).picked ⊆ (epochIter G Z q ε b st).picked := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [epochIter_succ]
    split_ifs
    · exact Finset.subset_union_left
    · exact Finset.Subset.rfl

private theorem epochIter_uncovered_anti (G : WeightedSetSystem α) (Z : Finset α) (q ε : ℝ)
    (st : ForwardState α) {a b : ℕ} (hab : a ≤ b) :
    (epochIter G Z q ε b st).uncovered ⊆ (epochIter G Z q ε a st).uncovered := by
  induction hab with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    refine Finset.Subset.trans ?_ ih
    rw [epochIter_succ]
    split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.Subset.rfl

private theorem mem_stepPicked_iff {G : WeightedSetSystem α} {Z : Finset α} {q ε : ℝ} {t : ℕ}
    {st : ForwardState α} {S : Finset α} :
    S ∈ stepPicked G Z q ε t st ↔
      S ∈ st.remaining ∧ residualWeight G (stepDual Z q ε t st) S ≤ ε * G.weight S := by
  classical
  simp [stepPicked]

private theorem forwardStep_inv {G : WeightedSetSystem α} {ε q : ℝ} {Z : Finset α}
    {stt : ForwardState α} {t : ℕ}
    (hZ : Z ⊆ G.ground) (hε0 : 0 < ε) (hq0 : 0 ≤ q)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S)
    (hinvt : ForwardInv G ε stt)
    (hqBound : t = 0 → ∀ S ∈ stt.remaining, (S ∩ (stt.uncovered ∩ Z)).Nonempty →
      q ≤ residualWeight G stt.dual S / ((S ∩ (stt.uncovered ∩ Z)).card : ℝ))
    (hzeroPicked : 0 < t → ∀ S ∈ G.sets, G.weight S = 0 → S ∈ stt.picked)
    (hacc : ∀ e ∈ stt.uncovered ∩ Z, ∑ i ∈ Finset.range t, alphaStep q ε i ≤ stt.dual e) :
    ForwardInv G ε (forwardStep G Z q ε t stt) ∧
    stt.picked ⊆ (forwardStep G Z q ε t stt).picked ∧
    (forwardStep G Z q ε t stt).uncovered ⊆ stt.uncovered ∧
    (∀ e, stt.dual e ≤ (forwardStep G Z q ε t stt).dual e) ∧
    (∀ e, (forwardStep G Z q ε t stt).dual e ≠ stt.dual e → e ∈ stt.uncovered ∩ Z) ∧
    (∀ e ∈ (forwardStep G Z q ε t stt).uncovered ∩ Z,
      ∑ i ∈ Finset.range (t + 1), alphaStep q ε i ≤ (forwardStep G Z q ε t stt).dual e) := by
  have hUsubG : stt.uncovered ∩ Z ⊆ G.ground := (Finset.inter_subset_right).trans hZ
  have hα0 : 0 ≤ alphaStep q ε t := alphaStep_nonneg hq0 hε0.le t
  have hC'rem : stepPicked G Z q ε t stt ⊆ stt.remaining := fun S hS => (mem_stepPicked_iff.mp hS).1
  have hC'G : stepPicked G Z q ε t stt ⊆ G.sets :=
    hC'rem.trans (by rw [hinvt.remaining_eq]; exact Finset.sdiff_subset)
  have hy'_ge : ∀ e, stt.dual e ≤ stepDual Z q ε t stt e := by
    intro e
    unfold stepDual
    split_ifs <;> linarith
  have hy'_eq_of_picked : ∀ S ∈ stt.picked, ∀ e ∈ S ∩ G.ground,
      stepDual Z q ε t stt e = stt.dual e := by
    intro S hSP e he
    have henot : e ∉ stt.uncovered := by
      rw [hinvt.uncovered_eq]
      intro hmem
      exact (Finset.mem_sdiff.mp hmem).2
        (mem_coverUnion_iff.mpr ⟨S, hSP, (Finset.mem_inter.mp he).1⟩)
    have henotU : e ∉ stt.uncovered ∩ Z := fun h => henot (Finset.mem_inter.mp h).1
    unfold stepDual
    simp only [henotU, ↓reduceIte]
  have hy'_upper : ∀ S ∈ G.sets, ∑ e ∈ S ∩ G.ground, stepDual Z q ε t stt e ≤ G.weight S := by
    intro S hSG
    by_cases hSP : S ∈ stt.picked
    · have hcongr : ∑ e ∈ S ∩ G.ground, stepDual Z q ε t stt e =
          ∑ e ∈ S ∩ G.ground, stt.dual e :=
        Finset.sum_congr rfl fun e he => hy'_eq_of_picked S hSP e he
      rw [hcongr]
      exact hinvt.dual_upper_all S hSG
    · have hSrem : S ∈ stt.remaining := by
        rw [hinvt.remaining_eq]
        exact Finset.mem_sdiff.mpr ⟨hSG, hSP⟩
      suffices hrw : 0 ≤ residualWeight G (stepDual Z q ε t stt) S by
        unfold residualWeight at hrw
        linarith
      have hrw_eq : residualWeight G (stepDual Z q ε t stt) S =
          residualWeight G stt.dual S -
            alphaStep q ε t * ((S ∩ (stt.uncovered ∩ Z)).card : ℝ) :=
        residualWeight_add_on G stt.dual (stt.uncovered ∩ Z) hUsubG (alphaStep q ε t) S
      rw [hrw_eq]
      cases t with
      | zero =>
        by_cases hSne : (S ∩ (stt.uncovered ∩ Z)).Nonempty
        · have hqle := hqBound rfl S hSrem hSne
          have hpos : (0 : ℝ) < ((S ∩ (stt.uncovered ∩ Z)).card : ℝ) :=
            Nat.cast_pos.mpr (Finset.card_pos.mpr hSne)
          rw [alphaStep_zero]
          have hmul : q * ((S ∩ (stt.uncovered ∩ Z)).card : ℝ) ≤ residualWeight G stt.dual S :=
            (le_div_iff₀ hpos).mp hqle
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          rw [hSne, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
          exact sub_nonneg.mpr (hinvt.dual_upper_all S hSG)
      | succ t' =>
        by_contra hneg
        push Not at hneg
        have hwSpos : 0 < G.weight S := by
          by_contra hle0
          have hw0 : G.weight S = 0 := le_antisymm (not_lt.mp hle0) (hw S hSG)
          exact hSP (hzeroPicked (Nat.succ_pos t') S hSG hw0)
        have hstr : ε * G.weight S < residualWeight G stt.dual S :=
          hinvt.remaining_strict S hSrem hwSpos
        have hbig : ε * G.weight S <
            alphaStep q ε (t' + 1) * ((S ∩ (stt.uncovered ∩ Z)).card : ℝ) := by
          linarith
        rw [alphaStep_succ_eq_mul_sum, mul_assoc] at hbig
        have hbig' : G.weight S <
            (∑ i ∈ Finset.range (t' + 1), alphaStep q ε i) *
              ((S ∩ (stt.uncovered ∩ Z)).card : ℝ) :=
          lt_of_mul_lt_mul_left hbig hε0.le
        have haccSum : (∑ i ∈ Finset.range (t' + 1), alphaStep q ε i) *
            ((S ∩ (stt.uncovered ∩ Z)).card : ℝ) ≤ ∑ e ∈ S ∩ G.ground, stt.dual e := by
          calc (∑ i ∈ Finset.range (t' + 1), alphaStep q ε i) *
                ((S ∩ (stt.uncovered ∩ Z)).card : ℝ)
              = ∑ _e ∈ S ∩ (stt.uncovered ∩ Z),
                  (∑ i ∈ Finset.range (t' + 1), alphaStep q ε i) := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ ∑ e ∈ S ∩ (stt.uncovered ∩ Z), stt.dual e :=
                Finset.sum_le_sum fun e he => hacc e (Finset.mem_inter.mp he).2
            _ ≤ ∑ e ∈ S ∩ G.ground, stt.dual e :=
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.inter_subset_inter_left hUsubG) fun e _ _ => hinvt.dual_nonneg e
        linarith [hinvt.dual_upper_all S hSG]
  have hinvNext : ForwardInv G ε (forwardStep G Z q ε t stt) :=
    { picked_subset := Finset.union_subset hinvt.picked_subset hC'G
      uncovered_eq := by
        change stt.uncovered \ coverUnion (stepPicked G Z q ε t stt) =
          G.ground \ coverUnion (stt.picked ∪ stepPicked G Z q ε t stt)
        rw [hinvt.uncovered_eq, coverUnion_union]
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      remaining_eq := by
        change stt.remaining \ stepPicked G Z q ε t stt =
          G.sets \ (stt.picked ∪ stepPicked G Z q ε t stt)
        rw [hinvt.remaining_eq]
        ext S
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      dual_nonneg := fun e => (hinvt.dual_nonneg e).trans (hy'_ge e)
      dual_zero_outside := fun e he => by
        have henot : e ∉ stt.uncovered ∩ Z := fun h => he (hUsubG h)
        change stepDual Z q ε t stt e = 0
        unfold stepDual
        simp only [henot, ↓reduceIte]
        exact hinvt.dual_zero_outside e he
      dual_lower_picked := fun S hS => by
        rcases Finset.mem_union.mp hS with hSP | hSC'
        · have hcongr : ∑ e ∈ S ∩ G.ground, stepDual Z q ε t stt e =
              ∑ e ∈ S ∩ G.ground, stt.dual e :=
            Finset.sum_congr rfl fun e he => hy'_eq_of_picked S hSP e he
          change (1 - ε) * G.weight S ≤ ∑ e ∈ S ∩ G.ground, stepDual Z q ε t stt e
          rw [hcongr]
          exact hinvt.dual_lower_picked S hSP
        · have hle : residualWeight G (stepDual Z q ε t stt) S ≤ ε * G.weight S :=
            (mem_stepPicked_iff.mp hSC').2
          unfold residualWeight at hle
          change (1 - ε) * G.weight S ≤ ∑ e ∈ S ∩ G.ground, stepDual Z q ε t stt e
          linarith
      dual_upper_all := hy'_upper
      remaining_strict := fun S hS _ => by
        obtain ⟨hSrem, hSnotC'⟩ := Finset.mem_sdiff.mp hS
        by_contra hle
        push Not at hle
        exact hSnotC' (mem_stepPicked_iff.mpr ⟨hSrem, hle⟩) }
  refine ⟨hinvNext, Finset.subset_union_left, Finset.sdiff_subset, hy'_ge, ?_, ?_⟩
  · intro e hne
    by_contra hnot
    apply hne
    change stepDual Z q ε t stt e = stt.dual e
    unfold stepDual
    simp only [hnot, ↓reduceIte]
  · intro e he
    have heStt : e ∈ stt.uncovered ∩ Z :=
      Finset.inter_subset_inter_right Finset.sdiff_subset he
    rw [Finset.sum_range_succ]
    change _ ≤ stepDual Z q ε t stt e
    unfold stepDual
    simp only [heStt, ↓reduceIte]
    linarith [hacc e heStt]

private theorem epochIter_inv {G : WeightedSetSystem α} {ε : ℝ} {Z : Finset α}
    {st : ForwardState α} (hZ : Z ⊆ G.ground) (hε0 : 0 < ε)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S) (hinv : ForwardInv G ε st) :
    ∀ t : ℕ,
      let q := epochInitialStep G Z st
      let stt := epochIter G Z q ε t st
      ForwardInv G ε stt ∧
      st.picked ⊆ stt.picked ∧
      stt.uncovered ⊆ st.uncovered ∧
      (∀ e, st.dual e ≤ stt.dual e) ∧
      (∀ e, stt.dual e ≠ st.dual e → e ∈ st.uncovered ∩ Z) ∧
      (∀ e ∈ stt.uncovered ∩ Z, ∑ i ∈ Finset.range t, alphaStep q ε i ≤ stt.dual e) := by
  intro t
  set q := epochInitialStep G Z st
  have hq0 : 0 ≤ q := epochInitialStep_nonneg hinv
  induction t with
  | zero =>
    simp only [epochIter_zero, Finset.range_zero, Finset.sum_empty]
    exact ⟨hinv, Finset.Subset.rfl, Finset.Subset.rfl, fun _ => le_rfl,
      fun _ h => absurd rfl h, fun e _ => hinv.dual_nonneg e⟩
  | succ t ih =>
    obtain ⟨hinvt, hpSub, huSub, hdLe, hdSupp, hacc⟩ := ih
    dsimp only
    rw [epochIter_succ]
    by_cases hne : ((epochIter G Z q ε t st).uncovered ∩ Z).Nonempty
    · simp only [hne, ↓reduceIte]
      have hqBound : t = 0 → ∀ S ∈ (epochIter G Z q ε t st).remaining,
          (S ∩ ((epochIter G Z q ε t st).uncovered ∩ Z)).Nonempty →
          q ≤ residualWeight G (epochIter G Z q ε t st).dual S /
            ((S ∩ ((epochIter G Z q ε t st).uncovered ∩ Z)).card : ℝ) := by
        rintro rfl S hSrem hSne
        rw [epochIter_zero] at hSrem hSne ⊢
        have hSact : S ∈ st.remaining.filter fun T => (T ∩ (st.uncovered ∩ Z)).Nonempty :=
          Finset.mem_filter.mpr ⟨hSrem, hSne⟩
        have hactNe : (st.remaining.filter fun T =>
            (T ∩ (st.uncovered ∩ Z)).Nonempty).Nonempty := ⟨S, hSact⟩
        change epochInitialStep G Z st ≤ _
        unfold epochInitialStep
        simp only [hactNe, ↓reduceDIte]
        exact Finset.inf'_le _ hSact
      have hzeroPicked : 0 < t → ∀ S ∈ G.sets, G.weight S = 0 →
          S ∈ (epochIter G Z q ε t st).picked := by
        intro htpos S hSG hw0
        by_cases hSP0 : S ∈ st.picked
        · exact hpSub hSP0
        · have hSrem0 : S ∈ st.remaining := by
            rw [hinv.remaining_eq]
            exact Finset.mem_sdiff.mpr ⟨hSG, hSP0⟩
          have hne0 : (st.uncovered ∩ Z).Nonempty :=
            hne.mono (Finset.inter_subset_inter_right huSub)
          have hpicked1 : S ∈ (epochIter G Z q ε 1 st).picked := by
            rw [epochIter_succ, epochIter_zero]
            simp only [hne0, ↓reduceIte]
            refine Finset.mem_union_right _ (mem_stepPicked_iff.mpr ⟨hSrem0, ?_⟩)
            rw [hw0, mul_zero]
            unfold residualWeight
            rw [hw0, zero_sub, neg_nonpos]
            refine Finset.sum_nonneg fun e _ => ?_
            unfold stepDual
            split_ifs
            · linarith [hinv.dual_nonneg e, alphaStep_nonneg hq0 hε0.le 0]
            · exact hinv.dual_nonneg e
          exact epochIter_picked_mono G Z q ε st htpos hpicked1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        forwardStep_inv hZ hε0 hq0 hw hinvt hqBound hzeroPicked hacc
      refine ⟨h1, hpSub.trans h2, h3.trans huSub, fun e => (hdLe e).trans (h4 e), ?_, h6⟩
      intro e hne'
      by_cases hchg : (forwardStep G Z q ε t (epochIter G Z q ε t st)).dual e ≠
          (epochIter G Z q ε t st).dual e
      · exact Finset.inter_subset_inter_right huSub (h5 e hchg)
      · push Not at hchg
        exact hdSupp e (hchg ▸ hne')
    · simp only [hne, ↓reduceIte]
      refine ⟨hinvt, hpSub, huSub, hdLe, hdSupp, ?_⟩
      intro e he
      exact absurd ⟨e, he⟩ hne

/-- **Termination and Lemma 3.3 (`lem2`, `main.tex:529-540`) for a single epoch** under positive
weights `0 < wMin ≤ w(S) ≤ wMax`: the epoch covers `Z` and executes at most
`log_{1+ε}(n w_max / (ε w_min)) + 1` rounds. -/
theorem epoch_terminates_and_rounds_le {G : WeightedSetSystem α} {ε wMin wMax : ℝ} {Z : Finset α}
    {st : ForwardState α} (hcov : G.Coverable) (hZ : Z ⊆ G.ground) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hwMin : 0 < wMin) (hwLo : ∀ S ∈ G.sets, wMin ≤ G.weight S)
    (hwHi : ∀ S ∈ G.sets, G.weight S ≤ wMax) (hinv : ForwardInv G ε st) :
    let res := runEpoch G ε Z st
    ¬ (res.state.uncovered ∩ Z).Nonempty ∧
    (G.ground.Nonempty →
      (res.rounds : ℝ) ≤
        Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)) + 1) := by
  have hw0 : ∀ S ∈ G.sets, 0 ≤ G.weight S := fun S hS => hwMin.le.trans (hwLo S hS)
  set q := epochInitialStep G Z st
  have hbound : ∀ T : ℕ, 1 ≤ T → ((epochIter G Z q ε (T - 1) st).uncovered ∩ Z).Nonempty →
      ((T : ℝ) - 1) < Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)) := by
    intro T hT hnePrev
    have hinvPrev := epochIter_inv hZ hε0 hw0 hinv (T - 1)
    have hne0 : (st.uncovered ∩ Z).Nonempty :=
      hnePrev.mono (Finset.inter_subset_inter_right hinvPrev.2.2.1)
    have hqgt : ε * wMin / (G.ground.card : ℝ) < q :=
      epochInitialStep_gt hcov hZ hinv hε0 hwMin hwLo hne0
    obtain ⟨e, hePrev⟩ := hnePrev
    have heG : e ∈ G.ground := hZ (Finset.mem_inter.mp hePrev).2
    obtain ⟨S, hSG, heS⟩ := mem_coverUnion_iff.mp ((G.toSetSystem.coverable_iff).mp hcov heG)
    have hinvT := epochIter_inv hZ hε0 hw0 hinv T
    have hTeq : T = (T - 1) + 1 := (Nat.sub_add_cancel hT).symm
    have hdualT : q * (1 + ε) ^ (T - 1) ≤ (epochIter G Z q ε T st).dual e := by
      have hstep : (epochIter G Z q ε T st).dual e =
          (epochIter G Z q ε (T - 1) st).dual e + alphaStep q ε (T - 1) := by
        conv_lhs => rw [hTeq, epochIter_succ]
        have hne' : ((epochIter G Z q ε (T - 1) st).uncovered ∩ Z).Nonempty := ⟨e, hePrev⟩
        simp only [hne', ↓reduceIte]
        change stepDual Z q ε (T - 1) (epochIter G Z q ε (T - 1) st) e = _
        unfold stepDual
        simp only [hePrev, ↓reduceIte]
      rw [hstep, ← sum_alphaStep q ε (T - 1), Finset.sum_range_succ]
      linarith [hinvPrev.2.2.2.2.2 e hePrev]
    have hdualLe : (epochIter G Z q ε T st).dual e ≤ wMax := by
      calc (epochIter G Z q ε T st).dual e
          ≤ ∑ x ∈ S ∩ G.ground, (epochIter G Z q ε T st).dual x :=
            Finset.single_le_sum (fun x _ => hinvT.1.dual_nonneg x)
              (Finset.mem_inter.mpr ⟨heS, heG⟩)
        _ ≤ G.weight S := hinvT.1.dual_upper_all S hSG
        _ ≤ wMax := hwHi S hSG
    have hnPos : (0 : ℝ) < G.ground.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, heG⟩)
    have hwMaxPos : 0 < wMax := lt_of_lt_of_le hwMin ((hwLo S hSG).trans (hwHi S hSG))
    have hpow : (1 + ε) ^ (T - 1) < (G.ground.card : ℝ) * wMax / (ε * wMin) := by
      have h1 : q * (1 + ε) ^ (T - 1) ≤ wMax := hdualT.trans hdualLe
      have hpowPos : (0 : ℝ) < (1 + ε) ^ (T - 1) := by positivity
      have h2 : (ε * wMin / (G.ground.card : ℝ)) * (1 + ε) ^ (T - 1) < wMax :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_right hqgt hpowPos) h1
      rw [lt_div_iff₀ (mul_pos hε0 hwMin)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ hnPos] at h2
      linarith
    have hb : 1 < 1 + ε := by linarith
    have hargPos : 0 < (G.ground.card : ℝ) * wMax / (ε * wMin) :=
      div_pos (mul_pos hnPos hwMaxPos) (mul_pos hε0 hwMin)
    rw [Real.lt_logb_iff_rpow_lt hb hargPos]
    have hcast : ((T : ℝ) - 1) = ((T - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hT, Nat.cast_one]
    rw [hcast, Real.rpow_natCast]
    exact hpow
  have hex : ∃ T, ¬ ((epochIter G Z q ε T st).uncovered ∩ Z).Nonempty := by
    let B := Nat.floor (Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin))) + 2
    refine ⟨B, ?_⟩
    by_contra hneB
    have hnePrev : ((epochIter G Z q ε (B - 1) st).uncovered ∩ Z).Nonempty :=
      hneB.mono (Finset.inter_subset_inter_right
        (epochIter_uncovered_anti G Z q ε st (Nat.sub_le B 1)))
    have hlt := hbound B (by omega) hnePrev
    have hfl := Nat.lt_floor_add_one (Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)))
    have hBcast : (B : ℝ) =
        (Nat.floor (Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin))) : ℝ) + 2 := by
      dsimp only [B]
      push_cast
      ring
    linarith
  have hTdef : epochRounds G Z q ε st = Nat.find hex := by
    unfold epochRounds
    simp only [hex, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · dsimp only [runEpoch]
    rw [hTdef]
    exact Nat.find_spec hex
  · intro hGne
    dsimp only [runEpoch]
    rw [hTdef]
    by_cases h0 : Nat.find hex = 0
    · rw [h0, Nat.cast_zero]
      obtain ⟨e₀, he₀⟩ := hGne
      obtain ⟨S₀, hS₀G, _⟩ := mem_coverUnion_iff.mp ((G.toSetSystem.coverable_iff).mp hcov he₀)
      have hwMaxGe : wMin ≤ wMax := (hwLo S₀ hS₀G).trans (hwHi S₀ hS₀G)
      have hnGe : (1 : ℝ) ≤ G.ground.card := by
        exact_mod_cast Finset.one_le_card.mpr ⟨e₀, he₀⟩
      have harg : 1 ≤ (G.ground.card : ℝ) * wMax / (ε * wMin) := by
        rw [le_div_iff₀ (mul_pos hε0 hwMin)]
        nlinarith
      have hlog0 : 0 ≤ Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)) :=
        Real.logb_nonneg (by linarith) harg
      linarith
    · have hpos : 1 ≤ Nat.find hex := Nat.pos_of_ne_zero h0
      have hnePrev : ((epochIter G Z q ε (Nat.find hex - 1) st).uncovered ∩ Z).Nonempty := by
        by_contra hdone
        exact Nat.find_min hex (Nat.sub_lt hpos Nat.one_pos) hdone
      have hlt := hbound (Nat.find hex) hpos hnePrev
      linarith

/-- Uniform-zero-weight epoch termination: when all sets have weight `0`, each epoch covers `Z`
in at most `1` round. -/
theorem epoch_terminates_zero_weights {G : WeightedSetSystem α} {ε : ℝ} {Z : Finset α}
    {st : ForwardState α} (hcov : G.Coverable) (hZ : Z ⊆ G.ground) (hε0 : 0 < ε)
    (hw0 : ∀ S ∈ G.sets, G.weight S = 0) (hinv : ForwardInv G ε st) :
    let res := runEpoch G ε Z st
    ¬ (res.state.uncovered ∩ Z).Nonempty ∧ res.rounds ≤ 1 := by
  set q := epochInitialStep G Z st
  have hdone1 : ¬ ((epochIter G Z q ε 1 st).uncovered ∩ Z).Nonempty := by
    rw [epochIter_succ, epochIter_zero]
    by_cases hne0 : (st.uncovered ∩ Z).Nonempty
    · simp only [hne0, ↓reduceIte]
      intro ⟨e, he⟩
      obtain ⟨heSdiff, heZ⟩ := Finset.mem_inter.mp he
      obtain ⟨heUnc, heNotCov⟩ := Finset.mem_sdiff.mp heSdiff
      obtain ⟨S, hSG, heS⟩ := mem_coverUnion_iff.mp ((G.toSetSystem.coverable_iff).mp hcov (hZ heZ))
      have hSnotP : S ∉ st.picked := by
        intro hP
        rw [hinv.uncovered_eq] at heUnc
        exact (Finset.mem_sdiff.mp heUnc).2 (mem_coverUnion_iff.mpr ⟨S, hP, heS⟩)
      have hSrem : S ∈ st.remaining := by
        rw [hinv.remaining_eq]
        exact Finset.mem_sdiff.mpr ⟨hSG, hSnotP⟩
      have hq0 : 0 ≤ q := epochInitialStep_nonneg hinv
      have hSC' : S ∈ stepPicked G Z q ε 0 st := by
        refine mem_stepPicked_iff.mpr ⟨hSrem, ?_⟩
        rw [hw0 S hSG, mul_zero]
        unfold residualWeight
        rw [hw0 S hSG, zero_sub, neg_nonpos]
        refine Finset.sum_nonneg fun x _ => ?_
        unfold stepDual
        split_ifs
        · linarith [hinv.dual_nonneg x, alphaStep_nonneg hq0 hε0.le 0]
        · exact hinv.dual_nonneg x
      exact heNotCov (mem_coverUnion_iff.mpr ⟨S, hSC', heS⟩)
    · simp only [hne0, ↓reduceIte, not_false_eq_true]
  have hex : ∃ T, ¬ ((epochIter G Z q ε T st).uncovered ∩ Z).Nonempty := ⟨1, hdone1⟩
  have hTdef : epochRounds G Z q ε st = Nat.find hex := by
    unfold epochRounds
    simp only [hex, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · dsimp only [runEpoch]
    rw [hTdef]
    exact Nat.find_spec hex
  · dsimp only [runEpoch]
    rw [hTdef]
    exact Nat.find_min' hex hdone1

private theorem runForwardAux_spec {G : WeightedSetSystem α} {ε : ℝ}
    (hε0 : 0 < ε)
    (hw : ∀ S ∈ G.sets, 0 ≤ G.weight S)
    (hterm : ∀ Z ⊆ G.ground, ∀ st, ForwardInv G ε st →
      ¬ ((runEpoch G ε Z st).state.uncovered ∩ Z).Nonempty)
    (layers : List (Finset α)) (hsub : ∀ Z ∈ layers, Z ⊆ G.ground)
    (st : ForwardState α) (hinv : ForwardInv G ε st) :
    let tr := runForwardAux G ε layers st
    ForwardInv G ε tr.finalState ∧
    tr.epochSets.length = layers.length ∧
    tr.frontiers.length = layers.length ∧
    tr.epochRoundCounts.length = layers.length ∧
    st.picked ⊆ tr.finalState.picked ∧
    tr.finalState.picked =
      st.picked ∪ tr.epochSets.foldr (· ∪ ·) ∅ ∧
    (∀ k (hk : k < layers.length),
      tr.frontiers[k]'(by simp [tr, hk]) ⊆ layers[k] ∧
      (∀ e ∈ tr.frontiers[k]'(by simp [tr, hk]), e ∉ coverUnion st.picked) ∧
      (∀ j (hj : j < k), ∀ S ∈ tr.epochSets[j]'(by simp [tr]; omega),
        ∀ e ∈ tr.frontiers[k]'(by simp [tr, hk]), e ∉ S)) ∧
    (∀ e ∈ upperUnion layers 0, e ∉ tr.finalState.uncovered) ∧
    (∀ e, tr.finalState.dual e ≠ st.dual e →
      ∃ k : Fin layers.length, e ∈ tr.frontiers[k.1]'(by simp [tr])) ∧
    (∀ (idx : ℕ) (hidx : idx < layers.length) (x : α), x ∈ layers[idx] →
      x ∈ coverUnion st.picked ∨
        ∃ j : Fin layers.length,
          j.1 ≤ idx ∧ x ∈ coverUnion (tr.epochSets[j.1]'(by simp [tr]))) := by
  induction layers generalizing st with
  | nil =>
    refine ⟨hinv, rfl, rfl, rfl, Finset.Subset.rfl, by simp [runForwardAux],
      fun k hk => absurd hk (Nat.not_lt_zero k), fun e he => by simp at he,
      fun _ hne => absurd rfl hne, fun _ hidx => absurd hidx (Nat.not_lt_zero _)⟩
  | cons Z rest ih =>
    have hZG : Z ⊆ G.ground := hsub Z (List.mem_cons_self ..)
    have hrestG : ∀ W ∈ rest, W ⊆ G.ground := fun W hW => hsub W (List.mem_cons_of_mem Z hW)
    set res := runEpoch G ε Z st
    have hresInv := epochIter_inv hZG hε0 hw hinv (epochRounds G Z (epochInitialStep G Z st) ε st)
    have hresDone : ¬ (res.state.uncovered ∩ Z).Nonempty := hterm Z hZG st hinv
    obtain ⟨hfinInv, hlenC, hlenF, hlenR, hpickTail, hpickEq, hfrontTail, hcovTail, hdualTail,
      hcovByTail⟩ := ih hrestG res.state hresInv.1
    set tail := runForwardAux G ε rest res.state
    have htr_eq : runForwardAux G ε (Z :: rest) st =
        ⟨tail.finalState, res.pickedSets :: tail.epochSets, res.frontier :: tail.frontiers,
         res.rounds :: tail.epochRoundCounts⟩ := rfl
    have hresPickEq : res.state.picked = st.picked ∪ res.pickedSets := by
      dsimp only [res, runEpoch]
      exact (Finset.union_sdiff_of_subset hresInv.2.1).symm
    refine ⟨hfinInv, by simp [htr_eq, hlenC], by simp [htr_eq, hlenF], by simp [htr_eq, hlenR],
      hresInv.2.1.trans hpickTail, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [htr_eq, List.foldr_cons]
      rw [hpickEq, hresPickEq, Finset.union_assoc]
    · intro k hk
      cases k with
      | zero =>
        simp only [htr_eq, List.getElem_cons_zero]
        refine ⟨Finset.inter_subset_right, fun e he => ?_,
          fun j hj => absurd hj (Nat.not_lt_zero j)⟩
        have heUnc : e ∈ st.uncovered := (Finset.mem_inter.mp he).1
        rw [hinv.uncovered_eq] at heUnc
        exact (Finset.mem_sdiff.mp heUnc).2
      | succ k' =>
        have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
        obtain ⟨hsubF, hnotResP, hdisjPrev⟩ := hfrontTail k' hk'
        simp only [htr_eq, List.getElem_cons_succ]
        refine ⟨hsubF, ?_, ?_⟩
        · intro e he hcovSt
          exact hnotResP e he (coverUnion_mono hresInv.2.1 hcovSt)
        · intro j hj S hS e he
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero] at hS
            have hSP : S ∈ res.state.picked := by
              rw [hresPickEq]
              exact Finset.mem_union_right _ hS
            intro heS
            exact hnotResP e he (mem_coverUnion_iff.mpr ⟨S, hSP, heS⟩)
          | succ j' =>
            simp only [List.getElem_cons_succ] at hS
            exact hdisjPrev j' (Nat.lt_of_succ_lt_succ hj) S hS e he
    · intro e he
      rw [htr_eq]
      rw [upperUnion_zero_cons, Finset.mem_union] at he
      rcases he with heZ | heRest
      · intro heUncFin
        have hresUnc : res.state.uncovered = G.ground \ coverUnion res.state.picked :=
          hresInv.1.uncovered_eq
        have heUncRes : e ∈ res.state.uncovered := by
          rw [hfinInv.uncovered_eq] at heUncFin
          rw [hresUnc]
          exact Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp heUncFin).1, fun h =>
              (Finset.mem_sdiff.mp heUncFin).2 (coverUnion_mono hpickTail h)⟩
        exact hresDone ⟨e, Finset.mem_inter.mpr ⟨heUncRes, heZ⟩⟩
      · exact hcovTail e heRest
    · intro e hne
      rw [htr_eq] at hne
      by_cases hchg : res.state.dual e ≠ st.dual e
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hresInv.2.2.2.2.1 e hchg⟩
      · push Not at hchg
        have htailChg : tail.finalState.dual e ≠ res.state.dual e := by rwa [hchg]
        obtain ⟨k', hk'⟩ := hdualTail e htailChg
        exact ⟨k'.succ, hk'⟩
    · intro idx hidx x hx
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hx
        have hresUnc : res.state.uncovered = G.ground \ coverUnion res.state.picked :=
          hresInv.1.uncovered_eq
        have hnotUnc : x ∉ res.state.uncovered := fun h =>
          hresDone ⟨x, Finset.mem_inter.mpr ⟨h, hx⟩⟩
        rw [hresUnc, Finset.mem_sdiff] at hnotUnc
        have hxCov : x ∈ coverUnion res.state.picked := by
          by_contra hn
          exact hnotUnc ⟨hZG hx, hn⟩
        rw [hresPickEq, coverUnion_union, Finset.mem_union] at hxCov
        rcases hxCov with h0 | h1
        · exact Or.inl h0
        · exact Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, le_rfl, h1⟩
      | succ idx' =>
        simp only [List.getElem_cons_succ] at hx
        rcases hcovByTail idx' (Nat.lt_of_succ_lt_succ hidx) x hx with hresCov | ⟨j', hj', hjCov⟩
        · rw [hresPickEq, coverUnion_union, Finset.mem_union] at hresCov
          rcases hresCov with h0 | h1
          · exact Or.inl h0
          · exact Or.inr ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.zero_le _, h1⟩
        · exact Or.inr ⟨j'.succ, Nat.succ_le_succ hj', hjCov⟩

private theorem layerDecomp_mem_subset_ground {G : SetSystem α} {τ : ℕ} (hsnc : G.HasTauSNC τ) :
    ∀ Z ∈ layerDecomp G τ, Z ⊆ G.ground := by
  have hld := isLayerDecomp_layerDecomp hsnc
  intro Z hZ
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hZ
  intro e he
  rw [← hld.union_eq]
  exact mem_upperUnion_iff.mpr ⟨⟨j, hj⟩, Nat.zero_le _, he⟩

/-- Summary specification of `runForward G τ ε` under positive weights (or uniform-zero weights)
and `τ`-SNC: covers `G.ground`, preserves `ForwardInv`, satisfies Lemma 3.2(ii), and guarantees
disjointness of `F^k` from earlier epochs `C_j` (`j < k`) and `Q_0 = G.ground`. -/
theorem forward_spec {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw : (∀ S ∈ G.sets, 0 < G.weight S) ∨ (∀ S ∈ G.sets, G.weight S = 0)) :
    let layers := layerDecomp G.toSetSystem τ
    let tr := runForward G τ ε
    ForwardInv G ε tr.finalState ∧
    tr.epochSets.length = layers.length ∧
    tr.frontiers.length = layers.length ∧
    tr.epochRoundCounts.length = layers.length ∧
    G.IsCover tr.finalState.picked ∧
    tr.finalState.picked = tr.epochSets.foldr (· ∪ ·) ∅ ∧
    G.IsDualFeasible tr.finalState.dual ∧
    (∀ S ∈ tr.finalState.picked,
      (1 - ε) * G.weight S ≤ ∑ e ∈ S ∩ G.ground, tr.finalState.dual e ∧
      ∑ e ∈ S ∩ G.ground, tr.finalState.dual e ≤ G.weight S) ∧
    (∀ k (hk : k < (layerDecomp G.toSetSystem τ).length),
      tr.frontiers[k]'(by simp [tr, hk]) ⊆ (layerDecomp G.toSetSystem τ)[k] ∧
      ∀ j (hj : j < k), ∀ S ∈ tr.epochSets[j]'(by simp [tr]; omega),
        ∀ e ∈ tr.frontiers[k]'(by simp [tr, hk]), e ∉ S) ∧
    (∀ e ∈ G.ground, 0 < tr.finalState.dual e →
      ∃ k : Fin (layerDecomp G.toSetSystem τ).length, e ∈ tr.frontiers[k.1]'(by simp [tr])) ∧
    layerCoverTarget layers tr.epochSets 0 = G.ground := by
  have hw0 : ∀ S ∈ G.sets, 0 ≤ G.weight S := by
    rcases hw with hpos | hzero
    · exact fun S hS => (hpos S hS).le
    · exact fun S hS => (hzero S hS).ge
  have hterm : ∀ Z ⊆ G.ground, ∀ st, ForwardInv G ε st →
      ¬ ((runEpoch G ε Z st).state.uncovered ∩ Z).Nonempty := by
    intro Z hZG st hinv
    rcases hw with hpos | hzero
    · by_cases hSne : G.sets.Nonempty
      · let wMin := G.sets.inf' hSne G.weight
        let wMax := G.sets.sup' hSne G.weight
        have hwMinPos : 0 < wMin := (Finset.lt_inf'_iff hSne).mpr hpos
        have hwLo : ∀ S ∈ G.sets, wMin ≤ G.weight S := fun S hS => Finset.inf'_le _ hS
        have hwHi : ∀ S ∈ G.sets, G.weight S ≤ wMax := fun S hS => Finset.le_sup' _ hS
        exact (epoch_terminates_and_rounds_le hcov hZG hε0 hε1 hwMinPos hwLo hwHi hinv).1
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        have hGempty : G.ground = ∅ := by
          have hsub := G.toSetSystem.coverable_iff.mp hcov
          rw [hSne, coverUnion_empty, Finset.subset_empty] at hsub
          exact hsub
        have hZempty : Z = ∅ := Finset.subset_empty.mp (hGempty ▸ hZG)
        simp [hZempty]
    · exact (epoch_terminates_zero_weights hcov hZG hε0 hzero hinv).1
  have hld := isLayerDecomp_layerDecomp hsnc
  have hsubLayers := layerDecomp_mem_subset_ground hsnc
  have haux := runForwardAux_spec hε0 hw0 hterm
    (layerDecomp G.toSetSystem τ) hsubLayers (initForwardState G)
    (forwardInv_init G hε1 hw0)
  obtain ⟨hfinInv, hlenC, hlenF, hlenR, _, hpickEq, hfront, hcovU, hdualSupp, hcovBy⟩ := haux
  have hpickEq' : (runForward G τ ε).finalState.picked =
      (runForward G τ ε).epochSets.foldr (· ∪ ·) ∅ := by
    simpa [runForward, initForwardState] using hpickEq
  have hcover : G.IsCover (runForward G τ ε).finalState.picked := by
    refine G.toSetSystem.isCover_of_subset_coverUnion hfinInv.picked_subset ?_
    intro e he
    have hnotUnc := hcovU e (hld.union_eq.symm ▸ he)
    rw [hfinInv.uncovered_eq, Finset.mem_sdiff] at hnotUnc
    by_contra hnot
    exact hnotUnc ⟨he, hnot⟩
  refine ⟨hfinInv, hlenC, hlenF, hlenR, hcover, hpickEq',
    G.isDualFeasible_iff _ |>.mpr ⟨fun e _ => hfinInv.dual_nonneg e, hfinInv.dual_upper_all⟩,
    fun S hS =>
      ⟨hfinInv.dual_lower_picked S hS, hfinInv.dual_upper_all S (hfinInv.picked_subset hS)⟩,
    fun k hk => ⟨(hfront k hk).1, (hfront k hk).2.2⟩, ?_, ?_⟩
  · intro e _ hpos
    have hne :
        (runForwardAux G ε (layerDecomp G.toSetSystem τ) (initForwardState G)).finalState.dual e ≠
        (initForwardState G).dual e := by
      change (runForward G τ ε).finalState.dual e ≠ 0
      linarith
    exact hdualSupp e hne
  · ext e
    rw [mem_layerCoverTarget_iff]
    constructor
    · rintro ⟨j, _, _, heU⟩
      rw [← hld.union_eq]
      exact upperUnion_anti (Nat.zero_le j.1) heU
    · intro heG
      have heU0 : e ∈ upperUnion (layerDecomp G.toSetSystem τ) 0 := hld.union_eq.symm ▸ heG
      obtain ⟨r, _, her⟩ := mem_upperUnion_iff.mp heU0
      rcases hcovBy r.1 r.2 e her with hInit | ⟨j', hj', hjCov⟩
      · simp [initForwardState] at hInit
      · exact ⟨⟨j'.1, by rw [show (runForward G τ ε).epochSets.length =
            (layerDecomp G.toSetSystem τ).length from hlenC]; omega⟩,
          Nat.zero_le _, hjCov, mem_upperUnion_iff.mpr ⟨r, hj', her⟩⟩

/-- **Lemma 3.3 (`lem2`, `main.tex:529-540`)**: For every epoch `k ∈ {0, ..., L - 1}` of the
forward phase on a positive-weight coverable `τ`-SNC instance with `w_min ≤ w(S) ≤ w_max`, the
number of rounds `T_k` satisfies `T_k ≤ log_{1+ε}(n w_max / (ε w_min)) + 1`. -/
theorem lemma_lem2_epochRounds_le {G : WeightedSetSystem α} {τ : ℕ} {ε wMin wMax : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hwMin : 0 < wMin) (hwLo : ∀ S ∈ G.sets, wMin ≤ G.weight S)
    (hwHi : ∀ S ∈ G.sets, G.weight S ≤ wMax)
    (k : Fin (runForward G τ ε).epochRoundCounts.length) :
    ((runForward G τ ε).epochRoundCounts[k] : ℝ) ≤
      Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)) + 1 := by
  have hw0 : ∀ S ∈ G.sets, 0 ≤ G.weight S := fun S hS => hwMin.le.trans (hwLo S hS)
  have hld := isLayerDecomp_layerDecomp hsnc
  have hsubLayers := layerDecomp_mem_subset_ground hsnc
  have hGne : G.ground.Nonempty := by
    have hlen : (runForward G τ ε).epochRoundCounts.length = (layerDecomp G.toSetSystem τ).length :=
      (forward_spec hcov hsnc hε0 hε1 (Or.inl fun S hS => lt_of_lt_of_le hwMin (hwLo S hS))).2.2.2.1
    have hk := k.2
    have hpos : 0 < (layerDecomp G.toSetSystem τ).length := by omega
    obtain ⟨e, he⟩ := hld.nonempty 0 hpos
    exact ⟨e, hsubLayers _ (List.getElem_mem hpos) he⟩
  have haux : ∀ (ls : List (Finset α)) (st : ForwardState α),
      (∀ Z ∈ ls, Z ⊆ G.ground) → ForwardInv G ε st →
      ∀ j : Fin (runForwardAux G ε ls st).epochRoundCounts.length,
        ((runForwardAux G ε ls st).epochRoundCounts[j] : ℝ) ≤
          Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)) + 1 := by
    intro ls
    induction ls with
    | nil =>
      intro st _ _ j
      exact absurd j.2 (Nat.not_lt_zero _)
    | cons Z rest ih =>
      intro st hsub hinv j
      have hZG := hsub Z (List.mem_cons_self ..)
      have hres := epoch_terminates_and_rounds_le hcov hZG hε0 hε1 hwMin hwLo hwHi hinv
      have hresInv := epochIter_inv hZG hε0 hw0 hinv
        (epochRounds G Z (epochInitialStep G Z st) ε st)
      cases j using Fin.cases with
      | zero => exact hres.2 hGne
      | succ j' =>
        exact ih (runEpoch G ε Z st).state
          (fun W hW => hsub W (List.mem_cons_of_mem Z hW)) hresInv.1 j'
  exact haux (layerDecomp G.toSetSystem τ) (initForwardState G) hsubLayers
    (forwardInv_init G hε1 hw0) k

/-- Total forward rounds bound under positive weights (`main.tex:590`):
`∑_{k=1}^L T_k ≤ L * (log_{1+ε}(n w_max / (ε w_min)) + 1)`. -/
theorem forward_totalRounds_le {G : WeightedSetSystem α} {τ : ℕ} {ε wMin wMax : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hwMin : 0 < wMin) (hwLo : ∀ S ∈ G.sets, wMin ≤ G.weight S)
    (hwHi : ∀ S ∈ G.sets, G.weight S ≤ wMax) :
    ((runForward G τ ε).totalRounds : ℝ) ≤
      (layerDepth G.toSetSystem τ : ℝ) *
        (Real.logb (1 + ε) ((G.ground.card : ℝ) * wMax / (ε * wMin)) + 1) := by
  have hlen : (runForward G τ ε).epochRoundCounts.length = layerDepth G.toSetSystem τ := by
    rw [layerDepth_eq_length]
    exact (forward_spec hcov hsnc hε0 hε1
      (Or.inl fun S hS => lt_of_lt_of_le hwMin (hwLo S hS))).2.2.2.1
  unfold ForwardTrace.totalRounds
  rw [← hlen]
  have hsum : ∀ (l : List ℕ) (B : ℝ), (∀ j : Fin l.length, (l[j] : ℝ) ≤ B) →
      (l.sum : ℝ) ≤ (l.length : ℝ) * B := by
    intro l B hB
    induction l with
    | nil => simp
    | cons a rest ih =>
      simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have ha : (a : ℝ) ≤ B := hB ⟨0, Nat.zero_lt_succ _⟩
      have hrest : (rest.sum : ℝ) ≤ (rest.length : ℝ) * B :=
        ih fun j => hB j.succ
      linarith
  exact hsum _ _ (lemma_lem2_epochRounds_le hcov hsnc hε0 hε1 hwMin hwLo hwHi)

/-- Total forward rounds bound under uniform-zero weights: `∑_{k=1}^L T_k ≤ L`. -/
theorem forward_totalRounds_le_zero_weights {G : WeightedSetSystem α} {τ : ℕ} {ε : ℝ}
    (hcov : G.Coverable) (hsnc : G.HasTauSNC τ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hw0 : ∀ S ∈ G.sets, G.weight S = 0) :
    (runForward G τ ε).totalRounds ≤ layerDepth G.toSetSystem τ := by
  rw [layerDepth_eq_length]
  have hsubLayers := layerDecomp_mem_subset_ground hsnc
  have haux : ∀ (ls : List (Finset α)) (st : ForwardState α),
      (∀ Z ∈ ls, Z ⊆ G.ground) → ForwardInv G ε st →
      (runForwardAux G ε ls st).totalRounds ≤ ls.length := by
    intro ls
    induction ls with
    | nil => intro _ _ _; simp [runForwardAux, ForwardTrace.totalRounds]
    | cons Z rest ih =>
      intro st hsub hinv
      have hZG := hsub Z (List.mem_cons_self ..)
      have hres := epoch_terminates_zero_weights hcov hZG hε0 hw0 hinv
      have hresInv := epochIter_inv hZG hε0 (fun S hS => (hw0 S hS).ge) hinv
        (epochRounds G Z (epochInitialStep G Z st) ε st)
      have htail := ih (runEpoch G ε Z st).state
        (fun W hW => hsub W (List.mem_cons_of_mem Z hW)) hresInv.1
      simp only [runForwardAux, ForwardTrace.totalRounds, List.sum_cons,
        List.length_cons] at htail ⊢
      omega
  exact haux (layerDecomp G.toSetSystem τ) (initForwardState G) hsubLayers
    (forwardInv_init G hε1 (fun S hS => (hw0 S hS).ge))

end ForwardAnalysis

end Papers.arxiv_2202_03872
