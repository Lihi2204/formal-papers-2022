module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Colcombet, Nathanaël Fijalkow,
   Florian Horn, "Playing Safe, Ten Years Later", arXiv:2212.12024v4,
   https://arxiv.org/abs/2212.12024, DOI: https://doi.org/10.46298/lmcs-20(1:10)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.SafetyLiveness
public import Cslib.Foundations.Data.OmegaSequence.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Antichain
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Data.OmegaSequence.Topology
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.CompleteLattice.Basic

/-!
# Core Definitions for "Playing Safe, Ten Years Later"

This module formalizes the core definitions from Sections 2 and 3 of Thomas Colcombet,
Nathanaël Fijalkow, and Florian Horn, *"Playing Safe, Ten Years Later"* (`arXiv:2212.12024v4`,
LMCS 20(1:10), 2024), building directly on `Cslib.ωSequence`, `Cslib.ωLanguage`, and
`Cslib.ωLanguage.IsSafety`.

## Main definitions

* `Arena`: two-player directed multigraph arena `(V, (V_∃, V_∀), E, c)` without dead-ends,
  and `Arena.FiniteDegree`.
* `EveStrategy`, `AdamStrategy`, `outcome`, `PlayConsistentWith`, `EveWins`, `AdamWins`.
* `Memory`, `Memory.updateStar`, `MemoryStrategy`, `PositionalStrategy`, `Arena.prodMemory`.
* `safetyCondition`, `EveWinsSafety`, `safeObj` (`Safe(P)`), `leftQuotient` (`w⁻¹ W`),
  `stepQuotient` (`L · a`), `residuals` (`Res(W)`), `HasNeutralLetter`.
* `posetWidth`: width of a poset subset in `ℕ∞`.
* `gameMem`, `mem`, `memFD`, `IsHalfPositional`, `IsHalfPositionalFD`.

## Main results

* `isWinning_iff_consistent`: equivalence between winning against all Adam strategies and winning
  on all consistent plays.
* `isSafety_iff_exists_safeObj`: equivalence between `Cslib.ωLanguage.IsSafety` (closed sets in
  the Cantor topology) and `Safe(P)` for a set `P` of forbidden prefixes.
* `prodMemoryPositionalToMemoryStrategy`: translating positional strategies in `𝒜 × ℳ` into
  `ℳ`-memory strategies in `𝒜`.
* Basic API for left quotients, residuals, poset width, and winning regions.
-/

public section

namespace Papers.arxiv_2212_12024

open Cslib Cslib.ωSequence Cslib.ωLanguage

universe u v w u'

/-! ### Arenas and Plays -/

/-- A two-player game arena `𝒜 = (V, (V_∃, V_∀), E, c)` over a color alphabet `A`,
without dead-ends (`main.tex`, Section 2). -/
structure Arena (A : Type u) : Type (max u (v + 1)) where
  /-- The vertex set `V`. -/
  V : Type v
  /-- The edge set `E`. -/
  E : Type v
  /-- The source vertex of an edge. -/
  src : E → V
  /-- The target vertex of an edge. -/
  tgt : E → V
  /-- Partition of vertices: `eveVertices` is `V_∃` (Eve), and its complement is `V_∀`
  (Adam). -/
  eveVertices : Set V
  /-- Coloring function `c : E → A` on edges. -/
  color : E → A
  /-- Standing assumption: graphs have no dead-ends. -/
  noDeadEnd : ∀ v : V, ∃ e : E, src e = v

/-- Partition predicate: `𝒜.isEve v` means `v ∈ V_∃` (Eve), `¬ 𝒜.isEve v` means `v ∈ V_∀`
(Adam). -/
@[expose] def Arena.isEve {A : Type u} (𝒜 : Arena.{u, v} A) (v : 𝒜.V) : Prop :=
  v ∈ 𝒜.eveVertices

/-- Characterization of `Arena.isEve`. -/
theorem Arena.isEve_iff {A : Type u} {𝒜 : Arena.{u, v} A} {v : 𝒜.V} :
    𝒜.isEve v ↔ v ∈ 𝒜.eveVertices :=
  Iff.rfl

/-- An arena has finite degree if every vertex has only finitely many outgoing edges. -/
def Arena.FiniteDegree {A : Type u} (𝒜 : Arena.{u, v} A) : Prop :=
  ∀ v : 𝒜.V, { e : 𝒜.E | 𝒜.src e = v }.Finite

/-- Characterization of `Arena.FiniteDegree`. -/
theorem Arena.finiteDegree_iff {A : Type u} {𝒜 : Arena.{u, v} A} :
    𝒜.FiniteDegree ↔ ∀ v : 𝒜.V, { e : 𝒜.E | 𝒜.src e = v }.Finite :=
  Iff.rfl

/-- A play `π : ωSequence 𝒜.E` starting from an initial vertex `v₀`: `π 0` leaves `v₀` and
consecutive edges match target-to-source. -/
def Arena.IsPlayFrom {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (π : ωSequence 𝒜.E) : Prop :=
  𝒜.src (π 0) = v₀ ∧ ∀ i : ℕ, 𝒜.src (π (i + 1)) = 𝒜.tgt (π i)

/-- Characterization of `Arena.IsPlayFrom`. -/
theorem Arena.isPlayFrom_iff {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {π : ωSequence 𝒜.E} :
    𝒜.IsPlayFrom v₀ π ↔ 𝒜.src (π 0) = v₀ ∧ ∀ i : ℕ, 𝒜.src (π (i + 1)) = 𝒜.tgt (π i) :=
  Iff.rfl

/-- The initial edge of a valid play from `v₀` leaves `v₀`. -/
theorem Arena.IsPlayFrom.src_zero {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {π : ωSequence 𝒜.E} (h : 𝒜.IsPlayFrom v₀ π) : 𝒜.src (π 0) = v₀ :=
  h.1

/-- Consecutive edges of a valid play match target-to-source. -/
theorem Arena.IsPlayFrom.src_succ {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {π : ωSequence 𝒜.E} (h : 𝒜.IsPlayFrom v₀ π) (i : ℕ) :
    𝒜.src (π (i + 1)) = 𝒜.tgt (π i) :=
  h.2 i

/-- The vertex visited at step `k` of a play starting from `v₀`. -/
def Arena.playVertex {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (π : ωSequence 𝒜.E) : ℕ → 𝒜.V
  | 0 => v₀
  | k + 1 => 𝒜.tgt (π k)

@[simp]
theorem Arena.playVertex_zero {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (π : ωSequence 𝒜.E) : 𝒜.playVertex v₀ π 0 = v₀ := by
  simp [Arena.playVertex]

@[simp]
theorem Arena.playVertex_succ {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (π : ωSequence 𝒜.E) (k : ℕ) : 𝒜.playVertex v₀ π (k + 1) = 𝒜.tgt (π k) := by
  simp [Arena.playVertex]

/-- Along a valid play from `v₀`, the source of the `k`-th edge is `playVertex 𝒜 v₀ π k`. -/
theorem Arena.src_eq_playVertex {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {π : ωSequence 𝒜.E} (hπ : 𝒜.IsPlayFrom v₀ π) :
    ∀ k : ℕ, 𝒜.src (π k) = 𝒜.playVertex v₀ π k
  | 0 => hπ.1
  | k + 1 => hπ.2 k

/-- Dropping the first `k` edges of a valid play gives a valid play from `playVertex 𝒜 v₀ π k`. -/
theorem Arena.isPlayFrom_drop {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {π : ωSequence 𝒜.E} (hπ : 𝒜.IsPlayFrom v₀ π) (k : ℕ) :
    𝒜.IsPlayFrom (𝒜.playVertex v₀ π k) (π.drop k) := by
  refine ⟨?_, fun i ↦ ?_⟩
  · simpa [ωSequence.get_drop] using Arena.src_eq_playVertex hπ k
  · simpa [ωSequence.get_drop, Nat.add_assoc] using hπ.2 (k + i)

/-- Prepending a valid edge `e` from `v₀` to a valid play from `𝒜.tgt e` gives a valid play
from `v₀`. -/
theorem Arena.isPlayFrom_cons {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {e : 𝒜.E} {π : ωSequence 𝒜.E} (he : 𝒜.src e = v₀) (hπ : 𝒜.IsPlayFrom (𝒜.tgt e) π) :
    𝒜.IsPlayFrom v₀ (e ::ω π) := by
  refine ⟨by simpa [ωSequence.get_zero_cons] using he, fun i ↦ ?_⟩
  cases i with
  | zero => simpa [ωSequence.get_succ_cons, ωSequence.get_zero_cons] using hπ.1
  | succ i => simpa [ωSequence.get_succ_cons] using hπ.2 i

/-- Every vertex in an arena without dead-ends has at least one infinite play starting from it. -/
theorem Arena.exists_isPlayFrom {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V) :
    ∃ π : ωSequence 𝒜.E, 𝒜.IsPlayFrom v₀ π := by
  let step : 𝒜.V → 𝒜.E := fun v ↦ (𝒜.noDeadEnd v).choose
  have hstep : ∀ v, 𝒜.src (step v) = v := fun v ↦ (𝒜.noDeadEnd v).choose_spec
  let e₀ : 𝒜.E := step v₀
  refine ⟨ωSequence.iterate (fun e ↦ step (𝒜.tgt e)) e₀, ?_, ?_⟩
  · simpa [ωSequence.get_zero_iterate] using hstep v₀
  · intro i
    rw [ωSequence.get_succ_iterate']
    exact hstep _

/-! ### Strategies, Outcomes, and Winning Regions -/

/-- A strategy for Eve in arena `𝒜`, prescribing an outgoing edge at every Eve vertex given
the finite history of edges played so far. -/
@[ext]
structure EveStrategy {A : Type u} (𝒜 : Arena.{u, v} A) : Type v where
  /-- Next edge chosen by Eve given the finite edge history and current vertex. -/
  next : List 𝒜.E → 𝒜.V → 𝒜.E
  /-- At every Eve vertex, the chosen edge leaves that vertex. -/
  src_next : ∀ (h : List 𝒜.E) (v : 𝒜.V), 𝒜.isEve v → 𝒜.src (next h v) = v

/-- A strategy for Adam in arena `𝒜`, prescribing an outgoing edge at every Adam vertex given
the finite history of edges played so far. -/
structure AdamStrategy {A : Type u} (𝒜 : Arena.{u, v} A) : Type v where
  /-- Next edge chosen by Adam given the finite edge history and current vertex. -/
  next : List 𝒜.E → 𝒜.V → 𝒜.E
  /-- At every Adam vertex, the chosen edge leaves that vertex. -/
  src_next : ∀ (h : List 𝒜.E) (v : 𝒜.V), ¬ 𝒜.isEve v → 𝒜.src (next h v) = v

private noncomputable def outcomeStep {A : Type u} (𝒜 : Arena.{u, v} A)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) (h : List 𝒜.E) (v : 𝒜.V) : 𝒜.E :=
  @ite _ (𝒜.isEve v) (Classical.propDecidable _) (σ.next h v) (τ.next h v)

private lemma outcomeStep_of_isEve {A : Type u} {𝒜 : Arena.{u, v} A}
    {σ : EveStrategy 𝒜} {τ : AdamStrategy 𝒜} {h : List 𝒜.E} {v : 𝒜.V} (hv : 𝒜.isEve v) :
    outcomeStep 𝒜 σ τ h v = σ.next h v := by
  simp [outcomeStep, hv]

private lemma outcomeStep_of_not_isEve {A : Type u} {𝒜 : Arena.{u, v} A}
    {σ : EveStrategy 𝒜} {τ : AdamStrategy 𝒜} {h : List 𝒜.E} {v : 𝒜.V} (hv : ¬ 𝒜.isEve v) :
    outcomeStep 𝒜 σ τ h v = τ.next h v := by
  simp [outcomeStep, hv]

private lemma src_outcomeStep {A : Type u} (𝒜 : Arena.{u, v} A)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) (h : List 𝒜.E) (v : 𝒜.V) :
    𝒜.src (outcomeStep 𝒜 σ τ h v) = v := by
  by_cases hv : 𝒜.isEve v
  · rw [outcomeStep_of_isEve hv]
    exact σ.src_next h v hv
  · rw [outcomeStep_of_not_isEve hv]
    exact τ.src_next h v hv

private noncomputable def outcomeState {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) : ℕ → List 𝒜.E × 𝒜.V
  | 0 => ([], v₀)
  | n + 1 =>
    let st := outcomeState 𝒜 v₀ σ τ n
    let e := outcomeStep 𝒜 σ τ st.1 st.2
    (st.1 ++ [e], 𝒜.tgt e)

/-- The unique infinite play `π(v₀, σ, τ)` induced by initial vertex `v₀`, Eve's strategy `σ`,
and Adam's strategy `τ` (`main.tex`, Section 2). -/
noncomputable def outcome {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) : ωSequence 𝒜.E :=
  ⟨fun n ↦
    let st := outcomeState 𝒜 v₀ σ τ n
    outcomeStep 𝒜 σ τ st.1 st.2⟩

private lemma outcomeState_fst {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) :
    ∀ n : ℕ, (outcomeState 𝒜 v₀ σ τ n).1 = (outcome 𝒜 v₀ σ τ).take n
  | 0 => rfl
  | n + 1 => by
    change (outcomeState 𝒜 v₀ σ τ n).1 ++ [outcome 𝒜 v₀ σ τ n] =
      (outcome 𝒜 v₀ σ τ).take (n + 1)
    rw [outcomeState_fst 𝒜 v₀ σ τ n, ωSequence.concat_take_get]

private lemma src_outcome {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) (n : ℕ) :
    𝒜.src (outcome 𝒜 v₀ σ τ n) = (outcomeState 𝒜 v₀ σ τ n).2 :=
  src_outcomeStep 𝒜 σ τ _ _

/-- A play `π` starting from `v₀` is consistent with Eve's strategy `σ` if at every Eve vertex
it follows `σ`. -/
def PlayConsistentWith {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (π : ωSequence 𝒜.E) : Prop :=
  𝒜.IsPlayFrom v₀ π ∧ ∀ k : ℕ, 𝒜.isEve (𝒜.src (π k)) → π k = σ.next (π.take k) (𝒜.src (π k))

/-- Characterization of `PlayConsistentWith`. -/
theorem playConsistentWith_iff {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {σ : EveStrategy 𝒜} {π : ωSequence 𝒜.E} :
    PlayConsistentWith 𝒜 v₀ σ π ↔
      𝒜.IsPlayFrom v₀ π ∧ ∀ k : ℕ, 𝒜.isEve (𝒜.src (π k)) → π k = σ.next (π.take k) (𝒜.src (π k)) :=
  Iff.rfl

/-- A consistent play is a valid play from `v₀`. -/
theorem PlayConsistentWith.isPlayFrom {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {σ : EveStrategy 𝒜} {π : ωSequence 𝒜.E} (h : PlayConsistentWith 𝒜 v₀ σ π) :
    𝒜.IsPlayFrom v₀ π :=
  h.1

/-- At every Eve vertex along a consistent play, the played edge is prescribed by `σ`. -/
theorem PlayConsistentWith.step_eve {A : Type u} {𝒜 : Arena.{u, v} A} {v₀ : 𝒜.V}
    {σ : EveStrategy 𝒜} {π : ωSequence 𝒜.E} (h : PlayConsistentWith 𝒜 v₀ σ π)
    (k : ℕ) (hk : 𝒜.isEve (𝒜.src (π k))) :
    π k = σ.next (π.take k) (𝒜.src (π k)) :=
  h.2 k hk

/-- The outcome `π(v₀, σ, τ)` is a valid play from `v₀`. -/
theorem outcome_isPlayFrom {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) :
    𝒜.IsPlayFrom v₀ (outcome 𝒜 v₀ σ τ) := by
  refine ⟨src_outcome 𝒜 v₀ σ τ 0, fun i ↦ ?_⟩
  rw [src_outcome]
  rfl

/-- The outcome `π(v₀, σ, τ)` is consistent with Eve's strategy `σ`. -/
theorem outcome_consistentWith {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) :
    PlayConsistentWith 𝒜 v₀ σ (outcome 𝒜 v₀ σ τ) := by
  refine ⟨outcome_isPlayFrom 𝒜 v₀ σ τ, fun k hk ↦ ?_⟩
  rw [src_outcome] at hk ⊢
  rw [← outcomeState_fst]
  exact outcomeStep_of_isEve hk

/-- At every Adam vertex along `outcome 𝒜 v₀ σ τ`, the played edge is prescribed by `τ`. -/
theorem outcome_step_adam {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V)
    (σ : EveStrategy 𝒜) (τ : AdamStrategy 𝒜) (k : ℕ)
    (hk : ¬ 𝒜.isEve (𝒜.src (outcome 𝒜 v₀ σ τ k))) :
    outcome 𝒜 v₀ σ τ k =
      τ.next ((outcome 𝒜 v₀ σ τ).take k) (𝒜.src (outcome 𝒜 v₀ σ τ k)) := by
  rw [src_outcome] at hk ⊢
  rw [← outcomeState_fst]
  exact outcomeStep_of_not_isEve hk

/-- Eve's strategy `σ` is winning from `v₀` for objective `W` if every outcome `π(v₀, σ, τ)`
has its color sequence in `W` (`main.tex`, Section 2). -/
def EveStrategy.IsWinning {A : Type u} {𝒜 : Arena.{u, v} A} (σ : EveStrategy 𝒜)
    (W : ωLanguage A) (v₀ : 𝒜.V) : Prop :=
  ∀ τ : AdamStrategy 𝒜, (outcome 𝒜 v₀ σ τ).map 𝒜.color ∈ W

/-- Eve's strategy `σ` is winning from `v₀` for `W` if and only if every play from `v₀`
consistent with `σ` has color sequence in `W`. -/
theorem isWinning_iff_consistent {A : Type u} {𝒜 : Arena.{u, v} A}
    {σ : EveStrategy 𝒜} {W : ωLanguage A} {v₀ : 𝒜.V} :
    σ.IsWinning W v₀ ↔
      ∀ π : ωSequence 𝒜.E, PlayConsistentWith 𝒜 v₀ σ π → π.map 𝒜.color ∈ W := by
  classical
  constructor
  · intro hwin π hπ
    let τ : AdamStrategy 𝒜 :=
      { next := fun h v ↦
          if h = π.take h.length ∧ v = 𝒜.src (π h.length) then π h.length
          else (𝒜.noDeadEnd v).choose
        src_next := fun h v _ ↦ by
          split_ifs with hc
          · exact hc.2.symm
          · exact (𝒜.noDeadEnd v).choose_spec }
    have hEq : outcome 𝒜 v₀ σ τ = π := by
      apply ωSequence.ext
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        have htake : (outcome 𝒜 v₀ σ τ).take n = π.take n := by
          apply List.ext_getElem (by simp)
          intro i hi _
          have hi' : i < n := by simpa using hi
          rw [ωSequence.take_get, ωSequence.take_get]
          exact ih i hi'
        have hsrc : (outcomeState 𝒜 v₀ σ τ n).2 = 𝒜.src (π n) := by
          cases n with
          | zero => exact hπ.1.1.symm
          | succ m =>
            change 𝒜.tgt (outcome 𝒜 v₀ σ τ m) = 𝒜.src (π (m + 1))
            rw [ih m (Nat.lt_succ_self m), hπ.1.2 m]
        have hfst : (outcomeState 𝒜 v₀ σ τ n).1 = π.take n := by
          rw [outcomeState_fst, htake]
        change outcomeStep 𝒜 σ τ (outcomeState 𝒜 v₀ σ τ n).1 (outcomeState 𝒜 v₀ σ τ n).2 = π n
        rw [hfst, hsrc]
        by_cases hv : 𝒜.isEve (𝒜.src (π n))
        · rw [outcomeStep_of_isEve hv, ← hπ.2 n hv]
        · rw [outcomeStep_of_not_isEve hv]
          change (if π.take n = π.take (π.take n).length ∧
              𝒜.src (π n) = 𝒜.src (π (π.take n).length)
            then π (π.take n).length else (𝒜.noDeadEnd (𝒜.src (π n))).choose) = π n
          simp only [ωSequence.length_take, and_self, ↓reduceIte]
    rw [← hEq]
    exact hwin τ
  · intro hcons τ
    exact hcons _ (outcome_consistentWith 𝒜 v₀ σ τ)

/-- Eve wins the game `(𝒜, W)` from initial vertex `v₀` (`v₀ ∈ W_E(𝒢)`). -/
def EveWins {A : Type u} (𝒜 : Arena.{u, v} A) (W : ωLanguage A) (v₀ : 𝒜.V) : Prop :=
  ∃ σ : EveStrategy 𝒜, σ.IsWinning W v₀

/-- Characterization of `EveWins`. -/
theorem eveWins_iff {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A} {v₀ : 𝒜.V} :
    EveWins 𝒜 W v₀ ↔ ∃ σ : EveStrategy 𝒜, σ.IsWinning W v₀ :=
  Iff.rfl

/-- Adam wins the game `(𝒜, W)` from initial vertex `v₀` (`v₀ ∈ W_A(𝒢)`). -/
def AdamWins {A : Type u} (𝒜 : Arena.{u, v} A) (W : ωLanguage A) (v₀ : 𝒜.V) : Prop :=
  ∃ τ : AdamStrategy 𝒜, ∀ σ : EveStrategy 𝒜, (outcome 𝒜 v₀ σ τ).map 𝒜.color ∉ W

/-- Characterization of `AdamWins`. -/
theorem adamWins_iff {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A} {v₀ : 𝒜.V} :
    AdamWins 𝒜 W v₀ ↔
      ∃ τ : AdamStrategy 𝒜, ∀ σ : EveStrategy 𝒜, (outcome 𝒜 v₀ σ τ).map 𝒜.color ∉ W :=
  Iff.rfl

/-- Winning for Eve is monotone in the objective `W`. -/
theorem eveWins_mono {A : Type u} {𝒜 : Arena.{u, v} A} {W₁ W₂ : ωLanguage A}
    (hW : W₁ ≤ W₂) {v₀ : 𝒜.V} (h : EveWins 𝒜 W₁ v₀) : EveWins 𝒜 W₂ v₀ := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun τ ↦ hW (hσ τ)⟩

/-- If `W = ⊥` (empty objective), Eve never wins from any vertex. -/
theorem not_eveWins_bot {A : Type u} (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V) :
    ¬ EveWins 𝒜 (⊥ : ωLanguage A) v₀ := by
  rintro ⟨σ, hσ⟩
  let τ : AdamStrategy 𝒜 :=
    { next := fun _ v ↦ (𝒜.noDeadEnd v).choose
      src_next := fun _ v _ ↦ (𝒜.noDeadEnd v).choose_spec }
  exact (ωLanguage.notMem_bot _) (hσ τ)

/-! ### Memory Structures, Positional Strategies, and Expanded Arenas -/

/-- A memory structure `ℳ = (M, m₀, μ)` for an arena `𝒜` (`main.tex`, Section 2). -/
structure Memory {A : Type u} (𝒜 : Arena.{u, v} A) : Type (max v (w + 1)) where
  /-- The set `M` of memory states. -/
  State : Type w
  /-- The initial memory state `m₀ ∈ M`. -/
  init : State
  /-- The update function `μ : M × E → M`. -/
  update : State → 𝒜.E → State

/-- The extended update function `μ* : E* → M` defined by `μ*(ε) = m₀` and
`μ*(π · e) = μ(μ*(π), e)` (`main.tex`, Section 2). -/
def Memory.updateStar {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜) :
    List 𝒜.E → ℳ.State :=
  List.foldl ℳ.update ℳ.init

@[simp]
theorem Memory.updateStar_nil {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜) :
    ℳ.updateStar [] = ℳ.init := by
  simp [Memory.updateStar]

@[simp]
theorem Memory.updateStar_concat {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜)
    (h : List 𝒜.E) (e : 𝒜.E) :
    ℳ.updateStar (h ++ [e]) = ℳ.update (ℳ.updateStar h) e := by
  simp [Memory.updateStar]

/-- Characterization of `Memory.updateStar` via `List.foldl`. -/
theorem Memory.updateStar_eq_foldl {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜)
    (h : List 𝒜.E) :
    ℳ.updateStar h = List.foldl ℳ.update ℳ.init h := by
  simp [Memory.updateStar]

/-- The trivial singleton memory structure (size 1). -/
@[expose] def Memory.trivial {A : Type u} (𝒜 : Arena.{u, v} A) : Memory.{u, v, 0} 𝒜 where
  State := PUnit
  init := PUnit.unit
  update _ _ := PUnit.unit

/-- A next-move function `ν : V_∃ × M → E` for a memory structure `ℳ`. -/
structure MemoryStrategy {A : Type u} (𝒜 : Arena.{u, v} A) (ℳ : Memory.{u, v, w} 𝒜) :
    Type (max v w) where
  /-- Next-move function `ν : V × M → E`. -/
  nextMove : 𝒜.V → ℳ.State → 𝒜.E
  /-- At every Eve vertex, the chosen edge leaves that vertex. -/
  src_nextMove : ∀ (v : 𝒜.V) (m : ℳ.State), 𝒜.isEve v → 𝒜.src (nextMove v m) = v

/-- The Eve strategy induced by a memory structure `ℳ` and a next-move function `ν`. -/
def MemoryStrategy.toEveStrategy {A : Type u} {𝒜 : Arena.{u, v} A} {ℳ : Memory.{u, v, w} 𝒜}
    (ν : MemoryStrategy 𝒜 ℳ) : EveStrategy 𝒜 where
  next h v := ν.nextMove v (ℳ.updateStar h)
  src_next h v hv := ν.src_nextMove v (ℳ.updateStar h) hv

@[simp]
theorem MemoryStrategy.toEveStrategy_next {A : Type u} {𝒜 : Arena.{u, v} A}
    {ℳ : Memory.{u, v, w} 𝒜} (ν : MemoryStrategy 𝒜 ℳ) (h : List 𝒜.E) (v : 𝒜.V) :
    ν.toEveStrategy.next h v = ν.nextMove v (ℳ.updateStar h) := by
  simp [MemoryStrategy.toEveStrategy]

/-- A memoryless (positional) strategy `σ : V_∃ → E` for Eve. -/
structure PositionalStrategy {A : Type u} (𝒜 : Arena.{u, v} A) : Type v where
  /-- Next-move function `σ : V → E`. -/
  nextMove : 𝒜.V → 𝒜.E
  /-- At every Eve vertex, the chosen edge leaves that vertex. -/
  src_nextMove : ∀ v : 𝒜.V, 𝒜.isEve v → 𝒜.src (nextMove v) = v

/-- View a positional strategy as a general Eve strategy. -/
def PositionalStrategy.toEveStrategy {A : Type u} {𝒜 : Arena.{u, v} A}
    (σ : PositionalStrategy 𝒜) : EveStrategy 𝒜 where
  next _ v := σ.nextMove v
  src_next _ v hv := σ.src_nextMove v hv

@[simp]
theorem PositionalStrategy.toEveStrategy_next {A : Type u} {𝒜 : Arena.{u, v} A}
    (σ : PositionalStrategy 𝒜) (h : List 𝒜.E) (v : 𝒜.V) :
    σ.toEveStrategy.next h v = σ.nextMove v := by
  simp [PositionalStrategy.toEveStrategy]

/-- View a positional strategy as a memory strategy with the trivial singleton memory. -/
def PositionalStrategy.toMemoryStrategy {A : Type u} {𝒜 : Arena.{u, v} A}
    (σ : PositionalStrategy 𝒜) : MemoryStrategy 𝒜 (Memory.trivial 𝒜) where
  nextMove v _ := σ.nextMove v
  src_nextMove v _ hv := σ.src_nextMove v hv

/-- `toMemoryStrategy` induces the exact same `EveStrategy` as `toEveStrategy`. -/
theorem PositionalStrategy.toMemoryStrategy_toEveStrategy {A : Type u} {𝒜 : Arena.{u, v} A}
    (σ : PositionalStrategy 𝒜) :
    σ.toMemoryStrategy.toEveStrategy = σ.toEveStrategy := by
  rfl

/-- Next-move characterization of `PositionalStrategy.toMemoryStrategy`. -/
@[simp]
theorem PositionalStrategy.toMemoryStrategy_nextMove {A : Type u} {𝒜 : Arena.{u, v} A}
    (σ : PositionalStrategy 𝒜) (v : 𝒜.V) (m : (Memory.trivial 𝒜).State) :
    σ.toMemoryStrategy.nextMove v m = σ.nextMove v := by
  simp [PositionalStrategy.toMemoryStrategy]

/-- Any memory strategy whose memory state space has cardinality at most `1` induces a
positional strategy with the exact same behavior. -/
theorem MemoryStrategy.exists_positional_of_encard_le_one {A : Type u} {𝒜 : Arena.{u, v} A}
    {ℳ : Memory.{u, v, w} 𝒜} (ν : MemoryStrategy 𝒜 ℳ)
    (hcard : ENat.card ℳ.State ≤ 1) :
    ∃ σ : PositionalStrategy 𝒜, σ.toEveStrategy = ν.toEveStrategy := by
  have hsub : Subsingleton ℳ.State := by
    rw [ENat.card_le_one_iff_subsingleton] at hcard
    exact hcard
  refine ⟨⟨fun v ↦ ν.nextMove v ℳ.init, fun v hv ↦ ν.src_nextMove v ℳ.init hv⟩, ?_⟩
  cases ν
  simp only [PositionalStrategy.toEveStrategy, MemoryStrategy.toEveStrategy, EveStrategy.mk.injEq]
  funext h v
  rw [Subsingleton.elim (ℳ.updateStar h) ℳ.init]

/-- The expanded arena `𝒜 × ℳ` equipped with a new coloring `c' : E × M → B`
(`main.tex`, Section 2). -/
@[expose] def Arena.prodMemory {A : Type u} (𝒜 : Arena.{u, v} A) (ℳ : Memory.{u, v, w} 𝒜)
    (B : Type u') (c' : 𝒜.E → ℳ.State → B) : Arena.{u', max v w} B where
  V := 𝒜.V × ℳ.State
  E := 𝒜.E × ℳ.State
  src e := (𝒜.src e.1, e.2)
  tgt e := (𝒜.tgt e.1, ℳ.update e.2 e.1)
  eveVertices := { v | 𝒜.isEve v.1 }
  color e := c' e.1 e.2
  noDeadEnd v := by
    obtain ⟨e, he⟩ := 𝒜.noDeadEnd v.1
    exact ⟨(e, v.2), Prod.ext he rfl⟩

/-- Lift a play `π` in `𝒜` starting from `v₀` to the unique tracked play in `𝒜 × ℳ` starting
from `(v₀, ℳ.init)`. -/
def Arena.liftPlay {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜)
    (π : ωSequence 𝒜.E) : ωSequence (𝒜.E × ℳ.State) :=
  ⟨fun k ↦ (π k, ℳ.updateStar (π.take k))⟩

@[simp]
theorem Arena.liftPlay_apply {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜)
    (π : ωSequence 𝒜.E) (k : ℕ) :
    𝒜.liftPlay ℳ π k = (π k, ℳ.updateStar (π.take k)) := by
  simp [Arena.liftPlay]

/-- Lifting a valid play in `𝒜` produces a valid play in `𝒜 × ℳ` from `(v₀, ℳ.init)`. -/
theorem Arena.liftPlay_isPlayFrom {A : Type u} {𝒜 : Arena.{u, v} A} (ℳ : Memory.{u, v, w} 𝒜)
    {B : Type u'} {c' : 𝒜.E → ℳ.State → B} {v₀ : 𝒜.V} {π : ωSequence 𝒜.E}
    (hπ : 𝒜.IsPlayFrom v₀ π) :
    (𝒜.prodMemory ℳ B c').IsPlayFrom (v₀, ℳ.init) (𝒜.liftPlay ℳ π) := by
  refine ⟨Prod.ext hπ.1 rfl, fun i ↦ ?_⟩
  apply Prod.ext
  · exact hπ.2 i
  · change ℳ.updateStar (π.take (i + 1)) = ℳ.update (ℳ.updateStar (π.take i)) (π i)
    rw [← ωSequence.concat_take_get, Memory.updateStar_concat]

/-- Key observation (`main.tex`, Section 2): a positional strategy in `𝒜 × ℳ` induces an
`ℳ`-memory strategy in `𝒜` whose consistent plays lift to consistent plays in `𝒜 × ℳ`. -/
def prodMemoryPositionalToMemoryStrategy {A : Type u} {𝒜 : Arena.{u, v} A}
    {ℳ : Memory.{u, v, w} 𝒜} {B : Type u'} {c' : 𝒜.E → ℳ.State → B}
    (σ : PositionalStrategy (𝒜.prodMemory ℳ B c')) : MemoryStrategy 𝒜 ℳ where
  nextMove v m := (σ.nextMove (v, m)).1
  src_nextMove v m hv := congrArg Prod.fst (σ.src_nextMove (v, m) hv)

/-- Next-move characterization of `prodMemoryPositionalToMemoryStrategy`. -/
@[simp]
theorem prodMemoryPositionalToMemoryStrategy_nextMove {A : Type u} {𝒜 : Arena.{u, v} A}
    {ℳ : Memory.{u, v, w} 𝒜} {B : Type u'} {c' : 𝒜.E → ℳ.State → B}
    (σ : PositionalStrategy (𝒜.prodMemory ℳ B c')) (v : 𝒜.V) (m : ℳ.State) :
    (prodMemoryPositionalToMemoryStrategy σ).nextMove v m = (σ.nextMove (v, m)).1 := by
  simp [prodMemoryPositionalToMemoryStrategy]

/-- Every play in `𝒜` consistent with `prodMemoryPositionalToMemoryStrategy σ` lifts to a play
in `𝒜 × ℳ` consistent with `σ`. -/
theorem liftPlay_consistentWith_prodMemory {A : Type u} {𝒜 : Arena.{u, v} A}
    {ℳ : Memory.{u, v, w} 𝒜} {B : Type u'} {c' : 𝒜.E → ℳ.State → B}
    {σ : PositionalStrategy (𝒜.prodMemory ℳ B c')} {v₀ : 𝒜.V} {π : ωSequence 𝒜.E}
    (hπ : PlayConsistentWith 𝒜 v₀ (prodMemoryPositionalToMemoryStrategy σ).toEveStrategy π) :
    PlayConsistentWith (𝒜.prodMemory ℳ B c') (v₀, ℳ.init) σ.toEveStrategy (𝒜.liftPlay ℳ π) := by
  refine ⟨𝒜.liftPlay_isPlayFrom ℳ hπ.1, fun k hk ↦ ?_⟩
  have h1 : π k = (σ.nextMove (𝒜.src (π k), ℳ.updateStar (π.take k))).1 := hπ.2 k hk
  have h2 : (σ.nextMove (𝒜.src (π k), ℳ.updateStar (π.take k))).2 = ℳ.updateStar (π.take k) :=
    congrArg Prod.snd (σ.src_nextMove (𝒜.src (π k), ℳ.updateStar (π.take k)) hk)
  exact Prod.ext h1 h2.symm

/-! ### Safety Conditions, Safety Objectives, and Left Quotients -/

/-- An internal safety condition on an arena `𝒜` given by a set `B ⊆ E` of forbidden edges:
a play wins iff it never traverses an edge in `B` (`main.tex`, Section 3). -/
def safetyCondition {A : Type u} {𝒜 : Arena.{u, v} A} (B : Set 𝒜.E) : ωLanguage 𝒜.E :=
  ⟨{ π : ωSequence 𝒜.E | ∀ i : ℕ, π i ∉ B }⟩

/-- Membership characterization of `safetyCondition`. -/
theorem mem_safetyCondition {A : Type u} {𝒜 : Arena.{u, v} A} {B : Set 𝒜.E}
    {π : ωSequence 𝒜.E} :
    π ∈ safetyCondition B ↔ ∀ i : ℕ, π i ∉ B :=
  Iff.rfl

/-- Eve wins the internal safety game `(𝒜, B)` from `v₀` if she has a strategy whose consistent
plays never visit an edge in `B`. -/
def EveWinsSafety {A : Type u} (𝒜 : Arena.{u, v} A) (B : Set 𝒜.E) (v₀ : 𝒜.V) : Prop :=
  ∃ σ : EveStrategy 𝒜, ∀ π : ωSequence 𝒜.E, PlayConsistentWith 𝒜 v₀ σ π → ∀ i : ℕ, π i ∉ B

/-- Characterization of `EveWinsSafety`. -/
theorem eveWinsSafety_iff {A : Type u} {𝒜 : Arena.{u, v} A} {B : Set 𝒜.E} {v₀ : 𝒜.V} :
    EveWinsSafety 𝒜 B v₀ ↔
      ∃ σ : EveStrategy 𝒜, ∀ π : ωSequence 𝒜.E, PlayConsistentWith 𝒜 v₀ σ π → ∀ i : ℕ, π i ∉ B :=
  Iff.rfl

/-- A safety objective `Safe(P)` induced by a set `P ⊆ A*` of forbidden prefixes of colors
(`main.tex`, Section 3). -/
def safeObj {A : Type u} (P : Set (List A)) : ωLanguage A :=
  ⟨{ ρ : ωSequence A | ∀ i : ℕ, ρ.take (i + 1) ∉ P }⟩

theorem mem_safeObj {A : Type u} {P : Set (List A)} {ρ : ωSequence A} :
    ρ ∈ safeObj P ↔ ∀ i : ℕ, ρ.take (i + 1) ∉ P :=
  Iff.rfl

/-- Equivalence between `Cslib.ωLanguage.IsSafety` (closed sets in the Cantor topology on `A^ω`)
and `Safe(P)` for a set `P ⊆ A*` of forbidden prefixes (`main.tex`, Section 3). -/
theorem isSafety_iff_exists_safeObj {A : Type u} (W : ωLanguage A) :
    W.IsSafety ↔ ∃ P : Set (List A), W = safeObj P := by
  rw [ωLanguage.isSafety_iff]
  constructor
  · intro hW
    refine ⟨{ w : List A | ∀ ys : ωSequence A, w ++ω ys ∉ W }, ?_⟩
    apply ωLanguage.mem_ext
    intro ρ
    rw [mem_safeObj]
    constructor
    · intro hρ i hbad
      exact hbad (ρ.drop (i + 1)) (by simpa [ωSequence.append_take_drop] using hρ)
    · intro hsafe
      by_contra hnot
      obtain ⟨n, hn⟩ := hW ρ hnot
      apply hsafe n
      intro ys
      have htake : ρ.take (n + 1) ++ω ys = ρ.take n ++ω (ρ n ::ω ys) := by
        rw [← ωSequence.concat_take_get, ωSequence.append_append_ωSequence,
          ωSequence.singleton_append_ωSequence]
      rw [htake]
      exact hn (ρ n ::ω ys)
  · rintro ⟨P, rfl⟩ ρ hρ
    rw [mem_safeObj] at hρ
    push Not at hρ
    obtain ⟨i, hi⟩ := hρ
    refine ⟨i + 1, fun ys hmem ↦ ?_⟩
    rw [mem_safeObj] at hmem
    have hpref : (ρ.take (i + 1) ++ω ys).take (i + 1) = ρ.take (i + 1) := by
      rw [ωSequence.take_append_of_le_length (i + 1) (ρ.take (i + 1)) ys (by simp),
        List.take_of_length_le (by simp)]
    exact hmem i (hpref.symm ▸ hi)

/-- Every `safeObj P` is a safety ω-language in the sense of `Cslib.ωLanguage.IsSafety`. -/
theorem isSafety_safeObj {A : Type u} (P : Set (List A)) : (safeObj P).IsSafety :=
  (isSafety_iff_exists_safeObj _).2 ⟨P, rfl⟩

/-- The left quotient `w⁻¹ W = { ρ ∈ A^ω | w · ρ ∈ W }` (`main.tex`, Section 3). -/
def leftQuotient {A : Type u} (W : ωLanguage A) (w : List A) : ωLanguage A :=
  ⟨{ ρ : ωSequence A | w ++ω ρ ∈ W }⟩

theorem mem_leftQuotient {A : Type u} {W : ωLanguage A} {w : List A} {ρ : ωSequence A} :
    ρ ∈ leftQuotient W w ↔ w ++ω ρ ∈ W :=
  Iff.rfl

@[simp]
theorem leftQuotient_nil {A : Type u} (W : ωLanguage A) : leftQuotient W [] = W :=
  ωLanguage.mem_ext fun _ ↦ Iff.rfl

theorem leftQuotient_append {A : Type u} (W : ωLanguage A) (u v : List A) :
    leftQuotient W (u ++ v) = leftQuotient (leftQuotient W u) v :=
  ωLanguage.mem_ext fun ρ ↦ by
    simp only [mem_leftQuotient, ωSequence.append_append_ωSequence]

/-- Monotonicity of left quotients with respect to language inclusion. -/
@[gcongr]
theorem leftQuotient_mono {A : Type u} {W₁ W₂ : ωLanguage A} (h : W₁ ≤ W₂) (w : List A) :
    leftQuotient W₁ w ≤ leftQuotient W₂ w :=
  fun _ hρ ↦ h hρ

/-- Left quotient by a single letter `L · a = a⁻¹ L` (`main.tex`, Section 3). -/
def stepQuotient {A : Type u} (L : ωLanguage A) (a : A) : ωLanguage A :=
  leftQuotient L [a]

/-- `stepQuotient L a` equals `leftQuotient L [a]`. -/
theorem stepQuotient_eq_leftQuotient {A : Type u} (L : ωLanguage A) (a : A) :
    stepQuotient L a = leftQuotient L [a] := by
  simp [stepQuotient]

theorem mem_stepQuotient {A : Type u} {L : ωLanguage A} {a : A} {ρ : ωSequence A} :
    ρ ∈ stepQuotient L a ↔ a ::ω ρ ∈ L :=
  Iff.rfl

theorem stepQuotient_leftQuotient {A : Type u} (W : ωLanguage A) (w : List A) (a : A) :
    stepQuotient (leftQuotient W w) a = leftQuotient W (w ++ [a]) :=
  (leftQuotient_append W w [a]).symm

@[gcongr]
theorem stepQuotient_mono {A : Type u} {L₁ L₂ : ωLanguage A} (h : L₁ ≤ L₂) (a : A) :
    stepQuotient L₁ a ≤ stepQuotient L₂ a :=
  leftQuotient_mono h [a]

@[simp]
theorem stepQuotient_bot {A : Type u} (a : A) : stepQuotient (⊥ : ωLanguage A) a = ⊥ :=
  ωLanguage.mem_ext fun _ ↦ by simp [mem_stepQuotient]

/-- Every left quotient of a safety objective is again a safety objective. -/
theorem isSafety_leftQuotient {A : Type u} {W : ωLanguage A} (hW : W.IsSafety) (w : List A) :
    (leftQuotient W w).IsSafety := by
  rw [ωLanguage.isSafety_iff] at hW ⊢
  intro ρ hρ
  obtain ⟨n, hn⟩ := hW (w ++ω ρ) hρ
  refine ⟨n, fun ys hmem ↦ ?_⟩
  have h1 : (w ++ω ρ).take n ++ω ((w ++ω ρ).drop n) = w ++ω ρ :=
    ωSequence.append_take_drop n (w ++ω ρ)
  rcases le_or_gt n w.length with hle | hgt
  · have hpref : (w ++ω ρ).take n = w.take n :=
      ωSequence.take_append_of_le_length n w ρ hle
    have hsplit : w.take n ++ w.drop n = w := List.take_append_drop n w
    have heq : w ++ω (ρ.take n ++ω ys) =
        (w ++ω ρ).take n ++ω (w.drop n ++ω (ρ.take n ++ω ys)) := by
      rw [hpref, ← ωSequence.append_append_ωSequence (w.take n) (w.drop n), hsplit]
    rw [mem_leftQuotient] at hmem
    exact hn (w.drop n ++ω (ρ.take n ++ω ys)) (heq ▸ hmem)
  · have hle : w.length ≤ n := le_of_lt hgt
    have hpref : (w ++ω ρ).take n = w ++ ρ.take (n - w.length) := by
      have h := ωSequence.append_take (x := w) (a := ρ) (n := n - w.length)
      rw [Nat.add_sub_of_le hle] at h
      exact h.symm
    have htake : ρ.take n = ρ.take (n - w.length) ++ (ρ.drop (n - w.length)).take w.length := by
      have h := ωSequence.take_add (a := ρ) (m := n - w.length) (n := w.length)
      rw [Nat.sub_add_cancel hle] at h
      exact h
    have heq : w ++ω (ρ.take n ++ω ys) =
        (w ++ω ρ).take n ++ω ((ρ.drop (n - w.length)).take w.length ++ω ys) := by
      rw [hpref, htake, ωSequence.append_append_ωSequence, ωSequence.append_append_ωSequence]
    rw [mem_leftQuotient] at hmem
    exact hn _ (heq ▸ hmem)

/-- Key remark (`main.tex`, Section 4): for a safety objective `W`, an ω-word `ρ` belongs to `W`
if and only if every finite prefix of `ρ` has a non-empty left quotient. -/
theorem mem_iff_forall_leftQuotient_ne_bot {A : Type u} {W : ωLanguage A}
    (hW : W.IsSafety) (ρ : ωSequence A) :
    ρ ∈ W ↔ ∀ k : ℕ, leftQuotient W (ρ.take k) ≠ ⊥ := by
  constructor
  · intro hρ k hbot
    have hmem : ρ.drop k ∈ leftQuotient W (ρ.take k) := by
      rw [mem_leftQuotient, ωSequence.append_take_drop]
      exact hρ
    rw [hbot] at hmem
    exact ωLanguage.notMem_bot _ hmem
  · intro hne
    by_contra hnot
    rw [ωLanguage.isSafety_iff] at hW
    obtain ⟨n, hn⟩ := hW ρ hnot
    apply hne n
    apply ωLanguage.mem_ext
    intro ys
    simp [mem_leftQuotient, hn ys]

/-- The set `Res(W)` of non-empty left quotients of `W` (`main.tex`, Section 3). -/
def residuals {A : Type u} (W : ωLanguage A) : Set (ωLanguage A) :=
  { L : ωLanguage A | L ≠ ⊥ ∧ ∃ w : List A, L = leftQuotient W w }

theorem mem_residuals_iff {A : Type u} {W L : ωLanguage A} :
    L ∈ residuals W ↔ L ≠ ⊥ ∧ ∃ w : List A, L = leftQuotient W w :=
  Iff.rfl

/-- Every element of `Res(W)` is non-empty. -/
theorem ne_bot_of_mem_residuals {A : Type u} {W L : ωLanguage A} (hL : L ∈ residuals W) :
    L ≠ ⊥ :=
  hL.1

/-- If `W ≠ ⊥`, then `W = ε⁻¹ W` belongs to `Res(W)`. -/
theorem self_mem_residuals {A : Type u} {W : ωLanguage A} (hW : W ≠ ⊥) :
    W ∈ residuals W :=
  ⟨hW, [], (leftQuotient_nil W).symm⟩

/-- `Res(W)` is closed under non-empty single-letter left quotients. -/
theorem stepQuotient_mem_residuals {A : Type u} {W L : ωLanguage A}
    (hL : L ∈ residuals W) (a : A) (hne : stepQuotient L a ≠ ⊥) :
    stepQuotient L a ∈ residuals W := by
  obtain ⟨_, w, rfl⟩ := hL
  exact ⟨hne, w ++ [a], stepQuotient_leftQuotient W w a⟩

/-- Every element of `Res(W)` is a safety objective when `W` is a safety objective. -/
theorem isSafety_of_mem_residuals {A : Type u} {W L : ωLanguage A}
    (hW : W.IsSafety) (hL : L ∈ residuals W) : L.IsSafety := by
  obtain ⟨_, w, rfl⟩ := hL
  exact isSafety_leftQuotient hW w

/-- A safety objective `W` has a neutral letter `e ∈ A` if appending `e` leaves every left
quotient unchanged (`(w · e)⁻¹ W = w⁻¹ W` for all `w ∈ A*`). -/
def HasNeutralLetter {A : Type u} (W : ωLanguage A) : Prop :=
  ∃ e : A, ∀ w : List A, leftQuotient W (w ++ [e]) = leftQuotient W w

/-- Characterization of `HasNeutralLetter`. -/
theorem hasNeutralLetter_iff {A : Type u} {W : ωLanguage A} :
    HasNeutralLetter W ↔ ∃ e : A, ∀ w : List A, leftQuotient W (w ++ [e]) = leftQuotient W w :=
  Iff.rfl

/-! ### One-Step Game Characterization for Eve -/

/-- If Eve wins `(𝒜, L)` from an Eve vertex `v`, there is an outgoing edge `e` from `v`
whose target wins `L · c(e)` (with `L · c(e) ≠ ⊥`). -/
theorem eveWins_step_eve {A : Type u} {𝒜 : Arena.{u, v} A} {L : ωLanguage A} {v : 𝒜.V}
    (hv : 𝒜.isEve v) (hwin : EveWins 𝒜 L v) :
    ∃ e : 𝒜.E, 𝒜.src e = v ∧ stepQuotient L (𝒜.color e) ≠ ⊥ ∧
      EveWins 𝒜 (stepQuotient L (𝒜.color e)) (𝒜.tgt e) := by
  obtain ⟨σ, hσ⟩ := hwin
  rw [isWinning_iff_consistent] at hσ
  let e₀ : 𝒜.E := σ.next [] v
  have he₀ : 𝒜.src e₀ = v := σ.src_next [] v hv
  let σ' : EveStrategy 𝒜 :=
    { next := fun h u ↦ σ.next (e₀ :: h) u
      src_next := fun h u hu ↦ σ.src_next (e₀ :: h) u hu }
  have hwin' : σ'.IsWinning (stepQuotient L (𝒜.color e₀)) (𝒜.tgt e₀) := by
    rw [isWinning_iff_consistent]
    intro π hπ
    have hcons : PlayConsistentWith 𝒜 v σ (e₀ ::ω π) := by
      refine ⟨𝒜.isPlayFrom_cons he₀ hπ.1, fun k hk ↦ ?_⟩
      cases k with
      | zero =>
        change e₀ = σ.next [] (𝒜.src e₀)
        rw [he₀]
      | succ k =>
        change π k = σ.next (e₀ :: π.take k) (𝒜.src (π k))
        exact hπ.2 k hk
    have hmem := hσ (e₀ ::ω π) hcons
    rw [mem_stepQuotient]
    simpa [ωSequence.map_cons] using hmem
  have hne : stepQuotient L (𝒜.color e₀) ≠ ⊥ := by
    intro hbot
    exact not_eveWins_bot 𝒜 (𝒜.tgt e₀) (hbot ▸ ⟨σ', hwin'⟩)
  exact ⟨e₀, he₀, hne, σ', hwin'⟩

/-- If Eve wins `(𝒜, L)` from an Adam vertex `v`, then for every outgoing edge `e` from `v`,
`L · c(e) ≠ ⊥` and Eve wins `(𝒜, L · c(e))` from `𝒜.tgt e`. -/
theorem eveWins_step_adam {A : Type u} {𝒜 : Arena.{u, v} A} {L : ωLanguage A} {v : 𝒜.V}
    (hv : ¬ 𝒜.isEve v) (hwin : EveWins 𝒜 L v) {e : 𝒜.E} (he : 𝒜.src e = v) :
    stepQuotient L (𝒜.color e) ≠ ⊥ ∧ EveWins 𝒜 (stepQuotient L (𝒜.color e)) (𝒜.tgt e) := by
  obtain ⟨σ, hσ⟩ := hwin
  rw [isWinning_iff_consistent] at hσ
  let σ' : EveStrategy 𝒜 :=
    { next := fun h u ↦ σ.next (e :: h) u
      src_next := fun h u hu ↦ σ.src_next (e :: h) u hu }
  have hwin' : σ'.IsWinning (stepQuotient L (𝒜.color e)) (𝒜.tgt e) := by
    rw [isWinning_iff_consistent]
    intro π hπ
    have hcons : PlayConsistentWith 𝒜 v σ (e ::ω π) := by
      refine ⟨𝒜.isPlayFrom_cons he hπ.1, fun k hk ↦ ?_⟩
      cases k with
      | zero =>
        change 𝒜.isEve (𝒜.src e) at hk
        rw [he] at hk
        exact absurd hk hv
      | succ k =>
        change π k = σ.next (e :: π.take k) (𝒜.src (π k))
        exact hπ.2 k hk
    have hmem := hσ (e ::ω π) hcons
    rw [mem_stepQuotient]
    simpa [ωSequence.map_cons] using hmem
  have hne : stepQuotient L (𝒜.color e) ≠ ⊥ := by
    intro hbot
    exact not_eveWins_bot 𝒜 (𝒜.tgt e) (hbot ▸ ⟨σ', hwin'⟩)
  exact ⟨hne, σ', hwin'⟩

/-! ### Poset Width -/

/-- The width of a subset `s` of a poset (in `ℕ∞`), defined as the supremum of cardinalities of
antichains contained in `s` (`main.tex`, Section 3). -/
noncomputable def posetWidth {α : Type*} [LE α] (s : Set α) : ℕ∞ :=
  ⨆ (t : Set α) (_ : t ⊆ s) (_ : IsAntichain (· ≤ ·) t), t.encard

/-- Every antichain contained in `s` has cardinality at most `posetWidth s`. -/
theorem encard_le_posetWidth {α : Type*} [LE α] {s t : Set α}
    (hts : t ⊆ s) (ht : IsAntichain (· ≤ ·) t) :
    t.encard ≤ posetWidth s :=
  le_iSup_of_le t (le_iSup_of_le hts (le_iSup_of_le ht le_rfl))

/-- `posetWidth s ≤ k` iff every antichain in `s` has cardinality at most `k`. -/
theorem posetWidth_le_iff {α : Type*} [LE α] {s : Set α} {k : ℕ∞} :
    posetWidth s ≤ k ↔ ∀ t ⊆ s, IsAntichain (· ≤ ·) t → t.encard ≤ k := by
  simp [posetWidth]

/-- For a natural number `k`, `posetWidth s ≤ k` iff every finite antichain in `s` has
cardinality at most `k`. -/
theorem posetWidth_le_nat_iff {α : Type*} [LE α] {s : Set α} {k : ℕ} :
    posetWidth s ≤ k ↔
      ∀ t : Finset α, (t : Set α) ⊆ s → IsAntichain (· ≤ ·) (t : Set α) → t.card ≤ k := by
  rw [posetWidth_le_iff]
  constructor
  · intro h t hts ht
    have hle := h t hts ht
    simpa [Set.encard_coe_eq_coe_finsetCard] using hle
  · intro h t hts ht
    by_contra hgt
    push Not at hgt
    have hsucc : (k + 1 : ℕ∞) ≤ t.encard := Order.add_one_le_of_lt hgt
    obtain ⟨u, hut, hucard⟩ := Set.exists_subset_encard_eq hsucc
    have hfin : u.Finite := Set.finite_of_encard_eq_coe hucard
    let f : Finset α := hfin.toFinset
    have hf : (f : Set α) = u := Set.Finite.coe_toFinset hfin
    have hcard : f.card ≤ k := h f (hf.symm ▸ hut.trans hts) (hf.symm ▸ ht.subset hut)
    have hfeq : f.card = k + 1 := by
      have : (f.card : ℕ∞) = (k + 1 : ℕ) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, hf]
        exact hucard
      exact Nat.cast_injective this
    omega

/-- Monotonicity of `posetWidth` under subset inclusion. -/
@[gcongr]
theorem posetWidth_mono {α : Type*} [LE α] {s₁ s₂ : Set α} (h : s₁ ⊆ s₂) :
    posetWidth s₁ ≤ posetWidth s₂ :=
  posetWidth_le_iff.2 fun _ ht hanti ↦ encard_le_posetWidth (ht.trans h) hanti

/-- `posetWidth ∅ = 0`. -/
@[simp]
theorem posetWidth_empty {α : Type*} [LE α] : posetWidth (∅ : Set α) = 0 := by
  apply le_antisymm _ bot_le
  rw [posetWidth_le_iff]
  intro t ht _
  rw [Set.subset_empty_iff.1 ht, Set.encard_empty]
  exact le_rfl

/-- If `s` is nonempty, `1 ≤ posetWidth s`. -/
theorem one_le_posetWidth {α : Type*} [LE α] {s : Set α} (hs : s.Nonempty) :
    1 ≤ posetWidth s := by
  obtain ⟨x, hx⟩ := hs
  have h1 : ({x} : Set α).encard ≤ posetWidth s :=
    encard_le_posetWidth (Set.singleton_subset_iff.2 hx) (Set.subsingleton_singleton.isAntichain _)
  simpa using h1

/-- `posetWidth s ≤ 1` if and only if `s` is a chain (linearly ordered by `≤`). -/
theorem posetWidth_le_one_iff_isChain {α : Type*} [LE α] {s : Set α} :
    posetWidth s ≤ 1 ↔ IsChain (· ≤ ·) s := by
  rw [posetWidth_le_iff]
  constructor
  · intro h x hx y hy hne
    by_contra hnot
    push Not at hnot
    have hanti : IsAntichain (· ≤ ·) ({x, y} : Set α) := by
      intro a ha b hb hab
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hnot.1
      · exact hnot.2
      · exact (hab rfl).elim
    have hsub : ({x, y} : Set α) ⊆ s := Set.insert_subset hx (Set.singleton_subset_iff.2 hy)
    have hle := h {x, y} hsub hanti
    rw [Set.encard_pair hne] at hle
    exact absurd hle (by decide)
  · intro hchain t hts hanti
    have hsub : t.Subsingleton := by
      intro x hx y hy
      by_contra hne
      rcases hchain (hts hx) (hts hy) hne with hxy | hyx
      · exact hanti hx hy hne hxy
      · exact hanti hy hx (Ne.symm hne) hyx
    exact Set.encard_le_one_iff_subsingleton.2 hsub

/-! ### Memory Complexity `mem(W)` and `memFD(W)` -/

/-- The minimal memory size (in `ℕ∞`) needed by Eve to win `(𝒜, W)` from `v₀`
(taken over memory structures with state type in universe `v`). -/
noncomputable def gameMem {A : Type u} (𝒜 : Arena.{u, v} A) (W : ωLanguage A)
    (v₀ : 𝒜.V) : ℕ∞ :=
  ⨅ (ℳ : Memory.{u, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ) (_ : ν.toEveStrategy.IsWinning W v₀),
    ENat.card ℳ.State

/-- Any winning memory strategy in ANY universe `w` gives an upper bound on `gameMem`. -/
theorem gameMem_le_of_memory {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A} {v₀ : 𝒜.V}
    (ℳ : Memory.{u, v, w} 𝒜) (ν : MemoryStrategy 𝒜 ℳ) (hwin : ν.toEveStrategy.IsWinning W v₀) :
    gameMem 𝒜 W v₀ ≤ ENat.card ℳ.State := by
  by_cases hfin : Finite ℳ.State
  · have : Fintype ℳ.State := Fintype.ofFinite ℳ.State
    let e : ℳ.State ≃ ULift.{v} (Fin (Fintype.card ℳ.State)) :=
      (Fintype.equivFin ℳ.State).trans Equiv.ulift.symm
    let ℳ' : Memory.{u, v, v} 𝒜 :=
      { State := ULift.{v} (Fin (Fintype.card ℳ.State))
        init := e ℳ.init
        update := fun m ed ↦ e (ℳ.update (e.symm m) ed) }
    have hstar : ∀ h : List 𝒜.E, ℳ'.updateStar h = e (ℳ.updateStar h) := by
      intro h
      induction h using List.reverseRecOn with
      | nil => rfl
      | append_singleton l ed ih =>
        simp only [Memory.updateStar_concat, ih, ℳ', Equiv.symm_apply_apply]
    let ν' : MemoryStrategy 𝒜 ℳ' :=
      { nextMove := fun x m ↦ ν.nextMove x (e.symm m)
        src_nextMove := fun x m hx ↦ ν.src_nextMove x (e.symm m) hx }
    have hEq : ν'.toEveStrategy = ν.toEveStrategy := by
      cases ν
      simp only [MemoryStrategy.toEveStrategy, EveStrategy.mk.injEq, ν']
      funext h x
      simp [hstar]
    have hwin' : ν'.toEveStrategy.IsWinning W v₀ := hEq ▸ hwin
    have hcard : ENat.card ℳ'.State = ENat.card ℳ.State := ENat.card_congr e.symm
    calc
      gameMem 𝒜 W v₀ ≤ ENat.card ℳ'.State :=
        iInf_le_of_le ℳ' (iInf_le_of_le ν' (iInf_le_of_le hwin' le_rfl))
      _ = ENat.card ℳ.State := hcard
  · have : Infinite ℳ.State := not_finite_iff_infinite.1 hfin
    rw [ENat.card_eq_top_of_infinite]
    exact le_top

/-- If `gameMem 𝒜 W v₀ < k` (or `gameMem 𝒜 W v₀ ≤ k` when Eve wins), there exists a winning
memory strategy with memory size at most `k`. -/
theorem exists_memory_of_gameMem_le {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A}
    {v₀ : 𝒜.V} {k : ℕ∞} (hwin : EveWins 𝒜 W v₀) (hle : gameMem 𝒜 W v₀ ≤ k) :
    ∃ (ℳ : Memory.{u, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
      ν.toEveStrategy.IsWinning W v₀ ∧ ENat.card ℳ.State ≤ k := by
  by_cases htop : k = ⊤
  · subst htop
    obtain ⟨σ, hσ⟩ := hwin
    let ℳ : Memory.{u, v, v} 𝒜 :=
      { State := List 𝒜.E
        init := []
        update := fun h e ↦ h ++ [e] }
    have hstar : ∀ h : List 𝒜.E, ℳ.updateStar h = h := by
      intro h
      induction h using List.reverseRecOn with
      | nil => rfl
      | append_singleton l e ih => simp [Memory.updateStar_concat, ih, ℳ]
    let ν : MemoryStrategy 𝒜 ℳ :=
      { nextMove := fun x h ↦ σ.next h x
        src_nextMove := fun x h hx ↦ σ.src_next h x hx }
    have hEq : ν.toEveStrategy = σ := by
      cases σ
      simp only [MemoryStrategy.toEveStrategy, EveStrategy.mk.injEq, ν]
      funext h x
      simp [hstar]
    exact ⟨ℳ, ν, hEq ▸ hσ, le_top⟩
  · by_contra hall
    push Not at hall
    have hge : k + 1 ≤ gameMem 𝒜 W v₀ := by
      refine le_iInf fun ℳ ↦ le_iInf fun ν ↦ le_iInf fun hν ↦ ?_
      exact Order.add_one_le_of_lt (hall ℳ ν hν)
    have hle' : k + 1 ≤ k := hge.trans hle
    rcases ENat.ne_top_iff_exists.1 htop with ⟨n, rfl⟩
    have : (n + 1 : ℕ∞) ≤ n := hle'
    have : n + 1 ≤ n := by exact_mod_cast this
    omega

/-- Every winning memory strategy has memory size at least `1`, so `1 ≤ gameMem 𝒜 W v₀`. -/
theorem one_le_gameMem {A : Type u} (𝒜 : Arena.{u, v} A) (W : ωLanguage A) (v₀ : 𝒜.V) :
    1 ≤ gameMem 𝒜 W v₀ := by
  refine le_iInf fun ℳ ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ ?_
  have : Nonempty ℳ.State := ⟨ℳ.init⟩
  exact Order.one_le_iff_pos.2 ENat.card_pos

/-- The memory requirement `mem(W)` over all arenas in universe `v` (`main.tex`, Section 3). -/
noncomputable def mem {A : Type u} (W : ωLanguage A) : ℕ∞ :=
  ⨆ (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V) (_ : EveWins 𝒜 W v₀), gameMem 𝒜 W v₀

/-- The memory requirement `memFD(W)` over all arenas of finite degree in universe `v`
(`main.tex`, Section 3). -/
noncomputable def memFD {A : Type u} (W : ωLanguage A) : ℕ∞ :=
  ⨆ (𝒜 : Arena.{u, v} A) (_ : 𝒜.FiniteDegree) (v₀ : 𝒜.V) (_ : EveWins 𝒜 W v₀),
    gameMem 𝒜 W v₀

/-- Upper-bound characterization of `mem(W)`. -/
theorem mem_le_iff {A : Type u} {W : ωLanguage A} {k : ℕ∞} :
    mem.{u, v} W ≤ k ↔
      ∀ (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V), EveWins 𝒜 W v₀ → gameMem 𝒜 W v₀ ≤ k := by
  simp [mem]

/-- Upper-bound characterization of `memFD(W)`. -/
theorem memFD_le_iff {A : Type u} {W : ωLanguage A} {k : ℕ∞} :
    memFD.{u, v} W ≤ k ↔
      ∀ (𝒜 : Arena.{u, v} A), 𝒜.FiniteDegree → ∀ (v₀ : 𝒜.V),
        EveWins 𝒜 W v₀ → gameMem 𝒜 W v₀ ≤ k := by
  simp [memFD]

/-- Lower-bound witness for `memFD(W)`: a single finite-degree game where Eve wins gives
`gameMem 𝒜 W v₀ ≤ memFD W`. -/
theorem gameMem_le_memFD {A : Type u} {W : ωLanguage A} (𝒜 : Arena.{u, v} A)
    (hfd : 𝒜.FiniteDegree) (v₀ : 𝒜.V) (hwin : EveWins 𝒜 W v₀) :
    gameMem 𝒜 W v₀ ≤ memFD.{u, v} W :=
  le_iSup_of_le 𝒜 (le_iSup_of_le hfd (le_iSup_of_le v₀
    (le_iSup (fun _ : EveWins 𝒜 W v₀ ↦ gameMem 𝒜 W v₀) hwin)))

/-- Lower-bound witness for `mem(W)`: a single game where Eve wins gives
`gameMem 𝒜 W v₀ ≤ mem W`. -/
theorem gameMem_le_mem {A : Type u} {W : ωLanguage A} (𝒜 : Arena.{u, v} A)
    (v₀ : 𝒜.V) (hwin : EveWins 𝒜 W v₀) :
    gameMem 𝒜 W v₀ ≤ mem.{u, v} W :=
  le_iSup_of_le 𝒜 (le_iSup_of_le v₀
    (le_iSup (fun _ : EveWins 𝒜 W v₀ ↦ gameMem 𝒜 W v₀) hwin))

/-- Lower-bound characterization of `gameMem`: if every winning memory strategy from `v₀`
requires at least `k` memory states, then `k ≤ gameMem 𝒜 W v₀`. -/
theorem le_gameMem_iff {A : Type u} {𝒜 : Arena.{u, v} A} {W : ωLanguage A} {v₀ : 𝒜.V} {k : ℕ∞} :
    k ≤ gameMem 𝒜 W v₀ ↔
      ∀ (ℳ : Memory.{u, v, v} 𝒜) (ν : MemoryStrategy 𝒜 ℳ),
        ν.toEveStrategy.IsWinning W v₀ → k ≤ ENat.card ℳ.State := by
  simp [gameMem]

/-- `memFD(W) ≤ mem(W)`. -/
theorem memFD_le_mem {A : Type u} (W : ωLanguage A) : memFD.{u, v} W ≤ mem.{u, v} W :=
  iSup_le fun 𝒜 ↦ iSup_le fun _ ↦ iSup_le fun v₀ ↦ iSup_le fun hwin ↦
    le_iSup_of_le 𝒜 (le_iSup_of_le v₀ (le_iSup (fun _ : EveWins 𝒜 W v₀ ↦ gameMem 𝒜 W v₀) hwin))

/-- An objective `W` is half-positional (over all arenas in universe `v`) if whenever Eve wins
from `v₀`, she has a positional winning strategy from `v₀`. -/
def IsHalfPositional {A : Type u} (W : ωLanguage A) : Prop :=
  ∀ (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V),
    EveWins 𝒜 W v₀ → ∃ σ : PositionalStrategy 𝒜, σ.toEveStrategy.IsWinning W v₀

/-- Characterization of `IsHalfPositional`. -/
theorem isHalfPositional_iff {A : Type u} {W : ωLanguage A} :
    IsHalfPositional.{u, v} W ↔
      ∀ (𝒜 : Arena.{u, v} A) (v₀ : 𝒜.V),
        EveWins 𝒜 W v₀ → ∃ σ : PositionalStrategy 𝒜, σ.toEveStrategy.IsWinning W v₀ :=
  Iff.rfl

/-- An objective `W` is half-positional over arenas of finite degree (in universe `v`) if
whenever Eve wins from `v₀` in a finite-degree arena, she has a positional winning strategy. -/
def IsHalfPositionalFD {A : Type u} (W : ωLanguage A) : Prop :=
  ∀ (𝒜 : Arena.{u, v} A), 𝒜.FiniteDegree → ∀ (v₀ : 𝒜.V),
    EveWins 𝒜 W v₀ → ∃ σ : PositionalStrategy 𝒜, σ.toEveStrategy.IsWinning W v₀

/-- Characterization of `IsHalfPositionalFD`. -/
theorem isHalfPositionalFD_iff {A : Type u} {W : ωLanguage A} :
    IsHalfPositionalFD.{u, v} W ↔
      ∀ (𝒜 : Arena.{u, v} A), 𝒜.FiniteDegree → ∀ (v₀ : 𝒜.V),
        EveWins 𝒜 W v₀ → ∃ σ : PositionalStrategy 𝒜, σ.toEveStrategy.IsWinning W v₀ :=
  Iff.rfl

/-- `IsHalfPositional W` is equivalent to `mem W ≤ 1`. -/
theorem isHalfPositional_iff_mem_le_one {A : Type u} (W : ωLanguage A) :
    IsHalfPositional.{u, v} W ↔ mem.{u, v} W ≤ 1 := by
  constructor
  · intro h
    refine iSup_le fun 𝒜 ↦ iSup_le fun v₀ ↦ iSup_le fun hwin ↦ ?_
    obtain ⟨σ, hσ⟩ := h 𝒜 v₀ hwin
    calc
      gameMem 𝒜 W v₀ ≤ ENat.card (Memory.trivial 𝒜).State :=
        gameMem_le_of_memory (Memory.trivial 𝒜) σ.toMemoryStrategy hσ
      _ = 1 := by simp [Memory.trivial]
  · intro h 𝒜 v₀ hwin
    have hle : gameMem 𝒜 W v₀ ≤ 1 :=
      (le_iSup_of_le 𝒜 (le_iSup_of_le v₀
        (le_iSup (fun _ : EveWins 𝒜 W v₀ ↦ gameMem 𝒜 W v₀) hwin))).trans h
    obtain ⟨ℳ, ν, hν, hcard⟩ := exists_memory_of_gameMem_le hwin hle
    obtain ⟨σ, hσ⟩ := ν.exists_positional_of_encard_le_one hcard
    exact ⟨σ, hσ ▸ hν⟩

/-- `IsHalfPositionalFD W` is equivalent to `memFD W ≤ 1`. -/
theorem isHalfPositionalFD_iff_memFD_le_one {A : Type u} (W : ωLanguage A) :
    IsHalfPositionalFD.{u, v} W ↔ memFD.{u, v} W ≤ 1 := by
  constructor
  · intro h
    refine iSup_le fun 𝒜 ↦ iSup_le fun hfd ↦ iSup_le fun v₀ ↦ iSup_le fun hwin ↦ ?_
    obtain ⟨σ, hσ⟩ := h 𝒜 hfd v₀ hwin
    calc
      gameMem 𝒜 W v₀ ≤ ENat.card (Memory.trivial 𝒜).State :=
        gameMem_le_of_memory (Memory.trivial 𝒜) σ.toMemoryStrategy hσ
      _ = 1 := by simp [Memory.trivial]
  · intro h 𝒜 hfd v₀ hwin
    have hle : gameMem 𝒜 W v₀ ≤ 1 :=
      (le_iSup_of_le 𝒜 (le_iSup_of_le hfd (le_iSup_of_le v₀
        (le_iSup (fun _ : EveWins 𝒜 W v₀ ↦ gameMem 𝒜 W v₀) hwin)))).trans h
    obtain ⟨ℳ, ν, hν, hcard⟩ := exists_memory_of_gameMem_le hwin hle
    obtain ⟨σ, hσ⟩ := ν.exists_positional_of_encard_le_one hcard
    exact ⟨σ, hσ ▸ hν⟩

/-- If `W ≠ ⊥`, then `1 ≤ memFD W` (there is a finite-degree ray arena where Eve wins). -/
theorem one_le_memFD {A : Type u} {W : ωLanguage A} (hW : W ≠ ⊥) :
    1 ≤ memFD.{u, v} W := by
  have hne : ∃ ρ : ωSequence A, ρ ∈ W := by
    by_contra h
    push Not at h
    exact hW (ωLanguage.mem_ext fun ρ ↦ by simp [h ρ])
  obtain ⟨ρ, hρ⟩ := hne
  let 𝒜 : Arena.{u, v} A :=
    { V := ULift.{v} ℕ
      E := ULift.{v} ℕ
      src := id
      tgt := fun n ↦ ULift.up (n.down + 1)
      eveVertices := Set.univ
      color := fun n ↦ ρ n.down
      noDeadEnd := fun n ↦ ⟨n, rfl⟩ }
  have hfd : 𝒜.FiniteDegree := by
    intro n
    have hsub : { e : 𝒜.E | 𝒜.src e = n } = {n} := by
      ext e; simp [𝒜]
    rw [hsub]
    exact Set.finite_singleton n
  let σ : EveStrategy 𝒜 :=
    { next := fun _ n ↦ n
      src_next := fun _ _ _ ↦ rfl }
  have hwin : EveWins 𝒜 W (ULift.up 0) := by
    refine ⟨σ, isWinning_iff_consistent.2 fun π hπ ↦ ?_⟩
    have hpi : ∀ k, π k = ULift.up k := by
      intro k
      induction k with
      | zero => exact hπ.1.1
      | succ k ih =>
        have hsrc : 𝒜.src (π (k + 1)) = 𝒜.tgt (π k) := hπ.1.2 k
        simpa [𝒜, ih] using hsrc
    have hmap : π.map 𝒜.color = ρ := by
      ext k
      simp [ωSequence.get_map, hpi k, 𝒜]
    rwa [hmap]
  exact (one_le_gameMem 𝒜 W (ULift.up 0)).trans
    (le_iSup_of_le 𝒜 (le_iSup_of_le hfd (le_iSup_of_le (ULift.up 0)
      (le_iSup (fun _ : EveWins 𝒜 W (ULift.up 0) ↦ gameMem 𝒜 W (ULift.up 0)) hwin))))

/-- When `W ≠ ⊥`, `IsHalfPositional W` is equivalent to `mem W = 1` (`main.tex`, Section 3). -/
theorem isHalfPositional_iff_mem_eq_one {A : Type u} {W : ωLanguage A} (hW : W ≠ ⊥) :
    IsHalfPositional.{u, v} W ↔ mem.{u, v} W = 1 := by
  rw [isHalfPositional_iff_mem_le_one]
  exact ⟨fun h ↦ le_antisymm h ((one_le_memFD hW).trans (memFD_le_mem W)), fun h ↦ h.le⟩

/-- When `W ≠ ⊥`, `IsHalfPositionalFD W` is equivalent to `memFD W = 1`. -/
theorem isHalfPositionalFD_iff_memFD_eq_one {A : Type u} {W : ωLanguage A} (hW : W ≠ ⊥) :
    IsHalfPositionalFD.{u, v} W ↔ memFD.{u, v} W = 1 := by
  rw [isHalfPositionalFD_iff_memFD_le_one]
  exact ⟨fun h ↦ le_antisymm h (one_le_memFD hW), fun h ↦ h.le⟩

end Papers.arxiv_2212_12024
