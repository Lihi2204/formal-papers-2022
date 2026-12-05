module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Brihaye, Sophie Pinchinat, Alexandre
   Terefenko, "Adversarial Formal Semantics of Attack Trees and Related Problems",
   arXiv:2209.10322, https://arxiv.org/abs/2209.10322, DOI:
   https://doi.org/10.4204/EPTCS.370.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10322.PathMembership
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup

/-!
# Upper Bound of Theorem `thm:SM` (`main.tex:1107`): Strategy Membership (`SM`) is in `coNP`

Formalizes concrete finite-memory (including positional / memoryless) Attacker strategies,
concrete instances of the Strategy Membership decision problem `SM` (Section 5 of
`arXiv:2209.10322`), and proves `SM ∈ coNP`:

## Main definitions

* `Papers.arxiv_2209_10322.ConcreteFMStrategy`,
  `Papers.arxiv_2209_10322.encConcreteFMStrategy`: concrete finite-memory (Moore) Attacker
  strategy with starting position `startPos` (`numMem = 0` gives positional strategies).
* `Papers.arxiv_2209_10322.SMInstance`, `Papers.arxiv_2209_10322.encSMInstance`,
  `Papers.arxiv_2209_10322.SM`: concrete instances and decision problem for Strategy Membership.
* `Papers.arxiv_2209_10322.smCoCheck`: polynomial-time `NP` verifier for `SMᶜ`.

## Main results

* `Papers.arxiv_2209_10322.SM_mem_coNP`: `SM ∈ coNP encSMInstance`, proved via the bounded
  co-certificate characterization `exists_witness_finiteMemory_iff_forall_bounded` and the
  polynomial-time path-membership decider `evalPathDP` (`main.tex:1107`).

## References

* Thomas Brihaye, Sophie Pinchinat, Alexandre Terefenko, *Adversarial Formal Semantics of Attack
  Trees and Related Problems*, EPTCS 370 (GandALF 2022), pp. 163–178,
  DOI `10.4204/EPTCS.370.11`, `arXiv:2209.10322`.
-/

public section

namespace Papers.arxiv_2209_10322

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete finite-memory strategies and `SM` instances -/

/-- A concrete finite-memory (Moore) Attacker strategy together with a starting position `startPos`.
The memory space is `Fin (numMem + 1)` (`numMem = 0` represents a positional / memoryless
strategy). Out-of-range table entries are clamped via `min`. -/
@[ext]
structure ConcreteFMStrategy where
  /-- Number of memory states minus one (encoded in unary; `0` = positional strategy). -/
  numMem : ℕ
  /-- Initial memory state (clamped to `≤ numMem`). -/
  init : ℕ
  /-- Memory transition table: `update[q][v]` is the next memory state (clamped to `≤ numMem`). -/
  update : List (List ℕ)
  /-- Action selection table: `action[q][v]` is Attacker's action (clamped to `≤ numAct₁`). -/
  action : List (List ℕ)
  /-- Starting game position `v₀`. -/
  startPos : ℕ
  deriving DecidableEq

/-- Clamped initial memory state of a concrete finite-memory strategy. -/
@[expose]
def ConcreteFMStrategy.initMem (fm : ConcreteFMStrategy) : ℕ :=
  min fm.numMem fm.init

/-- Clamped memory transition step of a concrete finite-memory strategy. -/
@[expose]
def ConcreteFMStrategy.stepMem (fm : ConcreteFMStrategy) (q v : ℕ) : ℕ :=
  min fm.numMem ((fm.update.getD q []).getD v 0)

/-- Clamped Attacker action selected by `fm` on arena `G` at memory state `q` and position `v`. -/
@[expose]
def ConcreteFMStrategy.pickAct (fm : ConcreteFMStrategy) (G : ConcreteGameArena) (q v : ℕ) : ℕ :=
  min G.numAct₁ ((fm.action.getD q []).getD v 0)

/-- Finite-memory strategy `FiniteMemoryStrategy G.toGameArena (Fin (fm.numMem + 1))` induced by
`fm` on `G`. -/
@[expose]
def ConcreteFMStrategy.toFiniteMemoryStrategy (fm : ConcreteFMStrategy) (G : ConcreteGameArena) :
    FiniteMemoryStrategy G.toGameArena (Fin (fm.numMem + 1)) where
  init := ⟨fm.initMem, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  upd := fun q v => ⟨fm.stepMem q.val v.val, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
  act := fun q v => ⟨fm.pickAct G q.val v.val, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- Binary encoding of a `ConcreteFMStrategy` (with `numMem` in unary). -/
def encConcreteFMStrategy : ConcreteFMStrategy ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun fm : ConcreteFMStrategy =>
      ((fm.numMem, fm.init), ((fm.update, fm.action), fm.startPos)), by
      intro a b h
      cases a; cases b; simp only [Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, ⟨⟨rfl, rfl⟩, rfl⟩⟩; rfl⟩
    (encPair (encPair encUnary encNat)
      (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat))

/-- Definitional unfolding of `encConcreteFMStrategy`. -/
theorem encConcreteFMStrategy_apply (fm : ConcreteFMStrategy) :
    encConcreteFMStrategy fm =
      encPair (encPair encUnary encNat)
        (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
        ((fm.numMem, fm.init), ((fm.update, fm.action), fm.startPos)) := by rfl

/-- An instance of the Strategy Membership problem `SM` (`main.tex:888-893`, `thm:SM`):
a concurrent game arena `arena`, an attack tree `tree`, and a finite-memory Attacker strategy
`strategy` (including its starting position `startPos`). -/
@[ext]
structure SMInstance where
  /-- The concurrent game arena. -/
  arena : ConcreteGameArena
  /-- The attack tree. -/
  tree : AttackTree ℕ
  /-- The finite-memory Attacker strategy and starting position. -/
  strategy : ConcreteFMStrategy

/-- Binary encoding of an `SMInstance`. -/
def encSMInstance : SMInstance ↪ List Bool :=
  Function.Embedding.trans
    ⟨fun x : SMInstance => (x.arena, (x.tree, x.strategy)), by
      intro a b h
      cases a; cases b; simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl⟩
    (encPair encConcreteGameArena (encPair encAttackTree encConcreteFMStrategy))

/-- Definitional unfolding of `encSMInstance`. -/
theorem encSMInstance_apply (x : SMInstance) :
    encSMInstance x =
      encPair encConcreteGameArena (encPair encAttackTree encConcreteFMStrategy)
        (x.arena, (x.tree, x.strategy)) := by rfl

/-- The **Strategy Membership problem `SM`** (`main.tex:888-893`, `main.tex:1102-1105`):
an instance `(G, τ, σ)` belongs to `SM` iff `σ.startPos` is a valid position of `G` and `σ` admits
a witness s-tree `T ∈ Strat_G(τ)` (i.e., `T` is a finite prefix of `T^σ_{startPos}` whose leaves
all lie in `Paths_G(τ)`). -/
@[expose]
def SM : Set SMInstance :=
  {x | ∃ h : x.strategy.startPos < x.arena.val.length,
    ∃ T ∈ strategySemantics x.arena.toGameArena x.tree,
      T.IsPrefix (stratSTree₁ x.arena.toGameArena
        (x.strategy.toFiniteMemoryStrategy x.arena).toStrategy ⟨x.strategy.startPos, h⟩)}

/-! ### `SM ∈ coNP` (`main.tex:1107`) -/

section SMMembership

private theorem liftPath_cons (n a : ℕ) (as : List ℕ)
    (h : ∀ s ∈ a :: as, s < n) (ha : a < n) (has : ∀ s ∈ as, s < n) :
    liftPath n (a :: as) h = ⟨a, ha⟩ :: liftPath n as has := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    apply Fin.ext
    rw [getElem_liftPath]
    cases i with
    | zero => rfl
    | succ r =>
      simp only [List.getElem_cons_succ]
      rw [getElem_liftPath]

private theorem liftPath_take (n : ℕ) (π : List ℕ) (h : ∀ s ∈ π, s < n) (k : ℕ) :
    (liftPath n π h).take k =
      liftPath n (π.take k) (fun s hs => h s (List.mem_of_mem_take hs)) := by
  simpa only [List.drop_zero] using liftPath_take_drop n π h 0 k

private theorem memAfter_toFiniteMemoryStrategy (G : ConcreteGameArena) (fm : ConcreteFMStrategy) :
    ∀ (π : List ℕ) (hbound : ∀ s ∈ π, s < G.val.length) (q : Fin (fm.numMem + 1)),
      ((fm.toFiniteMemoryStrategy G).memAfter q (liftPath G.val.length π hbound)).val =
        π.foldl fm.stepMem q.val
  | [], _, _ => rfl
  | a :: as, hbound, q => by
    have ha : a < G.val.length := hbound a (List.mem_cons_self ..)
    have has : ∀ s ∈ as, s < G.val.length := fun s hs => hbound s (List.mem_cons_of_mem _ hs)
    rw [liftPath_cons G.val.length a as hbound ha has, FiniteMemoryStrategy.memAfter_cons,
      List.foldl_cons]
    exact memAfter_toFiniteMemoryStrategy G fm as has _

/-- Checks whether there exists a Defender action `a₂ ∈ Fin (G.numAct₂ + 1)` transitioning from
`v` to `u` when Attacker plays `fm.pickAct G q v`. -/
def hasFMStep (G : ConcreteGameArena) (fm : ConcreteFMStrategy) (q v u : ℕ) : Bool :=
  (List.range (G.numAct₂ + 1)).any fun a₂ => decide (G.stepPos v (fm.pickAct G q v) a₂ = u)

/-- Checks whether a concrete position list `π` is consistent with `fm` on `G` at every step. -/
def isFMConsistentPath (G : ConcreteGameArena) (fm : ConcreteFMStrategy) (π : List ℕ) : Bool :=
  (List.range (π.length - 1)).all fun t =>
    hasFMStep G fm ((π.take (t + 1)).foldl fm.stepMem fm.initMem) (π.getD t 0) (π.getD (t + 1) 0)

private theorem isFMConsistentPath_eq_true_iff (G : ConcreteGameArena) (fm : ConcreteFMStrategy)
    (π : List ℕ) (hne : π ≠ []) (hbound : ∀ s ∈ π, s < G.val.length) :
    isFMConsistentPath G fm π = true ↔
      G.toGameArena.IsConsistentHistory₁ (fm.toFiniteMemoryStrategy G).toStrategy
        (liftPath G.val.length π hbound) := by
  have hstep_iff : ∀ t (ht : t + 1 < π.length),
      hasFMStep G fm ((π.take (t + 1)).foldl fm.stepMem fm.initMem)
          (π.getD t 0) (π.getD (t + 1) 0) = true ↔
        ∃ a₂ : Fin (G.numAct₂ + 1),
          G.toGameArena.trans ((liftPath G.val.length π hbound)[t]'(by simp; omega))
            ((fm.toFiniteMemoryStrategy G).act
              ((fm.toFiniteMemoryStrategy G).memAfter (fm.toFiniteMemoryStrategy G).init
                ((liftPath G.val.length π hbound).take (t + 1)))
              ((liftPath G.val.length π hbound)[t]'(by simp; omega)))
            a₂ = (liftPath G.val.length π hbound)[t + 1]'(by simp; omega) := by
    intro t ht
    have ht0 : t < π.length := by omega
    have hbound_tk : ∀ s ∈ π.take (t + 1), s < G.val.length := fun s hs =>
      hbound s (List.mem_of_mem_take hs)
    have htk_eq : (liftPath G.val.length π hbound).take (t + 1) =
        liftPath G.val.length (π.take (t + 1)) hbound_tk :=
      liftPath_take G.val.length π hbound (t + 1)
    have hmem_eq : ((fm.toFiniteMemoryStrategy G).memAfter (fm.toFiniteMemoryStrategy G).init
        ((liftPath G.val.length π hbound).take (t + 1))).val =
        (π.take (t + 1)).foldl fm.stepMem fm.initMem := by
      rw [htk_eq]
      exact memAfter_toFiniteMemoryStrategy G fm (π.take (t + 1)) hbound_tk _
    have hact_val : ((fm.toFiniteMemoryStrategy G).act
        ((fm.toFiniteMemoryStrategy G).memAfter (fm.toFiniteMemoryStrategy G).init
          ((liftPath G.val.length π hbound).take (t + 1)))
        ((liftPath G.val.length π hbound)[t]'(by simp; omega))).val =
        fm.pickAct G ((π.take (t + 1)).foldl fm.stepMem fm.initMem) π[t] := by
      change fm.pickAct G
        ((fm.toFiniteMemoryStrategy G).memAfter (fm.toFiniteMemoryStrategy G).init
          ((liftPath G.val.length π hbound).take (t + 1))).val
        ((liftPath G.val.length π hbound)[t]'(by simp; omega)).val = _
      rw [hmem_eq, getElem_liftPath]
    simp only [hasFMStep, List.any_eq_true, List.mem_range, decide_eq_true_eq,
      List.getD_eq_getElem _ _ ht0, List.getD_eq_getElem _ _ ht]
    constructor
    · rintro ⟨a₂, ha₂, hst⟩
      refine ⟨⟨a₂, ha₂⟩, Fin.ext ?_⟩
      change G.stepPos ((liftPath G.val.length π hbound)[t]'(by simp; omega)).val
        ((fm.toFiniteMemoryStrategy G).act _ _).val a₂ =
        ((liftPath G.val.length π hbound)[t + 1]'(by simp; omega)).val
      rw [hact_val, getElem_liftPath, getElem_liftPath]
      exact hst
    · rintro ⟨a₂, hst⟩
      refine ⟨a₂.val, a₂.isLt, ?_⟩
      have hval : G.stepPos ((liftPath G.val.length π hbound)[t]'(by simp; omega)).val
          ((fm.toFiniteMemoryStrategy G).act _ _).val a₂.val =
          ((liftPath G.val.length π hbound)[t + 1]'(by simp; omega)).val :=
        congrArg Fin.val hst
      rw [hact_val, getElem_liftPath, getElem_liftPath] at hval
      exact hval
  have hgetLast_tk : ∀ t (ht : t + 1 < π.length),
      ((liftPath G.val.length π hbound).take (t + 1)).getLast
          (by simp [hne]) =
        (liftPath G.val.length π hbound)[t]'(by simp; omega) := by
    intro t ht
    rw [List.getLast_eq_getElem]
    have hlen : ((liftPath G.val.length π hbound).take (t + 1)).length = t + 1 :=
      List.length_take_of_le (by simp; omega)
    simp only [List.getElem_take, hlen, Nat.add_sub_cancel]
  simp only [isFMConsistentPath, List.all_eq_true, List.mem_range]
  constructor
  · intro hall
    have hsteps : ∀ t (ht : t + 1 < (liftPath G.val.length π hbound).length),
        ∃ a₂ : Fin (G.numAct₂ + 1),
          G.toGameArena.trans ((liftPath G.val.length π hbound)[t]'(by omega))
            ((fm.toFiniteMemoryStrategy G).act
              ((fm.toFiniteMemoryStrategy G).memAfter (fm.toFiniteMemoryStrategy G).init
                ((liftPath G.val.length π hbound).take (t + 1)))
              ((liftPath G.val.length π hbound)[t]'(by omega)))
            a₂ = (liftPath G.val.length π hbound)[t + 1]'ht := by
      intro t ht
      have ht' : t + 1 < π.length := by simpa using ht
      exact (hstep_iff t ht').mp (hall t (by omega))
    have hhist : G.toGameArena.IsHistory (liftPath G.val.length π hbound) := by
      rw [G.toGameArena.isHistory_iff_isStepChain, IsStepChain.iff_forall_getElem]
      refine ⟨by simpa using hne, fun t ht => ?_⟩
      obtain ⟨a₂, ha₂⟩ := hsteps t ht
      exact ⟨_, a₂, ha₂⟩
    refine ⟨hhist, fun t ht => ?_⟩
    obtain ⟨a₂, ha₂⟩ := hsteps t ht
    refine ⟨a₂, ?_⟩
    simpa only [FiniteMemoryStrategy.toStrategy_apply, hgetLast_tk t (by simpa using ht)] using ha₂
  · rintro ⟨_, hcons⟩ t ht
    have ht' : t + 1 < π.length := by omega
    rw [hstep_iff t ht']
    obtain ⟨a₂, ha₂⟩ := hcons t (by simp; omega)
    refine ⟨a₂, ?_⟩
    simpa only [FiniteMemoryStrategy.toStrategy_apply, hgetLast_tk t ht'] using ha₂

/-- Polynomial-time `NP` verifier for `SMᶜ`: checks that either `startPos ≥ |Pos|`, or `π` is an
`fm`-consistent history from `startPos` of length `|Pos| × (numMem + 1) × numLeaves(τ) + 1` with no
prefix accepted by `evalPathDP`. -/
def smCoCheck (x : SMInstance) (π : List ℕ) : Bool :=
  decide (x.arena.val.length ≤ x.strategy.startPos) ||
    (decide (π.length = x.arena.val.length * (x.strategy.numMem + 1) * x.tree.numLeaves + 1) &&
     decide (π.headD 0 = x.strategy.startPos) &&
     π.all (fun s => decide (s < x.arena.val.length)) &&
     isFMConsistentPath x.arena x.strategy π &&
     (List.range π.length).all fun k => !evalPathDP x.arena.val (π.take (k + 1)) x.tree)

section PolyTimeSM

open ComputableInPolyTime

private theorem computableInPolyTime_fm_rep :
    ComputableInPolyTime
      (fun fm : ConcreteFMStrategy =>
        ((fm.numMem, fm.init), ((fm.update, fm.action), fm.startPos)))
      encConcreteFMStrategy
      (encPair (encPair encUnary encNat)
        (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)) :=
  of_eq fun fm => (encConcreteFMStrategy_apply fm).symm

private theorem computableInPolyTime_fm_numMem :
    ComputableInPolyTime ConcreteFMStrategy.numMem encConcreteFMStrategy encUnary :=
  (fst _ _).comp ((fst _ _).comp computableInPolyTime_fm_rep)

private theorem computableInPolyTime_fm_init :
    ComputableInPolyTime ConcreteFMStrategy.init encConcreteFMStrategy encNat :=
  (snd _ _).comp ((fst _ _).comp computableInPolyTime_fm_rep)

private theorem computableInPolyTime_fm_update :
    ComputableInPolyTime ConcreteFMStrategy.update encConcreteFMStrategy
      (encList (encList encNat)) :=
  (fst _ _).comp ((fst _ _).comp ((snd _ _).comp computableInPolyTime_fm_rep))

private theorem computableInPolyTime_fm_action :
    ComputableInPolyTime ConcreteFMStrategy.action encConcreteFMStrategy
      (encList (encList encNat)) :=
  (snd _ _).comp ((fst _ _).comp ((snd _ _).comp computableInPolyTime_fm_rep))

private theorem computableInPolyTime_fm_startPos :
    ComputableInPolyTime ConcreteFMStrategy.startPos encConcreteFMStrategy encNat :=
  (snd _ _).comp ((snd _ _).comp computableInPolyTime_fm_rep)

private theorem computableInPolyTime_fm_initMem :
    ComputableInPolyTime ConcreteFMStrategy.initMem encConcreteFMStrategy encUnary := by
  unfold ConcreteFMStrategy.initMem
  exact binary_min_unary' computableInPolyTime_fm_numMem computableInPolyTime_fm_init

private theorem computableInPolyTime_fm_stepMem :
    ComputableInPolyTime
      (fun p : (ConcreteFMStrategy × ℕ) × ℕ => p.1.1.stepMem p.1.2 p.2)
      (encPair (encPair encConcreteFMStrategy encUnary) encNat) encUnary := by
  set encQ := encPair (encPair encConcreteFMStrategy encUnary) encNat
  have hfm : ComputableInPolyTime (fun p : (ConcreteFMStrategy × ℕ) × ℕ => p.1.1)
      encQ encConcreteFMStrategy := (fst _ _).comp (fst _ _)
  have hq : ComputableInPolyTime (fun p : (ConcreteFMStrategy × ℕ) × ℕ => p.1.2)
      encQ encUnary := (snd _ _).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (ConcreteFMStrategy × ℕ) × ℕ => p.2)
      encQ encNat := snd _ _
  have hrow : ComputableInPolyTime
      (fun p : (ConcreteFMStrategy × ℕ) × ℕ => p.1.1.update.getD p.1.2 [])
      encQ (encList encNat) :=
    listGetDWithInput (computableInPolyTime_fm_update.comp hfm) hq []
  have hraw : ComputableInPolyTime
      (fun p : (ConcreteFMStrategy × ℕ) × ℕ => (p.1.1.update.getD p.1.2 []).getD p.2 0)
      encQ encNat :=
    listGetD_binary 0 hrow hv
  unfold ConcreteFMStrategy.stepMem
  exact binary_min_unary' (computableInPolyTime_fm_numMem.comp hfm) hraw

private theorem computableInPolyTime_fm_pickAct :
    ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ =>
        p.1.pickAct p.2.1 p.2.2.1 p.2.2.2)
      (encPair encConcreteFMStrategy
        (encPair encConcreteGameArena (encPair encUnary encNat))) encUnary := by
  set encQ := encPair encConcreteFMStrategy (encPair encConcreteGameArena (encPair encUnary encNat))
  have hfm : ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ => p.1)
      encQ encConcreteFMStrategy := fst _ _
  have hG : ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ => p.2.1)
      encQ encConcreteGameArena := (fst _ _).comp (snd _ _)
  have hq : ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ => p.2.2.1)
      encQ encUnary := (fst _ _).comp ((snd _ _).comp (snd _ _))
  have hv : ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ => p.2.2.2)
      encQ encNat := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hrow : ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ => p.1.action.getD p.2.2.1 [])
      encQ (encList encNat) :=
    listGetDWithInput (computableInPolyTime_fm_action.comp hfm) hq []
  have hraw : ComputableInPolyTime
      (fun p : ConcreteFMStrategy × ConcreteGameArena × ℕ × ℕ =>
        (p.1.action.getD p.2.2.1 []).getD p.2.2.2 0) encQ encNat :=
    listGetD_binary 0 hrow hv
  unfold ConcreteFMStrategy.pickAct
  exact binary_min_unary' (computableInPolyTime_arena_numAct₁.comp hG) hraw

private theorem computableInPolyTime_hasFMStep :
    ComputableInPolyTime
      (fun p : ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ =>
        hasFMStep p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encConcreteGameArena
        (encPair encConcreteFMStrategy (encPair encUnary (encPair encNat encNat)))) encBool := by
  set encQ := encPair encConcreteGameArena
    (encPair encConcreteFMStrategy (encPair encUnary (encPair encNat encNat)))
  have hG : ComputableInPolyTime
      (fun p : ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ => p.1)
      encQ encConcreteGameArena := fst _ _
  have hnum2 : ComputableInPolyTime
      (fun p : ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ => p.1.numAct₂ + 1)
      encQ encUnary := unary_add' (computableInPolyTime_arena_numAct₂.comp hG) (const 1)
  unfold hasFMStep
  refine anyWithInput (range.comp hnum2) ?_
  set encR := encPair encQ encUnary
  have hrG : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ => r.1.1)
      encR encConcreteGameArena := hG.comp (fst _ _)
  have hrfm : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ => r.1.2.1)
      encR encConcreteFMStrategy := ((fst _ _).comp (snd _ _)).comp (fst _ _)
  have hrq : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ => r.1.2.2.1)
      encR encUnary := ((fst _ _).comp ((snd _ _).comp (snd _ _))).comp (fst _ _)
  have hrv : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ => r.1.2.2.2.1)
      encR encNat :=
    ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp (fst _ _)
  have hru : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ => r.1.2.2.2.2)
      encR encNat :=
    ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _)))).comp (fst _ _)
  have hra₂ : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ => r.2)
      encR encUnary := snd _ _
  have hact : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ =>
        r.1.2.1.pickAct r.1.1 r.1.2.2.1 r.1.2.2.2.1) encR encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_fm_pickAct.comp (hrfm.prod (hrG.prod (hrq.prod hrv)))
  have hstep : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × ℕ × ℕ × ℕ) × ℕ =>
        r.1.1.stepPos r.1.2.2.2.1 (r.1.2.1.pickAct r.1.1 r.1.2.2.1 r.1.2.2.2.1) r.2)
      encR encNat := by
    simpa only [Function.comp_def] using
      computableInPolyTime_stepPos.comp (hrG.prod (hrv.prod (hact.prod hra₂)))
  exact decide_eq' hstep hru

private theorem length_encUnary_eq (n : ℕ) : (encUnary n).length = n := by
  change (List.replicate n true).length = n
  exact List.length_replicate

private theorem numMem_le_length_encFM (fm : ConcreteFMStrategy) :
    fm.numMem ≤ (encConcreteFMStrategy fm).length := by
  rw [encConcreteFMStrategy_apply]
  have h1 := length_le_encPair_left (encPair encUnary encNat)
    (encPair (encPair (encList (encList encNat)) (encList (encList encNat))) encNat)
    ((fm.numMem, fm.init), ((fm.update, fm.action), fm.startPos))
  have h2 := length_le_encPair_left encUnary encNat (fm.numMem, fm.init)
  have h3 := length_encUnary_eq fm.numMem
  dsimp only at h1 h2
  omega

private theorem computableInPolyTime_fmMemAt :
    ComputableInPolyTime
      (fun r : (ConcreteFMStrategy × List ℕ) × ℕ =>
        (r.1.2.take (r.2 + 1)).foldl r.1.1.stepMem r.1.1.initMem)
      (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary) encUnary := by
  have hrfm : ComputableInPolyTime (fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.1)
      (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary)
      encConcreteFMStrategy := (fst _ _).comp (fst _ _)
  have hrπ : ComputableInPolyTime (fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.2)
      (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary)
      (encList encNat) := (snd _ _).comp (fst _ _)
  have hrt : ComputableInPolyTime (fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.2)
      (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary) encUnary := snd _ _
  have htake : ComputableInPolyTime
      (fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.2.take (r.2 + 1))
      (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary)
      (encList encNat) := listTakeWithInput hrπ (unary_add' hrt (const 1))
  have hinit : ComputableInPolyTime (fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.1.initMem)
      (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary) encUnary := by
    simpa only [Function.comp_def] using computableInPolyTime_fm_initMem.comp hrfm
  have hgrowth : PolyBounded
      (fun r : (ConcreteFMStrategy × List ℕ) × ℕ =>
        (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary r).length)
      (fun r =>
        (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary r).length) :=
    PolyBounded.self
  have hstepBound : ∀ (r : (ConcreteFMStrategy × List ℕ) × ℕ) (q v : ℕ),
      v ∈ r.1.2.take (r.2 + 1) →
      (encUnary (r.1.1.stepMem q v)).length ≤
        (encUnary q).length +
          (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary r).length := by
    intro r q v _
    calc (encUnary (r.1.1.stepMem q v)).length
        = r.1.1.stepMem q v := length_encUnary_eq _
      _ ≤ r.1.1.numMem := Nat.min_le_left _ _
      _ ≤ (encConcreteFMStrategy r.1.1).length := numMem_le_length_encFM r.1.1
      _ ≤ (encPair encConcreteFMStrategy (encList encNat) r.1).length :=
          length_le_encPair_left encConcreteFMStrategy (encList encNat) r.1
      _ ≤ (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary r).length :=
          length_le_encPair_left (encPair encConcreteFMStrategy (encList encNat)) encUnary r
      _ ≤ (encUnary q).length +
          (encPair (encPair encConcreteFMStrategy (encList encNat)) encUnary r).length :=
        Nat.le_add_left _ _
  have hfold := foldlWith_of_bounded_growth (encA := encNat) (encL := encList encNat)
    (encB := encUnary) (encP := encConcreteFMStrategy)
    (par := fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.1)
    (list := fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.2.take (r.2 + 1))
    (init := fun r : (ConcreteFMStrategy × List ℕ) × ℕ => r.1.1.initMem)
    (step := ConcreteFMStrategy.stepMem)
    hrfm htake hinit computableInPolyTime_fm_stepMem hgrowth hstepBound
  exact hfold

private theorem computableInPolyTime_isFMConsistentPath :
    ComputableInPolyTime
      (fun p : ConcreteGameArena × ConcreteFMStrategy × List ℕ =>
        isFMConsistentPath p.1 p.2.1 p.2.2)
      (encPair encConcreteGameArena (encPair encConcreteFMStrategy (encList encNat))) encBool := by
  set encQ := encPair encConcreteGameArena (encPair encConcreteFMStrategy (encList encNat))
  have hπ : ComputableInPolyTime
      (fun p : ConcreteGameArena × ConcreteFMStrategy × List ℕ => p.2.2)
      encQ (encList encNat) := (snd _ _).comp (snd _ _)
  unfold isFMConsistentPath
  refine allWithInput (range.comp (unary_sub' ((length_list _).comp hπ) (const 1))) ?_
  set encR := encPair encQ encUnary
  have hrG : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ => r.1.1)
      encR encConcreteGameArena := (fst _ _).comp (fst _ _)
  have hrfm : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ => r.1.2.1)
      encR encConcreteFMStrategy := ((fst _ _).comp (snd _ _)).comp (fst _ _)
  have hrπ : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ => r.1.2.2)
      encR (encList encNat) := ((snd _ _).comp (snd _ _)).comp (fst _ _)
  have hrt : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ => r.2)
      encR encUnary := snd _ _
  have hmem : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ =>
        (r.1.2.2.take (r.2 + 1)).foldl r.1.2.1.stepMem r.1.2.1.initMem) encR encUnary := by
    simpa only [Function.comp_def] using
      computableInPolyTime_fmMemAt.comp (((snd _ _).comp (fst _ _)).prod hrt)
  have hv : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ => r.1.2.2.getD r.2 0)
      encR encNat := listGetDWithInput hrπ hrt 0
  have hu : ComputableInPolyTime
      (fun r : (ConcreteGameArena × ConcreteFMStrategy × List ℕ) × ℕ => r.1.2.2.getD (r.2 + 1) 0)
      encR encNat := listGetDWithInput hrπ (unary_add' hrt (const 1)) 0
  have hres := computableInPolyTime_hasFMStep.comp (hrG.prod (hrfm.prod (hmem.prod (hv.prod hu))))
  convert hres using 1
  rfl

private theorem computableInPolyTime_sm_rep :
    ComputableInPolyTime (fun x : SMInstance => (x.arena, (x.tree, x.strategy))) encSMInstance
      (encPair encConcreteGameArena (encPair encAttackTree encConcreteFMStrategy)) :=
  of_eq fun x => (encSMInstance_apply x).symm

private theorem computableInPolyTime_smCoCheck :
    ComputableInPolyTime (fun p : SMInstance × List ℕ => smCoCheck p.1 p.2)
      (encPair encSMInstance (encList encNat)) encBool := by
  set encQ := encPair encSMInstance (encList encNat)
  have hG : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.arena)
      encQ encConcreteGameArena := ((fst _ _).comp computableInPolyTime_sm_rep).comp (fst _ _)
  have hτ : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.tree)
      encQ encAttackTree :=
    ((fst _ _).comp ((snd _ _).comp computableInPolyTime_sm_rep)).comp (fst _ _)
  have hfm : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.strategy)
      encQ encConcreteFMStrategy :=
    ((snd _ _).comp ((snd _ _).comp computableInPolyTime_sm_rep)).comp (fst _ _)
  have hπ : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.2)
      encQ (encList encNat) := snd _ _
  have hval : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.arena.val)
      encQ (encList (encList encNat)) := computableInPolyTime_arena_val.comp hG
  have hvalLen : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.arena.val.length)
      encQ encUnary := (length_list _).comp hval
  have hvalLenBin : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.arena.val.length)
      encQ encNat := unary_to_binary.comp hvalLen
  have hstart : ComputableInPolyTime (fun p : SMInstance × List ℕ => p.1.strategy.startPos)
      encQ encNat := computableInPolyTime_fm_startPos.comp hfm
  have hbadStart : ComputableInPolyTime
      (fun p : SMInstance × List ℕ => decide (p.1.arena.val.length ≤ p.1.strategy.startPos))
      encQ encBool := by
    have hlt := bool_not.comp (binary_lt' hstart hvalLenBin)
    convert hlt using 1
    funext p
    by_cases h : p.1.arena.val.length ≤ p.1.strategy.startPos
    · have hnot : ¬p.1.strategy.startPos < p.1.arena.val.length := by omega
      simp [h, hnot]
    · have hlt' : p.1.strategy.startPos < p.1.arena.val.length := by omega
      simp [h, hlt']
  have hL : ComputableInPolyTime
      (fun p : SMInstance × List ℕ =>
        p.1.arena.val.length * (p.1.strategy.numMem + 1) * p.1.tree.numLeaves + 1)
      encQ encUnary :=
    unary_add'
      (unary_mul' (unary_mul' hvalLen
          (unary_add' (computableInPolyTime_fm_numMem.comp hfm) (const 1)))
        (computableInPolyTime_numLeaves.comp hτ))
      (const 1)
  have hlenEq : ComputableInPolyTime
      (fun p : SMInstance × List ℕ =>
        decide (p.2.length =
          p.1.arena.val.length * (p.1.strategy.numMem + 1) * p.1.tree.numLeaves + 1))
      encQ encBool := by
    have hb := unary_beq ((length_list _).comp hπ) hL
    convert hb using 1
    funext p
    by_cases h : p.2.length =
        p.1.arena.val.length * (p.1.strategy.numMem + 1) * p.1.tree.numLeaves + 1 <;>
      simp [h]
  have hheadEq : ComputableInPolyTime
      (fun p : SMInstance × List ℕ => decide (p.2.headD 0 = p.1.strategy.startPos))
      encQ encBool :=
    decide_eq' (listHeadDWithInput hπ (const 0)) hstart
  have hbound : ComputableInPolyTime
      (fun p : SMInstance × List ℕ => p.2.all fun s => decide (s < p.1.arena.val.length))
      encQ encBool := by
    refine allWithInput hπ ?_
    exact binary_lt' (snd _ _) (hvalLenBin.comp (fst _ _))
  have hcons : ComputableInPolyTime
      (fun p : SMInstance × List ℕ => isFMConsistentPath p.1.arena p.1.strategy p.2)
      encQ encBool := by
    simpa only [Function.comp_def] using
      computableInPolyTime_isFMConsistentPath.comp (hG.prod (hfm.prod hπ))
  have hnoPref : ComputableInPolyTime
      (fun p : SMInstance × List ℕ =>
        (List.range p.2.length).all fun k => !evalPathDP p.1.arena.val (p.2.take (k + 1)) p.1.tree)
      encQ encBool := by
    refine allWithInput (range.comp ((length_list _).comp hπ)) ?_
    have htk : ComputableInPolyTime
        (fun q : (SMInstance × List ℕ) × ℕ => q.1.2.take (q.2 + 1))
        (encPair encQ encUnary) (encList encNat) :=
      listTakeWithInput (hπ.comp (fst _ _)) (unary_add' (snd _ _) (const 1))
    have hdp : ComputableInPolyTime
        (fun q : (SMInstance × List ℕ) × ℕ =>
          evalPathDP q.1.1.arena.val (q.1.2.take (q.2 + 1)) q.1.1.tree)
        (encPair encQ encUnary) encBool := by
      simpa only [Function.comp_def] using
        computableInPolyTime_evalPathDP.comp
          ((hval.comp (fst _ _)).prod (htk.prod (hτ.comp (fst _ _))))
    exact bool_not.comp hdp
  have hbody := bool_and.comp
    ((bool_and.comp ((bool_and.comp ((bool_and.comp (hlenEq.prod hheadEq)).prod hbound)).prod
      hcons)).prod hnoPref)
  unfold smCoCheck
  exact bool_or.comp (hbadStart.prod hbody)

end PolyTimeSM

private theorem sm_component_bounds (x : SMInstance) :
    x.arena.val.length ≤ (encSMInstance x).length ∧
      x.strategy.numMem ≤ (encSMInstance x).length ∧
      x.tree.numLeaves ≤ (encSMInstance x).length := by
  have hG : (encConcreteGameArena x.arena).length ≤ (encSMInstance x).length := by
    rw [encSMInstance_apply]
    exact length_le_encPair_left encConcreteGameArena
      (encPair encAttackTree encConcreteFMStrategy) (x.arena, (x.tree, x.strategy))
  have hR : (encPair encAttackTree encConcreteFMStrategy (x.tree, x.strategy)).length ≤
      (encSMInstance x).length := by
    rw [encSMInstance_apply]
    exact length_le_encPair_right encConcreteGameArena
      (encPair encAttackTree encConcreteFMStrategy) (x.arena, (x.tree, x.strategy))
  have hT := length_le_encPair_left encAttackTree encConcreteFMStrategy (x.tree, x.strategy)
  have hF := length_le_encPair_right encAttackTree encConcreteFMStrategy (x.tree, x.strategy)
  dsimp only at hT hF
  have hV1 : x.arena.val.length ≤ (encList (encList encNat) x.arena.val).length :=
    length_le_length_encList _ _
  have hV2 : (encList (encList encNat) x.arena.val).length ≤
      (encConcreteGameArena x.arena).length := by
    rw [encConcreteGameArena_apply]
    exact length_le_encPair_left (encList (encList encNat))
      (encPair encUnary (encPair encUnary (encList (encList (encList encNat)))))
      (x.arena.val, x.arena.numAct₁, x.arena.numAct₂, x.arena.trans)
  have hM : x.strategy.numMem ≤ (encConcreteFMStrategy x.strategy).length :=
    numMem_le_length_encFM x.strategy
  have hL : x.tree.numLeaves ≤ (encAttackTree x.tree).length :=
    AttackTree.numLeaves_le_length_enc x.tree
  omega

/-- **Upper bound of Theorem `thm:SM` (`main.tex:1107`)**: `SM ∈ coNP`. If a finite-memory strategy
fails to admit a witness s-tree, then by `exists_witness_finiteMemory_iff_forall_bounded` there is a
polynomially bounded consistent history of length `|Pos| × (numMem + 1) × numLeaves(τ) + 1` with no
prefix in `Paths_G(τ)`, verified in polynomial time by `smCoCheck`. -/
theorem SM_mem_coNP : SM ∈ coNP encSMInstance := by
  rw [coNP_eq_preimage_compl_NP, Set.mem_preimage]
  refine mem_NP_of_check (p := Polynomial.C 4 * (Polynomial.X + 1) ^ 4)
    (Decoder.list Decoder.nat) computableInPolyTime_smCoCheck ?_ ?_
  · intro x π hchk
    simp only [smCoCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hchk
    rintro ⟨hstart, T, hT, hpref⟩
    rcases hchk with hbad | ⟨⟨⟨⟨hlen, hhead⟩, hbound⟩, hcons⟩, hnoPref⟩
    · omega
    · have hne : π ≠ [] := by
        intro he; rw [he] at hlen; simp at hlen
      have hcons' := (isFMConsistentPath_eq_true_iff x.arena x.strategy π hne hbound).mp hcons
      have hhead' : (liftPath x.arena.val.length π hbound).head? =
          some ⟨x.strategy.startPos, hstart⟩ := by
        cases π with
        | nil => exact (hne rfl).elim
        | cons a as =>
          simp only [List.headD_cons] at hhead
          have ha : a < x.arena.val.length := hbound a (List.mem_cons_self ..)
          have has : ∀ s ∈ as, s < x.arena.val.length := fun s hs =>
            hbound s (List.mem_cons_of_mem _ hs)
          rw [liftPath_cons _ a as hbound ha has, List.head?_cons]
          congr 1
          exact Fin.ext hhead
      have hlen' : (liftPath x.arena.val.length π hbound).length =
          Fintype.card (Fin x.arena.val.length) * Fintype.card (Fin (x.strategy.numMem + 1)) *
            x.tree.numLeaves + 1 := by
        simp only [length_liftPath, Fintype.card_fin]
        exact hlen
      obtain ⟨h', hpr', hmem'⟩ :=
        (exists_witness_finiteMemory_iff_forall_bounded x.arena.toGameArena x.tree
          (x.strategy.toFiniteMemoryStrategy x.arena) ⟨x.strategy.startPos, hstart⟩).mp
          ⟨T, hT, hpref⟩ (liftPath x.arena.val.length π hbound) hcons' hhead' hlen'
      have hh'ne : h' ≠ [] :=
        (pathSemantics_subset_paths x.arena.toGameArena.toTransitionSystem x.tree hmem').ne_nil
      have hh'pos : 0 < h'.length := List.length_pos_of_ne_nil hh'ne
      have hh'le : h'.length ≤ π.length := by
        have := hpr'.length_le; simpa using this
      set k := h'.length - 1
      have hk_lt : k < π.length := by omega
      have hpr_eq : h' = (liftPath x.arena.val.length π hbound).take (k + 1) := by
        obtain ⟨r, hr⟩ := hpr'
        have hkeq : k + 1 = h'.length := by omega
        rw [hkeq, ← hr, List.take_left]
      have hbound_tk : ∀ s ∈ π.take (k + 1), s < x.arena.val.length := fun s hs =>
        hbound s (List.mem_of_mem_take hs)
      have htk_eq : h' = liftPath x.arena.val.length (π.take (k + 1)) hbound_tk := by
        rw [hpr_eq, liftPath_take x.arena.val.length π hbound (k + 1)]
      have hpath_tk : x.arena.toGameArena.toTransitionSystem.IsPath
          (liftPath x.arena.val.length (π.take (k + 1)) hbound_tk) :=
        htk_eq ▸ pathSemantics_subset_paths x.arena.toGameArena.toTransitionSystem x.tree hmem'
      have hdp := (evalPathDP_eq_true_iff x.arena.val x.arena.toGameArena.toTransitionSystem
        (fun _ => rfl) (π.take (k + 1)) hbound_tk hpath_tk x.tree).mpr (htk_eq ▸ hmem')
      have hfalse := hnoPref k hk_lt
      rw [hdp] at hfalse
      exact Bool.noConfusion hfalse
  · intro x hnot
    by_cases hstart : x.strategy.startPos < x.arena.val.length
    · have hnot' : ¬∃ T ∈ strategySemantics x.arena.toGameArena x.tree,
          T.IsPrefix (stratSTree₁ x.arena.toGameArena
            (x.strategy.toFiniteMemoryStrategy x.arena).toStrategy
            ⟨x.strategy.startPos, hstart⟩) := fun h => hnot ⟨hstart, h⟩
      rw [exists_witness_finiteMemory_iff_forall_bounded] at hnot'
      push Not at hnot'
      obtain ⟨h, hcons, hhead, hlen, hno⟩ := hnot'
      let π : List ℕ := h.map Fin.val
      have hbound : ∀ s ∈ π, s < x.arena.val.length := by
        intro s hs
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hs
        exact v.isLt
      have hlift : liftPath x.arena.val.length π hbound = h := by
        apply List.ext_getElem
        · simp [π]
        · intro i h1 h2
          apply Fin.ext
          rw [getElem_liftPath]
          simp [π]
      have hne : π ≠ [] := by
        intro he
        have : h.length = 0 := by
          have := congrArg List.length he
          simpa [π] using this
        omega
      refine ⟨π, ?_, ?_⟩
      · simp only [smCoCheck, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true, List.mem_range, Bool.not_eq_true']
        right
        refine ⟨⟨⟨⟨?_, ?_⟩, hbound⟩, ?_⟩, ?_⟩
        · simpa [π, Fintype.card_fin] using hlen
        · cases h with
          | nil => simp at hhead
          | cons a as =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            simp [π, hhead]
        · exact (isFMConsistentPath_eq_true_iff x.arena x.strategy π hne hbound).mpr
            (hlift ▸ hcons)
        · intro k hk
          have hbound_tk : ∀ s ∈ π.take (k + 1), s < x.arena.val.length := fun s hs =>
            hbound s (List.mem_of_mem_take hs)
          have htk_eq : liftPath x.arena.val.length (π.take (k + 1)) hbound_tk =
              h.take (k + 1) := by
            rw [← liftPath_take x.arena.val.length π hbound (k + 1), hlift]
          have hpath_tk : x.arena.toGameArena.toTransitionSystem.IsPath
              (liftPath x.arena.val.length (π.take (k + 1)) hbound_tk) := by
            rw [htk_eq]
            exact hcons.1.isStepChain.of_prefix (List.take_prefix _ _)
              (by simp [hcons.1.ne_nil])
          cases hdp : evalPathDP x.arena.val (π.take (k + 1)) x.tree
          · rfl
          · exfalso
            have hsem := (evalPathDP_eq_true_iff x.arena.val x.arena.toGameArena.toTransitionSystem
              (fun _ => rfl) (π.take (k + 1)) hbound_tk hpath_tk x.tree).mp hdp
            exact hno (h.take (k + 1)) (List.take_prefix _ _) (htk_eq ▸ hsem)
      · obtain ⟨hV, hM, hL⟩ := sm_component_bounds x
        set n := (encSMInstance x).length
        have hlen_π : π.length ≤ (n + 1) ^ 3 := by
          have hlen_eq : π.length =
              x.arena.val.length * (x.strategy.numMem + 1) * x.tree.numLeaves + 1 := by
            simpa [π, Fintype.card_fin] using hlen
          have hm1 : x.arena.val.length * (x.strategy.numMem + 1) ≤ n * (n + 1) :=
            Nat.mul_le_mul hV (by omega)
          have hm2 : x.arena.val.length * (x.strategy.numMem + 1) * x.tree.numLeaves ≤
              n * (n + 1) * n := Nat.mul_le_mul hm1 hL
          nlinarith
        have hentry : ∀ s ∈ π, (encNat s).length ≤ n := by
          intro s hs
          have hslt := hbound s hs
          have h1 : (encNat s).length = s.size := by simp only [encNat_apply, Nat.size_eq_bits_len]
          have h2 : s.size ≤ s := Nat.size_le_self s
          omega
        have hlist := length_encList_le encNat π hentry
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
        have hstep : π.length * (2 * n + 1) ≤ (n + 1) ^ 3 * (2 * n + 1) :=
          Nat.mul_le_mul_right _ hlen_π
        nlinarith
    · refine ⟨[], ?_, ?_⟩
      · simp only [smCoCheck, Bool.or_eq_true, decide_eq_true_eq]
        left
        omega
      · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one]
        have hnil : (encList encNat ([] : List ℕ)).length ≤ 0 := by
          have h0 := length_encList_le encNat ([] : List ℕ) (b := 0) (by simp)
          simp only [List.length_nil, zero_mul] at h0
          exact h0
        have hpow : 1 ≤ ((encSMInstance x).length + 1) ^ 4 :=
          Nat.one_le_pow 4 _ (by omega)
        omega

end SMMembership

end Papers.arxiv_2209_10322
