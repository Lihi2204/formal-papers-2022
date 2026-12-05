module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jānis Buls, "The infinite dihedral group",
   arXiv:2206.08665 (v1), https://arxiv.org/abs/2206.08665. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_08665.InfiniteDihedral
public import Papers.arxiv_2206_08665.Preliminaries

import Mathlib.Data.Nat.Find

/-!
# The Infinite Dihedral Group as a Machine Group

This module formalizes under standard Lean axioms Section 3 (*The infinite dihedral group as
machine group*) of Jānis Buls, *The infinite dihedral group* (`arXiv:2206.08665v1`), constructing
the 2-state binary Mealy machine $V_{26}$, its sequential square $V'_{26}$, its 3-state reduced
machine, the prefix-flip property of powers of $\overline{pq}$, orbit infiniteness on $0^\omega$,
and the group isomorphism $\Gamma(V_{26}) \cong D_\infty$.

## Main declarations

- `Papers.arxiv_2206_08665.V26State`, `Papers.arxiv_2206_08665.flipBit`,
  `Papers.arxiv_2206_08665.v26Machine`, `Papers.arxiv_2206_08665.v26MachineDual`,
  `Papers.arxiv_2206_08665.v26SquareMachine`
- `Papers.arxiv_2206_08665.V26RedState`, `Papers.arxiv_2206_08665.v26ReducedMachine`,
  `Papers.arxiv_2206_08665.v26Reduce`,
  `Papers.arxiv_2206_08665.v26SquareMachine_evalWordInf_eq_v26ReducedMachine`,
  `Papers.arxiv_2206_08665.v26SquareMachine_evalWordInf_pp`,
  `Papers.arxiv_2206_08665.v26SquareMachine_evalWordInf_qq`
- `Papers.arxiv_2206_08665.v26GenP`, `Papers.arxiv_2206_08665.v26GenQ`,
  `Papers.arxiv_2206_08665.v26GenPQ`, `Papers.arxiv_2206_08665.IsV26Realization`,
  `Papers.arxiv_2206_08665.isV26Realization_iff`
- `Papers.arxiv_2206_08665.iterPQ`, `Papers.arxiv_2206_08665.stepWord_pq_of_odd`,
  `Papers.arxiv_2206_08665.stepWord_pq_of_even`,
  `Papers.arxiv_2206_08665.exists_iterPQ_apply_eq_flipBit`,
  `Papers.arxiv_2206_08665.exists_pow_v26GenPQ_apply_eq_flipBit`
- `Papers.arxiv_2206_08665.stepWord_pq_append_zero_zero`,
  `Papers.arxiv_2206_08665.exists_prependWord_const_zero_iterPQ`,
  `Papers.arxiv_2206_08665.iterPQ_const_zero_two_mul`,
  `Papers.arxiv_2206_08665.injective_iterPQ_const_zero`,
  `Papers.arxiv_2206_08665.injective_pow_v26GenPQ`,
  `Papers.arxiv_2206_08665.instInfiniteV26MachineGroup`
- `Papers.arxiv_2206_08665.v26MachineGroupMulEquivInfiniteDihedral`,
  `Papers.arxiv_2206_08665.v26MachineGroupMulEquivSemidirect`,
  `Papers.arxiv_2206_08665.v26TreeAutGroupMulEquivInfiniteDihedral`,
  `Papers.arxiv_2206_08665.v26MachineGroupMulEquivDihedralGroupZero`,
  `Papers.arxiv_2206_08665.IsV26Realization.machineGroupMulEquivInfiniteDihedral`

## Source correspondence

- `Diedrala_21.tex`, Section 3 (`The infinite dihedral group as
  machine group`, lines 435–561):
  - Figures , ,  and lines 437–462 ($V_{26}$,
    $V'_{26} = V_{26} \leadsto V_{26}$, reduced machine, $\bar{p}^2 = \bar{q}^2 = \mathbb{I}$):
    `V26State`, `v26Machine`, `v26MachineDual`, `v26SquareMachine`, `V26RedState`,
    `v26ReducedMachine`, `v26Reduce`, `v26SquareMachine_evalWordInf_pp`,
    `v26SquareMachine_evalWordInf_qq`, `v26GenP_sq`, `v26GenQ_sq`, `IsV26Realization`,
    `isV26Realization_iff`.
  - Lemma 3.2 and lines 464–537 (bit negation $\tilde{x}_n$, basis cases (i), prefix-length
    induction (iii) with odd/even parity split):
    `flipBit`, `iterPQ`, `evalInf_pq_zero_cons`, `evalInf_pq_one_cons`,
    `evalInf_pq_zero_zero_cons`, `evalInf_pq_zero_one_cons`, `iterPQ_two_one_zero_cons`,
    `iterPQ_two_one_one_cons`, `stepWord_pq_of_odd`, `stepWord_pq_of_even`,
    `exists_iterPQ_apply_eq_flipBit`, `exists_pow_v26GenPQ_apply_eq_flipBit`,
    `exists_iterPQ_prependWord_cons_flipBit`.
  - Example 3.1 and lines 444–450, 540–560 ($u00 \circ pq = \mathbb{I}$,
    $(\overline{pq})^s 0^\omega = w 0^\omega$ with $|w| \le 2s$, infiniteness of $\Gamma(V_{26})$,
    $\Gamma(V_{26}) \cong D_\infty$):
    `stepWord_pq_append_zero_zero`, `exists_prependWord_const_zero_iterPQ`,
    `iterPQ_const_zero_two_mul`, `injective_iterPQ_const_zero`, `injective_pow_v26GenPQ`,
    `instInfiniteV26MachineGroup`, `v26MachineGroupMulEquivInfiniteDihedral`,
    `v26MachineGroupMulEquivSemidirect`, `v26TreeAutGroupMulEquivInfiniteDihedral`,
    `v26MachineGroupMulEquivDihedralGroupZero`,
    `IsV26Realization.machineGroupMulEquivInfiniteDihedral`.

## Formalization Notes

- In case b) of the proof of Lemma 3.2 (`Diedrala_21.tex` line 534 of `arXiv:2206.08665v1`), where
  $|v'| = 2k$ is even and $pq \circ v' = pq$, the text writes `This demonstrates that
  $pq\circ v'1=qp$`. Under $pq \circ v' = pq$, reading `1` transitions to the identity state
  $pq \circ (v' 1) = (pq \circ v') \circ 1 = pq \circ 1 = \mathbb{I} \ne qp$ (witnessed at
  $v' = []$ in `even_nil_and_stepWord_pq_one_ne_qp`), whereas the prefix actually read in
  $v' 0 y' \overline{pq} = v 1 y$ on lines 529–532 is $v' 0$, which satisfies
  $pq \circ (v' 0) = (pq \circ v') \circ 0 = pq \circ 0 = qp$
  (`stepWord_pq_concat_zero_eq_qp_of_eq_pq`).
-/

@[expose] public section

namespace Papers.arxiv_2206_08665

/-! ### 1. Binary Bit Negation and State Types for $V_{26}$ and Its Reduced Machine -/

/-- State set $Q = \{p, q\}$ of the 2-state Mealy machine $V_{26}$. -/
inductive V26State : Type | p | q deriving DecidableEq

/-- `V26State` is inhabited by state `.p`. -/
instance : Inhabited V26State := ⟨.p⟩

/-- `V26State` is a finite 2-element type `{.p, .q}`. -/
instance : Fintype V26State := ⟨{.p, .q}, fun x ↦ by cases x <;> simp⟩

@[simp, grind =] theorem card_v26State : Fintype.card V26State = 2 := rfl

private theorem fin2_eq_zero_or_one : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide

/-- Bit negation $\tilde{a} = 1 - a$ on the binary alphabet `Fin 2`, swapping `0` and `1`. -/
def flipBit (a : Fin 2) : Fin 2 := 1 - a

theorem flipBit_def (a : Fin 2) : flipBit a = 1 - a := rfl
@[simp, grind =] theorem flipBit_zero : flipBit 0 = 1 := rfl
@[simp, grind =] theorem flipBit_one : flipBit 1 = 0 := rfl

@[simp, grind =]
theorem flipBit_flipBit (a : Fin 2) : flipBit (flipBit a) = a := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Bit negation `flipBit` is involutive on `Fin 2`. -/
theorem involutive_flipBit : Function.Involutive flipBit := flipBit_flipBit

/-- Bit negation `flipBit` is a bijection on `Fin 2`. -/
theorem bijective_flipBit : Function.Bijective flipBit := involutive_flipBit.bijective

@[simp]
theorem flipBit_ne_self (a : Fin 2) : flipBit a ≠ a := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> decide

@[simp]
theorem self_ne_flipBit (a : Fin 2) : a ≠ flipBit a := (flipBit_ne_self a).symm

/-- On `Fin 2`, `a = flipBit b` holds if and only if `a ≠ b`. -/
theorem eq_flipBit_iff_ne (a b : Fin 2) : a = flipBit b ↔ a ≠ b := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b with rfl | rfl <;> decide

/-- State set $\{pq, qp, \mathbb{I}\}$ of the 3-state reduced machine of $V'_{26}$. -/
inductive V26RedState : Type | pq | qp | idState deriving DecidableEq

/-- `V26RedState` is inhabited by `.idState`. -/
instance : Inhabited V26RedState := ⟨.idState⟩

/-- `V26RedState` is a finite 3-element type `{.pq, .qp, .idState}`. -/
instance : Fintype V26RedState := ⟨{.pq, .qp, .idState}, fun x ↦ by cases x <;> simp⟩

@[simp, grind =] theorem card_v26RedState : Fintype.card V26RedState = 3 := rfl

/-! ### 2. Machines $V_{26}$, $V_{26}^{\mathrm{dual}}$, $V'_{26}$, and the Reduced Machine -/

/-- The 2-state binary Mealy machine $V_{26}$ with transitions $p \xrightarrow{0/0} q$,
$p \xrightarrow{1/1} p$, $q \xrightarrow{0/1} p$, and $q \xrightarrow{1/0} p$. -/
def v26Machine : MealyMachine V26State (Fin 2) where
  step | .p, 0 => .q | .p, 1 => .p | .q, _ => .p
  out | .p, a => a | .q, a => flipBit a

@[simp, grind =] theorem v26Machine_step_p_zero : v26Machine.step .p 0 = .q := rfl
@[simp, grind =] theorem v26Machine_step_p_one : v26Machine.step .p 1 = .p := rfl
@[simp, grind =] theorem v26Machine_step_q (a : Fin 2) : v26Machine.step .q a = .p := rfl
@[simp, grind =] theorem v26Machine_out_p (a : Fin 2) : v26Machine.out .p a = a := rfl
@[simp, grind =] theorem v26Machine_out_q (a : Fin 2) : v26Machine.out .q a = flipBit a := rfl

/-- The Mealy machine `v26Machine` is invertible. -/
theorem isInvertible_v26Machine : v26Machine.IsInvertible := by
  rw [MealyMachine.isInvertible_iff]; rintro (_ | _)
  · exact Function.bijective_id
  · exact bijective_flipBit

/-- `v26Machine` is equal to its own arrow-switched inverse machine. -/
@[simp, grind =]
theorem invMachine_v26Machine :
    v26Machine.invMachine isInvertible_v26Machine = v26Machine := by
  have hout : ∀ (s : V26State) (a : Fin 2),
      (v26Machine.invMachine isInvertible_v26Machine).out s a = v26Machine.out s a := by
    intro s a; cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl
    · exact v26Machine.invMachine_out_out isInvertible_v26Machine .p 0
    · exact v26Machine.invMachine_out_out isInvertible_v26Machine .p 1
    · exact v26Machine.invMachine_out_out isInvertible_v26Machine .q 1
    · exact v26Machine.invMachine_out_out isInvertible_v26Machine .q 0
  refine MealyMachine.ext (funext fun s ↦ funext fun a ↦ ?_) (funext fun s ↦ funext (hout s))
  rw [← MealyMachine.step_invMachine_out, hout]
  cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Dual 2-state binary Mealy machine realizing the same involutive state relations and the same
composite map $\overline{pq}$, with transitions $p \xrightarrow{0/1} q$, $p \xrightarrow{1/0} q$,
$q \xrightarrow{0/0} q$, and $q \xrightarrow{1/1} p$. -/
def v26MachineDual : MealyMachine V26State (Fin 2) where
  step | .p, _ => .q | .q, 0 => .q | .q, 1 => .p
  out | .p, a => flipBit a | .q, a => a

@[simp, grind =] theorem v26MachineDual_step_p (a : Fin 2) : v26MachineDual.step .p a = .q := rfl
@[simp, grind =] theorem v26MachineDual_step_q_zero : v26MachineDual.step .q 0 = .q := rfl
@[simp, grind =] theorem v26MachineDual_step_q_one : v26MachineDual.step .q 1 = .p := rfl
@[simp, grind =] theorem v26MachineDual_out_p (a : Fin 2) :
    v26MachineDual.out .p a = flipBit a := rfl
@[simp, grind =] theorem v26MachineDual_out_q (a : Fin 2) : v26MachineDual.out .q a = a := rfl

/-- The dual 2-state Mealy machine `v26MachineDual` is invertible. -/
theorem isInvertible_v26MachineDual : v26MachineDual.IsInvertible := by
  rw [MealyMachine.isInvertible_iff]; rintro (_ | _)
  · exact bijective_flipBit
  · exact Function.bijective_id

/-- `v26MachineDual` is equal to its own arrow-switched inverse machine. -/
@[simp, grind =]
theorem invMachine_v26MachineDual :
    v26MachineDual.invMachine isInvertible_v26MachineDual = v26MachineDual := by
  have hout : ∀ (s : V26State) (a : Fin 2),
      (v26MachineDual.invMachine isInvertible_v26MachineDual).out s a =
        v26MachineDual.out s a := by
    intro s a; cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl
    · exact v26MachineDual.invMachine_out_out isInvertible_v26MachineDual .p 1
    · exact v26MachineDual.invMachine_out_out isInvertible_v26MachineDual .p 0
    · exact v26MachineDual.invMachine_out_out isInvertible_v26MachineDual .q 0
    · exact v26MachineDual.invMachine_out_out isInvertible_v26MachineDual .q 1
  refine MealyMachine.ext (funext fun s ↦ funext fun a ↦ ?_) (funext fun s ↦ funext (hout s))
  rw [← MealyMachine.step_invMachine_out, hout]
  cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Sequential square $V'_{26} = V_{26} \leadsto V_{26}$ on state set `V26State × V26State`. -/
def v26SquareMachine : MealyMachine (V26State × V26State) (Fin 2) :=
  v26Machine.seqComp v26Machine

theorem v26SquareMachine_def : v26SquareMachine = v26Machine.seqComp v26Machine := rfl

/-- The sequential square `v26SquareMachine` is invertible. -/
theorem isInvertible_v26SquareMachine : v26SquareMachine.IsInvertible :=
  isInvertible_v26Machine.seqComp isInvertible_v26Machine

/-- Sequential square $V_{26}^{\mathrm{dual}} \leadsto V_{26}^{\mathrm{dual}}$ of
`v26MachineDual`. -/
def v26DualSquareMachine : MealyMachine (V26State × V26State) (Fin 2) :=
  v26MachineDual.seqComp v26MachineDual

theorem v26DualSquareMachine_def :
    v26DualSquareMachine = v26MachineDual.seqComp v26MachineDual := rfl

/-- The dual sequential square `v26DualSquareMachine` is invertible. -/
theorem isInvertible_v26DualSquareMachine : v26DualSquareMachine.IsInvertible :=
  isInvertible_v26MachineDual.seqComp isInvertible_v26MachineDual

/-- The 3-state reduced Mealy machine of $V'_{26}$ on $\{pq, qp, \mathbb{I}\}$, with transitions
$pq \xrightarrow{0/1} qp$, $pq \xrightarrow{1/0} \mathbb{I}$, $qp \xrightarrow{0/1} \mathbb{I}$,
$qp \xrightarrow{1/0} pq$, and $\mathbb{I} \xrightarrow{a/a} \mathbb{I}$. -/
def v26ReducedMachine : MealyMachine V26RedState (Fin 2) where
  step
    | .pq, 0 => .qp | .pq, 1 => .idState
    | .qp, 0 => .idState | .qp, 1 => .pq
    | .idState, _ => .idState
  out | .pq, a => flipBit a | .qp, a => flipBit a | .idState, a => a

@[simp, grind =] theorem v26ReducedMachine_step_pq_zero : v26ReducedMachine.step .pq 0 = .qp := rfl
@[simp, grind =] theorem v26ReducedMachine_step_pq_one :
    v26ReducedMachine.step .pq 1 = .idState := rfl
@[simp, grind =] theorem v26ReducedMachine_step_qp_zero :
    v26ReducedMachine.step .qp 0 = .idState := rfl
@[simp, grind =] theorem v26ReducedMachine_step_qp_one : v26ReducedMachine.step .qp 1 = .pq := rfl
@[simp, grind =] theorem v26ReducedMachine_step_idState (a : Fin 2) :
    v26ReducedMachine.step .idState a = .idState := rfl
@[simp, grind =] theorem v26ReducedMachine_out_pq (a : Fin 2) :
    v26ReducedMachine.out .pq a = flipBit a := rfl
@[simp, grind =] theorem v26ReducedMachine_out_qp (a : Fin 2) :
    v26ReducedMachine.out .qp a = flipBit a := rfl
@[simp, grind =] theorem v26ReducedMachine_out_idState (a : Fin 2) :
    v26ReducedMachine.out .idState a = a := rfl

/-- The reduced machine `v26ReducedMachine` is invertible. -/
theorem isInvertible_v26ReducedMachine : v26ReducedMachine.IsInvertible := by
  rw [MealyMachine.isInvertible_iff]; rintro (_ | _ | _)
  · exact bijective_flipBit
  · exact bijective_flipBit
  · exact Function.bijective_id

@[simp, grind =] theorem v26ReducedMachine_stepWord_idState (u : List (Fin 2)) :
    v26ReducedMachine.stepWord .idState u = .idState := by induction u <;> simp [*]
@[simp, grind =] theorem v26ReducedMachine_evalWord_idState (u : List (Fin 2)) :
    v26ReducedMachine.evalWord .idState u = u := by induction u <;> simp [*]
@[simp, grind =] theorem v26ReducedMachine_evalInf_idState (x : ℕ → Fin 2) :
    v26ReducedMachine.evalInf .idState x = x := by funext n; simp
@[simp, grind =] theorem v26ReducedMachine_evalWordInf_idState (w : WordInf (Fin 2)) :
    v26ReducedMachine.evalWordInf .idState w = w := by cases w <;> simp

/-- State reduction quotient map from `V26State × V26State` onto `V26RedState` identifying both
diagonal pairs `(.p, .p)` and `(.q, .q)` with `.idState`. -/
def v26Reduce : V26State × V26State → V26RedState
  | (.p, .q) => .pq | (.q, .p) => .qp | (.p, .p) => .idState | (.q, .q) => .idState

@[simp, grind =] theorem v26Reduce_pq : v26Reduce (.p, .q) = .pq := rfl
@[simp, grind =] theorem v26Reduce_qp : v26Reduce (.q, .p) = .qp := rfl
@[simp, grind =] theorem v26Reduce_pp : v26Reduce (.p, .p) = .idState := rfl
@[simp, grind =] theorem v26Reduce_qq : v26Reduce (.q, .q) = .idState := rfl

private theorem v26Reduce_step_v26SquareMachine (s : V26State × V26State) (r : V26RedState)
    (hsr : v26Reduce s = r) (a : Fin 2) :
    v26Reduce (v26SquareMachine.step s a) = v26ReducedMachine.step r a := by
  subst hsr; rcases s with ⟨_ | _, _ | _⟩ <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

private theorem v26Reduce_out_v26SquareMachine (s : V26State × V26State) (r : V26RedState)
    (hsr : v26Reduce s = r) (a : Fin 2) :
    v26SquareMachine.out s a = v26ReducedMachine.out r a := by
  subst hsr; rcases s with ⟨_ | _, _ | _⟩ <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

private theorem v26Reduce_step_v26DualSquareMachine (s : V26State × V26State) (r : V26RedState)
    (hsr : v26Reduce s = r) (a : Fin 2) :
    v26Reduce (v26DualSquareMachine.step s a) = v26ReducedMachine.step r a := by
  subst hsr; rcases s with ⟨_ | _, _ | _⟩ <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

private theorem v26Reduce_out_v26DualSquareMachine (s : V26State × V26State) (r : V26RedState)
    (hsr : v26Reduce s = r) (a : Fin 2) :
    v26DualSquareMachine.out s a = v26ReducedMachine.out r a := by
  subst hsr; rcases s with ⟨_ | _, _ | _⟩ <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- `v26Reduce` intertwines multi-letter state runs of `v26SquareMachine` and
`v26ReducedMachine`. -/
@[simp, grind =]
theorem v26Reduce_stepWord_v26SquareMachine (s : V26State × V26State) (u : List (Fin 2)) :
    v26Reduce (v26SquareMachine.stepWord s u) = v26ReducedMachine.stepWord (v26Reduce s) u :=
  (MealyMachine.stepWord_rel_and_evalWord_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26SquareMachine v26Reduce_out_v26SquareMachine rfl u).1

/-- Finite-word transduction of `v26SquareMachine` factors through `v26Reduce` and
`v26ReducedMachine`. -/
theorem v26SquareMachine_evalWord_eq_v26ReducedMachine
    (s : V26State × V26State) (u : List (Fin 2)) :
    v26SquareMachine.evalWord s u = v26ReducedMachine.evalWord (v26Reduce s) u :=
  (MealyMachine.stepWord_rel_and_evalWord_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26SquareMachine v26Reduce_out_v26SquareMachine rfl u).2

/-- Infinite-word transduction of `v26SquareMachine` factors through `v26Reduce` and
`v26ReducedMachine`. -/
theorem v26SquareMachine_evalInf_eq_v26ReducedMachine
    (s : V26State × V26State) (x : ℕ → Fin 2) :
    v26SquareMachine.evalInf s x = v26ReducedMachine.evalInf (v26Reduce s) x :=
  MealyMachine.evalInf_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26SquareMachine v26Reduce_out_v26SquareMachine rfl x

/-- Unified `WordInf (Fin 2)` transduction of `v26SquareMachine` factors through `v26Reduce` and
`v26ReducedMachine`. -/
theorem v26SquareMachine_evalWordInf_eq_v26ReducedMachine
    (s : V26State × V26State) (w : WordInf (Fin 2)) :
    v26SquareMachine.evalWordInf s w = v26ReducedMachine.evalWordInf (v26Reduce s) w :=
  MealyMachine.evalWordInf_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26SquareMachine v26Reduce_out_v26SquareMachine rfl w

/-- Finite-word transduction of `v26DualSquareMachine` factors through `v26Reduce` and
`v26ReducedMachine`. -/
theorem v26DualSquareMachine_evalWord_eq_v26ReducedMachine
    (s : V26State × V26State) (u : List (Fin 2)) :
    v26DualSquareMachine.evalWord s u = v26ReducedMachine.evalWord (v26Reduce s) u :=
  (MealyMachine.stepWord_rel_and_evalWord_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26DualSquareMachine v26Reduce_out_v26DualSquareMachine rfl u).2

/-- Infinite-word transduction of `v26DualSquareMachine` factors through `v26Reduce` and
`v26ReducedMachine`. -/
theorem v26DualSquareMachine_evalInf_eq_v26ReducedMachine
    (s : V26State × V26State) (x : ℕ → Fin 2) :
    v26DualSquareMachine.evalInf s x = v26ReducedMachine.evalInf (v26Reduce s) x :=
  MealyMachine.evalInf_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26DualSquareMachine v26Reduce_out_v26DualSquareMachine rfl x

/-- Unified `WordInf (Fin 2)` transduction of `v26DualSquareMachine` factors through `v26Reduce`
and `v26ReducedMachine`. -/
theorem v26DualSquareMachine_evalWordInf_eq_v26ReducedMachine
    (s : V26State × V26State) (w : WordInf (Fin 2)) :
    v26DualSquareMachine.evalWordInf s w = v26ReducedMachine.evalWordInf (v26Reduce s) w :=
  MealyMachine.evalWordInf_eq_of_rel (fun s r ↦ v26Reduce s = r)
    v26Reduce_step_v26DualSquareMachine v26Reduce_out_v26DualSquareMachine rfl w

/-- State pair `(.p, .p)` of `v26SquareMachine` acts as the identity on `WordInf (Fin 2)`
($\bar{p}^2 = \mathbb{I}$). -/
@[simp, grind =]
theorem v26SquareMachine_evalWordInf_pp (w : WordInf (Fin 2)) :
    v26SquareMachine.evalWordInf (.p, .p) w = w := by
  rw [v26SquareMachine_evalWordInf_eq_v26ReducedMachine, v26Reduce_pp,
    v26ReducedMachine_evalWordInf_idState]

/-- State pair `(.q, .q)` of `v26SquareMachine` acts as the identity on `WordInf (Fin 2)`
($\bar{q}^2 = \mathbb{I}$). -/
@[simp, grind =]
theorem v26SquareMachine_evalWordInf_qq (w : WordInf (Fin 2)) :
    v26SquareMachine.evalWordInf (.q, .q) w = w := by
  rw [v26SquareMachine_evalWordInf_eq_v26ReducedMachine, v26Reduce_qq,
    v26ReducedMachine_evalWordInf_idState]

@[simp, grind =]
theorem v26Machine_evalInf_p_evalInf_p (x : ℕ → Fin 2) :
    v26Machine.evalInf .p (v26Machine.evalInf .p x) = x := by
  rw [← MealyMachine.evalInf_seqComp, ← v26SquareMachine_def,
    v26SquareMachine_evalInf_eq_v26ReducedMachine, v26Reduce_pp,
    v26ReducedMachine_evalInf_idState]

@[simp, grind =]
theorem v26Machine_evalInf_q_evalInf_q (x : ℕ → Fin 2) :
    v26Machine.evalInf .q (v26Machine.evalInf .q x) = x := by
  rw [← MealyMachine.evalInf_seqComp, ← v26SquareMachine_def,
    v26SquareMachine_evalInf_eq_v26ReducedMachine, v26Reduce_qq,
    v26ReducedMachine_evalInf_idState]

/-- Postfix composition $\overline{pq}$ of states `.p` and `.q` in `v26Machine` equals
`v26ReducedMachine.evalInf .pq`. -/
theorem v26Machine_evalInf_q_evalInf_p (x : ℕ → Fin 2) :
    v26Machine.evalInf .q (v26Machine.evalInf .p x) = v26ReducedMachine.evalInf .pq x := by
  rw [← MealyMachine.evalInf_seqComp, ← v26SquareMachine_def,
    v26SquareMachine_evalInf_eq_v26ReducedMachine, v26Reduce_pq]

@[simp, grind =]
theorem v26MachineDual_evalInf_p_evalInf_p (x : ℕ → Fin 2) :
    v26MachineDual.evalInf .p (v26MachineDual.evalInf .p x) = x := by
  rw [← MealyMachine.evalInf_seqComp, ← v26DualSquareMachine_def,
    v26DualSquareMachine_evalInf_eq_v26ReducedMachine, v26Reduce_pp,
    v26ReducedMachine_evalInf_idState]

@[simp, grind =]
theorem v26MachineDual_evalInf_q_evalInf_q (x : ℕ → Fin 2) :
    v26MachineDual.evalInf .q (v26MachineDual.evalInf .q x) = x := by
  rw [← MealyMachine.evalInf_seqComp, ← v26DualSquareMachine_def,
    v26DualSquareMachine_evalInf_eq_v26ReducedMachine, v26Reduce_qq,
    v26ReducedMachine_evalInf_idState]

/-- Postfix composition $\overline{pq}$ of states `.p` and `.q` in `v26MachineDual` equals
`v26ReducedMachine.evalInf .pq`. -/
theorem v26MachineDual_evalInf_q_evalInf_p (x : ℕ → Fin 2) :
    v26MachineDual.evalInf .q (v26MachineDual.evalInf .p x) = v26ReducedMachine.evalInf .pq x := by
  rw [← MealyMachine.evalInf_seqComp, ← v26DualSquareMachine_def,
    v26DualSquareMachine_evalInf_eq_v26ReducedMachine, v26Reduce_pq]

/-! ### 3. Generators $\bar{p}$, $\bar{q}$, $\overline{pq}$ and 2-State Realization Uniqueness -/

/-- State generator $\bar{p} \in \Gamma(V_{26})$ induced by state `p` of `v26Machine`. -/
noncomputable def v26GenP : ↥(v26Machine.machineGroup isInvertible_v26Machine) :=
  v26Machine.genStatePerm isInvertible_v26Machine .p

/-- State generator $\bar{q} \in \Gamma(V_{26})$ induced by state `q` of `v26Machine`. -/
noncomputable def v26GenQ : ↥(v26Machine.machineGroup isInvertible_v26Machine) :=
  v26Machine.genStatePerm isInvertible_v26Machine .q

/-- Composite generator $\overline{pq} = \bar{p}\bar{q} \in \Gamma(V_{26})$. -/
noncomputable def v26GenPQ : ↥(v26Machine.machineGroup isInvertible_v26Machine) :=
  v26GenP * v26GenQ

theorem v26GenP_def : v26GenP = v26Machine.genStatePerm isInvertible_v26Machine .p := rfl
theorem v26GenQ_def : v26GenQ = v26Machine.genStatePerm isInvertible_v26Machine .q := rfl
theorem v26GenPQ_def : v26GenPQ = v26GenP * v26GenQ := rfl

@[simp, grind =] theorem actInf_v26GenP (x : ℕ → Fin 2) :
    v26Machine.actInf isInvertible_v26Machine v26GenP x = v26Machine.evalInf .p x := by
  rw [v26GenP_def, MealyMachine.actInf_genStatePerm]

@[simp, grind =] theorem actInf_v26GenQ (x : ℕ → Fin 2) :
    v26Machine.actInf isInvertible_v26Machine v26GenQ x = v26Machine.evalInf .q x := by
  rw [v26GenQ_def, MealyMachine.actInf_genStatePerm]

/-- Action of `v26GenPQ` on infinite binary words equals `v26ReducedMachine.evalInf .pq`. -/
@[simp, grind =] theorem actInf_v26GenPQ (x : ℕ → Fin 2) :
    v26Machine.actInf isInvertible_v26Machine v26GenPQ x = v26ReducedMachine.evalInf .pq x := by
  rw [v26GenPQ_def, MealyMachine.actInf_mul, actInf_v26GenP, actInf_v26GenQ,
    v26Machine_evalInf_q_evalInf_p]

/-- Generator `v26GenP` satisfies $\bar{p}^2 = 1$ in $\Gamma(V_{26})$. -/
@[simp, grind =] theorem v26GenP_sq : v26GenP ^ 2 = 1 := by
  apply MealyMachine.machineGroup_ext_actInf; intro x
  rw [sq, MealyMachine.actInf_mul, actInf_v26GenP, actInf_v26GenP, v26Machine_evalInf_p_evalInf_p,
    MealyMachine.actInf_one]

/-- Generator `v26GenQ` satisfies $\bar{q}^2 = 1$ in $\Gamma(V_{26})$. -/
@[simp, grind =] theorem v26GenQ_sq : v26GenQ ^ 2 = 1 := by
  apply MealyMachine.machineGroup_ext_actInf; intro x
  rw [sq, MealyMachine.actInf_mul, actInf_v26GenQ, actInf_v26GenQ, v26Machine_evalInf_q_evalInf_q,
    MealyMachine.actInf_one]

/-- Generator `v26GenP` is nontrivial in $\Gamma(V_{26})$. -/
theorem v26GenP_ne_one : v26GenP ≠ 1 := fun h ↦ by
  have h1 := congrFun (congrArg
    (fun g ↦ v26Machine.actInf isInvertible_v26Machine g (fun _ ↦ 0)) h) 1
  rw [actInf_v26GenP, MealyMachine.actInf_one, MealyMachine.evalInf_apply,
    TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero] at h1
  exact absurd h1 (by decide)

/-- Generator `v26GenQ` is nontrivial in $\Gamma(V_{26})$. -/
theorem v26GenQ_ne_one : v26GenQ ≠ 1 := fun h ↦ by
  have h0 := congrFun (congrArg
    (fun g ↦ v26Machine.actInf isInvertible_v26Machine g (fun _ ↦ 0)) h) 0
  rw [actInf_v26GenQ, MealyMachine.actInf_one, MealyMachine.evalInf_apply,
    TreeAut.wordPrefix_zero] at h0
  exact absurd h0 (by decide)

/-- Generators `v26GenP` and `v26GenQ` are distinct in $\Gamma(V_{26})$. -/
theorem v26GenP_ne_v26GenQ : v26GenP ≠ v26GenQ := fun h ↦ by
  have h0 := congrFun (congrArg
    (fun g ↦ v26Machine.actInf isInvertible_v26Machine g (fun _ ↦ 0)) h) 0
  rw [actInf_v26GenP, actInf_v26GenQ, MealyMachine.evalInf_apply, MealyMachine.evalInf_apply,
    TreeAut.wordPrefix_zero] at h0
  exact absurd h0 (by decide)

private theorem closure_genStatePerm_v26State
    (M : MealyMachine V26State (Fin 2)) (hM : M.IsInvertible) :
    Subgroup.closure ({M.genStatePerm hM .p, M.genStatePerm hM .q} :
      Set ↥(M.machineGroup hM)) = ⊤ := by
  have hrange : Set.range (M.genStatePerm hM) = {M.genStatePerm hM .p, M.genStatePerm hM .q} := by
    ext g; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨s, hs⟩ ↦ by cases s <;> [exact Or.inl hs.symm; exact Or.inr hs.symm],
      fun h ↦ h.elim (fun hp ↦ ⟨.p, hp.symm⟩) (fun hq ↦ ⟨.q, hq.symm⟩)⟩
  rw [← hrange, MealyMachine.closure_range_genStatePerm]

/-- The involutions `v26GenP` and `v26GenQ` generate the full machine group $\Gamma(V_{26})$. -/
theorem closure_v26GenP_v26GenQ :
    Subgroup.closure ({v26GenP, v26GenQ} :
      Set ↥(v26Machine.machineGroup isInvertible_v26Machine)) = ⊤ :=
  closure_genStatePerm_v26State v26Machine isInvertible_v26Machine

/-- Specification of a 2-state binary Mealy machine realizing $V_{26}$: `M` is invertible, states
`.p` and `.q` act as involutions on $\{0, 1\}^\omega$, and their postfix composite $\overline{pq}$
equals `v26ReducedMachine.evalInf .pq`. -/
def IsV26Realization (M : MealyMachine V26State (Fin 2)) : Prop :=
  M.IsInvertible ∧
    (∀ x : ℕ → Fin 2, M.evalInf .p (M.evalInf .p x) = x) ∧
    (∀ x : ℕ → Fin 2, M.evalInf .q (M.evalInf .q x) = x) ∧
    (∀ x : ℕ → Fin 2, M.evalInf .q (M.evalInf .p x) = v26ReducedMachine.evalInf .pq x)

theorem isV26Realization_def (M : MealyMachine V26State (Fin 2)) :
    IsV26Realization M =
      (M.IsInvertible ∧
        (∀ x : ℕ → Fin 2, M.evalInf .p (M.evalInf .p x) = x) ∧
        (∀ x : ℕ → Fin 2, M.evalInf .q (M.evalInf .q x) = x) ∧
        (∀ x : ℕ → Fin 2, M.evalInf .q (M.evalInf .p x) = v26ReducedMachine.evalInf .pq x)) := rfl

/-- `v26Machine` satisfies `IsV26Realization`. -/
theorem isV26Realization_v26Machine : IsV26Realization v26Machine :=
  ⟨isInvertible_v26Machine, v26Machine_evalInf_p_evalInf_p, v26Machine_evalInf_q_evalInf_q,
    v26Machine_evalInf_q_evalInf_p⟩

/-- `v26MachineDual` satisfies `IsV26Realization`. -/
theorem isV26Realization_v26MachineDual : IsV26Realization v26MachineDual :=
  ⟨isInvertible_v26MachineDual, v26MachineDual_evalInf_p_evalInf_p,
    v26MachineDual_evalInf_q_evalInf_q, v26MachineDual_evalInf_q_evalInf_p⟩

/-- `v26Machine` and `v26MachineDual` are distinct 2-state Mealy machines. -/
theorem v26Machine_ne_v26MachineDual : v26Machine ≠ v26MachineDual := fun h ↦
  absurd (congrArg (fun M ↦ M.out .p 0) h) (by decide)

private theorem evalInf_apply_zero {Q : Type*} [Finite Q] [Nonempty Q]
    (M : MealyMachine Q (Fin 2)) (s : Q) (x : ℕ → Fin 2) :
    M.evalInf s x 0 = M.out s (x 0) := by
  rw [MealyMachine.evalInf_apply, TreeAut.wordPrefix_zero, MealyMachine.stepWord_nil]

private theorem evalInf_apply_one {Q : Type*} [Finite Q] [Nonempty Q]
    (M : MealyMachine Q (Fin 2)) (s : Q) (x : ℕ → Fin 2) :
    M.evalInf s x 1 = M.out (M.step s (x 0)) (x 1) := by
  rw [MealyMachine.evalInf_apply, TreeAut.wordPrefix_succ, TreeAut.wordPrefix_zero,
    List.nil_append, MealyMachine.stepWord_cons, MealyMachine.stepWord_nil]

private theorem evalInf_apply_two {Q : Type*} [Finite Q] [Nonempty Q]
    (M : MealyMachine Q (Fin 2)) (s : Q) (x : ℕ → Fin 2) :
    M.evalInf s x 2 = M.out (M.step (M.step s (x 0)) (x 1)) (x 2) := by
  rw [MealyMachine.evalInf_apply, TreeAut.wordPrefix_succ, TreeAut.wordPrefix_succ,
    TreeAut.wordPrefix_zero]; simp

/-- Exact classification of 2-state realizations of $V_{26}$: a 2-state binary Mealy machine `M`
satisfies `IsV26Realization M` if and only if `M = v26Machine` or `M = v26MachineDual`. -/
@[grind =]
theorem isV26Realization_iff (M : MealyMachine V26State (Fin 2)) :
    IsV26Realization M ↔ M = v26Machine ∨ M = v26MachineDual := by
  refine ⟨fun ⟨hinv, hpp, hqq, hpq⟩ ↦ ?_, fun h ↦ ?_⟩
  · let z : ℕ → Fin 2 := fun _ ↦ 0
    have hinv_p : M.out .p 0 ≠ M.out .p 1 := fun h ↦
      absurd ((MealyMachine.isInvertible_iff.mp hinv .p).1 h) (by decide)
    have hinv_q : M.out .q 0 ≠ M.out .q 1 := fun h ↦
      absurd ((MealyMachine.isInvertible_iff.mp hinv .q).1 h) (by decide)
    have hpq0 : M.out .q (M.out .p 0) = 1 := by
      have h := congrFun (hpq z) 0
      rw [evalInf_apply_zero, evalInf_apply_zero, evalInf_apply_zero] at h; exact h
    have hpq1 : M.out (M.step .q (M.out .p 0)) (M.out (M.step .p 0) 0) = 1 := by
      have h := congrFun (hpq z) 1
      rw [evalInf_apply_one, evalInf_apply_zero, evalInf_apply_one, evalInf_apply_one] at h; exact h
    have hpq2 :
        M.out (M.step (M.step .q (M.out .p 0)) (M.out (M.step .p 0) 0))
          (M.out (M.step (M.step .p 0) 0) 0) = 0 := by
      have h := congrFun (hpq z) 2
      rw [evalInf_apply_two, evalInf_apply_zero, evalInf_apply_one, evalInf_apply_two,
        evalInf_apply_two] at h; exact h
    have hpq_w1 : M.out (M.step .q (M.out .p 1)) (M.out (M.step .p 1) 0) = 0 := by
      have h := congrFun (hpq (TreeAut.prependWord [1] z)) 1
      rw [evalInf_apply_one, evalInf_apply_zero, evalInf_apply_one, evalInf_apply_one] at h; exact h
    have hpp1 : M.out (M.step .p (M.out .p 0)) (M.out (M.step .p 0) 0) = 0 := by
      have h := congrFun (hpp z) 1
      rw [evalInf_apply_one, evalInf_apply_zero, evalInf_apply_one] at h; exact h
    have hqq1 : M.out (M.step .q (M.out .q 0)) (M.out (M.step .q 0) 0) = 0 := by
      have h := congrFun (hqq z) 1
      rw [evalInf_apply_one, evalInf_apply_zero, evalInf_apply_one] at h; exact h
    rcases hp0 : M.step .p 0 with _ | _ <;> rcases hp1 : M.step .p 1 with _ | _ <;>
      rcases hq0 : M.step .q 0 with _ | _ <;> rcases hq1 : M.step .q 1 with _ | _ <;>
      rcases fin2_eq_zero_or_one (M.out .p 0) with hop0 | hop0 <;>
      rcases fin2_eq_zero_or_one (M.out .p 1) with hop1 | hop1 <;>
      rcases fin2_eq_zero_or_one (M.out .q 0) with hoq0 | hoq0 <;>
      rcases fin2_eq_zero_or_one (M.out .q 1) with hoq1 | hoq1
    all_goals
      simp only [hp0, hp1, hq0, hq1, hop0, hop1, hoq0, hoq1]
        at hinv_p hinv_q hpq0 hpq1 hpq2 hpq_w1 hpp1 hqq1
    all_goals try contradiction
    · left
      refine MealyMachine.ext (funext fun s ↦ funext fun a ↦ ?_) (funext fun s ↦ funext fun a ↦ ?_)
      · cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> assumption
      · cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> assumption
    · right
      refine MealyMachine.ext (funext fun s ↦ funext fun a ↦ ?_) (funext fun s ↦ funext fun a ↦ ?_)
      · cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> assumption
      · cases s <;> rcases fin2_eq_zero_or_one a with rfl | rfl <;> assumption
  · rcases h with rfl | rfl
    · exact isV26Realization_v26Machine
    · exact isV26Realization_v26MachineDual

/-! ### 4. Prefix-Flip Property of Iterated Action $(\overline{pq})^s$ -/

/-- Iterated infinite-word transduction $(\overline{pq})^s : \{0, 1\}^\omega \to \{0, 1\}^\omega$
of state `.pq` in `v26ReducedMachine`. -/
def iterPQ (s : ℕ) (x : ℕ → Fin 2) : ℕ → Fin 2 := (v26ReducedMachine.evalInf .pq)^[s] x

theorem iterPQ_def (s : ℕ) (x : ℕ → Fin 2) :
    iterPQ s x = (v26ReducedMachine.evalInf .pq)^[s] x := rfl
@[simp, grind =] theorem iterPQ_zero (x : ℕ → Fin 2) : iterPQ 0 x = x := rfl
@[simp, grind =] theorem iterPQ_succ (s : ℕ) (x : ℕ → Fin 2) :
    iterPQ (s + 1) x = v26ReducedMachine.evalInf .pq (iterPQ s x) :=
  Function.iterate_succ_apply' _ s x
/-- One iterate `iterPQ 1` equals `v26ReducedMachine.evalInf .pq`. -/
theorem iterPQ_one (x : ℕ → Fin 2) : iterPQ 1 x = v26ReducedMachine.evalInf .pq x := rfl

/-- Addition law `iterPQ (s + t) x = iterPQ s (iterPQ t x)` for `iterPQ`. -/
theorem iterPQ_add (s t : ℕ) (x : ℕ → Fin 2) : iterPQ (s + t) x = iterPQ s (iterPQ t x) :=
  Function.iterate_add_apply _ s t x

/-- Action of `v26GenPQ ^ s` on `x : ℕ → Fin 2` equals `iterPQ s x`. -/
@[simp, grind =] theorem actInf_v26GenPQ_pow (s : ℕ) (x : ℕ → Fin 2) :
    v26Machine.actInf isInvertible_v26Machine (v26GenPQ ^ s) x = iterPQ s x := by
  induction s with
  | zero => simp
  | succ s ih => rw [MealyMachine.actInf_pow_succ, ih, actInf_v26GenPQ, iterPQ_succ]

/-- `v26ReducedMachine.evalInf .pq` sends `0 y` to `1 (evalInf .qp y)`. -/
@[grind =] theorem evalInf_pq_zero_cons (y : ℕ → Fin 2) :
    v26ReducedMachine.evalInf .pq (TreeAut.prependWord [0] y) =
      TreeAut.prependWord [1] (v26ReducedMachine.evalInf .qp y) := by simp

/-- `v26ReducedMachine.evalInf .pq` sends `1 y` to `0 y`. -/
@[grind =] theorem evalInf_pq_one_cons (y : ℕ → Fin 2) :
    v26ReducedMachine.evalInf .pq (TreeAut.prependWord [1] y) = TreeAut.prependWord [0] y := by simp

/-- `v26ReducedMachine.evalInf .pq` sends `00 y` to `11 y`. -/
@[grind =] theorem evalInf_pq_zero_zero_cons (y : ℕ → Fin 2) :
    v26ReducedMachine.evalInf .pq (TreeAut.prependWord [0, 0] y) =
      TreeAut.prependWord [1, 1] y := by simp

/-- `v26ReducedMachine.evalInf .pq` sends `01 y` to `10 (evalInf .pq y)`. -/
@[grind =] theorem evalInf_pq_zero_one_cons (y : ℕ → Fin 2) :
    v26ReducedMachine.evalInf .pq (TreeAut.prependWord [0, 1] y) =
      TreeAut.prependWord [1, 0] (v26ReducedMachine.evalInf .pq y) := by simp

/-- Two iterates `iterPQ 2` send `10 y` to `11 y`. -/
@[grind =] theorem iterPQ_two_one_zero_cons (y : ℕ → Fin 2) :
    iterPQ 2 (TreeAut.prependWord [1, 0] y) = TreeAut.prependWord [1, 1] y := by
  have h1 : TreeAut.prependWord ([1, 0] : List (Fin 2)) y =
      TreeAut.prependWord [1] (TreeAut.prependWord [0] y) := by
    simpa using TreeAut.prependWord_append [1] [0] y
  have h2 : TreeAut.prependWord ([0] : List (Fin 2)) (TreeAut.prependWord [0] y) =
      TreeAut.prependWord [0, 0] y := (TreeAut.prependWord_append [0] [0] y).symm
  rw [iterPQ_succ, iterPQ_succ, iterPQ_zero, h1, evalInf_pq_one_cons, h2,
    evalInf_pq_zero_zero_cons]

/-- Two iterates `iterPQ 2` send `11 y` to `10 (evalInf .pq y)`. -/
@[grind =] theorem iterPQ_two_one_one_cons (y : ℕ → Fin 2) :
    iterPQ 2 (TreeAut.prependWord [1, 1] y) =
      TreeAut.prependWord [1, 0] (v26ReducedMachine.evalInf .pq y) := by
  have h1 : TreeAut.prependWord ([1, 1] : List (Fin 2)) y =
      TreeAut.prependWord [1] (TreeAut.prependWord [1] y) := by
    simpa using TreeAut.prependWord_append [1] [1] y
  have h2 : TreeAut.prependWord ([0] : List (Fin 2)) (TreeAut.prependWord [1] y) =
      TreeAut.prependWord [0, 1] y := (TreeAut.prependWord_append [0] [1] y).symm
  rw [iterPQ_succ, iterPQ_succ, iterPQ_zero, h1, evalInf_pq_one_cons, h2,
    evalInf_pq_zero_one_cons]

private theorem stepWord_pq_parity_aux (v : List (Fin 2)) :
    (Even v.length →
      v26ReducedMachine.stepWord .pq v = .pq ∨ v26ReducedMachine.stepWord .pq v = .idState) ∧
    (Odd v.length →
      v26ReducedMachine.stepWord .pq v = .qp ∨ v26ReducedMachine.stepWord .pq v = .idState) := by
  induction v using List.reverseRecOn with
  | nil => refine ⟨fun _ ↦ Or.inl rfl, fun ⟨k, hk⟩ ↦ ?_⟩; simp at hk
  | append_singleton u a ih =>
    refine ⟨fun hev ↦ ?_, fun hodd ↦ ?_⟩
    · have hu_odd : Odd u.length := by
        rcases Nat.even_or_odd u.length with ⟨m, hm⟩ | h
        · rcases hev with ⟨k, hk⟩; simp [hm] at hk; omega
        · exact h
      rw [MealyMachine.stepWord_concat]
      rcases ih.2 hu_odd with hqp | hid <;>
        (rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [*])
    · have hu_even : Even u.length := by
        rcases Nat.even_or_odd u.length with h | ⟨m, hm⟩
        · exact h
        · rcases hodd with ⟨k, hk⟩; simp [hm] at hk; omega
      rw [MealyMachine.stepWord_concat]
      rcases ih.1 hu_even with hpq | hid <;>
        (rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [*])

/-- Along any finite binary word `v` of odd length, `v26ReducedMachine.stepWord .pq v` equals `.qp`
or `.idState`. -/
theorem stepWord_pq_of_odd {v : List (Fin 2)} (hv : Odd v.length) :
    v26ReducedMachine.stepWord .pq v = .qp ∨ v26ReducedMachine.stepWord .pq v = .idState :=
  (stepWord_pq_parity_aux v).2 hv

/-- Along any finite binary word `v` of even length, `v26ReducedMachine.stepWord .pq v` equals `.pq`
or `.idState`. -/
theorem stepWord_pq_of_even {v : List (Fin 2)} (hv : Even v.length) :
    v26ReducedMachine.stepWord .pq v = .pq ∨ v26ReducedMachine.stepWord .pq v = .idState :=
  (stepWord_pq_parity_aux v).1 hv

/-- Repaired transition step for prefixes satisfying `pq ∘ v' = pq`: appending `0` reaches `.qp`
(`pq ∘ (v'0) = qp`). -/
theorem stepWord_pq_concat_zero_eq_qp_of_eq_pq {v' : List (Fin 2)}
    (hv' : v26ReducedMachine.stepWord .pq v' = .pq) :
    v26ReducedMachine.stepWord .pq (v' ++ [0]) = .qp := by
  rw [MealyMachine.stepWord_concat, hv', v26ReducedMachine_step_pq_zero]

/-- For prefixes satisfying `pq ∘ v' = pq`, appending `1` reaches `.idState`
(`pq ∘ (v'1) = idState`). -/
theorem stepWord_pq_concat_one_eq_idState_of_eq_pq {v' : List (Fin 2)}
    (hv' : v26ReducedMachine.stepWord .pq v' = .pq) :
    v26ReducedMachine.stepWord .pq (v' ++ [1]) = .idState := by
  rw [MealyMachine.stepWord_concat, hv', v26ReducedMachine_step_pq_one]

/-- Concrete witness refuting the literal equation `pq ∘ (v'1) = qp` under even length and
`pq ∘ v' = pq`: `v' = []` has even length and `pq ∘ [] = pq`, while `pq ∘ [1] = idState ≠ qp`. -/
theorem even_nil_and_stepWord_pq_one_ne_qp :
    Even ([] : List (Fin 2)).length ∧
      v26ReducedMachine.stepWord .pq [] = .pq ∧
      v26ReducedMachine.stepWord .pq ([] ++ [1]) ≠ .qp :=
  ⟨⟨0, rfl⟩, rfl, by decide⟩

private theorem evalInf_pq_apply_succ (w : ℕ → Fin 2) (n : ℕ) :
    v26ReducedMachine.evalInf .pq w (n + 1) =
      v26ReducedMachine.out
        (v26ReducedMachine.step (v26ReducedMachine.stepWord .pq (TreeAut.wordPrefix w n)) (w n))
        (w (n + 1)) := by
  rw [MealyMachine.evalInf_apply, TreeAut.wordPrefix_succ, MealyMachine.stepWord_concat]

private theorem exists_iterPQ_succ_of_state_dichotomy
    {n : ℕ} {b : Fin 2} {rTarget : V26RedState}
    (ih : ∀ w : ℕ → Fin 2, ∃ s : ℕ, iterPQ s w n = flipBit (w n))
    (hdich : ∀ w : ℕ → Fin 2,
      v26ReducedMachine.stepWord .pq (TreeAut.wordPrefix w n) = rTarget ∨
        v26ReducedMachine.stepWord .pq (TreeAut.wordPrefix w n) = .idState)
    (hout_r : v26ReducedMachine.out rTarget b = flipBit b)
    (hstep_out : ∀ c : Fin 2,
      v26ReducedMachine.out (v26ReducedMachine.step rTarget b) c = flipBit c)
    (x : ℕ → Fin 2) :
    ∃ s : ℕ, iterPQ s x (n + 1) = flipBit (x (n + 1)) := by
  classical
  have halign :
      (∃ σ : ℕ, iterPQ σ x (n + 1) = flipBit (x (n + 1))) ∨
        ∃ t₀ : ℕ, iterPQ t₀ x n = b ∧ iterPQ t₀ x (n + 1) = x (n + 1) := by
    by_cases hxb : x n = b
    · exact Or.inr ⟨0, hxb, rfl⟩
    · obtain ⟨t₀, ht₀⟩ := ih x
      have hflip : flipBit (x n) = b := by
        rcases fin2_eq_zero_or_one (x n) with h0 | h1 <;>
          rcases fin2_eq_zero_or_one b with hb0 | hb1 <;> simp_all
      rw [hflip] at ht₀
      by_cases hchg : iterPQ t₀ x (n + 1) = x (n + 1)
      · exact Or.inr ⟨t₀, ht₀, hchg⟩
      · exact Or.inl ⟨t₀, (eq_flipBit_iff_ne _ _).mpr hchg⟩
  rcases halign with hdone | ⟨t₀, ht₀_n, ht₀_succ⟩
  · exact hdone
  let w₁ : ℕ → Fin 2 := iterPQ t₀ x
  have hex : ∃ s : ℕ, iterPQ s w₁ n = flipBit b := by
    obtain ⟨s, hs⟩ := ih w₁; exact ⟨s, by simpa [w₁, ht₀_n] using hs⟩
  let s : ℕ := Nat.find hex
  have hs_spec : iterPQ s w₁ n = flipBit b := Nat.find_spec hex
  have hs_pos : 0 < s := by
    by_contra hle; have hs0 : s = 0 := by omega
    have h0eq : w₁ n = iterPQ s w₁ n := by simp [hs0]
    exact self_ne_flipBit b (ht₀_n.symm.trans (h0eq.trans hs_spec))
  have hj_eq_b : ∀ j : ℕ, j < s → iterPQ j w₁ n = b := fun j hj ↦ by
    have hnot : iterPQ j w₁ n ≠ flipBit b := Nat.find_min hex hj
    rcases fin2_eq_zero_or_one (iterPQ j w₁ n) with h0 | h1 <;>
      rcases fin2_eq_zero_or_one b with hb0 | hb1 <;> simp_all
  have hj_preserve : ∀ j : ℕ, j ≤ s - 1 → iterPQ j w₁ (n + 1) = x (n + 1) := by
    intro j hj; induction j with
    | zero => exact ht₀_succ
    | succ j ihj =>
      have hbit_j : iterPQ j w₁ n = b := hj_eq_b j (by omega)
      have hbit_succ : iterPQ (j + 1) w₁ n = b := hj_eq_b (j + 1) (by omega)
      rcases hdich (iterPQ j w₁) with hr | hid
      · rw [iterPQ_succ, MealyMachine.evalInf_apply, hr, hbit_j, hout_r] at hbit_succ
        exact absurd hbit_succ (flipBit_ne_self b)
      · rw [iterPQ_succ, evalInf_pq_apply_succ, hid, v26ReducedMachine_step_idState,
          v26ReducedMachine_out_idState]
        exact ihj (by omega)
  let w' : ℕ → Fin 2 := iterPQ (s - 1) w₁
  have hw'_n : w' n = b := hj_eq_b (s - 1) (by omega)
  have hw'_succ : w' (n + 1) = x (n + 1) := hj_preserve (s - 1) (le_refl _)
  have hs_eq : s = (s - 1) + 1 := by omega
  have heval_n : v26ReducedMachine.evalInf .pq w' n = flipBit b := by
    have h := hs_spec; rw [hs_eq, iterPQ_succ] at h; exact h
  have hr' : v26ReducedMachine.stepWord .pq (TreeAut.wordPrefix w' n) = rTarget := by
    rcases hdich w' with hr | hid
    · exact hr
    · rw [MealyMachine.evalInf_apply, hid, hw'_n, v26ReducedMachine_out_idState] at heval_n
      exact absurd heval_n (self_ne_flipBit b)
  refine ⟨s + t₀, ?_⟩
  rw [iterPQ_add, show iterPQ t₀ x = w₁ from rfl, hs_eq, iterPQ_succ,
    show iterPQ (s - 1) w₁ = w' from rfl, evalInf_pq_apply_succ, hr', hw'_n, hstep_out, hw'_succ]

/-- Prefix-flip property of `iterPQ`: for every infinite binary word `x : ℕ → Fin 2` and every
coordinate `n : ℕ`, some power `iterPQ s x` flips the `n`-th bit of `x`. -/
theorem exists_iterPQ_apply_eq_flipBit (x : ℕ → Fin 2) (n : ℕ) :
    ∃ s : ℕ, iterPQ s x n = flipBit (x n) := by
  induction n generalizing x with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · exact exists_iterPQ_succ_of_state_dichotomy (b := 0) (rTarget := .pq)
        (fun w ↦ ih w) (fun w ↦ stepWord_pq_of_even (by simpa using hn_even)) rfl (fun _ ↦ rfl) x
    · exact exists_iterPQ_succ_of_state_dichotomy (b := 1) (rTarget := .qp)
        (fun w ↦ ih w) (fun w ↦ stepWord_pq_of_odd (by simpa using hn_odd)) rfl (fun _ ↦ rfl) x

/-- Machine-group formulation of the prefix-flip property: for every `x : ℕ → Fin 2` and `n : ℕ`,
there exists `s : ℕ` such that `(v26GenPQ ^ s)` flips the `n`-th bit of `x`. -/
theorem exists_pow_v26GenPQ_apply_eq_flipBit (x : ℕ → Fin 2) (n : ℕ) :
    ∃ s : ℕ, v26Machine.actInf isInvertible_v26Machine (v26GenPQ ^ s) x n = flipBit (x n) := by
  simpa only [actInf_v26GenPQ_pow] using exists_iterPQ_apply_eq_flipBit x n

/-- Word-decomposition form of the prefix-flip property: for any finite prefix `u`, bit `a`, and
infinite tail `x`, some iterate `iterPQ s` sends `u a x` to `u' (flipBit a) x'` with
`u'.length = u.length`. -/
theorem exists_iterPQ_prependWord_cons_flipBit
    (u : List (Fin 2)) (a : Fin 2) (x : ℕ → Fin 2) :
    ∃ (s : ℕ) (u' : List (Fin 2)) (x' : ℕ → Fin 2),
      u'.length = u.length ∧
        iterPQ s (TreeAut.prependWord (u ++ [a]) x) =
          TreeAut.prependWord (u' ++ [flipBit a]) x' := by
  let w := TreeAut.prependWord (u ++ [a]) x
  have hwn : w u.length = a := by
    change TreeAut.prependWord (u ++ [a]) x u.length = a
    rw [TreeAut.prependWord_append, TreeAut.prependWord_of_le (le_refl u.length), Nat.sub_self,
      TreeAut.prependWord_cons_zero]
  obtain ⟨s, hs⟩ := exists_iterPQ_apply_eq_flipBit w u.length; rw [hwn] at hs
  refine ⟨s, TreeAut.wordPrefix (iterPQ s w) u.length,
    TreeAut.wordDrop (iterPQ s w) (u.length + 1),
    TreeAut.length_wordPrefix (iterPQ s w) u.length, ?_⟩
  have hpre : TreeAut.wordPrefix (iterPQ s w) (u.length + 1) =
      TreeAut.wordPrefix (iterPQ s w) u.length ++ [flipBit a] := by rw [TreeAut.wordPrefix_succ, hs]
  rw [← hpre, TreeAut.prependWord_wordPrefix_wordDrop]

/-! ### 5. Tail Absorption, Orbit Infiniteness, and $\Gamma(V_{26}) \cong D_\infty$ -/

/-- From every state `r : V26RedState`, reading `u ++ [0, 0]` drives `v26ReducedMachine` to
`.idState`. -/
@[grind =] theorem stepWord_append_zero_zero (r : V26RedState) (u : List (Fin 2)) :
    v26ReducedMachine.stepWord r (u ++ [0, 0]) = .idState := by
  rw [MealyMachine.stepWord_append]; cases v26ReducedMachine.stepWord r u <;> rfl

/-- From `.pq`, reading `u ++ [0, 0]` drives `v26ReducedMachine` to `.idState`. -/
theorem stepWord_pq_append_zero_zero (u : List (Fin 2)) :
    v26ReducedMachine.stepWord .pq (u ++ [0, 0]) = .idState := stepWord_append_zero_zero .pq u

private theorem const_zero_eq_prependWord_zero_zero :
    (fun _ : ℕ ↦ (0 : Fin 2)) = TreeAut.prependWord [0, 0] (fun _ ↦ 0) := by
  funext k; rcases k with _ | _ | k <;> rfl

/-- Action of `v26ReducedMachine.evalInf .pq` on `u 0^ω` equals `(evalWord .pq (u ++ [0, 0])) 0^ω`
because reading `00` absorbs into `.idState`. -/
theorem evalInf_pq_prependWord_const_zero (u : List (Fin 2)) :
    v26ReducedMachine.evalInf .pq (TreeAut.prependWord u (fun _ ↦ 0)) =
      TreeAut.prependWord (v26ReducedMachine.evalWord .pq (u ++ [0, 0])) (fun _ ↦ 0) := by
  conv_lhs => rw [const_zero_eq_prependWord_zero_zero, ← TreeAut.prependWord_append]
  rw [MealyMachine.evalInf_prependWord, stepWord_pq_append_zero_zero,
    v26ReducedMachine_evalInf_idState]

/-- Applying `v26ReducedMachine.evalInf .pq` to `u 0^ω` produces `v 0^ω` with
`v.length ≤ u.length + 2`. -/
theorem exists_prependWord_const_zero_evalInf_pq (u : List (Fin 2)) :
    ∃ v : List (Fin 2), v.length ≤ u.length + 2 ∧
      v26ReducedMachine.evalInf .pq (TreeAut.prependWord u (fun _ ↦ 0)) =
        TreeAut.prependWord v (fun _ ↦ 0) :=
  ⟨v26ReducedMachine.evalWord .pq (u ++ [0, 0]), by simp, evalInf_pq_prependWord_const_zero u⟩

/-- Exact length form: `iterPQ s 0^ω = w 0^ω` for a finite binary word `w` of length `2 * s`. -/
theorem exists_prependWord_length_eq_two_mul_iterPQ (s : ℕ) :
    ∃ w : List (Fin 2),
      w.length = 2 * s ∧ iterPQ s (fun _ ↦ 0) = TreeAut.prependWord w (fun _ ↦ 0) := by
  induction s with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ s ih =>
    obtain ⟨w, hwlen, hweq⟩ := ih
    refine ⟨v26ReducedMachine.evalWord .pq (w ++ [0, 0]), by simp [hwlen, Nat.mul_add], ?_⟩
    rw [iterPQ_succ, hweq, evalInf_pq_prependWord_const_zero]

/-- For every `s : ℕ`, $(\overline{pq})^s 0^\omega = w 0^\omega$ for a finite binary word `w` with
`w.length ≤ 2 * s`. -/
theorem exists_prependWord_const_zero_iterPQ (s : ℕ) :
    ∃ w : List (Fin 2),
      w.length ≤ 2 * s ∧ iterPQ s (fun _ ↦ 0) = TreeAut.prependWord w (fun _ ↦ 0) :=
  let ⟨w, hwlen, hweq⟩ := exists_prependWord_length_eq_two_mul_iterPQ s
  ⟨w, hwlen.le, hweq⟩

/-- Every coordinate `k ≥ 2 * s` of `iterPQ s (fun _ ↦ 0)` equals `0`. -/
@[grind =] theorem iterPQ_const_zero_apply_of_two_mul_le {s k : ℕ} (hk : 2 * s ≤ k) :
    iterPQ s (fun _ ↦ 0) k = 0 := by
  obtain ⟨w, hwlen, hweq⟩ := exists_prependWord_const_zero_iterPQ s
  rw [hweq, TreeAut.prependWord_of_le (hwlen.trans hk)]

/-- At coordinate `2 * s`, `(iterPQ s (fun _ ↦ 0)) (2 * s) = 0`. -/
@[simp, grind =] theorem iterPQ_const_zero_two_mul (s : ℕ) :
    iterPQ s (fun _ ↦ 0) (2 * s) = 0 := iterPQ_const_zero_apply_of_two_mul_le (le_refl _)

private theorem iterPQ_period_from {s n : ℕ} (hn : 0 < n)
    (hper : iterPQ s (fun _ ↦ 0) = iterPQ (s + n) (fun _ ↦ 0)) (k : ℕ) :
    iterPQ (s + k) (fun _ ↦ 0) = iterPQ (s + k % n) (fun _ ↦ 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have hmod : k % n = (k - n) % n := by
        conv_lhs => rw [(Nat.sub_add_cancel hge).symm]; exact Nat.add_mod_right (k - n) n
      calc
        iterPQ (s + k) (fun _ ↦ 0)
            = iterPQ ((k - n) + (s + n)) (fun _ ↦ 0) := by congr 1; omega
        _ = iterPQ (k - n) (iterPQ (s + n) (fun _ ↦ 0)) := iterPQ_add (k - n) (s + n) _
        _ = iterPQ (k - n) (iterPQ s (fun _ ↦ 0)) := by rw [← hper]
        _ = iterPQ (s + (k - n)) (fun _ ↦ 0) := by rw [← iterPQ_add, Nat.add_comm]
        _ = iterPQ (s + (k - n) % n) (fun _ ↦ 0) := ih (k - n) (by omega)
        _ = iterPQ (s + k % n) (fun _ ↦ 0) := by rw [hmod]

/-- All iterates `j ↦ iterPQ j (fun _ ↦ 0)` on the all-zeros $\omega$-word $0^\omega$ are pairwise
distinct. -/
theorem injective_iterPQ_const_zero :
    Function.Injective (fun j : ℕ ↦ iterPQ j (fun _ ↦ 0)) := by
  have hlt_imp : ∀ {s t : ℕ}, s < t → iterPQ s (fun _ ↦ 0) ≠ iterPQ t (fun _ ↦ 0) := by
    intro s t hst heq
    let n : ℕ := t - s
    have hn : 0 < n := by omega
    have hper : iterPQ s (fun _ ↦ 0) = iterPQ (s + n) (fun _ ↦ 0) := by
      simpa [n, Nat.add_sub_of_le hst.le] using heq
    have hbdd : ∀ j : ℕ, ∃ r : ℕ, r < s + n ∧
        iterPQ j (fun _ ↦ 0) = iterPQ r (fun _ ↦ 0) := fun j ↦ by
      rcases lt_or_ge j s with hjs | hjs
      · exact ⟨j, by omega, rfl⟩
      · refine ⟨s + (j - s) % n, by have := Nat.mod_lt (j - s) hn; omega, ?_⟩
        conv_lhs => rw [(Nat.add_sub_of_le hjs).symm]
        exact iterPQ_period_from hn hper (j - s)
    let N : ℕ := 2 * (s + n + 1)
    obtain ⟨κ, hκ⟩ := exists_iterPQ_apply_eq_flipBit (fun _ ↦ 0) N
    obtain ⟨r, hr_lt, hr_eq⟩ := hbdd κ
    have hr_zero : iterPQ κ (fun _ ↦ 0) N = 0 := by
      rw [hr_eq]; exact iterPQ_const_zero_apply_of_two_mul_le (by omega)
    rw [hr_zero, flipBit_zero] at hκ; exact absurd hκ (by decide)
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hlt_imp hlt)
  · rfl
  · exact absurd hij.symm (hlt_imp hgt)

/-- Natural powers `j ↦ v26GenPQ ^ j` in $\Gamma(V_{26})$ are pairwise distinct. -/
theorem injective_pow_v26GenPQ : Function.Injective (fun j : ℕ ↦ v26GenPQ ^ j) := by
  intro i j hij; apply injective_iterPQ_const_zero
  have hact := congrArg
    (fun g ↦ v26Machine.actInf isInvertible_v26Machine g (fun _ ↦ 0)) hij
  simpa only [actInf_v26GenPQ_pow] using hact

/-- The composite generator `v26GenPQ` has infinite order in $\Gamma(V_{26})$. -/
theorem not_isOfFinOrder_v26GenPQ : ¬ IsOfFinOrder v26GenPQ := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨s, hs, hpow⟩
  have hs0 : s = 0 := injective_pow_v26GenPQ (by simpa using hpow); omega

/-- The machine group $\Gamma(V_{26})$ is infinite. -/
instance instInfiniteV26MachineGroup :
    Infinite ↥(v26Machine.machineGroup isInvertible_v26Machine) :=
  Infinite.of_injective (fun j : ℕ ↦ v26GenPQ ^ j) injective_pow_v26GenPQ

/-- Group isomorphism $\Gamma(V_{26}) \simeq* D_\infty$ between the machine group of $V_{26}$ and
`InfiniteDihedral`, sending $\bar{p}$ to `intRefl 0`, $\bar{q}$ to `intRefl (-1)`, and
$\overline{pq}$ to `intTrans 1`. -/
noncomputable def v26MachineGroupMulEquivInfiniteDihedral :
    ↥(v26Machine.machineGroup isInvertible_v26Machine) ≃* InfiniteDihedral :=
  mulEquivInfiniteDihedralOfTwoInvolutions
    v26GenP_ne_one v26GenQ_ne_one v26GenP_ne_v26GenQ v26GenP_sq v26GenQ_sq closure_v26GenP_v26GenQ

@[simp, grind =] theorem v26MachineGroupMulEquivInfiniteDihedral_v26GenP :
    v26MachineGroupMulEquivInfiniteDihedral v26GenP = intRefl 0 :=
  mulEquivInfiniteDihedralOfTwoInvolutions_apply_left
    v26GenP_ne_one v26GenQ_ne_one v26GenP_ne_v26GenQ v26GenP_sq v26GenQ_sq closure_v26GenP_v26GenQ

@[simp, grind =] theorem v26MachineGroupMulEquivInfiniteDihedral_v26GenQ :
    v26MachineGroupMulEquivInfiniteDihedral v26GenQ = intRefl (-1) :=
  mulEquivInfiniteDihedralOfTwoInvolutions_apply_right
    v26GenP_ne_one v26GenQ_ne_one v26GenP_ne_v26GenQ v26GenP_sq v26GenQ_sq closure_v26GenP_v26GenQ

@[simp, grind =] theorem v26MachineGroupMulEquivInfiniteDihedral_v26GenPQ :
    v26MachineGroupMulEquivInfiniteDihedral v26GenPQ = intTrans 1 :=
  mulEquivInfiniteDihedralOfTwoInvolutions_apply_mul
    v26GenP_ne_one v26GenQ_ne_one v26GenP_ne_v26GenQ v26GenP_sq v26GenQ_sq closure_v26GenP_v26GenQ

/-- Integer powers `v26GenPQ ^ k` correspond to translations `intTrans k` under
`v26MachineGroupMulEquivInfiniteDihedral`. -/
theorem v26MachineGroupMulEquivInfiniteDihedral_v26GenPQ_zpow (k : ℤ) :
    v26MachineGroupMulEquivInfiniteDihedral (v26GenPQ ^ k) = intTrans k := by
  rw [map_zpow, v26MachineGroupMulEquivInfiniteDihedral_v26GenPQ, intTrans_zpow, mul_one]

/-- Group isomorphism $\Gamma(V_{26}) \simeq* \mathbb{Z} \rtimes \mathbb{Z}_2$ between the machine
group of $V_{26}$ and `DihedralSemidirect`. -/
noncomputable def v26MachineGroupMulEquivSemidirect :
    ↥(v26Machine.machineGroup isInvertible_v26Machine) ≃* DihedralSemidirect :=
  v26MachineGroupMulEquivInfiniteDihedral.trans semidirectMulEquivInfiniteDihedral.symm

@[simp, grind =] theorem v26MachineGroupMulEquivSemidirect_v26GenP :
    v26MachineGroupMulEquivSemidirect v26GenP =
      ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1⟩ := by
  change semidirectMulEquivInfiniteDihedral.symm
    (v26MachineGroupMulEquivInfiniteDihedral v26GenP) = _
  rw [v26MachineGroupMulEquivInfiniteDihedral_v26GenP,
    semidirectMulEquivInfiniteDihedral_symm_intRefl]

@[simp, grind =] theorem v26MachineGroupMulEquivSemidirect_v26GenQ :
    v26MachineGroupMulEquivSemidirect v26GenQ = semidirectGenX := by
  change semidirectMulEquivInfiniteDihedral.symm
    (v26MachineGroupMulEquivInfiniteDihedral v26GenQ) = _
  rw [v26MachineGroupMulEquivInfiniteDihedral_v26GenQ,
    semidirectMulEquivInfiniteDihedral_symm_intRefl, semidirectGenX_def]

@[simp, grind =] theorem v26MachineGroupMulEquivSemidirect_v26GenPQ :
    v26MachineGroupMulEquivSemidirect v26GenPQ = semidirectGenA := by
  change semidirectMulEquivInfiniteDihedral.symm
    (v26MachineGroupMulEquivInfiniteDihedral v26GenPQ) = _
  rw [v26MachineGroupMulEquivInfiniteDihedral_v26GenPQ,
    semidirectMulEquivInfiniteDihedral_symm_intTrans, semidirectGenA_def]

/-- Group isomorphism between the rooted-tree automaton group of `v26Machine` in `TreeAut (Fin 2)`
and `InfiniteDihedral`. -/
noncomputable def v26TreeAutGroupMulEquivInfiniteDihedral :
    (v26Machine.toMealyAutomaton isInvertible_v26Machine).automatonGroup ≃* InfiniteDihedral :=
  (v26Machine.machineGroupMulEquivTreeAutAutomatonGroup isInvertible_v26Machine).symm.trans
    v26MachineGroupMulEquivInfiniteDihedral

/-- Group isomorphism between $\Gamma(V_{26})$ and Mathlib's `DihedralGroup 0`. -/
noncomputable def v26MachineGroupMulEquivDihedralGroupZero :
    ↥(v26Machine.machineGroup isInvertible_v26Machine) ≃* DihedralGroup 0 :=
  v26MachineGroupMulEquivInfiniteDihedral.trans infiniteDihedralMulEquivDihedralGroupZero

@[simp, grind =] theorem v26MachineGroupMulEquivDihedralGroupZero_v26GenP :
    v26MachineGroupMulEquivDihedralGroupZero v26GenP = DihedralGroup.sr 0 := by
  change infiniteDihedralMulEquivDihedralGroupZero
    (v26MachineGroupMulEquivInfiniteDihedral v26GenP) = _; simp

@[simp, grind =] theorem v26MachineGroupMulEquivDihedralGroupZero_v26GenQ :
    v26MachineGroupMulEquivDihedralGroupZero v26GenQ = DihedralGroup.sr 1 := by
  change infiniteDihedralMulEquivDihedralGroupZero
    (v26MachineGroupMulEquivInfiniteDihedral v26GenQ) = _; simp

@[simp, grind =] theorem v26MachineGroupMulEquivDihedralGroupZero_v26GenPQ :
    v26MachineGroupMulEquivDihedralGroupZero v26GenPQ = DihedralGroup.r 1 := by
  change infiniteDihedralMulEquivDihedralGroupZero
    (v26MachineGroupMulEquivInfiniteDihedral v26GenPQ) = _; simp

namespace IsV26Realization

variable {M : MealyMachine V26State (Fin 2)}

@[simp, grind =] theorem genStatePerm_p_sq (h : IsV26Realization M) :
    (M.genStatePerm h.1 .p) ^ 2 = 1 := by
  apply MealyMachine.machineGroup_ext_actInf; intro x
  rw [sq, MealyMachine.actInf_mul, MealyMachine.actInf_genStatePerm,
    MealyMachine.actInf_genStatePerm, h.2.1 x, MealyMachine.actInf_one]

@[simp, grind =] theorem genStatePerm_q_sq (h : IsV26Realization M) :
    (M.genStatePerm h.1 .q) ^ 2 = 1 := by
  apply MealyMachine.machineGroup_ext_actInf; intro x
  rw [sq, MealyMachine.actInf_mul, MealyMachine.actInf_genStatePerm,
    MealyMachine.actInf_genStatePerm, h.2.2.1 x, MealyMachine.actInf_one]

/-- Iterated action of `(genStatePerm .p * genStatePerm .q) ^ s` in any 2-state realization `M`
equals `iterPQ s`. -/
@[simp, grind =]
theorem actInf_mul_genStatePerm_pow (h : IsV26Realization M) (s : ℕ) (x : ℕ → Fin 2) :
    M.actInf h.1 ((M.genStatePerm h.1 .p * M.genStatePerm h.1 .q) ^ s) x = iterPQ s x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [MealyMachine.actInf_pow_succ, ih, MealyMachine.actInf_mul,
      MealyMachine.actInf_genStatePerm, MealyMachine.actInf_genStatePerm, h.2.2.2, iterPQ_succ]

/-- Natural powers of `genStatePerm .p * genStatePerm .q` are pairwise distinct in `M.machineGroup`.
-/
theorem injective_pow_mul_genStatePerm (h : IsV26Realization M) :
    Function.Injective (fun j : ℕ ↦ (M.genStatePerm h.1 .p * M.genStatePerm h.1 .q) ^ j) := by
  intro i j hij; apply injective_iterPQ_const_zero
  have hact := congrArg (fun g ↦ M.actInf h.1 g (fun _ ↦ 0)) hij
  simpa only [h.actInf_mul_genStatePerm_pow] using hact

/-- The machine group of any 2-state realization `M` of $V_{26}$ is infinite. -/
theorem infinite_machineGroup (h : IsV26Realization M) : Infinite ↥(M.machineGroup h.1) :=
  Infinite.of_injective _ h.injective_pow_mul_genStatePerm

/-- State generators `.p` and `.q` generate the full machine group of `M`. -/
theorem closure_genStatePerm (h : IsV26Realization M) :
    Subgroup.closure ({M.genStatePerm h.1 .p, M.genStatePerm h.1 .q} :
      Set ↥(M.machineGroup h.1)) = ⊤ :=
  closure_genStatePerm_v26State M h.1

/-- State generators `.p` and `.q` are nontrivial and distinct in `M.machineGroup`. -/
theorem genStatePerm_ne (h : IsV26Realization M) :
    M.genStatePerm h.1 .p ≠ 1 ∧
      M.genStatePerm h.1 .q ≠ 1 ∧
      M.genStatePerm h.1 .p ≠ M.genStatePerm h.1 .q := by
  have : Infinite ↥(M.machineGroup h.1) := h.infinite_machineGroup
  have : Infinite ↥(Subgroup.closure ({M.genStatePerm h.1 .p, M.genStatePerm h.1 .q} :
      Set ↥(M.machineGroup h.1))) := by
    rw [h.closure_genStatePerm]; exact Subgroup.topEquiv.toEquiv.infinite_iff.mpr inferInstance
  exact involutions_ne_of_closure_infinite h.genStatePerm_p_sq h.genStatePerm_q_sq

/-- Universal dihedral isomorphism: the machine group of every 2-state realization
`IsV26Realization M` (including both `v26Machine` and `v26MachineDual`) is isomorphic to
`InfiniteDihedral`. -/
noncomputable def machineGroupMulEquivInfiniteDihedral (h : IsV26Realization M) :
    ↥(M.machineGroup h.1) ≃* InfiniteDihedral := by
  have : Infinite ↥(M.machineGroup h.1) := h.infinite_machineGroup
  exact mulEquivInfiniteDihedralOfTwoInvolutions
    h.genStatePerm_ne.1 h.genStatePerm_ne.2.1 h.genStatePerm_ne.2.2
    h.genStatePerm_p_sq h.genStatePerm_q_sq h.closure_genStatePerm

@[simp, grind =] theorem machineGroupMulEquivInfiniteDihedral_genStatePerm_p
    (h : IsV26Realization M) :
    h.machineGroupMulEquivInfiniteDihedral (M.genStatePerm h.1 .p) = intRefl 0 := by
  have : Infinite ↥(M.machineGroup h.1) := h.infinite_machineGroup
  exact mulEquivInfiniteDihedralOfTwoInvolutions_apply_left
    h.genStatePerm_ne.1 h.genStatePerm_ne.2.1 h.genStatePerm_ne.2.2
    h.genStatePerm_p_sq h.genStatePerm_q_sq h.closure_genStatePerm

@[simp, grind =] theorem machineGroupMulEquivInfiniteDihedral_genStatePerm_q
    (h : IsV26Realization M) :
    h.machineGroupMulEquivInfiniteDihedral (M.genStatePerm h.1 .q) = intRefl (-1) := by
  have : Infinite ↥(M.machineGroup h.1) := h.infinite_machineGroup
  exact mulEquivInfiniteDihedralOfTwoInvolutions_apply_right
    h.genStatePerm_ne.1 h.genStatePerm_ne.2.1 h.genStatePerm_ne.2.2
    h.genStatePerm_p_sq h.genStatePerm_q_sq h.closure_genStatePerm

@[simp, grind =] theorem machineGroupMulEquivInfiniteDihedral_mul_genStatePerm
    (h : IsV26Realization M) :
    h.machineGroupMulEquivInfiniteDihedral (M.genStatePerm h.1 .p * M.genStatePerm h.1 .q) =
      intTrans 1 := by
  have : Infinite ↥(M.machineGroup h.1) := h.infinite_machineGroup
  exact mulEquivInfiniteDihedralOfTwoInvolutions_apply_mul
    h.genStatePerm_ne.1 h.genStatePerm_ne.2.1 h.genStatePerm_ne.2.2
    h.genStatePerm_p_sq h.genStatePerm_q_sq h.closure_genStatePerm

end IsV26Realization

/-- Concrete instantiation of the universal dihedral isomorphism on `v26MachineDual`. -/
noncomputable def v26DualMachineGroupMulEquivInfiniteDihedral :
    ↥(v26MachineDual.machineGroup isInvertible_v26MachineDual) ≃* InfiniteDihedral :=
  isV26Realization_v26MachineDual.machineGroupMulEquivInfiniteDihedral

end Papers.arxiv_2206_08665
