module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiaan Brand, Thomas Bäck, Alfons
   Laarman, "A Decision Diagram Operation for Reachability", arXiv:2212.03684,
   https://arxiv.org/abs/2212.03684, DOI: https://doi.org/10.1007/978-3-031-27481-7_29. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.CongrExclamation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Decision Diagrams and Canonicity

This module formalizes binary and multi-valued decision diagrams (BDDs and MDDs), Shannon
decomposition, cofactors, interleaved variable ordering, and Bryant / quasi-reduced canonicity
from Sections 2.1–2.2 and 2.5 (`sec:bdd`, `sec:mdds`, `sec:prelim-reach`,
`main.tex:316-491, 584-627`) of Sebastiaan Brand, Thomas Bäck, and Alfons Laarman,
*A Decision Diagram Operation for Reachability* (`arXiv:2212.03684`).

## Main definitions

- `Papers.arxiv_2212_03684.interleave`, `interleaveEquiv`: interleaved source/target variable
  encoding `(x_1, x_1', ..., x_n, x_n')` (Sec. 2.5, `main.tex:589`).
- `Papers.arxiv_2212_03684.DecisionDiagram`: rooted multi-valued decision diagrams (`m`-ary
  branching nodes labeled by variable indices, with Boolean terminal leaves `0` and `1`).
- `Papers.arxiv_2212_03684.DecisionDiagram.eval`, `cofactor`, `relCofactor`: Shannon
  decomposition semantics (Eq. 1–2, `main.tex:359-379`) and variable conditioning.
- `Papers.arxiv_2212_03684.DecisionDiagram.Ordered`, `IsReduced`, `IsQuasiReduced`,
  `IsStrictQuasi`: orderedness, Bryant reduction (ROBDD/ROMDD), constant-reduced quasi-MDDs,
  and strict quasi-ROBDDs/quasi-MDDs.
- `Papers.arxiv_2212_03684.ROMDDAt`, `ROMDD`, `ROBDD`, `QuasiMDDAt`, `QuasiMDD`,
  `QuasiROBDD`, `StrictQuasiMDD`: canonical bundled decision diagram types.

## Main results

- `Papers.arxiv_2212_03684.DecisionDiagram.IsReduced.eq_of_eval_eq`,
  `Papers.arxiv_2212_03684.DecisionDiagram.IsQuasiReduced.eq_of_eval_eq`,
  `Papers.arxiv_2212_03684.DecisionDiagram.IsStrictQuasi.eq_of_eval_eq`: canonicity of
  ROBDDs/ROMDDs, constant-reduced quasi-MDDs, and strict quasi-ROBDDs/quasi-MDDs.
-/

public section

namespace Papers.arxiv_2212_03684

/-! ### Interleaved source/target variable encoding -/

/-- Interleaves a source state `x : Fin n → α` and target state `y : Fin n → α` into a single
`2 * n`-tuple `(x 0, y 0, x 1, y 1, ..., x (n - 1), y (n - 1))`, matching the interleaved variable
order `(x_1, x_1', ..., x_n, x_n')` of Section 2.5 (`main.tex:589`). -/
def interleave {α : Type*} {n : ℕ} (x y : Fin n → α) (p : Fin (2 * n)) : α :=
  if p.val % 2 = 0 then x ⟨p.val / 2, by omega⟩ else y ⟨p.val / 2, by omega⟩

/-- Extracts the source and target components from an interleaved `2 * n`-tuple. -/
def deinterleave {α : Type*} {n : ℕ} (z : Fin (2 * n) → α) : (Fin n → α) × (Fin n → α) :=
  (fun t => z ⟨2 * t.val, by omega⟩, fun t => z ⟨2 * t.val + 1, by omega⟩)

/-- Evaluating an interleaved tuple at an even index `2 * t` yields the source coordinate `x t`. -/
@[simp]
theorem interleave_even {α : Type*} {n : ℕ} (x y : Fin n → α) (t : Fin n)
    (ht : 2 * t.val < 2 * n := by omega) :
    interleave x y ⟨2 * t.val, ht⟩ = x t := by
  simp only [interleave, Nat.mul_mod_right, ↓reduceIte]
  congr 1
  ext
  dsimp only
  omega

/-- Evaluating an interleaved tuple at an odd index `2 * t + 1` yields the target coordinate
`y t`. -/
@[simp]
theorem interleave_odd {α : Type*} {n : ℕ} (x y : Fin n → α) (t : Fin n)
    (ht : 2 * t.val + 1 < 2 * n := by omega) :
    interleave x y ⟨2 * t.val + 1, ht⟩ = y t := by
  simp only [interleave]
  have hmod : (2 * t.val + 1) % 2 ≠ 0 := by omega
  simp only [hmod, ↓reduceIte]
  congr 1
  ext
  dsimp only
  omega

/-- Bijection between pairs of `n`-tuples and interleaved `2 * n`-tuples. -/
def interleaveEquiv (α : Type*) (n : ℕ) :
    ((Fin n → α) × (Fin n → α)) ≃ (Fin (2 * n) → α) where
  toFun p := interleave p.1 p.2
  invFun := deinterleave
  left_inv p := by
    ext t <;> simp [deinterleave]
  right_inv z := by
    funext p
    simp only [deinterleave, interleave]
    split_ifs with h
    · congr 1; ext; dsimp only; omega
    · congr 1; ext; dsimp only; omega

/-- First component of `deinterleave z` at index `t` is `z (2 * t)`. -/
@[simp]
theorem deinterleave_fst {α : Type*} {n : ℕ} (z : Fin (2 * n) → α) (t : Fin n)
    (ht : 2 * t.val < 2 * n := by omega) :
    (deinterleave z).1 t = z ⟨2 * t.val, ht⟩ := by
  rfl

/-- Second component of `deinterleave z` at index `t` is `z (2 * t + 1)`. -/
@[simp]
theorem deinterleave_snd {α : Type*} {n : ℕ} (z : Fin (2 * n) → α) (t : Fin n)
    (ht : 2 * t.val + 1 < 2 * n := by omega) :
    (deinterleave z).2 t = z ⟨2 * t.val + 1, ht⟩ := by
  rfl

/-- `deinterleave` is a left inverse to `interleave`. -/
@[simp]
theorem deinterleave_interleave {α : Type*} {n : ℕ} (x y : Fin n → α) :
    deinterleave (interleave x y) = (x, y) := by
  ext t <;> simp [deinterleave]

/-- `interleave` is a right inverse to `deinterleave`. -/
@[simp]
theorem interleave_deinterleave {α : Type*} {n : ℕ} (z : Fin (2 * n) → α) :
    interleave (deinterleave z).1 (deinterleave z).2 = z := by
  funext p
  simp only [deinterleave, interleave]
  split_ifs with h
  · congr 1; ext; dsimp only; omega
  · congr 1; ext; dsimp only; omega

/-- Updating an even coordinate `2 * k` of `interleave x y` updates coordinate `k` of `x`. -/
theorem update_interleave_even {α : Type*} {n : ℕ} (x y : Fin n → α) (k : Fin n) (a : α) :
    Function.update (interleave x y) ⟨2 * k.val, by omega⟩ a =
      interleave (Function.update x k a) y := by
  funext p
  by_cases hp : p = ⟨2 * k.val, by omega⟩
  · subst hp
    simp
  · rw [Function.update_of_ne hp]
    simp only [interleave]
    split_ifs with hmod
    · have hne : (⟨p.val / 2, by omega⟩ : Fin n) ≠ k := by
        intro heq
        apply hp
        ext
        have hval : p.val / 2 = k.val := congrArg Fin.val heq
        dsimp only
        omega
      rw [Function.update_of_ne hne]
    · rfl

/-- Updating an odd coordinate `2 * k + 1` of `interleave x y` updates coordinate `k` of `y`. -/
theorem update_interleave_odd {α : Type*} {n : ℕ} (x y : Fin n → α) (k : Fin n) (a : α) :
    Function.update (interleave x y) ⟨2 * k.val + 1, by omega⟩ a =
      interleave x (Function.update y k a) := by
  funext p
  by_cases hp : p = ⟨2 * k.val + 1, by omega⟩
  · subst hp
    simp
  · rw [Function.update_of_ne hp]
    simp only [interleave]
    split_ifs with hmod
    · rfl
    · have hne : (⟨p.val / 2, by omega⟩ : Fin n) ≠ k := by
        intro heq
        apply hp
        ext
        have hval : p.val / 2 = k.val := congrArg Fin.val heq
        dsimp only
        omega
      rw [Function.update_of_ne hne]

/-! ### Multi-valued and binary decision diagrams -/

/-- A rooted multi-valued decision diagram (MDD) with per-variable domain `Fin m`.
A terminal node carries a Boolean value (`leaf false` = terminal `0`, `leaf true` = terminal `1`),
and a non-terminal node carries a 0-based variable index `var : ℕ` and `m` child diagrams
`children : Fin m → DecisionDiagram m`. Setting `m = 2` gives binary decision diagrams (BDDs),
matching Sections 2.1–2.2 (`main.tex:316-491`). -/
inductive DecisionDiagram (m : ℕ) : Type
  /-- Terminal leaf node with value `false` (`0`) or `true` (`1`). -/
  | leaf (val : Bool) : DecisionDiagram m
  /-- Non-terminal decision node labeled by variable index `var` with `m` child branches. -/
  | branch (var : ℕ) (children : Fin m → DecisionDiagram m) : DecisionDiagram m

namespace DecisionDiagram

/-- Structural equality on `DecisionDiagram m` is decidable. -/
def decEq {m : ℕ} : (d₁ d₂ : DecisionDiagram m) → Decidable (d₁ = d₂)
  | .leaf b₁, .leaf b₂ =>
    if h : b₁ = b₂ then isTrue (by rw [h]) else isFalse (by intro heq; cases heq; exact h rfl)
  | .leaf _, .branch _ _ => isFalse (by intro h; cases h)
  | .branch _ _, .leaf _ => isFalse (by intro h; cases h)
  | .branch v₁ ch₁, .branch v₂ ch₂ =>
    if hv : v₁ = v₂ then
      have : ∀ a : Fin m, Decidable (ch₁ a = ch₂ a) := fun a => decEq (ch₁ a) (ch₂ a)
      if hch : ∀ a : Fin m, ch₁ a = ch₂ a then
        isTrue (by rw [hv]; congr 1; funext a; exact hch a)
      else
        isFalse (by
          intro heq
          cases heq
          exact hch (fun _ => rfl))
    else
      isFalse (by intro heq; cases heq; exact hv rfl)

instance instDecidableEq {m : ℕ} : DecidableEq (DecisionDiagram m) :=
  decEq

/-- Evaluates a decision diagram on an assignment `x : Fin n → Fin m` via the Shannon
decomposition (Eq. 1, `main.tex:359-367`). -/
def eval {m n : ℕ} (d : DecisionDiagram m) (x : Fin n → Fin m) : Bool :=
  match d with
  | .leaf b => b
  | .branch v ch =>
    if hv : v < n then eval (ch (x ⟨v, hv⟩)) x else false

/-- Evaluating a leaf node returns its Boolean value. -/
@[simp]
theorem eval_leaf {m n : ℕ} (b : Bool) (x : Fin n → Fin m) :
    (DecisionDiagram.leaf b : DecisionDiagram m).eval x = b := by
  rfl

/-- Evaluating a branch node with in-range variable `v < n` follows child `x ⟨v, hv⟩`. -/
@[simp]
theorem eval_branch {m n : ℕ} (v : ℕ) (ch : Fin m → DecisionDiagram m)
    (x : Fin n → Fin m) (hv : v < n) :
    (DecisionDiagram.branch v ch).eval x = (ch (x ⟨v, hv⟩)).eval x := by
  simp only [eval, hv, ↓reduceDIte]

/-- Shannon decomposition for binary decision diagrams (`m = 2`, Eq. 1, `main.tex:359-367`):
`f^v(x) = (x_i ∧ f^{v[1]}(x)) ∨ (¬ x_i ∧ f^{v[0]}(x))`. -/
theorem eval_branch_bdd {n : ℕ} (v : ℕ) (ch : Fin 2 → DecisionDiagram 2)
    (x : Fin n → Fin 2) (hv : v < n) :
    (DecisionDiagram.branch v ch).eval x =
      ((x ⟨v, hv⟩ == 1) && (ch 1).eval x) || ((x ⟨v, hv⟩ == 0) && (ch 0).eval x) := by
  rw [eval_branch v ch x hv]
  generalize x ⟨v, hv⟩ = b
  fin_cases b <;> simp

/-- The characteristic set `{x | d.eval x = true}` represented by a decision diagram
(`main.tex:489`). -/
def stateSet {m n : ℕ} (d : DecisionDiagram m) : Set (Fin n → Fin m) :=
  {x | d.eval x = true}

/-- The finite set of states represented by a decision diagram. -/
def stateFinset {m n : ℕ} (d : DecisionDiagram m) : Finset (Fin n → Fin m) :=
  Finset.univ.filter (fun x => d.eval x = true)

/-- Membership in `stateSet` coincides with `eval = true`. -/
@[simp]
theorem mem_stateSet {m n : ℕ} (d : DecisionDiagram m) (x : Fin n → Fin m) :
    x ∈ (d.stateSet : Set (Fin n → Fin m)) ↔ d.eval x = true :=
  Iff.rfl

/-- Membership in `stateFinset` coincides with `eval = true`. -/
@[simp]
theorem mem_stateFinset {m n : ℕ} (d : DecisionDiagram m) (x : Fin n → Fin m) :
    x ∈ (d.stateFinset : Finset (Fin n → Fin m)) ↔ d.eval x = true := by
  simp only [stateFinset, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Coercion of `stateFinset` to `Set` is `stateSet`. -/
@[simp]
theorem coe_stateFinset {m n : ℕ} (d : DecisionDiagram m) :
    ((d.stateFinset : Finset (Fin n → Fin m)) : Set (Fin n → Fin m)) = d.stateSet := by
  ext x
  simp

/-- The empty diagram `leaf false` represents `∅`. -/
@[simp]
theorem stateSet_leaf_false {m n : ℕ} :
    ((DecisionDiagram.leaf false : DecisionDiagram m).stateSet : Set (Fin n → Fin m)) = ∅ := by
  ext x
  simp

/-- The universal diagram `leaf true` represents `Set.univ`. -/
@[simp]
theorem stateSet_leaf_true {m n : ℕ} :
    ((DecisionDiagram.leaf true : DecisionDiagram m).stateSet : Set (Fin n → Fin m)) =
      Set.univ := by
  ext x
  simp

/-- The transition relation on `Fin n → Fin m` encoded by a `2 * n`-variable decision diagram
under interleaved variable ordering (`main.tex:588-589`). -/
def toRel {m n : ℕ} (R : DecisionDiagram m) (x y : Fin n → Fin m) : Prop :=
  R.eval (interleave x y) = true

/-- Membership in `toRel` unfolds to evaluation on `interleave x y`. -/
@[simp]
theorem toRel_iff {m n : ℕ} (R : DecisionDiagram m) (x y : Fin n → Fin m) :
    R.toRel x y ↔ R.eval (interleave x y) = true :=
  Iff.rfl

/-- The cofactor `d[a]` conditioning a diagram at variable level `k` to value `a : Fin m`
(Eq. 2, `main.tex:370-379`). If variable `k` is skipped in `d`, `d` is returned unchanged. -/
def cofactor {m : ℕ} (k : ℕ) (a : Fin m) : DecisionDiagram m → DecisionDiagram m
  | .leaf b => .leaf b
  | .branch v ch => if v = k then ch a else .branch v ch

/-- Cofactoring a leaf returns the same leaf. -/
@[simp]
theorem cofactor_leaf {m : ℕ} (k : ℕ) (a : Fin m) (b : Bool) :
    cofactor k a (DecisionDiagram.leaf b) = .leaf b := by
  rfl

/-- Cofactoring a branch labeled by `k` selects child `a`. -/
@[simp]
theorem cofactor_branch_eq {m : ℕ} (k : ℕ) (a : Fin m) (ch : Fin m → DecisionDiagram m) :
    cofactor k a (.branch k ch) = ch a := by
  simp only [cofactor, ↓reduceIte]

/-- Cofactoring a branch labeled by `v ≠ k` leaves the branch unchanged. -/
@[simp]
theorem cofactor_branch_ne {m : ℕ} {v k : ℕ} (h : v ≠ k) (a : Fin m)
    (ch : Fin m → DecisionDiagram m) :
    cofactor k a (.branch v ch) = .branch v ch := by
  simp only [cofactor, h, ↓reduceIte]

/-- Extracts the transition relation block `R[i][j]` for source value `i` at variable `2 * k`
and target value `j` at variable `2 * k + 1` (Sec. 3.1 & 3.3, `main.tex:715, 869-876`). -/
def relCofactor {m : ℕ} (k : ℕ) (i j : Fin m) (R : DecisionDiagram m) : DecisionDiagram m :=
  cofactor (2 * k + 1) j (cofactor (2 * k) i R)

/-- Block cofactor of a leaf is the same leaf. -/
@[simp]
theorem relCofactor_leaf {m : ℕ} (k : ℕ) (i j : Fin m) (b : Bool) :
    relCofactor k i j (DecisionDiagram.leaf b) = .leaf b := by
  rfl

/-! ### Ordering and reduction invariants -/

/-- A decision diagram is `Ordered n k` if all variable labels lie in `[k, n)` and strictly
increase along every path from root to leaf (`main.tex:321-323`). -/
def Ordered {m : ℕ} (n : ℕ) : ℕ → DecisionDiagram m → Prop
  | _, .leaf _ => True
  | k, .branch v ch => k ≤ v ∧ v < n ∧ ∀ a, Ordered n (v + 1) (ch a)

/-- Leaf nodes are ordered at every level. -/
@[simp]
theorem ordered_leaf {m : ℕ} (n k : ℕ) (b : Bool) :
    (DecisionDiagram.leaf b : DecisionDiagram m).Ordered n k :=
  trivial

/-- Characterization of `Ordered` on a branch node. -/
theorem ordered_branch_iff {m : ℕ} (n k v : ℕ) (ch : Fin m → DecisionDiagram m) :
    (DecisionDiagram.branch v ch).Ordered n k ↔
      k ≤ v ∧ v < n ∧ ∀ a, (ch a).Ordered n (v + 1) :=
  Iff.rfl

/-- An ordered diagram at level `k'` is also ordered at any earlier level `k ≤ k'`. -/
theorem Ordered.mono_level {m : ℕ} {n k k' : ℕ} {d : DecisionDiagram m}
    (hd : d.Ordered n k') (hk : k ≤ k') : d.Ordered n k := by
  cases d with
  | leaf _ => trivial
  | branch v ch => exact ⟨le_trans hk hd.1, hd.2.1, hd.2.2⟩

/-- Evaluation of an `Ordered n k` diagram depends only on coordinates `t ≥ k`. -/
theorem eval_congr_of_ordered {m n : ℕ} :
    ∀ {k : ℕ} {d : DecisionDiagram m}, d.Ordered n k →
      ∀ {x y : Fin n → Fin m}, (∀ t : Fin n, k ≤ t.val → x t = y t) →
        d.eval x = d.eval y
  | _, .leaf _, _, _, _, _ => rfl
  | k, .branch v ch, hd, x, y, hxy => by
    rcases hd with ⟨hkv, hv, hch⟩
    rw [eval_branch v ch x hv, eval_branch v ch y hv]
    have hxv : x ⟨v, hv⟩ = y ⟨v, hv⟩ := hxy ⟨v, hv⟩ hkv
    rw [hxv]
    exact eval_congr_of_ordered (hch (y ⟨v, hv⟩)) (fun t ht => hxy t (by omega))

/-- Cofactoring an `Ordered n k` diagram at level `k` yields an `Ordered n (k + 1)` diagram. -/
theorem Ordered.cofactor {m n k : ℕ} {d : DecisionDiagram m}
    (hd : d.Ordered n k) (a : Fin m) : (d.cofactor k a).Ordered n (k + 1) := by
  cases d with
  | leaf _ => trivial
  | branch v ch =>
    rcases hd with ⟨hkv, hv, hch⟩
    by_cases h : v = k
    · subst h
      simpa only [cofactor_branch_eq] using hch a
    · rw [cofactor_branch_ne h]
      exact ⟨by omega, hv, hch⟩

/-- Block cofactoring an `Ordered (2 * n) (2 * k)` relation diagram yields an
`Ordered (2 * n) (2 * (k + 1))` diagram. -/
theorem Ordered.relCofactor {m n k : ℕ} {R : DecisionDiagram m}
    (hR : R.Ordered (2 * n) (2 * k)) (i j : Fin m) :
    (R.relCofactor k i j).Ordered (2 * n) (2 * (k + 1)) := by
  have h1 : (R.cofactor (2 * k) i).Ordered (2 * n) (2 * k + 1) := hR.cofactor i
  have h2 : ((R.cofactor (2 * k) i).cofactor (2 * k + 1) j).Ordered (2 * n) (2 * k + 2) :=
    h1.cofactor j
  exact h2.mono_level (by omega)

/-- Conditioned subfunction identity (Eq. 2, `main.tex:370-379`): evaluating `d.cofactor k a` at
`x` equals evaluating `d` with coordinate `k` set to `a`. -/
theorem eval_cofactor {m n k : ℕ} {d : DecisionDiagram m}
    (hd : d.Ordered n k) (hk : k < n) (a : Fin m) (x : Fin n → Fin m) :
    (d.cofactor k a).eval x = d.eval (Function.update x ⟨k, hk⟩ a) := by
  cases d with
  | leaf b => rfl
  | branch v ch =>
    rcases hd with ⟨hkv, hv, hch⟩
    by_cases h : v = k
    · subst h
      rw [cofactor_branch_eq, eval_branch v ch (Function.update x ⟨v, hk⟩ a) hk]
      rw [Function.update_self]
      exact eval_congr_of_ordered (hch a) fun t ht => by
        have hne : t ≠ ⟨v, hk⟩ := fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        rw [Function.update_of_ne hne]
    · rw [cofactor_branch_ne h]
      have hd' : (DecisionDiagram.branch v ch).Ordered n (k + 1) :=
        ⟨by omega, hv, hch⟩
      exact eval_congr_of_ordered hd' fun t ht => by
        have hne : t ≠ ⟨k, hk⟩ := fun heq => by
          have := congrArg Fin.val heq
          dsimp only at this
          omega
        rw [Function.update_of_ne hne]

/-- Evaluating a block relation cofactor `R[i][j]` on `(x, y)` equals evaluating `R` with source
coordinate `k` set to `i` and target coordinate `k` set to `j`. -/
theorem eval_relCofactor {m n k : ℕ} {R : DecisionDiagram m}
    (hR : R.Ordered (2 * n) (2 * k)) (hk : k < n) (i j : Fin m) (x y : Fin n → Fin m) :
    (R.relCofactor k i j).eval (interleave x y) =
      R.eval (interleave (Function.update x ⟨k, hk⟩ i) (Function.update y ⟨k, hk⟩ j)) := by
  have hk0 : 2 * k < 2 * n := by omega
  have hk1 : 2 * k + 1 < 2 * n := by omega
  have h1 : (R.cofactor (2 * k) i).Ordered (2 * n) (2 * k + 1) := hR.cofactor i
  rw [relCofactor, eval_cofactor h1 hk1 j (interleave x y)]
  rw [update_interleave_odd x y ⟨k, hk⟩ j]
  rw [eval_cofactor hR hk0 i (interleave x (Function.update y ⟨k, hk⟩ j))]
  rw [update_interleave_even x (Function.update y ⟨k, hk⟩ j) ⟨k, hk⟩ i]

/-- A decision diagram is Bryant-reduced (`IsReduced`) if no branch node is redundant, i.e.,
every branch node has at least two distinct children (`main.tex:385-390`). For `m = 2`, this is
exact ROBDD reduction (`ch 0 ≠ ch 1`). -/
def IsReduced {m : ℕ} : DecisionDiagram m → Prop
  | .leaf _ => True
  | .branch _ ch => (∃ a b : Fin m, ch a ≠ ch b) ∧ ∀ a, IsReduced (ch a)

/-- Leaf nodes are reduced. -/
@[simp]
theorem isReduced_leaf {m : ℕ} (b : Bool) :
    (DecisionDiagram.leaf b : DecisionDiagram m).IsReduced :=
  trivial

/-- Characterization of `IsReduced` on a branch node. -/
theorem isReduced_branch_iff {m : ℕ} (v : ℕ) (ch : Fin m → DecisionDiagram m) :
    (DecisionDiagram.branch v ch).IsReduced ↔
      (∃ a b : Fin m, ch a ≠ ch b) ∧ ∀ a, (ch a).IsReduced :=
  Iff.rfl

/-- Cofactoring preserves Bryant reduction. -/
theorem IsReduced.cofactor {m : ℕ} {d : DecisionDiagram m}
    (hd : d.IsReduced) (k : ℕ) (a : Fin m) : (d.cofactor k a).IsReduced := by
  cases d with
  | leaf _ => trivial
  | branch v ch =>
    by_cases h : v = k
    · subst h
      simpa only [cofactor_branch_eq] using hd.2 a
    · rw [cofactor_branch_ne h]
      exact hd

/-- Block cofactoring preserves Bryant reduction. -/
theorem IsReduced.relCofactor {m : ℕ} {R : DecisionDiagram m}
    (hR : R.IsReduced) (k : ℕ) (i j : Fin m) : (R.relCofactor k i j).IsReduced :=
  (hR.cofactor (2 * k) i).cofactor (2 * k + 1) j

/-- A decision diagram is constant-reduced quasi-ordered (`IsQuasiReduced n k`) if:
- terminal leaves `0` and `1` may occur at any level `≤ n` (supporting all 4 terminal base cases
  of `ReachMdd`, `main.tex:1284-1294`),
- every non-terminal node at level `k` has `var = k < n` (no skipped variables on non-constant
  subfunctions, `main.tex:478-481`), and
- no non-terminal node has all children equal to `leaf false` or all equal to `leaf true`. -/
def IsQuasiReduced {m : ℕ} (n : ℕ) : ℕ → DecisionDiagram m → Prop
  | _, .leaf _ => True
  | k, .branch v ch =>
    v = k ∧ k < n ∧ (∃ a, ch a ≠ .leaf false) ∧ (∃ a, ch a ≠ .leaf true) ∧
      ∀ a, IsQuasiReduced n (k + 1) (ch a)

/-- Leaf nodes are quasi-reduced at every level. -/
@[simp]
theorem isQuasiReduced_leaf {m : ℕ} (n k : ℕ) (b : Bool) :
    (DecisionDiagram.leaf b : DecisionDiagram m).IsQuasiReduced n k :=
  trivial

/-- Characterization of `IsQuasiReduced` on a branch node. -/
theorem isQuasiReduced_branch_iff {m : ℕ} (n k v : ℕ) (ch : Fin m → DecisionDiagram m) :
    (DecisionDiagram.branch v ch).IsQuasiReduced n k ↔
      v = k ∧ k < n ∧ (∃ a, ch a ≠ .leaf false) ∧ (∃ a, ch a ≠ .leaf true) ∧
        ∀ a, (ch a).IsQuasiReduced n (k + 1) :=
  Iff.rfl

/-- Every `IsQuasiReduced n k` diagram is `Ordered n k`. -/
theorem IsQuasiReduced.ordered {m n : ℕ} :
    ∀ {k : ℕ} {d : DecisionDiagram m}, d.IsQuasiReduced n k → d.Ordered n k
  | _, .leaf _, _ => trivial
  | _, .branch _ _, hd => by
    rcases hd with ⟨rfl, hk, _, _, hch⟩
    exact ⟨le_rfl, hk, fun a => (hch a).ordered⟩

/-- Cofactoring preserves `IsQuasiReduced`. -/
theorem IsQuasiReduced.cofactor {m n k : ℕ} {d : DecisionDiagram m}
    (hd : d.IsQuasiReduced n k) (a : Fin m) : (d.cofactor k a).IsQuasiReduced n (k + 1) := by
  cases d with
  | leaf _ => trivial
  | branch v ch =>
    rcases hd with ⟨rfl, _, _, _, hch⟩
    simpa only [cofactor_branch_eq] using hch a

/-- Block cofactoring preserves `IsQuasiReduced`. -/
theorem IsQuasiReduced.relCofactor {m n k : ℕ} {R : DecisionDiagram m}
    (hR : R.IsQuasiReduced (2 * n) (2 * k)) (i j : Fin m) :
    (R.relCofactor k i j).IsQuasiReduced (2 * n) (2 * (k + 1)) := by
  rw [DecisionDiagram.relCofactor]
  have h1 : (R.cofactor (2 * k) i).IsQuasiReduced (2 * n) (2 * k + 1) := hR.cofactor i
  have h2 : ((R.cofactor (2 * k) i).cofactor (2 * k + 1) j).IsQuasiReduced (2 * n) (2 * k + 2) :=
    h1.cofactor j
  simpa only [Nat.mul_add, Nat.mul_one] using h2

/-- A decision diagram is strictly quasi-reduced (`IsStrictQuasi n k`) if no variable is skipped
on any path from level `k` to level `n`, so leaves occur strictly at level `n`
(`main.tex:399-405, 478-480`). -/
def IsStrictQuasi {m : ℕ} (n : ℕ) : ℕ → DecisionDiagram m → Prop
  | k, .leaf _ => k = n
  | k, .branch v ch => v = k ∧ k < n ∧ ∀ a, IsStrictQuasi n (k + 1) (ch a)

/-- Every `IsStrictQuasi n k` diagram is `Ordered n k`. -/
theorem IsStrictQuasi.ordered {m n : ℕ} :
    ∀ {k : ℕ} {d : DecisionDiagram m}, d.IsStrictQuasi n k → d.Ordered n k
  | _, .leaf _, _ => trivial
  | _, .branch _ _, hd => by
    rcases hd with ⟨rfl, hk, hch⟩
    exact ⟨le_rfl, hk, fun a => (hch a).ordered⟩

/-- Cofactoring a strict quasi-reduced diagram at level `k < n` yields a strict quasi-reduced
diagram at level `k + 1`. -/
theorem IsStrictQuasi.cofactor {m n k : ℕ} {d : DecisionDiagram m}
    (hd : d.IsStrictQuasi n k) (hk : k < n) (a : Fin m) :
    (d.cofactor k a).IsStrictQuasi n (k + 1) := by
  cases d with
  | leaf _ =>
    have hkn : k = n := hd
    omega
  | branch v ch =>
    rcases hd with ⟨rfl, _, hch⟩
    simpa only [cofactor_branch_eq] using hch a

/-! ### Canonicity theorems (Sections 2.1–2.2) -/

/-- Helper: updating coordinate `v` does not change evaluation of an `Ordered n (v + 1)`
diagram. -/
private theorem eval_update_of_ordered_succ {m n v : ℕ} {d : DecisionDiagram m}
    (hd : d.Ordered n (v + 1)) (hv : v < n) (a : Fin m) (x : Fin n → Fin m) :
    d.eval (Function.update x ⟨v, hv⟩ a) = d.eval x :=
  eval_congr_of_ordered hd fun t ht => by
    have hne : t ≠ ⟨v, hv⟩ := fun heq => by
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    exact Function.update_of_ne hne a x

/-- Auxiliary lemma: if an ordered reduced diagram evaluates constantly to `b`, it is `leaf b`. -/
private theorem isReduced_eq_leaf_of_eval_const {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} {d : DecisionDiagram m},
      d.Ordered n k → d.IsReduced → ∀ (b : Bool),
        (∀ x : Fin n → Fin m, d.eval x = b) → d = .leaf b
  | _, .leaf b', _, _, b, heval => by
    have h := heval (fun _ => 0)
    simp only [eval_leaf] at h
    rw [h]
  | k, .branch v ch, hord, hred, b, heval => by
    exfalso
    rcases hred with ⟨⟨a₁, a₂, hne⟩, hchred⟩
    have hv : v < n := hord.2.1
    have hconst : ∀ a : Fin m, ch a = .leaf b := fun a =>
      isReduced_eq_leaf_of_eval_const (hord.2.2 a) (hchred a) b fun x => by
        have hx := heval (Function.update x ⟨v, hv⟩ a)
        rw [eval_branch v ch _ hv, Function.update_self,
          eval_update_of_ordered_succ (hord.2.2 a) hv a x] at hx
        exact hx
    exact hne (by rw [hconst a₁, hconst a₂])

/-- **Bryant Canonicity Theorem** (`main.tex:390-393`): any two ordered reduced decision diagrams
representing the same function `(Fin n → Fin m) → Bool` are structurally identical. -/
theorem IsReduced.eq_of_eval_eq {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} {d₁ d₂ : DecisionDiagram m},
      d₁.Ordered n k → d₁.IsReduced → d₂.Ordered n k → d₂.IsReduced →
        (∀ x : Fin n → Fin m, d₁.eval x = d₂.eval x) → d₁ = d₂
  | _, .leaf b₁, d₂, _, _, ho₂, hr₂, heq =>
    (isReduced_eq_leaf_of_eval_const ho₂ hr₂ b₁ fun x => (heq x).symm).symm
  | _, d₁, .leaf b₂, ho₁, hr₁, _, _, heq =>
    isReduced_eq_leaf_of_eval_const ho₁ hr₁ b₂ heq
  | k, .branch v₁ ch₁, .branch v₂ ch₂, ho₁, hr₁, ho₂, hr₂, heq => by
    rcases ho₁ with ⟨hkv₁, hv₁, hcho₁⟩
    rcases ho₂ with ⟨hkv₂, hv₂, hcho₂⟩
    rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · exfalso
      rcases hr₁ with ⟨⟨a₁, a₂, hne⟩, hch₁⟩
      have ho₂' : (DecisionDiagram.branch v₂ ch₂).Ordered n (v₁ + 1) :=
        ⟨by omega, hv₂, hcho₂⟩
      have hsame : ch₁ a₁ = ch₁ a₂ := by
        apply IsReduced.eq_of_eval_eq (k := v₁ + 1)
          (hcho₁ a₁) (hch₁ a₁) (hcho₁ a₂) (hch₁ a₂)
        intro x
        have h1 := heq (Function.update x ⟨v₁, hv₁⟩ a₁)
        have h2 := heq (Function.update x ⟨v₁, hv₁⟩ a₂)
        rw [eval_branch v₁ ch₁ _ hv₁, Function.update_self,
          eval_update_of_ordered_succ (hcho₁ a₁) hv₁ a₁ x,
          eval_update_of_ordered_succ ho₂' hv₁ a₁ x] at h1
        rw [eval_branch v₁ ch₁ _ hv₁, Function.update_self,
          eval_update_of_ordered_succ (hcho₁ a₂) hv₁ a₂ x,
          eval_update_of_ordered_succ ho₂' hv₁ a₂ x] at h2
        rw [h1, ← h2]
      exact hne hsame
    · congr 1
      funext a
      apply IsReduced.eq_of_eval_eq (k := v₁ + 1)
        (hcho₁ a) (hr₁.2 a) (hcho₂ a) (hr₂.2 a)
      intro x
      have hx := heq (Function.update x ⟨v₁, hv₁⟩ a)
      rw [eval_branch v₁ ch₁ _ hv₁, eval_branch v₁ ch₂ _ hv₁, Function.update_self,
        eval_update_of_ordered_succ (hcho₁ a) hv₁ a x,
        eval_update_of_ordered_succ (hcho₂ a) hv₁ a x] at hx
      exact hx
    · exfalso
      rcases hr₂ with ⟨⟨a₁, a₂, hne⟩, hch₂⟩
      have ho₁' : (DecisionDiagram.branch v₁ ch₁).Ordered n (v₂ + 1) :=
        ⟨by omega, hv₁, hcho₁⟩
      have hsame : ch₂ a₁ = ch₂ a₂ := by
        apply IsReduced.eq_of_eval_eq (k := v₂ + 1)
          (hcho₂ a₁) (hch₂ a₁) (hcho₂ a₂) (hch₂ a₂)
        intro x
        have h1 := (heq (Function.update x ⟨v₂, hv₂⟩ a₁)).symm
        have h2 := (heq (Function.update x ⟨v₂, hv₂⟩ a₂)).symm
        rw [eval_branch v₂ ch₂ _ hv₂, Function.update_self,
          eval_update_of_ordered_succ (hcho₂ a₁) hv₂ a₁ x,
          eval_update_of_ordered_succ ho₁' hv₂ a₁ x] at h1
        rw [eval_branch v₂ ch₂ _ hv₂, Function.update_self,
          eval_update_of_ordered_succ (hcho₂ a₂) hv₂ a₂ x,
          eval_update_of_ordered_succ ho₁' hv₂ a₂ x] at h2
        rw [h1, ← h2]
      exact hne hsame
termination_by k => n - k

/-- Auxiliary lemma: if a constant-reduced quasi-MDD evaluates constantly to `b`, it is
`leaf b`. -/
private theorem isQuasiReduced_eq_leaf_of_eval_const {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} {d : DecisionDiagram m},
      d.IsQuasiReduced n k → ∀ (b : Bool),
        (∀ x : Fin n → Fin m, d.eval x = b) → d = .leaf b
  | _, .leaf b', _, b, heval => by
    have h := heval (fun _ => 0)
    simp only [eval_leaf] at h
    rw [h]
  | k, .branch v ch, hq, b, heval => by
    exfalso
    rcases hq with ⟨rfl, hk, hneF, hneT, hch⟩
    have hconst : ∀ a : Fin m, ch a = .leaf b := fun a =>
      isQuasiReduced_eq_leaf_of_eval_const (hch a) b fun x => by
        have hx := heval (Function.update x ⟨v, hk⟩ a)
        rw [eval_branch v ch _ hk, Function.update_self,
          eval_update_of_ordered_succ (hch a).ordered hk a x] at hx
        exact hx
    cases b with
    | false =>
      obtain ⟨a, ha⟩ := hneF
      exact ha (hconst a)
    | true =>
      obtain ⟨a, ha⟩ := hneT
      exact ha (hconst a)

/-- **Canonicity of constant-reduced quasi-MDDs** (`main.tex:478-482`): any two
`IsQuasiReduced n k` diagrams with identical evaluation are structurally identical. -/
theorem IsQuasiReduced.eq_of_eval_eq {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} {d₁ d₂ : DecisionDiagram m},
      d₁.IsQuasiReduced n k → d₂.IsQuasiReduced n k →
        (∀ x : Fin n → Fin m, d₁.eval x = d₂.eval x) → d₁ = d₂
  | _, .leaf b₁, d₂, _, hq₂, heq =>
    (isQuasiReduced_eq_leaf_of_eval_const hq₂ b₁ fun x => (heq x).symm).symm
  | _, d₁, .leaf b₂, hq₁, _, heq =>
    isQuasiReduced_eq_leaf_of_eval_const hq₁ b₂ heq
  | k, .branch v₁ ch₁, .branch v₂ ch₂, hq₁, hq₂, heq => by
    rcases hq₁ with ⟨hv₁, hk, _, _, hch₁⟩
    rcases hq₂ with ⟨hv₂, _, _, _, hch₂⟩
    subst hv₁
    subst hv₂
    congr 1
    funext a
    apply IsQuasiReduced.eq_of_eval_eq (hch₁ a) (hch₂ a)
    intro x
    have hx := heq (Function.update x ⟨v₂, hk⟩ a)
    rw [eval_branch v₂ ch₁ _ hk, eval_branch v₂ ch₂ _ hk, Function.update_self,
      eval_update_of_ordered_succ (hch₁ a).ordered hk a x,
      eval_update_of_ordered_succ (hch₂ a).ordered hk a x] at hx
    exact hx

/-- **Canonicity of strict quasi-ROBDDs / quasi-MDDs** (`main.tex:399-405, 478-482`): any two
`IsStrictQuasi n k` diagrams representing the same Boolean function are identical. -/
theorem IsStrictQuasi.eq_of_eval_eq {m n : ℕ} [NeZero m] :
    ∀ {k : ℕ} {d₁ d₂ : DecisionDiagram m},
      d₁.IsStrictQuasi n k → d₂.IsStrictQuasi n k →
        (∀ x : Fin n → Fin m, d₁.eval x = d₂.eval x) → d₁ = d₂
  | _, .leaf b₁, .leaf b₂, _, _, heq => by
    have h := heq (fun _ => 0)
    simp only [eval_leaf] at h
    rw [h]
  | k, .leaf _, .branch _ _, hq₁, hq₂, _ => by
    have hkn : k = n := hq₁
    rcases hq₂ with ⟨_, hk, _⟩
    omega
  | k, .branch _ _, .leaf _, hq₁, hq₂, _ => by
    have hkn : k = n := hq₂
    rcases hq₁ with ⟨_, hk, _⟩
    omega
  | k, .branch v₁ ch₁, .branch v₂ ch₂, hq₁, hq₂, heq => by
    rcases hq₁ with ⟨hv₁, hk, hch₁⟩
    rcases hq₂ with ⟨hv₂, _, hch₂⟩
    subst hv₁
    subst hv₂
    congr 1
    funext a
    apply IsStrictQuasi.eq_of_eval_eq (hch₁ a) (hch₂ a)
    intro x
    have hx := heq (Function.update x ⟨v₂, hk⟩ a)
    rw [eval_branch v₂ ch₁ _ hk, eval_branch v₂ ch₂ _ hk, Function.update_self,
      eval_update_of_ordered_succ (hch₁ a).ordered hk a x,
      eval_update_of_ordered_succ (hch₂ a).ordered hk a x] at hx
    exact hx

/-- For a reduced ordered diagram with `m > 0`, `d = leaf false` iff `d` evaluates to `false`
everywhere (zero-reducedness, ensuring soundness of the `R = 1 ∧ S ≠ 0` base case). -/
theorem IsReduced.eq_leaf_false_iff {m n k : ℕ} [NeZero m] {d : DecisionDiagram m}
    (ho : d.Ordered n k) (hr : d.IsReduced) :
    d = .leaf false ↔ ∀ x : Fin n → Fin m, d.eval x = false :=
  ⟨fun h x => by rw [h, eval_leaf], isReduced_eq_leaf_of_eval_const ho hr false⟩

/-- For a constant-reduced quasi-MDD with `m > 0`, `d = leaf false` iff `d` evaluates to `false`
everywhere (zero-reducedness, ensuring soundness of the `R = 1 ∧ S ≠ 0` base case). -/
theorem IsQuasiReduced.eq_leaf_false_iff {m n k : ℕ} [NeZero m] {d : DecisionDiagram m}
    (hq : d.IsQuasiReduced n k) :
    d = .leaf false ↔ ∀ x : Fin n → Fin m, d.eval x = false :=
  ⟨fun h x => by rw [h, eval_leaf], isQuasiReduced_eq_leaf_of_eval_const hq false⟩

/-- For a reduced ordered diagram with `m > 0`, `d ≠ leaf false` iff `d.stateSet` is nonempty. -/
theorem IsReduced.ne_leaf_false_iff_nonempty {m n k : ℕ} [NeZero m] {d : DecisionDiagram m}
    (ho : d.Ordered n k) (hr : d.IsReduced) :
    d ≠ .leaf false ↔ (d.stateSet : Set (Fin n → Fin m)).Nonempty := by
  rw [ne_eq, hr.eq_leaf_false_iff ho]
  simp only [Set.Nonempty, mem_stateSet, not_forall, Bool.not_eq_false]

/-- For a constant-reduced quasi-MDD with `m > 0`, `d ≠ leaf false` iff `d.stateSet` is
nonempty. -/
theorem IsQuasiReduced.ne_leaf_false_iff_nonempty {m n k : ℕ} [NeZero m] {d : DecisionDiagram m}
    (hq : d.IsQuasiReduced n k) :
    d ≠ .leaf false ↔ (d.stateSet : Set (Fin n → Fin m)).Nonempty := by
  rw [ne_eq, hq.eq_leaf_false_iff]
  simp only [Set.Nonempty, mem_stateSet, not_forall, Bool.not_eq_false]

/-! ### Canonical bundled decision diagram carriers -/

/-- A reduced ordered multi-valued decision diagram (ROMDD) over `n` variables rooted at or below
level `k`. Setting `k = 0` gives `ROMDD m n` and setting `m = 2, k = 0` gives `ROBDD n`. -/
@[ext]
structure ROMDDAt (m n k : ℕ) where
  /-- The underlying decision diagram. -/
  toDiagram : DecisionDiagram m
  /-- Orderedness invariant at level `k`. -/
  ordered : toDiagram.Ordered n k
  /-- Bryant reduction invariant (no redundant nodes). -/
  reduced : toDiagram.IsReduced

/-- A reduced ordered multi-valued decision diagram over `n` variables. -/
abbrev ROMDD (m n : ℕ) := ROMDDAt m n 0

/-- A reduced ordered binary decision diagram (ROBDD) over `n` Boolean variables
(`main.tex:390`). -/
abbrev ROBDD (n : ℕ) := ROMDD 2 n

instance instDecidableEqROMDDAt {m n k : ℕ} : DecidableEq (ROMDDAt m n k) := fun a b =>
  if h : a.toDiagram = b.toDiagram then
    isTrue (ROMDDAt.ext h)
  else
    isFalse (fun heq => h (congrArg ROMDDAt.toDiagram heq))

/-- Constant leaf `ROMDDAt`. -/
def ROMDDAt.leaf {m n k : ℕ} (b : Bool) : ROMDDAt m n k :=
  ⟨.leaf b, ordered_leaf n k b, isReduced_leaf b⟩

/-- Evaluates a `ROMDDAt` on a state vector. -/
def ROMDDAt.eval {m n k : ℕ} (d : ROMDDAt m n k) (x : Fin n → Fin m) : Bool :=
  d.toDiagram.eval x

/-- Semantic link between `ROMDDAt.eval` and underlying `DecisionDiagram.eval`. -/
theorem ROMDDAt.eval_eq_toDiagram_eval {m n k : ℕ} (d : ROMDDAt m n k) (x : Fin n → Fin m) :
    d.eval x = d.toDiagram.eval x := by
  rfl

/-- The set of states represented by a `ROMDDAt`. -/
def ROMDDAt.stateSet {m n k : ℕ} (d : ROMDDAt m n k) : Set (Fin n → Fin m) :=
  d.toDiagram.stateSet

/-- The finite set of states represented by a `ROMDDAt`. -/
def ROMDDAt.stateFinset {m n k : ℕ} (d : ROMDDAt m n k) : Finset (Fin n → Fin m) :=
  d.toDiagram.stateFinset

/-- The transition relation encoded by a `2 * n`-variable `ROMDDAt`. -/
def ROMDDAt.toRel {m n k : ℕ} (R : ROMDDAt m (2 * n) k) (x y : Fin n → Fin m) : Prop :=
  R.toDiagram.toRel x y

/-- Cofactor of a `ROMDDAt` at level `k`. -/
def ROMDDAt.cofactor {m n k : ℕ} (d : ROMDDAt m n k) (a : Fin m) : ROMDDAt m n (k + 1) :=
  ⟨d.toDiagram.cofactor k a, d.ordered.cofactor a, d.reduced.cofactor k a⟩

/-- Block cofactor `R[i][j]` of a `2 * n`-variable `ROMDDAt` at level `2 * k`. -/
def ROMDDAt.relCofactor {m n k : ℕ} (R : ROMDDAt m (2 * n) (2 * k)) (i j : Fin m) :
    ROMDDAt m (2 * n) (2 * (k + 1)) :=
  ⟨R.toDiagram.relCofactor k i j, R.ordered.relCofactor i j, R.reduced.relCofactor k i j⟩

/-- Evaluation of `ROMDDAt.leaf`. -/
@[simp]
theorem ROMDDAt.eval_leaf {m n k : ℕ} (b : Bool) (x : Fin n → Fin m) :
    (ROMDDAt.leaf b : ROMDDAt m n k).eval x = b := by
  rfl

/-- State set of `ROMDDAt.leaf false` is `∅`. -/
@[simp]
theorem ROMDDAt.stateSet_leaf_false {m n k : ℕ} :
    (ROMDDAt.leaf false : ROMDDAt m n k).stateSet = ∅ :=
  DecisionDiagram.stateSet_leaf_false

/-- State set of `ROMDDAt.leaf true` is `Set.univ`. -/
@[simp]
theorem ROMDDAt.stateSet_leaf_true {m n k : ℕ} :
    (ROMDDAt.leaf true : ROMDDAt m n k).stateSet = Set.univ :=
  DecisionDiagram.stateSet_leaf_true

/-- Canonicity of `ROMDDAt`: equality of evaluation implies equality of `ROMDDAt`s. -/
theorem ROMDDAt.eq_of_eval_eq {m n k : ℕ} [NeZero m] {d₁ d₂ : ROMDDAt m n k}
    (h : ∀ x : Fin n → Fin m, d₁.eval x = d₂.eval x) : d₁ = d₂ :=
  ROMDDAt.ext (IsReduced.eq_of_eval_eq d₁.ordered d₁.reduced d₂.ordered d₂.reduced h)

/-- Canonicity of `ROMDDAt` via `stateFinset`. -/
theorem ROMDDAt.eq_of_stateFinset_eq {m n k : ℕ} [NeZero m] {d₁ d₂ : ROMDDAt m n k}
    (h : d₁.stateFinset = d₂.stateFinset) : d₁ = d₂ := by
  apply ROMDDAt.eq_of_eval_eq
  intro x
  have hx := Finset.ext_iff.mp h x
  simp only [ROMDDAt.stateFinset, DecisionDiagram.mem_stateFinset] at hx
  cases h₁ : d₁.eval x <;> cases h₂ : d₂.eval x <;> simp_all [ROMDDAt.eval]

/-- Membership in `ROMDDAt.stateSet`. -/
@[simp]
theorem ROMDDAt.mem_stateSet {m n k : ℕ} (d : ROMDDAt m n k) (x : Fin n → Fin m) :
    x ∈ d.stateSet ↔ d.eval x = true :=
  Iff.rfl

/-- Membership in `ROMDDAt.stateFinset`. -/
@[simp]
theorem ROMDDAt.mem_stateFinset {m n k : ℕ} (d : ROMDDAt m n k) (x : Fin n → Fin m) :
    x ∈ d.stateFinset ↔ d.eval x = true :=
  DecisionDiagram.mem_stateFinset d.toDiagram x

/-- Coercion of `ROMDDAt.stateFinset` to `Set` is `ROMDDAt.stateSet`. -/
@[simp]
theorem ROMDDAt.coe_stateFinset {m n k : ℕ} (d : ROMDDAt m n k) :
    (d.stateFinset : Set (Fin n → Fin m)) = d.stateSet :=
  DecisionDiagram.coe_stateFinset d.toDiagram

/-- Membership in `ROMDDAt.toRel`. -/
@[simp]
theorem ROMDDAt.toRel_iff {m n k : ℕ} (R : ROMDDAt m (2 * n) k) (x y : Fin n → Fin m) :
    R.toRel x y ↔ R.eval (interleave x y) = true :=
  Iff.rfl

/-- `ROMDDAt.toRel` for `leaf false` is always `False`. -/
theorem ROMDDAt.toRel_leaf_false {m n k : ℕ} (x y : Fin n → Fin m) :
    (ROMDDAt.leaf false : ROMDDAt m (2 * n) k).toRel x y ↔ False := by
  simp [ROMDDAt.toRel, ROMDDAt.leaf]

/-- `ROMDDAt.toRel` for `leaf true` is always `True`. -/
theorem ROMDDAt.toRel_leaf_true {m n k : ℕ} (x y : Fin n → Fin m) :
    (ROMDDAt.leaf true : ROMDDAt m (2 * n) k).toRel x y ↔ True := by
  simp [ROMDDAt.toRel, ROMDDAt.leaf]

/-- Evaluation of a `ROMDDAt m n k` depends only on coordinates `t ≥ k`. -/
theorem ROMDDAt.eval_congr_of_level {m n k : ℕ} (d : ROMDDAt m n k)
    {x y : Fin n → Fin m} (hxy : ∀ t : Fin n, k ≤ t.val → x t = y t) :
    d.eval x = d.eval y :=
  DecisionDiagram.eval_congr_of_ordered d.ordered hxy

/-- Underlying diagram of `ROMDDAt.leaf`. -/
@[simp]
theorem ROMDDAt.toDiagram_leaf {m n k : ℕ} (b : Bool) :
    (ROMDDAt.leaf b : ROMDDAt m n k).toDiagram = .leaf b := by
  rfl

/-- Cofactor of `ROMDDAt.leaf`. -/
@[simp]
theorem ROMDDAt.cofactor_leaf {m n k : ℕ} (b : Bool) (a : Fin m) :
    (ROMDDAt.leaf b : ROMDDAt m n k).cofactor a = ROMDDAt.leaf b := by
  ext
  simp [ROMDDAt.cofactor, ROMDDAt.leaf]

/-- Relation block cofactor of `ROMDDAt.leaf`. -/
@[simp]
theorem ROMDDAt.relCofactor_leaf {m n k : ℕ} (b : Bool) (i j : Fin m) :
    (ROMDDAt.leaf b : ROMDDAt m (2 * n) (2 * k)).relCofactor i j = ROMDDAt.leaf b := by
  ext
  simp [ROMDDAt.relCofactor, ROMDDAt.leaf]

/-- Canonicity of `ROMDDAt` via `stateSet`. -/
theorem ROMDDAt.eq_of_stateSet_eq {m n k : ℕ} [NeZero m] {d₁ d₂ : ROMDDAt m n k}
    (h : d₁.stateSet = d₂.stateSet) : d₁ = d₂ := by
  apply ROMDDAt.eq_of_stateFinset_eq
  ext x
  have hx := Set.ext_iff.mp h x
  simpa only [ROMDDAt.mem_stateFinset, ROMDDAt.mem_stateSet] using hx

/-- Zero-reducedness of `ROMDDAt`: `d ≠ leaf false` iff `d.stateSet` is nonempty. -/
theorem ROMDDAt.ne_leaf_false_iff_nonempty {m n k : ℕ} [NeZero m] (d : ROMDDAt m n k) :
    d ≠ ROMDDAt.leaf false ↔ d.stateSet.Nonempty := by
  rw [ne_eq, ROMDDAt.ext_iff, ROMDDAt.toDiagram_leaf]
  exact d.reduced.ne_leaf_false_iff_nonempty d.ordered

/-- `ROMDDAt` at level `k = n` is always a leaf. -/
theorem ROMDDAt.eq_leaf_of_ge {m n k : ℕ} (hk : n ≤ k) (d : ROMDDAt m n k) :
    ∃ b : Bool, d = ROMDDAt.leaf b := by
  rcases d with ⟨diag, hord, hred⟩
  cases diag with
  | leaf b => exact ⟨b, rfl⟩
  | branch v ch =>
    rcases hord with ⟨hkv, hvn, _⟩
    omega

/-- Evaluating a `ROMDDAt.cofactor` sets coordinate `k` to `a`. -/
theorem ROMDDAt.eval_cofactor {m n k : ℕ} (d : ROMDDAt m n k) (hk : k < n) (a : Fin m)
    (x : Fin n → Fin m) :
    (d.cofactor a).eval x = d.eval (Function.update x ⟨k, hk⟩ a) :=
  DecisionDiagram.eval_cofactor d.ordered hk a x

/-- Evaluating a `ROMDDAt.relCofactor` sets source coordinate `k` to `i` and target coordinate
`k` to `j`. -/
theorem ROMDDAt.eval_relCofactor {m n k : ℕ} (R : ROMDDAt m (2 * n) (2 * k)) (hk : k < n)
    (i j : Fin m) (x y : Fin n → Fin m) :
    (R.relCofactor i j).eval (interleave x y) =
      R.eval (interleave (Function.update x ⟨k, hk⟩ i) (Function.update y ⟨k, hk⟩ j)) :=
  DecisionDiagram.eval_relCofactor R.ordered hk i j x y

/-- A constant-reduced quasi-ordered multi-valued decision diagram (`QuasiMDDAt`) over `n`
variables rooted at level `k` (`main.tex:444-491, 861-910`). -/
@[ext]
structure QuasiMDDAt (m n k : ℕ) where
  /-- The underlying decision diagram. -/
  toDiagram : DecisionDiagram m
  /-- Constant-reduced quasi-ordered invariant at level `k`. -/
  quasiReduced : toDiagram.IsQuasiReduced n k

/-- A canonical quasi-reduced multi-valued decision diagram (MDD) over `n` variables with domain
`Fin m` (`main.tex:444-491`). -/
abbrev QuasiMDD (m n : ℕ) := QuasiMDDAt m n 0

/-- A quasi-reduced ordered binary decision diagram (Quasi-ROBDD) over `n` variables
(`main.tex:399-405, 480`). -/
abbrev QuasiROBDD (n : ℕ) := QuasiMDD 2 n

instance instDecidableEqQuasiMDDAt {m n k : ℕ} : DecidableEq (QuasiMDDAt m n k) := fun a b =>
  if h : a.toDiagram = b.toDiagram then
    isTrue (QuasiMDDAt.ext h)
  else
    isFalse (fun heq => h (congrArg QuasiMDDAt.toDiagram heq))

/-- Constant leaf `QuasiMDDAt`. -/
def QuasiMDDAt.leaf {m n k : ℕ} (b : Bool) : QuasiMDDAt m n k :=
  ⟨.leaf b, isQuasiReduced_leaf n k b⟩

/-- Orderedness of the underlying diagram of a `QuasiMDDAt`. -/
theorem QuasiMDDAt.ordered {m n k : ℕ} (d : QuasiMDDAt m n k) : d.toDiagram.Ordered n k :=
  d.quasiReduced.ordered

/-- Evaluates a `QuasiMDDAt` on a state vector. -/
def QuasiMDDAt.eval {m n k : ℕ} (d : QuasiMDDAt m n k) (x : Fin n → Fin m) : Bool :=
  d.toDiagram.eval x

/-- Semantic link between `QuasiMDDAt.eval` and underlying `DecisionDiagram.eval`. -/
theorem QuasiMDDAt.eval_eq_toDiagram_eval {m n k : ℕ} (d : QuasiMDDAt m n k) (x : Fin n → Fin m) :
    d.eval x = d.toDiagram.eval x := by
  rfl

/-- The set of states represented by a `QuasiMDDAt`. -/
def QuasiMDDAt.stateSet {m n k : ℕ} (d : QuasiMDDAt m n k) : Set (Fin n → Fin m) :=
  d.toDiagram.stateSet

/-- The finite set of states represented by a `QuasiMDDAt`. -/
def QuasiMDDAt.stateFinset {m n k : ℕ} (d : QuasiMDDAt m n k) : Finset (Fin n → Fin m) :=
  d.toDiagram.stateFinset

/-- The transition relation encoded by a `2 * n`-variable `QuasiMDDAt`. -/
def QuasiMDDAt.toRel {m n k : ℕ} (R : QuasiMDDAt m (2 * n) k) (x y : Fin n → Fin m) : Prop :=
  R.toDiagram.toRel x y

/-- Cofactor of a `QuasiMDDAt` at level `k`. -/
def QuasiMDDAt.cofactor {m n k : ℕ} (d : QuasiMDDAt m n k) (a : Fin m) : QuasiMDDAt m n (k + 1) :=
  ⟨d.toDiagram.cofactor k a, d.quasiReduced.cofactor a⟩

/-- Block cofactor `R[i][j]` of a `2 * n`-variable `QuasiMDDAt` at level `2 * k`. -/
def QuasiMDDAt.relCofactor {m n k : ℕ} (R : QuasiMDDAt m (2 * n) (2 * k)) (i j : Fin m) :
    QuasiMDDAt m (2 * n) (2 * (k + 1)) :=
  ⟨R.toDiagram.relCofactor k i j, R.quasiReduced.relCofactor i j⟩

/-- Evaluation of `QuasiMDDAt.leaf`. -/
@[simp]
theorem QuasiMDDAt.eval_leaf {m n k : ℕ} (b : Bool) (x : Fin n → Fin m) :
    (QuasiMDDAt.leaf b : QuasiMDDAt m n k).eval x = b := by
  rfl

/-- State set of `QuasiMDDAt.leaf false` is `∅`. -/
@[simp]
theorem QuasiMDDAt.stateSet_leaf_false {m n k : ℕ} :
    (QuasiMDDAt.leaf false : QuasiMDDAt m n k).stateSet = ∅ :=
  DecisionDiagram.stateSet_leaf_false

/-- State set of `QuasiMDDAt.leaf true` is `Set.univ`. -/
@[simp]
theorem QuasiMDDAt.stateSet_leaf_true {m n k : ℕ} :
    (QuasiMDDAt.leaf true : QuasiMDDAt m n k).stateSet = Set.univ :=
  DecisionDiagram.stateSet_leaf_true

/-- Canonicity of `QuasiMDDAt`: equality of evaluation implies equality of `QuasiMDDAt`s. -/
theorem QuasiMDDAt.eq_of_eval_eq {m n k : ℕ} [NeZero m] {d₁ d₂ : QuasiMDDAt m n k}
    (h : ∀ x : Fin n → Fin m, d₁.eval x = d₂.eval x) : d₁ = d₂ :=
  QuasiMDDAt.ext (IsQuasiReduced.eq_of_eval_eq d₁.quasiReduced d₂.quasiReduced h)

/-- Canonicity of `QuasiMDDAt` via `stateFinset`. -/
theorem QuasiMDDAt.eq_of_stateFinset_eq {m n k : ℕ} [NeZero m] {d₁ d₂ : QuasiMDDAt m n k}
    (h : d₁.stateFinset = d₂.stateFinset) : d₁ = d₂ := by
  apply QuasiMDDAt.eq_of_eval_eq
  intro x
  have hx := Finset.ext_iff.mp h x
  simp only [QuasiMDDAt.stateFinset, DecisionDiagram.mem_stateFinset] at hx
  cases h₁ : d₁.eval x <;> cases h₂ : d₂.eval x <;> simp_all [QuasiMDDAt.eval]

/-- Membership in `QuasiMDDAt.stateSet`. -/
@[simp]
theorem QuasiMDDAt.mem_stateSet {m n k : ℕ} (d : QuasiMDDAt m n k) (x : Fin n → Fin m) :
    x ∈ d.stateSet ↔ d.eval x = true :=
  Iff.rfl

/-- Membership in `QuasiMDDAt.stateFinset`. -/
@[simp]
theorem QuasiMDDAt.mem_stateFinset {m n k : ℕ} (d : QuasiMDDAt m n k) (x : Fin n → Fin m) :
    x ∈ d.stateFinset ↔ d.eval x = true :=
  DecisionDiagram.mem_stateFinset d.toDiagram x

/-- Coercion of `QuasiMDDAt.stateFinset` to `Set` is `QuasiMDDAt.stateSet`. -/
@[simp]
theorem QuasiMDDAt.coe_stateFinset {m n k : ℕ} (d : QuasiMDDAt m n k) :
    (d.stateFinset : Set (Fin n → Fin m)) = d.stateSet :=
  DecisionDiagram.coe_stateFinset d.toDiagram

/-- Membership in `QuasiMDDAt.toRel`. -/
@[simp]
theorem QuasiMDDAt.toRel_iff {m n k : ℕ} (R : QuasiMDDAt m (2 * n) k) (x y : Fin n → Fin m) :
    R.toRel x y ↔ R.eval (interleave x y) = true :=
  Iff.rfl

/-- `QuasiMDDAt.toRel` for `leaf false` is always `False`. -/
theorem QuasiMDDAt.toRel_leaf_false {m n k : ℕ} (x y : Fin n → Fin m) :
    (QuasiMDDAt.leaf false : QuasiMDDAt m (2 * n) k).toRel x y ↔ False := by
  simp [QuasiMDDAt.toRel, QuasiMDDAt.leaf]

/-- `QuasiMDDAt.toRel` for `leaf true` is always `True`. -/
theorem QuasiMDDAt.toRel_leaf_true {m n k : ℕ} (x y : Fin n → Fin m) :
    (QuasiMDDAt.leaf true : QuasiMDDAt m (2 * n) k).toRel x y ↔ True := by
  simp [QuasiMDDAt.toRel, QuasiMDDAt.leaf]

/-- Evaluation of a `QuasiMDDAt m n k` depends only on coordinates `t ≥ k`. -/
theorem QuasiMDDAt.eval_congr_of_level {m n k : ℕ} (d : QuasiMDDAt m n k)
    {x y : Fin n → Fin m} (hxy : ∀ t : Fin n, k ≤ t.val → x t = y t) :
    d.eval x = d.eval y :=
  DecisionDiagram.eval_congr_of_ordered d.ordered hxy

/-- Underlying diagram of `QuasiMDDAt.leaf`. -/
@[simp]
theorem QuasiMDDAt.toDiagram_leaf {m n k : ℕ} (b : Bool) :
    (QuasiMDDAt.leaf b : QuasiMDDAt m n k).toDiagram = .leaf b := by
  rfl

/-- Cofactor of `QuasiMDDAt.leaf`. -/
@[simp]
theorem QuasiMDDAt.cofactor_leaf {m n k : ℕ} (b : Bool) (a : Fin m) :
    (QuasiMDDAt.leaf b : QuasiMDDAt m n k).cofactor a = QuasiMDDAt.leaf b := by
  ext
  simp [QuasiMDDAt.cofactor, QuasiMDDAt.leaf]

/-- Relation block cofactor of `QuasiMDDAt.leaf`. -/
@[simp]
theorem QuasiMDDAt.relCofactor_leaf {m n k : ℕ} (b : Bool) (i j : Fin m) :
    (QuasiMDDAt.leaf b : QuasiMDDAt m (2 * n) (2 * k)).relCofactor i j = QuasiMDDAt.leaf b := by
  ext
  simp [QuasiMDDAt.relCofactor, QuasiMDDAt.leaf]

/-- Canonicity of `QuasiMDDAt` via `stateSet`. -/
theorem QuasiMDDAt.eq_of_stateSet_eq {m n k : ℕ} [NeZero m] {d₁ d₂ : QuasiMDDAt m n k}
    (h : d₁.stateSet = d₂.stateSet) : d₁ = d₂ := by
  apply QuasiMDDAt.eq_of_stateFinset_eq
  ext x
  have hx := Set.ext_iff.mp h x
  simpa only [QuasiMDDAt.mem_stateFinset, QuasiMDDAt.mem_stateSet] using hx

/-- Zero-reducedness of `QuasiMDDAt`: `d ≠ leaf false` iff `d.stateSet` is nonempty. -/
theorem QuasiMDDAt.ne_leaf_false_iff_nonempty {m n k : ℕ} [NeZero m] (d : QuasiMDDAt m n k) :
    d ≠ QuasiMDDAt.leaf false ↔ d.stateSet.Nonempty := by
  rw [ne_eq, QuasiMDDAt.ext_iff, QuasiMDDAt.toDiagram_leaf]
  exact d.quasiReduced.ne_leaf_false_iff_nonempty

/-- `QuasiMDDAt` at level `k = n` is always a leaf. -/
theorem QuasiMDDAt.eq_leaf_of_ge {m n k : ℕ} (hk : n ≤ k) (d : QuasiMDDAt m n k) :
    ∃ b : Bool, d = QuasiMDDAt.leaf b := by
  rcases d with ⟨diag, hq⟩
  cases diag with
  | leaf b => exact ⟨b, rfl⟩
  | branch v ch =>
    rcases hq with ⟨rfl, hvn, _, _, _⟩
    omega

/-- Evaluating a `QuasiMDDAt.cofactor` sets coordinate `k` to `a`. -/
theorem QuasiMDDAt.eval_cofactor {m n k : ℕ} (d : QuasiMDDAt m n k) (hk : k < n) (a : Fin m)
    (x : Fin n → Fin m) :
    (d.cofactor a).eval x = d.eval (Function.update x ⟨k, hk⟩ a) :=
  DecisionDiagram.eval_cofactor d.ordered hk a x

/-- Evaluating a `QuasiMDDAt.relCofactor` sets source coordinate `k` to `i` and target coordinate
`k` to `j`. -/
theorem QuasiMDDAt.eval_relCofactor {m n k : ℕ} (R : QuasiMDDAt m (2 * n) (2 * k)) (hk : k < n)
    (i j : Fin m) (x y : Fin n → Fin m) :
    (R.relCofactor i j).eval (interleave x y) =
      R.eval (interleave (Function.update x ⟨k, hk⟩ i) (Function.update y ⟨k, hk⟩ j)) :=
  DecisionDiagram.eval_relCofactor R.ordered hk i j x y

/-- A strictly quasi-reduced MDD where no variable is skipped on any path from root to leaf
(`main.tex:399-405, 478-480`). -/
@[ext]
structure StrictQuasiMDD (m n : ℕ) where
  /-- The underlying decision diagram. -/
  toDiagram : DecisionDiagram m
  /-- Strict quasi-reduced invariant from level `0`. -/
  strictQuasi : toDiagram.IsStrictQuasi n 0

/-- Evaluates a `StrictQuasiMDD` on a state vector. -/
def StrictQuasiMDD.eval {m n : ℕ} (d : StrictQuasiMDD m n) (x : Fin n → Fin m) : Bool :=
  d.toDiagram.eval x

/-- Canonicity of `StrictQuasiMDD`. -/
theorem StrictQuasiMDD.eq_of_eval_eq {m n : ℕ} [NeZero m] {d₁ d₂ : StrictQuasiMDD m n}
    (h : ∀ x : Fin n → Fin m, d₁.eval x = d₂.eval x) : d₁ = d₂ :=
  StrictQuasiMDD.ext (IsStrictQuasi.eq_of_eval_eq d₁.strictQuasi d₂.strictQuasi h)

end DecisionDiagram

end Papers.arxiv_2212_03684
