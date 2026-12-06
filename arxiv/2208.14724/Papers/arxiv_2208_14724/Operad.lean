module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# Operads, Operad Modules, and the Graded Module Monad `GradMod`

This module formalizes the operadic foundations from Section 4 (`main.tex:501-554`) and the
graded module monad `GradMod(𝕆)` from Section 6 (`main.tex:943-957`) of Attou, Mignot, Miklarz,
and Nicart, *Monadic Expressions and their Derivatives* (`arXiv:2208.14724`):

* Indexed tuple flattening (`flatSum`, `flatArgs`, `sliceArgs`, `flatIdx`) and associativity laws.
* `Operad` (`main.tex:501-540`), partial compositions `Operad.pcomp` (`∘_j`, `main.tex:538`),
  the partial-composition identity laws (`main.tex:511`), and for the endomorphism operad
  sequential associativity (`main.tex:512`) and strict parallel associativity (`0 < j' < j ≤ m`,
  repairing `main.tex:513`).
* Counterexample `endOperad_parallel_assoc_le_false` showing that the non-strict inequality
  `0 < j' ≤ j ≤ m` stated in `main.tex:513` fails at `j' = j = 1` for the endomorphism operad of
  `n`-ary functions over `ℕ`.
* The endomorphism operad `endOperad K` of `n`-ary functions `(Fin n → K) → K` (`main.tex:540`).
* Modules over an operad (`OperadModule`, `main.tex:543-548`).
* The graded module functor and lawful monad `GradMod O` (`main.tex:943-957`), together with its
  canonical `OperadModule` structure (`main.tex:549-554`).
-/

public section

namespace Papers.arxiv_2208_14724

universe u v

/-! ## Flattening of Indexed `Fin`-Tuples -/

/-- Total arity `k 0 + k 1 + ⋯ + k (n - 1)` of a family of arities `k : Fin n → ℕ`. -/
@[expose]
def flatSum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, k => k 0 + flatSum n (fun i ↦ k i.succ)

@[simp]
theorem flatSum_zero (k : Fin 0 → ℕ) : flatSum 0 k = 0 := rfl

@[simp]
theorem flatSum_succ {n : ℕ} (k : Fin (n + 1) → ℕ) :
    flatSum (n + 1) k = k 0 + flatSum n (fun i ↦ k i.succ) := rfl

@[simp]
theorem flatSum_one (k : Fin 1 → ℕ) : flatSum 1 k = k 0 := rfl

theorem flatSum_ones (n : ℕ) : flatSum n (fun _ ↦ 1) = n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [flatSum_succ, ih, Nat.add_comm]

theorem flatSum_congr {n : ℕ} {k₁ k₂ : Fin n → ℕ} (h : ∀ i, k₁ i = k₂ i) :
    flatSum n k₁ = flatSum n k₂ := by
  congr 1; exact funext h

/-- Total arity when replacing slot `j : Fin (n + 1)` of `(1, ..., 1)` by `m`. -/
theorem flatSum_update_ones {n : ℕ} (j : Fin (n + 1)) (m : ℕ) :
    flatSum (n + 1) (Function.update (fun _ : Fin (n + 1) ↦ 1) j m) = n + m := by
  induction n with
  | zero =>
    fin_cases j
    simp
  | succ n ih =>
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · rw [flatSum_succ]
      have h0 : Function.update (fun _ : Fin (n + 2) ↦ 1) 0 m 0 = m := by simp
      have hrest : (fun i : Fin (n + 1) ↦
          Function.update (fun _ : Fin (n + 2) ↦ 1) 0 m i.succ) = fun _ ↦ 1 := by
        funext i; simp [Fin.succ_ne_zero]
      rw [h0, hrest, flatSum_ones]; omega
    · rw [flatSum_succ]
      have h0 : Function.update (fun _ : Fin (n + 2) ↦ 1) j'.succ m 0 = 1 := by
        simp [Ne.symm (Fin.succ_ne_zero j')]
      have hrest : (fun i : Fin (n + 1) ↦
          Function.update (fun _ : Fin (n + 2) ↦ 1) j'.succ m i.succ) =
          Function.update (fun _ : Fin (n + 1) ↦ 1) j' m := by
        funext i
        by_cases h : i = j'
        · subst h; simp
        · simp [h, Fin.succ_inj]
      rw [h0, hrest, ih j']; omega

/-- Concatenating `n` tuples `args i : Fin (k i) → S` into a single tuple on
`Fin (flatSum n k)`. -/
def flatArgs {S : Type u} : {n : ℕ} → {k : Fin n → ℕ} →
    ((i : Fin n) → Fin (k i) → S) → Fin (flatSum n k) → S
  | 0, _, _, x => Fin.elim0 x
  | _ + 1, _, args, x =>
      Fin.addCases (args 0) (flatArgs (fun i ↦ args i.succ)) x

/-- Splitting a tuple `v : Fin (flatSum n k) → S` into `n` blocks `Fin (k i) → S`. -/
def sliceArgs {S : Type u} : {n : ℕ} → {k : Fin n → ℕ} →
    (Fin (flatSum n k) → S) → (i : Fin n) → Fin (k i) → S
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, k, v, i =>
      Fin.cases
        (fun j ↦ v (Fin.castAdd (flatSum _ (fun t ↦ k t.succ)) j))
        (fun i' ↦ sliceArgs (fun y ↦ v (Fin.natAdd (k 0) y)) i')
        i

/-- Canonical index embedding `(i : Fin n) → Fin (k i) → Fin (flatSum n k)`. -/
def flatIdx : {n : ℕ} → {k : Fin n → ℕ} → (i : Fin n) → Fin (k i) → Fin (flatSum n k)
  | 0, _, i => Fin.elim0 i
  | _ + 1, k, i =>
      Fin.cases
        (fun j ↦ Fin.castAdd (flatSum _ (fun t ↦ k t.succ)) j)
        (fun i' j ↦ Fin.natAdd (k 0) (flatIdx i' j))
        i

private theorem ofFn_addCases {S : Type u} {m n : ℕ} (f : Fin m → S) (g : Fin n → S) :
    List.ofFn (Fin.addCases f g) = List.ofFn f ++ List.ofFn g := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i hi₁ hi₂
    simp only [List.length_ofFn, List.length_append] at hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    by_cases h : i < m
    · simp only [h, ↓reduceDIte]
      have hcast : (⟨i, by omega⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, h⟩ := by ext; rfl
      rw [hcast, Fin.addCases_left]
    · simp only [h, ↓reduceDIte]
      have hcast : (⟨i, by omega⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, by omega⟩ := by
        ext; simp; omega
      rw [hcast, Fin.addCases_right]

/-- `List.ofFn` turns `flatArgs` directly into `List.flatten`. -/
theorem ofFn_flatArgs {S : Type u} {n : ℕ} {k : Fin n → ℕ}
    (args : (i : Fin n) → Fin (k i) → S) :
    List.ofFn (flatArgs args) = (List.ofFn fun i ↦ List.ofFn (args i)).flatten := by
  induction n with
  | zero => simp [flatArgs]
  | succ n ih =>
    change List.ofFn (Fin.addCases (args 0) (flatArgs fun i ↦ args i.succ)) = _
    rw [ofFn_addCases, ih (fun i ↦ args i.succ), List.ofFn_succ, List.flatten_cons]

/-- Two `Fin`-indexed tuples are `HEq` whenever their `List.ofFn` representations are equal. -/
theorem heq_of_ofFn_eq {S : Type u} {m₁ m₂ : ℕ} {f : Fin m₁ → S} {g : Fin m₂ → S}
    (h : List.ofFn f = List.ofFn g) : m₁ = m₂ ∧ HEq f g := by
  have hm : m₁ = m₂ := by
    have := congrArg List.length h
    simpa using this
  subst hm
  exact ⟨rfl, heq_of_eq (List.ofFn_injective h)⟩

private theorem heq_cast_fin {S : Type u} {a b : ℕ} (h : a = b) (v : Fin a → S) :
    HEq v (fun x : Fin b ↦ v (x.cast h.symm)) := by
  subst h; rfl

theorem sliceArgs_eq_comp_flatIdx {S : Type u} {n : ℕ} {k : Fin n → ℕ}
    (v : Fin (flatSum n k) → S) (i : Fin n) (j : Fin (k i)) :
    sliceArgs v i j = v (flatIdx i j) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    revert j
    refine Fin.cases ?_ (fun i' j ↦ ?_) i
    · intro j; rfl
    · exact ih (fun y ↦ v (Fin.natAdd (k 0) y)) i' j

theorem sliceArgs_flatArgs {S : Type u} {n : ℕ} {k : Fin n → ℕ}
    (args : (i : Fin n) → Fin (k i) → S) :
    sliceArgs (flatArgs args) = args := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · funext j
      change Fin.addCases (args 0) (flatArgs fun t ↦ args t.succ)
        (Fin.castAdd _ j) = args 0 j
      exact Fin.addCases_left j
    · funext j
      change sliceArgs (fun y ↦ Fin.addCases (args 0) (flatArgs fun t ↦ args t.succ)
        (Fin.natAdd (k 0) y)) i' j = args i'.succ j
      have h : (fun y ↦ Fin.addCases (args 0) (flatArgs fun t ↦ args t.succ)
          (Fin.natAdd (k 0) y)) = flatArgs (fun t ↦ args t.succ) := by
        funext y; exact Fin.addCases_right y
      rw [h]
      exact congrFun (congrFun (ih (fun t ↦ args t.succ)) i') j

theorem flatArgs_sliceArgs {S : Type u} {n : ℕ} {k : Fin n → ℕ}
    (v : Fin (flatSum n k) → S) :
    flatArgs (sliceArgs v) = v := by
  induction n with
  | zero => funext x; exact Fin.elim0 x
  | succ n ih =>
    funext x
    change Fin.addCases
      (fun j ↦ v (Fin.castAdd _ j))
      (flatArgs (sliceArgs fun y ↦ v (Fin.natAdd (k 0) y))) x = v x
    rw [ih (fun y ↦ v (Fin.natAdd (k 0) y))]
    refine Fin.addCases (m := k 0) (n := flatSum n (fun t ↦ k t.succ))
      (motive := fun x ↦ Fin.addCases (fun j ↦ v (Fin.castAdd _ j))
        (fun y ↦ v (Fin.natAdd (k 0) y)) x = v x)
      (fun j ↦ Fin.addCases_left j) (fun y ↦ Fin.addCases_right y) x

theorem flatArgs_flatIdx {S : Type u} {n : ℕ} {k : Fin n → ℕ}
    (args : (i : Fin n) → Fin (k i) → S) (i : Fin n) (j : Fin (k i)) :
    flatArgs args (flatIdx i j) = args i j := by
  rw [← sliceArgs_eq_comp_flatIdx (flatArgs args) i j, sliceArgs_flatArgs]

theorem flatArgs_comp {S T : Type u} {n : ℕ} {k : Fin n → ℕ}
    (g : S → T) (args : (i : Fin n) → Fin (k i) → S) :
    flatArgs (fun i j ↦ g (args i j)) = g ∘ flatArgs args := by
  apply List.ofFn_injective
  rw [ofFn_flatArgs, ← List.map_ofFn, ofFn_flatArgs, List.map_flatten, List.map_ofFn]
  congr 2; funext i; exact List.map_ofFn.symm

theorem flatArgs_one {S : Type u} {m : ℕ} (args : Fin 1 → Fin m → S) :
    flatArgs (k := fun _ ↦ m) args = args 0 := by
  apply List.ofFn_injective
  rw [ofFn_flatArgs, List.ofFn_succ, List.ofFn_zero, List.flatten_cons, List.flatten_nil,
    List.append_nil]
  rfl

theorem sliceArgs_one {S : Type u} {m : ℕ} (v : Fin m → S) :
    sliceArgs (n := 1) (k := fun _ ↦ m) v 0 = v := by
  funext j; rfl

theorem flatArgs_ones {S : Type u} {n : ℕ} (s : Fin n → S) :
    HEq (flatArgs (k := fun _ ↦ 1) (fun i _ ↦ s i)) s := by
  refine (heq_of_ofFn_eq ?_).2
  rw [ofFn_flatArgs]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.ofFn_succ, List.ofFn_zero, List.cons_append,
      List.nil_append, ih (fun i ↦ s i.succ), List.ofFn_succ]

private theorem ofFn_comp_flatIdx {S : Type u} {n : ℕ} {k : Fin n → ℕ}
    (g : Fin (flatSum n k) → S) :
    (List.ofFn fun i ↦ List.ofFn fun j ↦ g (flatIdx i j)).flatten = List.ofFn g := by
  have h := ofFn_flatArgs (sliceArgs g)
  rw [flatArgs_sliceArgs] at h
  rw [h]
  congr 2; funext i; congr 1; funext j
  exact (sliceArgs_eq_comp_flatIdx g i j).symm

/-- Associativity of `flatSum`: flattening in two stages gives the same total arity. -/
theorem flatSum_assoc {n : ℕ} (k : Fin n → ℕ) (m : Fin (flatSum n k) → ℕ) :
    flatSum (flatSum n k) m =
      flatSum n (fun i ↦ flatSum (k i) (fun j ↦ m (flatIdx i j))) := by
  have h1 := congrArg List.length
    (ofFn_flatArgs (S := PUnit.{1}) (n := flatSum n k) (k := m) (fun _ _ ↦ PUnit.unit))
  have h2 := congrArg List.length
    (ofFn_flatArgs (S := PUnit.{1}) (n := n)
      (k := fun i ↦ flatSum (k i) (fun j ↦ m (flatIdx i j)))
      (fun i ↦ flatArgs (k := fun j ↦ m (flatIdx i j)) (fun _ _ ↦ PUnit.unit)))
  simp only [List.length_ofFn] at h1 h2
  rw [h1, h2]
  have hflat : (List.ofFn fun i ↦ List.ofFn (flatArgs (S := PUnit.{1})
      (k := fun j ↦ m (flatIdx i j)) (fun _ _ ↦ PUnit.unit))).flatten =
      (List.ofFn fun z ↦ List.ofFn (fun _ : Fin (m z) ↦ PUnit.unit)).flatten := by
    have hinner : (fun i ↦ List.ofFn (flatArgs (S := PUnit.{1})
        (k := fun j ↦ m (flatIdx i j)) (fun _ _ ↦ PUnit.unit))) =
        List.flatten ∘ (fun i ↦ List.ofFn fun j ↦
          List.ofFn (fun _ : Fin (m (flatIdx i j)) ↦ PUnit.unit)) := by
      funext i; exact ofFn_flatArgs _
    rw [hinner, ← List.map_ofFn, ← List.flatten_flatten]
    congr 1
    exact ofFn_comp_flatIdx (fun z ↦ List.ofFn (fun _ : Fin (m z) ↦ PUnit.unit))
  rw [hflat]

/-- Associativity of `flatArgs`: flattening in two stages matches nested flattening. -/
theorem flatArgs_assoc {S : Type u} {n : ℕ} {k : Fin n → ℕ} {m : Fin (flatSum n k) → ℕ}
    (args : (z : Fin (flatSum n k)) → Fin (m z) → S) :
    HEq (flatArgs args)
      (flatArgs (n := n) (k := fun i ↦ flatSum (k i) (fun j ↦ m (flatIdx i j)))
        (fun i ↦ flatArgs (fun j ↦ args (flatIdx i j)))) := by
  refine (heq_of_ofFn_eq ?_).2
  rw [ofFn_flatArgs, ofFn_flatArgs]
  have hinner : (fun i ↦ List.ofFn (flatArgs (fun j ↦ args (flatIdx i j)))) =
      List.flatten ∘ (fun i ↦ List.ofFn fun j ↦ List.ofFn (args (flatIdx i j))) := by
    funext i; exact ofFn_flatArgs _
  rw [hinner, ← List.map_ofFn, ← List.flatten_flatten]
  congr 1
  exact (ofFn_comp_flatIdx (fun z ↦ List.ofFn (args z))).symm

/-- Flattening index correspondence for two-stage `sliceArgs`. -/
theorem sliceArgs_assoc {S : Type u} {n : ℕ} {k : Fin n → ℕ} {m : Fin (flatSum n k) → ℕ}
    (v : Fin (flatSum (flatSum n k) m) → S) :
    ∀ (i : Fin n) (j : Fin (k i)),
      sliceArgs (k := fun j ↦ m (flatIdx i j))
        (sliceArgs (n := n) (k := fun i ↦ flatSum (k i) (fun j ↦ m (flatIdx i j)))
          (fun x ↦ v (x.cast (flatSum_assoc k m).symm)) i) j =
        sliceArgs v (flatIdx i j) := by
  have hv : flatArgs (n := n) (k := fun i ↦ flatSum (k i) (fun j ↦ m (flatIdx i j)))
      (fun i ↦ flatArgs (fun j ↦ sliceArgs v (flatIdx i j))) =
      fun x ↦ v (x.cast (flatSum_assoc k m).symm) := by
    have h1 := flatArgs_assoc (sliceArgs v)
    rw [flatArgs_sliceArgs] at h1
    exact eq_of_heq (h1.symm.trans (heq_cast_fin (flatSum_assoc k m) v))
  intro i j
  rw [← hv, sliceArgs_flatArgs, sliceArgs_flatArgs]

/-! ## Operads (`main.tex:501-540`) -/

/-- An operad `(O, ∘, id)` (`main.tex:501-540`), packaged via total composition `comp` and unit
`id`, from which the partial compositions `pcomp` (`∘_j`) are recovered (`main.tex:538`). -/
structure Operad : Type (u + 1) where
  /-- Operations of arity `n`. -/
  carrier : ℕ → Type u
  /-- Identity operation `id ∈ O₁`. -/
  id : carrier 1
  /-- Total operadic composition `o ∘ (q₁, ..., qₙ)`. -/
  comp : {n : ℕ} → carrier n → {k : Fin n → ℕ} →
    ((i : Fin n) → carrier (k i)) → carrier (flatSum n k)
  /-- Left unit law `id ∘ (o) = o`. -/
  comp_id_left : ∀ {m : ℕ} (o : carrier m), comp id (fun _ : Fin 1 ↦ o) = o
  /-- Right unit law `o ∘ (id, ..., id) = o` (up to `flatSum_ones`). -/
  comp_id_right : ∀ {n : ℕ} (o : carrier n), HEq (comp o (fun _ : Fin n ↦ id)) o
  /-- Associativity of total composition. -/
  comp_assoc : ∀ {n : ℕ} (o : carrier n) {k : Fin n → ℕ}
    (qs : (i : Fin n) → carrier (k i)) {m : Fin (flatSum n k) → ℕ}
    (rs : (z : Fin (flatSum n k)) → carrier (m z)),
    HEq (comp (comp o qs) rs)
      (comp o (fun i ↦ comp (qs i) (fun j ↦ rs (flatIdx i j))))

namespace Operad

/-- Heterogeneous congruence for `Operad.comp` when arity families agree. -/
theorem comp_heq_congr (O : Operad.{u}) {n : ℕ} (o : O.carrier n)
    {k₁ k₂ : Fin n → ℕ} (hk : k₁ = k₂)
    (q₁ : (i : Fin n) → O.carrier (k₁ i)) (q₂ : (i : Fin n) → O.carrier (k₂ i))
    (hq : ∀ i, HEq (q₁ i) (q₂ i)) : HEq (O.comp o q₁) (O.comp o q₂) := by
  subst hk
  have heq : q₁ = q₂ := funext fun i ↦ eq_of_heq (hq i)
  subst heq
  exact HEq.refl (O.comp o q₁)

private theorem cast_heq {α : ℕ → Type u} {a b : ℕ} (h : a = b) (x : α a) :
    HEq (h ▸ x) x := by
  subst h; rfl

/-- Partial composition `p ∘_j q = p ∘ (id, ..., id, q, id, ..., id)` (`main.tex:535-539`),
indexed by `j : Fin (k + 1)` (corresponding to 1-indexed `0 < j + 1 ≤ k + 1`). -/
def pcomp (O : Operad.{u}) {k m : ℕ} (p : O.carrier (k + 1)) (j : Fin (k + 1))
    (q : O.carrier m) : O.carrier (k + m) :=
  (flatSum_update_ones j m) ▸
    O.comp p (k := Function.update (fun _ : Fin (k + 1) ↦ 1) j m)
      (fun i ↦
        if h : i = j then
          (show m = Function.update (fun _ : Fin (k + 1) ↦ 1) j m i by rw [h]; simp) ▸ q
        else
          (show 1 = Function.update (fun _ : Fin (k + 1) ↦ 1) j m i by simp [h]) ▸ O.id)

/-- Partial composition left identity `id ∘₁ p = p` (`main.tex:511`). -/
theorem pcomp_id_left (O : Operad.{u}) {m : ℕ} (p : O.carrier m) :
    HEq (O.pcomp O.id (0 : Fin 1) p) p := by
  unfold pcomp
  refine (cast_heq (α := O.carrier) _ _).trans ?_
  have hupd : Function.update (fun _ : Fin 1 ↦ 1) (0 : Fin 1) m = fun _ ↦ m := by
    funext i; fin_cases i; simp
  refine (comp_heq_congr O O.id hupd _ (fun _ : Fin 1 ↦ p) ?_).trans
    (heq_of_eq (O.comp_id_left p))
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [↓reduceDIte]
  rfl

/-- Partial composition right identity `p ∘_j id = p` (`main.tex:511`). -/
theorem pcomp_id_right (O : Operad.{u}) {k : ℕ} (p : O.carrier (k + 1)) (j : Fin (k + 1)) :
    O.pcomp p j O.id = p := by
  apply eq_of_heq
  unfold pcomp
  refine (cast_heq (α := O.carrier) _ _).trans ?_
  have hupd : Function.update (fun _ : Fin (k + 1) ↦ 1) j 1 = fun _ ↦ 1 := by
    funext i; by_cases h : i = j <;> simp [h]
  refine (comp_heq_congr O p hupd _ (fun _ : Fin (k + 1) ↦ O.id) ?_).trans (O.comp_id_right p)
  intro i
  by_cases h : i = j
  · simp only [h, ↓reduceDIte]; exact cast_heq (α := O.carrier) _ O.id
  · simp only [h, ↓reduceDIte]; exact cast_heq (α := O.carrier) _ O.id

end Operad

/-! ## The Endomorphism Operad of `n`-ary Functions (`main.tex:540`) -/

private theorem heq_end_cast {K : Type u} {a b : ℕ} (h : a = b) (f : (Fin b → K) → K) :
    HEq (fun v : Fin a → K ↦ f (fun i ↦ v (i.cast h.symm))) f := by
  subst h; rfl

private theorem heq_end_cast_fn {K : Type u} {a b : ℕ} (h : a = b)
    (g : (Fin b → K) → K) :
    HEq (fun v : Fin a → K ↦ g (fun x ↦ v (x.cast h.symm))) g := by
  subst h; rfl

/-- The endomorphism operad of all `n`-ary functions `(Fin n → K) → K` on a set `K`
(`main.tex:540`). -/
@[expose]
def endOperad (K : Type u) : Operad.{u} where
  carrier n := (Fin n → K) → K
  id v := v 0
  comp {_} f {_} gs v := f (fun i ↦ gs i (sliceArgs v i))
  comp_id_left o := by
    funext v; congr 1
  comp_id_right {n} o := by
    have hfun : (fun v : Fin (flatSum n (fun _ ↦ 1)) → K ↦
        o (fun i ↦ sliceArgs (k := fun _ ↦ 1) v i 0)) =
        fun v ↦ o (fun i ↦ v (i.cast (flatSum_ones n).symm)) := by
      funext v; congr 1; funext i
      have h1 : flatArgs (k := fun _ ↦ 1) (fun t _ ↦ sliceArgs (k := fun _ ↦ 1) v t 0) = v := by
        have : (fun (t : Fin n) (_ : Fin 1) ↦ sliceArgs (k := fun _ ↦ 1) v t 0) =
            sliceArgs (k := fun _ ↦ 1) v := by
          funext t x; fin_cases x; rfl
        rw [this, flatArgs_sliceArgs]
      have h2 := flatArgs_ones (fun t ↦ sliceArgs (k := fun _ ↦ 1) v t 0)
      rw [h1] at h2
      have h3 : ∀ (a b : ℕ) (hab : a = b) (u : Fin a → K) (w : Fin b → K),
          HEq u w → ∀ i : Fin b, w i = u (i.cast hab.symm) := by
        intro a b hab; subst hab; intro u w h i; cases h; rfl
      exact h3 _ _ (flatSum_ones n) v _ h2 i
    change HEq (fun v ↦ o (fun i ↦ sliceArgs (k := fun _ ↦ 1) v i 0)) o
    rw [hfun]
    exact heq_end_cast (flatSum_ones n) o
  comp_assoc {n} o {k} qs {m} rs := by
    change HEq
      (fun v : Fin (flatSum (flatSum n k) m) → K ↦
        o (fun i ↦ qs i (sliceArgs (fun z ↦ rs z (sliceArgs v z)) i)))
      (fun w : Fin (flatSum n fun i ↦ flatSum (k i) fun j ↦ m (flatIdx i j)) → K ↦
        o (fun i ↦ qs i (fun j ↦ rs (flatIdx i j)
          (sliceArgs (k := fun j ↦ m (flatIdx i j)) (sliceArgs w i) j))))
    have hpt : ∀ v : Fin (flatSum (flatSum n k) m) → K,
        o (fun i ↦ qs i (sliceArgs (fun z ↦ rs z (sliceArgs v z)) i)) =
        o (fun i ↦ qs i (fun j ↦ rs (flatIdx i j)
          (sliceArgs (k := fun j ↦ m (flatIdx i j))
            (sliceArgs (fun x ↦ v (x.cast (flatSum_assoc k m).symm)) i) j))) := by
      intro v; congr 1; funext i; congr 1; funext j
      rw [sliceArgs_eq_comp_flatIdx, sliceArgs_assoc v i j]
    have heq1 : (fun v : Fin (flatSum (flatSum n k) m) → K ↦
        o (fun i ↦ qs i (sliceArgs (fun z ↦ rs z (sliceArgs v z)) i))) =
        fun v ↦ o (fun i ↦ qs i (fun j ↦ rs (flatIdx i j)
          (sliceArgs (k := fun j ↦ m (flatIdx i j))
            (sliceArgs (fun x ↦ v (x.cast (flatSum_assoc k m).symm)) i) j))) := funext hpt
    rw [heq1]
    exact heq_end_cast_fn (flatSum_assoc k m)
      (fun w ↦ o (fun i ↦ qs i (fun j ↦ rs (flatIdx i j)
        (sliceArgs (k := fun j ↦ m (flatIdx i j)) (sliceArgs w i) j))))

/-- Explicit formula for partial composition `p ∘_j q` in the endomorphism operad `endOperad K`:
inserts `q(v_j, ..., v_{j+m-1})` into slot `j` of `p` (`main.tex:508`). -/
def endPcomp {K : Type u} {k m : ℕ} (p : (Fin k → K) → K) (j : Fin k)
    (q : (Fin m → K) → K) : (Fin (k - 1 + m) → K) → K :=
  fun v ↦ p fun i ↦
    if hlt : i.val < j.val then v ⟨i.val, by omega⟩
    else if heq : i.val = j.val then q (fun t ↦ v ⟨j.val + t.val, by omega⟩)
    else v ⟨i.val - 1 + m, by omega⟩

/-- Sequential associativity for `endPcomp` (`main.tex:512`). -/
theorem endPcomp_seq_assoc {K : Type u} {m n p : ℕ}
    (p₁ : (Fin (m + 1) → K) → K) (p₂ : (Fin (n + 1) → K) → K) (p₃ : (Fin p → K) → K)
    (j : Fin (m + 1)) (j' : Fin (n + 1)) (v : Fin (m + n + p) → K) :
    endPcomp p₁ j (endPcomp p₂ j' p₃) (fun x ↦ v (x.cast (by omega))) =
      endPcomp (endPcomp p₁ j p₂) ⟨j.val + j'.val, by omega⟩ p₃
        (fun x ↦ v (x.cast (by omega))) := by
  unfold endPcomp
  congr 1; funext i
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceDIte]
    have hlt2 : i.val < j.val + j'.val := by omega
    simp only [hlt2, ↓reduceDIte]
    congr 1
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : i.val = j.val
    · simp only [heq, ↓reduceDIte]
      congr 1; funext t
      by_cases ht : t.val < j'.val
      · have hlt2 : j.val + t.val < j.val + j'.val := by omega
        simp only [ht, hlt2, ↓reduceDIte]
        congr 1
      · by_cases hteq : t.val = j'.val
        · have h1 : ¬ (j.val + j'.val < j.val + j'.val) := Nat.lt_irrefl _
          have h2 : ¬ (j'.val < j'.val) := Nat.lt_irrefl _
          simp only [hteq, h1, h2, ↓reduceDIte]
          congr 1; funext s; congr 1; ext; simp [Nat.add_assoc]
        · have hgt2 : ¬ (j.val + t.val < j.val + j'.val) := by omega
          have hne2 : j.val + t.val ≠ j.val + j'.val := by omega
          simp only [ht, hteq, hgt2, hne2, ↓reduceDIte]
          congr 1; ext; simp; omega
    · simp only [heq, ↓reduceDIte]
      have hgt2 : ¬ (i.val - 1 + (n + 1) < j.val + j'.val) := by omega
      have hne2 : i.val - 1 + (n + 1) ≠ j.val + j'.val := by omega
      simp only [hgt2, hne2, ↓reduceDIte]
      congr 1; ext; simp; omega

/-- Strict parallel associativity for `endPcomp` (`0 < j' < j ≤ m + 2`, repairing the non-strict
bound in `main.tex:513`). -/
theorem endPcomp_par_assoc {K : Type u} {m n p : ℕ}
    (p₁ : (Fin (m + 2) → K) → K) (p₂ : (Fin n → K) → K) (p₃ : (Fin p → K) → K)
    (j' j : Fin (m + 2)) (hj : j'.val < j.val) (v : Fin (m + n + p) → K) :
    endPcomp (endPcomp p₁ j p₂) ⟨j'.val, by omega⟩ p₃ (fun x ↦ v (x.cast (by omega))) =
      endPcomp (endPcomp p₁ j' p₃) ⟨j.val - 1 + p, by omega⟩ p₂
        (fun x ↦ v (x.cast (by omega))) := by
  unfold endPcomp
  congr 1; funext i
  by_cases hi1 : i.val < j'.val
  · have hi2 : i.val < j.val := by omega
    have hi3 : i.val < j.val - 1 + p := by omega
    simp only [hi1, hi2, hi3, ↓reduceDIte]
    congr 1
  · by_cases hi1eq : i.val = j'.val
    · have hlt_self : ¬ (j'.val < j'.val) := Nat.lt_irrefl _
      simp only [hi1eq, hj, hlt_self, ↓reduceDIte]
      congr 1; funext t
      have ht : j'.val + t.val < j.val - 1 + p := by omega
      simp only [ht, ↓reduceDIte]
      congr 1
    · by_cases hi2 : i.val < j.val
      · have hlt3 : i.val - 1 + p < j.val - 1 + p := by omega
        simp only [hi1, hi1eq, hi2, hlt3, ↓reduceDIte]
        congr 1
      · by_cases hi2eq : i.val = j.val
        · have h1 : ¬ (j.val - 1 + p < j.val - 1 + p) := Nat.lt_irrefl _
          have h2 : ¬ (j.val < j.val) := Nat.lt_irrefl _
          have h3 : ¬ (j.val < j'.val) := by omega
          have h4 : j.val ≠ j'.val := by omega
          simp only [hi2eq, h1, h2, h3, h4, ↓reduceDIte]
          congr 1; funext t
          have ht1 : ¬ (j.val + t.val < j'.val) := by omega
          have ht2 : j.val + t.val ≠ j'.val := by omega
          simp only [ht1, ht2, ↓reduceDIte]
          congr 1; ext; simp; omega
        · have hgt3 : ¬ (i.val - 1 + n < j'.val) := by omega
          have hne3 : i.val - 1 + n ≠ j'.val := by omega
          have hgt4 : ¬ (i.val - 1 + p < j.val - 1 + p) := by omega
          have hne4 : i.val - 1 + p ≠ j.val - 1 + p := by omega
          simp only [hi1, hi1eq, hi2, hi2eq, hgt3, hne3, hgt4, hne4, ↓reduceDIte]
          congr 1; ext; simp; omega

/-- **Formalization Note Counterexample 1** (`main.tex:513`): the non-strict parallel associativity
bound `0 < j' ≤ j ≤ m` fails at `j' = j = 1` (0-indexed `0`) in the endomorphism operad over `ℕ`.
With `p₁(x, y) = x + y`, `p₂(x, y) = x + 2y`, `p₃(z) = 3z`, we have
`(p₁ ∘₁ p₂) ∘₁ p₃ (0, 1, 0) = 2 ≠ 6 = (p₁ ∘₁ p₃) ∘₁ p₂ (0, 1, 0)`. -/
theorem endOperad_parallel_assoc_le_false :
    ∃ (p₁ : (Fin 2 → ℕ) → ℕ) (p₂ : (Fin 2 → ℕ) → ℕ) (p₃ : (Fin 1 → ℕ) → ℕ)
      (v : Fin 3 → ℕ),
      endPcomp (endPcomp p₁ 0 p₂) 0 p₃ v ≠
        endPcomp (endPcomp p₁ 0 p₃) 0 p₂ v := by
  refine ⟨fun x ↦ x 0 + x 1, fun x ↦ x 0 + 2 * x 1, fun x ↦ 3 * x 0, ![0, 1, 0], ?_⟩
  decide

/-! ## Modules over an Operad (`main.tex:543-548`) -/

/-- A module over an operad `O` (`main.tex:543-548`): a set `S` equipped with an action
`act : O_n → (Fin n → S) → S` compatible with operadic composition `O.comp`. -/
structure OperadModule (O : Operad.{u}) (S : Type u) : Type u where
  /-- Operadic action `f ⋇ (s₁, ..., sₙ)`. -/
  act : {n : ℕ} → O.carrier n → (Fin n → S) → S
  /-- Associativity of the operad module action (`main.tex:544-548`). -/
  act_comp : ∀ {n : ℕ} (f : O.carrier n) {k : Fin n → ℕ}
    (fs : (i : Fin n) → O.carrier (k i)) (ss : (i : Fin n) → Fin (k i) → S),
    act f (fun i ↦ act (fs i) (ss i)) = act (O.comp f fs) (flatArgs ss)

/-! ## The Graded Module Monad `GradMod(𝕆)` (`main.tex:943-957`) -/

/-- The graded module monad `GradMod(𝕆)(S) = ⋃_{n ∈ ℕ} Oₙ × Sⁿ` (Section 6,
`main.tex:943-957`). -/
structure GradMod (O : Operad.{u}) (S : Type u) : Type u where
  /-- Arity `n ∈ ℕ`. -/
  arity : ℕ
  /-- Operad element `o ∈ Oₙ`. -/
  op : O.carrier arity
  /-- Tuple of `n` elements `(s₁, ..., sₙ) ∈ Sⁿ`. -/
  args : Fin arity → S

namespace GradMod

/-- Extensionality for `GradMod O S`: equal arity and `HEq` operator and argument tuples. -/
theorem ext_heq {O : Operad.{u}} {S : Type u} {x y : GradMod O S}
    (hn : x.arity = y.arity) (ho : HEq x.op y.op) (ha : HEq x.args y.args) : x = y := by
  cases x; cases y
  dsimp only at hn ho ha
  subst hn
  cases ho
  cases ha
  rfl

/-- Functor and monad structure on `GradMod O` (`main.tex:945-957`):
`map f (o, s) = (o, f ∘ s)`, `pure s = (id, (s))`,
`bind (o, s) f = (o ∘ (o₁, ..., oₙ), concat sⱼ)`. -/
instance {O : Operad.{u}} : Monad (GradMod O) where
  pure s := ⟨1, O.id, fun _ ↦ s⟩
  map f x := ⟨x.arity, x.op, f ∘ x.args⟩
  bind x f :=
    ⟨flatSum x.arity (fun i ↦ (f (x.args i)).arity),
     O.comp x.op (fun i ↦ (f (x.args i)).op),
     flatArgs (fun i ↦ (f (x.args i)).args)⟩

theorem pure_eq {O : Operad.{u}} {S : Type u} (s : S) :
    (pure s : GradMod O S) = ⟨1, O.id, fun _ ↦ s⟩ := by rfl

theorem bind_eq {O : Operad.{u}} {α β : Type u} (x : GradMod O α) (f : α → GradMod O β) :
    (x >>= f) =
      ⟨flatSum x.arity (fun i ↦ (f (x.args i)).arity),
       O.comp x.op (fun i ↦ (f (x.args i)).op),
       flatArgs (fun i ↦ (f (x.args i)).args)⟩ := by rfl

/-- `GradMod O` is a lawful monad for every operad `O` (`main.tex:951-957`). -/
instance {O : Operad.{u}} : LawfulMonad (GradMod O) := LawfulMonad.mk'
  (id_map := fun x ↦ by cases x; rfl)
  (pure_bind := fun s f ↦ by
    refine ext_heq rfl ?_ ?_
    · exact heq_of_eq (O.comp_id_left (f s).op)
    · exact heq_of_eq (flatArgs_one (fun _ : Fin 1 ↦ (f s).args)))
  (bind_assoc := fun x f g ↦ by
    have harity : (x >>= f >>= g).arity = (x >>= fun s ↦ f s >>= g).arity :=
      (flatSum_assoc (fun i ↦ (f (x.args i)).arity)
        (fun z ↦ (g (flatArgs (fun i ↦ (f (x.args i)).args) z)).arity)).trans
        (flatSum_congr fun i ↦ flatSum_congr fun j ↦ by rw [flatArgs_flatIdx])
    refine ext_heq harity ?_ ?_
    · refine (O.comp_assoc x.op (fun i ↦ (f (x.args i)).op)
        (fun z ↦ (g (flatArgs (fun i ↦ (f (x.args i)).args) z)).op)).trans ?_
      refine Operad.comp_heq_congr O x.op
        (funext fun i ↦ flatSum_congr fun j ↦ by rw [flatArgs_flatIdx]) _ _ fun i ↦ ?_
      exact Operad.comp_heq_congr O (f (x.args i)).op
        (funext fun j ↦ by rw [flatArgs_flatIdx]) _ _ fun j ↦ by rw [flatArgs_flatIdx]
    · refine (flatArgs_assoc
        (k := fun i ↦ (f (x.args i)).arity)
        (m := fun z ↦ (g (flatArgs (fun i ↦ (f (x.args i)).args) z)).arity)
        (fun z ↦ (g (flatArgs (fun i ↦ (f (x.args i)).args) z)).args)).trans ?_
      refine (heq_of_ofFn_eq ?_).2
      change List.ofFn (flatArgs _) = List.ofFn (flatArgs _)
      rw [ofFn_flatArgs, ofFn_flatArgs]
      congr 2; funext i
      change List.ofFn (flatArgs _) = List.ofFn (flatArgs _)
      rw [ofFn_flatArgs, ofFn_flatArgs]
      congr 2; funext j
      rw [flatArgs_flatIdx])
  (bind_pure_comp := fun f x ↦ by
    refine ext_heq (flatSum_ones x.arity) ?_ ?_
    · exact O.comp_id_right x.op
    · exact flatArgs_ones (f ∘ x.args))

/-- Canonical `OperadModule O` structure on `GradMod O S` (`main.tex:549-554`). -/
def operadModule (O : Operad.{u}) (S : Type u) : OperadModule O (GradMod O S) where
  act {n} f gs :=
    ⟨flatSum n (fun i ↦ (gs i).arity),
     O.comp f (fun i ↦ (gs i).op),
     flatArgs (fun i ↦ (gs i).args)⟩
  act_comp {n} f {k} fs ss := by
    have harity :
        flatSum n (fun i ↦ flatSum (k i) (fun j ↦ (ss i j).arity)) =
          flatSum (flatSum n k) (fun z ↦ (flatArgs ss z).arity) :=
      ((flatSum_assoc k (fun z ↦ (flatArgs ss z).arity)).trans
        (flatSum_congr fun i ↦ flatSum_congr fun j ↦ by rw [flatArgs_flatIdx])).symm
    refine ext_heq harity ?_ ?_
    · refine ((O.comp_assoc f fs (fun z ↦ (flatArgs ss z).op)).trans ?_).symm
      refine Operad.comp_heq_congr O f
        (funext fun i ↦ flatSum_congr fun j ↦ by rw [flatArgs_flatIdx]) _ _ fun i ↦ ?_
      exact Operad.comp_heq_congr O (fs i)
        (funext fun j ↦ by rw [flatArgs_flatIdx]) _ _ fun j ↦ by rw [flatArgs_flatIdx]
    · refine ((flatArgs_assoc (k := k) (m := fun z ↦ (flatArgs ss z).arity)
        (fun z ↦ (flatArgs ss z).args)).trans ?_).symm
      refine (heq_of_ofFn_eq ?_).2
      rw [ofFn_flatArgs, ofFn_flatArgs]
      congr 2; funext i
      rw [ofFn_flatArgs, ofFn_flatArgs]
      congr 2; funext j
      rw [flatArgs_flatIdx]

end GradMod

end Papers.arxiv_2208_14724
