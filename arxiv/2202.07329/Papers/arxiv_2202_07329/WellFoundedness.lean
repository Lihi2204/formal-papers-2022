module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gratzer, Michael Shulman, Jonathan
   Sterling, "The directed plump ordering", arXiv:2202.07329 (v2),
   https://arxiv.org/abs/2202.07329. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07329.ContainerCoproduct
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Well-Foundedness and Container Closure for the Directed Plump Ordering

This module formalizes Section 3 ("Well-foundedness of the directed plump ordering") of Daniel
Gratzer, Michael Shulman, and Jonathan Sterling's paper *The directed plump ordering*
(`arXiv:2202.07329v2`), building directly on Section 1
(`Papers.arxiv_2202_07329.ContainerCoproduct`) and Section 2
(`PaperLib.Order.WellFounded.ListDomination`).

Specifically, we establish:

1. **Key accessibility lemma (`cov_wf_helper`, )** and
   **well-foundedness of `PlumpLT` (`plumpLT_wellFounded`)**:
   Using `List.DomLT WType.IsChild` (shown well-founded via `List.wellFounded_domLT` and
   `WType.wellFounded_isChild`), if `l : {l : List P.W // l ≠ []}` and
   `PlumpLE C u (foldLub C l)`, then `u` is `PlumpLT C`-accessible; specializing to `[u]` yields
   `WellFounded (PlumpLT C)`.
2. **Directed plump ordinals summary theorem (`directed_plump_theorem`,
   )**:
   For any container `P : PFunctor.{u, v}` with coproduct closure `C : CoprodClosure P`,
   `(P.W, PlumpLE C, PlumpLT C, lub C)` satisfies conditions (1)–(8):
   - (1) `PlumpLE` is reflexive and transitive;
   - (2) `PlumpLT` is transitive and well-founded;
   - (3) `PlumpLT u v → PlumpLE u v`;
   - (4) left and right flex (`u ≺ v ≤ w` or `u ≤ v ≺ w` implies `u ≺ w`);
   - (5) existence of a `PlumpLE`-least element whenever some `a : P.A` has empty arity;
   - (6) upper bounds in both `PlumpLE` and `PlumpLT` for arbitrary `P.B a`-indexed families;
   - (7) binary joins `u ⊔ v` satisfying `u ⊔ v ≤ w ↔ u ≤ w ∧ v ≤ w`;
   - (8) join preservation `u ≺ w → v ≺ w → u ⊔ v ≺ w`.
3. **Free coproduct closure of an arbitrary container (`listBranch`, `listPFunctor`,
   `listBranchEquiv`, `listCoprodClosure`,  & lines 351–365)**:
   Given an arbitrary container `P : PFunctor.{u, v}`, define `C = List P.A` and
   `D [] = PEmpty`, `D (a :: c) = P.B a ⊕ D c` (`listBranch`). We build canonical
   concatenation equivalences `D (c₁ ++ c₂) ≃ D c₁ ⊕ D c₂`, instantiate `listCoprodClosure P`,
   prove all eight conditions of  (with unconditional empty-shape least
   element `listBot`, and upper bounds in both `PlumpLE` and `PlumpLT` for both `D c`-families
   and original `P.B a`-families via `D [a] ≃ P.B a`), and exhibit concrete positive and negative
   witnesses on `(ℕ, Fin)` and `PUnit ⊳ Bool` containers.

## Main declarations

- `Papers.arxiv_2202_07329.cov_wf_helper`, `plumpLT_wellFounded`: Section 3 accessibility
  and well-foundedness of `PlumpLT`.
- `Papers.arxiv_2202_07329.plumpLE_least_of_empty`, `plumpLE_bound_family`,
  `plumpLT_bound_family`: least elements from empty arities and upper bounds for arbitrary
  `P.B a`-families.
- `Papers.arxiv_2202_07329.directed_plump_theorem`: items (1)–(8) of Theorem
  .
- `Papers.arxiv_2202_07329.listBranch`, `listPFunctor`, `listBranchEquiv`,
  `listCoprodClosure`, `listBot`, `listPFunctor_satisfies_directed_plump`,
  `listPFunctor_bound_orig_family`: inductive list closure of an arbitrary container satisfying
  all eight conditions of  (for both `D c`- and `P.B a`-families).
- `Papers.arxiv_2202_07329.natFinPFunctor`, `natFinCoprodClosure`,
  `natClosure_zero_plumpLT_one`, `natClosure_not_one_plumpLE_zero`,
  `natClosure_lub_strict_witness`, `listPFunctor_bool_nontrivial_witness`: non-vacuity and
  sharpness witnesses.

## Source correspondence

- `main.tex`:
  - `L294-299` (`NonEmptyList X`, `⨆ l`): `{l : List P.W // l ≠ []}`, `foldLub`.
  -  (`main.tex:301`): `cov_wf_helper`.
  - `L315-327` (well-foundedness of `≺`): `plumpLT_wellFounded`.
  -  (`main.tex:329-349`):
    `plumpLE_least_of_empty`, `plumpLE_bound_family`, `plumpLT_bound_family`,
    `directed_plump_theorem`.
  -  (`main.tex:68-95`) and `L351-365` (`C = List A`, `D [] = 0`,
    `D (a :: c) = B a + D c`): `listBranch`, `listPFunctor`, `listBranchEquiv`,
    `listCoprodClosure`, `listBot`, `listPFunctor_satisfies_directed_plump`,
    `listPFunctor_bound_orig_family`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_07329

universe u v

section WellFoundedness

variable {P : PFunctor.{u, v}} (C : CoprodClosure P)

private theorem cov_wf_helper_aux :
    ∀ (xs : List P.W) (hxs : xs ≠ []) (u : P.W),
      PlumpLE C u (foldLub C ⟨xs, hxs⟩) → Acc (PlumpLT C) u := by
  intro xs
  have hwf : WellFounded (fun l₁ l₂ : List P.W ↦ List.DomLT WType.IsChild l₁ l₂) :=
    List.wellFounded_domLT WType.wellFounded_isChild
  refine hwf.induction (C := fun xs ↦ ∀ (hxs : xs ≠ []) (u : P.W),
    PlumpLE C u (foldLub C ⟨xs, hxs⟩) → Acc (PlumpLT C) u) xs ?_
  intro xs ih hxs u hu
  refine Acc.intro u fun v hv ↦ ?_
  have hlt : PlumpLT C v (foldLub C ⟨xs, hxs⟩) := plumpLT_of_lt_of_le C hv hu
  obtain ⟨bs, hbs, hle_bs⟩ := (plumpLT_iff C).mp hlt
  let ys := bs.map (foldLub C ⟨xs, hxs⟩).children
  have hys : ys ≠ [] := fun h ↦ hbs (List.map_eq_nil_iff.mp h)
  have hdom : List.DomLT WType.IsChild ys xs := by
    refine (List.domLT_def WType.IsChild ys xs).mpr ⟨hxs, fun y hy ↦ ?_⟩
    obtain ⟨bf, _, rfl⟩ := List.mem_map.mp hy
    exact isChild_child_foldLub C hxs bf
  exact ih ys hdom hys v hle_bs

/-- Section 3 key accessibility lemma (`lem:cov-wf-helper`): for any non-empty list
`l : {l : List P.W // l ≠ []}` and tree `u : P.W`, if `PlumpLE C u (foldLub C l)`, then `u`
is `PlumpLT C`-accessible. -/
theorem cov_wf_helper (l : {l : List P.W // l ≠ []}) (u : P.W)
    (hu : PlumpLE C u (foldLub C l)) : Acc (PlumpLT C) u :=
  cov_wf_helper_aux C l.1 l.2 u hu

/-- Main well-foundedness theorem (Section 3): the strict directed plump ordering `PlumpLT C`
on `P.W` is well-founded. -/
theorem plumpLT_wellFounded : WellFounded (PlumpLT C) := by
  refine ⟨fun u ↦ ?_⟩
  refine cov_wf_helper C ⟨[u], List.cons_ne_nil u []⟩ u ?_
  rw [foldLub_singleton]
  exact plumpLE_refl C u

end WellFoundedness

section DirectedPlumpProperties

variable {P : PFunctor.{u, v}} (C : CoprodClosure P)

/-- Condition (5) of : if there exists a shape `a : P.A`
with empty arity (`IsEmpty (P.B a)`), then `(P.W, PlumpLE C)` has a least element. -/
theorem plumpLE_least_of_empty (a : P.A) (ha : IsEmpty (P.B a)) :
    ∃ bot : P.W, ∀ u : P.W, PlumpLE C bot u := by
  refine ⟨PFunctor.W.mk ⟨a, IsEmpty.elim' ha⟩, fun u ↦ ?_⟩
  refine PlumpLE.intro _ u fun b ↦ ?_
  exact (ha.false b).elim

/-- Condition (6a) of : for every shape `a : P.A` and every
`P.B a`-indexed family `f : P.B a → P.W`, the node `PFunctor.W.mk ⟨a, f⟩` is a `PlumpLE C`-upper
bound for `f`. -/
theorem plumpLE_bound_family (a : P.A) (f : P.B a → P.W) :
    ∃ ub : P.W, ∀ b : P.B a, PlumpLE C (f b) ub :=
  ⟨PFunctor.W.mk ⟨a, f⟩, fun b ↦ plumpLE_child C (PFunctor.W.mk ⟨a, f⟩) b⟩

/-- Condition (6b) of : for every shape `a : P.A` and every
`P.B a`-indexed family `f : P.B a → P.W`, the node `PFunctor.W.mk ⟨a, f⟩` is a `PlumpLT C`-upper
bound for `f`. -/
theorem plumpLT_bound_family (a : P.A) (f : P.B a → P.W) :
    ∃ ub : P.W, ∀ b : P.B a, PlumpLT C (f b) ub :=
  ⟨PFunctor.W.mk ⟨a, f⟩, fun b ↦ plumpLT_child C (PFunctor.W.mk ⟨a, f⟩) b⟩

/-- Theorem : for any container `P : PFunctor.{u, v}` with
coproduct closure `C : CoprodClosure P`, the well-founded tree type `P.W` equipped with `PlumpLE C`,
`PlumpLT C`, and `lub C` satisfies all eight axioms of the directed plump ordering. -/
theorem directed_plump_theorem :
    (∀ u : P.W, PlumpLE C u u) ∧
    (∀ u v w : P.W, PlumpLE C u v → PlumpLE C v w → PlumpLE C u w) ∧
    (∀ u v w : P.W, PlumpLT C u v → PlumpLT C v w → PlumpLT C u w) ∧
    WellFounded (PlumpLT C) ∧
    (∀ u v : P.W, PlumpLT C u v → PlumpLE C u v) ∧
    (∀ u v w : P.W, PlumpLT C u v → PlumpLE C v w → PlumpLT C u w) ∧
    (∀ u v w : P.W, PlumpLE C u v → PlumpLT C v w → PlumpLT C u w) ∧
    (∀ a : P.A, IsEmpty (P.B a) → ∃ bot : P.W, ∀ u : P.W, PlumpLE C bot u) ∧
    (∀ (a : P.A) (f : P.B a → P.W),
      (∃ ub : P.W, ∀ b : P.B a, PlumpLE C (f b) ub) ∧
      (∃ ub : P.W, ∀ b : P.B a, PlumpLT C (f b) ub)) ∧
    (∀ u v w : P.W, PlumpLE C (lub C u v) w ↔ PlumpLE C u w ∧ PlumpLE C v w) ∧
    (∀ u v w : P.W, PlumpLT C u w → PlumpLT C v w → PlumpLT C (lub C u v) w) :=
  ⟨plumpLE_refl C,
   fun _ _ _ ↦ plumpLE_trans C,
   fun _ _ _ ↦ plumpLT_trans C,
   plumpLT_wellFounded C,
   fun _ _ ↦ plumpLE_of_lt C,
   fun _ _ _ ↦ plumpLT_of_lt_of_le C,
   fun _ _ _ ↦ plumpLT_of_le_of_lt C,
   plumpLE_least_of_empty C,
   fun a f ↦ ⟨plumpLE_bound_family C a f, plumpLT_bound_family C a f⟩,
   fun _ _ _ ↦ lub_plumpLE_iff C,
   fun _ _ _ ↦ lub_plumpLT C⟩

/-- Literal equality-arity specialization of `directed_plump_theorem` matching
`B (a₁ ⊕̂ a₂) = B a₁ + B a₂` (`main.tex:331-334`) via `CoprodClosure.ofEq`. -/
theorem directed_plump_theorem_of_eq {P : PFunctor.{u, v}} (sumShape : P.A → P.A → P.A)
    (hB : ∀ a₁ a₂ : P.A, P.B (sumShape a₁ a₂) = (P.B a₁ ⊕ P.B a₂)) :
    let C := CoprodClosure.ofEq sumShape hB
    (∀ u : P.W, PlumpLE C u u) ∧
    (∀ u v w : P.W, PlumpLE C u v → PlumpLE C v w → PlumpLE C u w) ∧
    (∀ u v w : P.W, PlumpLT C u v → PlumpLT C v w → PlumpLT C u w) ∧
    WellFounded (PlumpLT C) ∧
    (∀ u v : P.W, PlumpLT C u v → PlumpLE C u v) ∧
    (∀ u v w : P.W, PlumpLT C u v → PlumpLE C v w → PlumpLT C u w) ∧
    (∀ u v w : P.W, PlumpLE C u v → PlumpLT C v w → PlumpLT C u w) ∧
    (∀ a : P.A, IsEmpty (P.B a) → ∃ bot : P.W, ∀ u : P.W, PlumpLE C bot u) ∧
    (∀ (a : P.A) (f : P.B a → P.W),
      (∃ ub : P.W, ∀ b : P.B a, PlumpLE C (f b) ub) ∧
      (∃ ub : P.W, ∀ b : P.B a, PlumpLT C (f b) ub)) ∧
    (∀ u v w : P.W, PlumpLE C (lub C u v) w ↔ PlumpLE C u w ∧ PlumpLE C v w) ∧
    (∀ u v w : P.W, PlumpLT C u w → PlumpLT C v w → PlumpLT C (lub C u v) w) :=
  directed_plump_theorem (CoprodClosure.ofEq sumShape hB)

end DirectedPlumpProperties

section FreeListClosure

/-- Inductive branching family `D` on `C = List P.A` defined by `D [] = PEmpty` and
`D (a :: c) = P.B a ⊕ D c` (`main.tex:353-360`). -/
@[expose] def listBranch (P : PFunctor.{u, v}) : List P.A → Type v
  | [] => PEmpty
  | a :: c => P.B a ⊕ listBranch P c

/-- Base case evaluation of `listBranch`. -/
@[simp, grind =]
theorem listBranch_nil (P : PFunctor.{u, v}) : listBranch P [] = PEmpty :=
  rfl

/-- Cons case evaluation of `listBranch`. -/
@[simp, grind =]
theorem listBranch_cons (P : PFunctor.{u, v}) (a : P.A) (c : List P.A) :
    listBranch P (a :: c) = (P.B a ⊕ listBranch P c) :=
  rfl

/-- The free list-closed polynomial functor `(C, D)` over `P` (`C = List P.A`, `D = listBranch P`).
-/
@[expose] def listPFunctor (P : PFunctor.{u, v}) : PFunctor.{u, v} where
  A := List P.A
  B := listBranch P

/-- Unfolding characterization of `(listPFunctor P).A`. -/
@[simp, grind =]
theorem listPFunctor_A (P : PFunctor.{u, v}) : (listPFunctor P).A = List P.A :=
  rfl

/-- Unfolding characterization of `(listPFunctor P).B`. -/
@[simp, grind =]
theorem listPFunctor_B (P : PFunctor.{u, v}) : (listPFunctor P).B = listBranch P :=
  rfl

/-- Canonical equivalence `listBranch P (c₁ ++ c₂) ≃ listBranch P c₁ ⊕ listBranch P c₂`. -/
@[expose] def listBranchEquiv (P : PFunctor.{u, v}) :
    ∀ c₁ c₂ : List P.A, listBranch P (c₁ ++ c₂) ≃ listBranch P c₁ ⊕ listBranch P c₂
  | [], c₂ =>
    { toFun := Sum.inr
      invFun := Sum.elim PEmpty.elim id
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by rcases y with e | x <;> [exact PEmpty.elim e; rfl] }
  | a :: c₁, c₂ =>
    (Equiv.sumCongr (Equiv.refl (P.B a)) (listBranchEquiv P c₁ c₂)).trans
      (Equiv.sumAssoc (P.B a) (listBranch P c₁) (listBranch P c₂)).symm

/-- Canonical coproduct closure `CoprodClosure (listPFunctor P)` with shape coproduct `List.append`.
-/
@[expose] def listCoprodClosure (P : PFunctor.{u, v}) : CoprodClosure (listPFunctor P) where
  sumShape := List.append
  sumEquiv := listBranchEquiv P

/-- Singleton equivalence `listBranch P [a] ≃ P.B a` relating original `P.B a`-families to
`(listPFunctor P).B [a]`-families. -/
@[expose] def listBranchSingletonEquiv (P : PFunctor.{u, v}) (a : P.A) :
    listBranch P [a] ≃ P.B a where
  toFun := Sum.elim id PEmpty.elim
  invFun := Sum.inl
  left_inv x := by rcases x with b | e <;> [rfl; exact PEmpty.elim e]
  right_inv _ := rfl

/-- Unconditional least element `listBot P` in `(listPFunctor P).W` labeled by the empty list `[]`.
-/
@[expose] def listBot (P : PFunctor.{u, v}) : (listPFunctor P).W :=
  PFunctor.W.mk ⟨[], PEmpty.elim⟩

/-- `listBot P` is least in `(listPFunctor P).W` under `PlumpLE`. -/
theorem listBot_plumpLE (P : PFunctor.{u, v}) (u : (listPFunctor P).W) :
    PlumpLE (listCoprodClosure P) (listBot P) u := by
  refine PlumpLE.intro _ u fun b ↦ ?_
  exact PEmpty.elim (show PEmpty from b)

/-- Upper bounds in `(listPFunctor P).W` for arbitrary original `P.B a`-indexed families under both
`PlumpLE` and `PlumpLT`. -/
theorem listPFunctor_bound_orig_family (P : PFunctor.{u, v}) (a : P.A)
    (f : P.B a → (listPFunctor P).W) :
    (∃ ub : (listPFunctor P).W,
      ∀ b : P.B a, PlumpLE (listCoprodClosure P) (f b) ub) ∧
    (∃ ub : (listPFunctor P).W,
      ∀ b : P.B a, PlumpLT (listCoprodClosure P) (f b) ub) := by
  let g : (listPFunctor P).B [a] → (listPFunctor P).W :=
    fun x ↦ f (listBranchSingletonEquiv P a x)
  let ub : (listPFunctor P).W := PFunctor.W.mk ⟨[a], g⟩
  refine ⟨⟨ub, fun b ↦ ?_⟩, ⟨ub, fun b ↦ ?_⟩⟩
  · have h := plumpLE_child (listCoprodClosure P) ub (Sum.inl b)
    exact h
  · have h := plumpLT_child (listCoprodClosure P) ub (Sum.inl b)
    exact h

/-- Verification of all requirements of  for `(listPFunctor P).W` (`C = List A`,
`D [] = 0`, `D (a :: c) = B a + D c`, `main.tex:351-365`): items (1)–(4), unconditional least
element (5), upper bounds (6) for both `D c`-families and original `P.B a`-families, and join
properties (7)–(8). -/
theorem listPFunctor_satisfies_directed_plump (P : PFunctor.{u, v}) :
    (∀ u : (listPFunctor P).W, PlumpLE (listCoprodClosure P) u u) ∧
    (∀ u v w : (listPFunctor P).W,
      PlumpLE (listCoprodClosure P) u v →
      PlumpLE (listCoprodClosure P) v w →
      PlumpLE (listCoprodClosure P) u w) ∧
    (∀ u v w : (listPFunctor P).W,
      PlumpLT (listCoprodClosure P) u v →
      PlumpLT (listCoprodClosure P) v w →
      PlumpLT (listCoprodClosure P) u w) ∧
    WellFounded (PlumpLT (listCoprodClosure P)) ∧
    (∀ u v : (listPFunctor P).W,
      PlumpLT (listCoprodClosure P) u v → PlumpLE (listCoprodClosure P) u v) ∧
    (∀ u v w : (listPFunctor P).W,
      PlumpLT (listCoprodClosure P) u v →
      PlumpLE (listCoprodClosure P) v w →
      PlumpLT (listCoprodClosure P) u w) ∧
    (∀ u v w : (listPFunctor P).W,
      PlumpLE (listCoprodClosure P) u v →
      PlumpLT (listCoprodClosure P) v w →
      PlumpLT (listCoprodClosure P) u w) ∧
    (∃ bot : (listPFunctor P).W, ∀ u : (listPFunctor P).W,
      PlumpLE (listCoprodClosure P) bot u) ∧
    (∀ (c : (listPFunctor P).A) (f : (listPFunctor P).B c → (listPFunctor P).W),
      (∃ ub : (listPFunctor P).W,
        ∀ b : (listPFunctor P).B c, PlumpLE (listCoprodClosure P) (f b) ub) ∧
      (∃ ub : (listPFunctor P).W,
        ∀ b : (listPFunctor P).B c, PlumpLT (listCoprodClosure P) (f b) ub)) ∧
    (∀ (a : P.A) (f : P.B a → (listPFunctor P).W),
      (∃ ub : (listPFunctor P).W,
        ∀ b : P.B a, PlumpLE (listCoprodClosure P) (f b) ub) ∧
      (∃ ub : (listPFunctor P).W,
        ∀ b : P.B a, PlumpLT (listCoprodClosure P) (f b) ub)) ∧
    (∀ u v w : (listPFunctor P).W,
      PlumpLE (listCoprodClosure P) (lub (listCoprodClosure P) u v) w ↔
        PlumpLE (listCoprodClosure P) u w ∧ PlumpLE (listCoprodClosure P) v w) ∧
    (∀ u v w : (listPFunctor P).W,
      PlumpLT (listCoprodClosure P) u w →
      PlumpLT (listCoprodClosure P) v w →
      PlumpLT (listCoprodClosure P) (lub (listCoprodClosure P) u v) w) := by
  let C := listCoprodClosure P
  exact
    ⟨plumpLE_refl C,
     fun _ _ _ ↦ plumpLE_trans C,
     fun _ _ _ ↦ plumpLT_trans C,
     plumpLT_wellFounded C,
     fun _ _ ↦ plumpLE_of_lt C,
     fun _ _ _ ↦ plumpLT_of_lt_of_le C,
     fun _ _ _ ↦ plumpLT_of_le_of_lt C,
     ⟨listBot P, listBot_plumpLE P⟩,
     fun c f ↦ ⟨plumpLE_bound_family C c f, plumpLT_bound_family C c f⟩,
     fun a f ↦ listPFunctor_bound_orig_family P a f,
     fun _ _ _ ↦ lub_plumpLE_iff C,
     fun _ _ _ ↦ lub_plumpLT C⟩

end FreeListClosure

section Witnesses

/-- Concrete `PFunctor` over `ℕ` whose shape `n : ℕ` has arity `Fin n`. -/
@[expose, reducible] def natFinPFunctor : PFunctor.{0, 0} :=
  ⟨ℕ, Fin⟩

/-- Canonical coproduct closure on `natFinPFunctor` using `finSumFinEquiv.symm`. -/
@[expose] def natFinCoprodClosure : CoprodClosure natFinPFunctor where
  sumShape := (· + ·)
  sumEquiv _ _ := finSumFinEquiv.symm

/-- Leaf tree `0` in `natFinPFunctor.W`. -/
@[expose] def natZeroTree : natFinPFunctor.W :=
  PFunctor.W.mk ⟨0, Fin.elim0⟩

/-- Successor tree `1` in `natFinPFunctor.W` with a single child `natZeroTree`. -/
@[expose] def natOneTree : natFinPFunctor.W :=
  PFunctor.W.mk ⟨1, fun _ ↦ natZeroTree⟩

/-- Positive non-vacuity witness: `natZeroTree ≺ natOneTree` in `natFinPFunctor.W`. -/
theorem natClosure_zero_plumpLT_one :
    PlumpLT natFinCoprodClosure natZeroTree natOneTree := by
  refine PlumpLT.intro natZeroTree natOneTree [(0 : Fin 1)] (List.cons_ne_nil _ []) ?_
  refine PlumpLE.intro natZeroTree _ fun b ↦ ?_
  exact Fin.elim0 (show Fin 0 from b)

/-- Negative witness: `¬ (natOneTree ≤ natZeroTree)` in `natFinPFunctor.W` (strict separation). -/
theorem natClosure_not_one_plumpLE_zero :
    ¬ PlumpLE natFinCoprodClosure natOneTree natZeroTree := by
  intro h
  have hlt : PlumpLT natFinCoprodClosure natZeroTree natZeroTree :=
    (plumpLE_iff natFinCoprodClosure).mp h (0 : Fin 1)
  obtain ⟨bs, hbs, _⟩ := (plumpLT_iff natFinCoprodClosure).mp hlt
  rcases List.exists_mem_of_ne_nil bs hbs with ⟨b, -⟩
  exact Fin.elim0 (show Fin 0 from b)

/-- Non-trivial join witness on `natFinPFunctor.W`: `lub` preserves `PlumpLT`. -/
theorem natClosure_lub_strict_witness :
    PlumpLT natFinCoprodClosure
      (lub natFinCoprodClosure natZeroTree natZeroTree) natOneTree :=
  lub_plumpLT natFinCoprodClosure natClosure_zero_plumpLT_one natClosure_zero_plumpLT_one

/-- Non-triviality witness for the free list closure `listPFunctor` instantiated on the
binary-branching container `PUnit ⊳ Bool` (which has no empty-arity shape originally):
`listBot` is strictly below the unary `[()]`-branching node over `listBot`. -/
theorem listPFunctor_bool_nontrivial_witness :
    let P : PFunctor.{0, 0} := ⟨PUnit, fun _ ↦ Bool⟩
    let u₀ := listBot P
    let u₁ : (listPFunctor P).W := PFunctor.W.mk ⟨[PUnit.unit], fun _ ↦ u₀⟩
    PlumpLT (listCoprodClosure P) u₀ u₁ ∧ ¬ PlumpLE (listCoprodClosure P) u₁ u₀ := by
  dsimp only
  constructor
  · refine PlumpLT.intro (listBot _) _ [Sum.inl true] (List.cons_ne_nil _ []) ?_
    refine PlumpLE.intro _ _ fun b ↦ ?_
    exact PEmpty.elim (show PEmpty from b)
  · intro h
    have hlt := (plumpLE_iff (listCoprodClosure ⟨PUnit, fun _ ↦ Bool⟩)).mp h (Sum.inl true)
    obtain ⟨bs, hbs, _⟩ := (plumpLT_iff _).mp hlt
    rcases List.exists_mem_of_ne_nil bs hbs with ⟨b, -⟩
    exact PEmpty.elim (show PEmpty from b)

end Witnesses

end Papers.arxiv_2202_07329
