module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiguang Feng, Xishun Zhao, "The Complexity
   and Expressive Power of Second-Order Extended Logic", arXiv:2209.04837,
   https://arxiv.org/abs/2209.04837. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04837.PosFO
public import Papers.arxiv_2209_04837.MultiIFPLFP
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Tauto

/-!
# Stage 2 (`MultiIFP ⊆ DATALOG^r`) and Theorem 2 (`DATALOG^r ≡ S-DATALOG^r ≡ FO(LFP)`)

This module completes the finite-structure collapse of `FO(LFP)` into `DATALOG^r` and proves
**Theorem 2 (`thm:D^rEqToS-D^rEqToLFP`)** of Section 3 of Feng and Zhao (`arXiv:2209.04837`):

* **Gurevich–Shelah Stage Comparison (`MultiIFP → DATALOG^r`)**: Using `PosFOFormula` and
  `PosFOSystem` from `Papers.arxiv_2209_04837.PosFO`, for any simultaneous inflationary
  fixed-point system `S : MultiIFP L (Fin free)` we construct a positive first-order system
  defining the stage-comparison relations `Le_{i,j}` (`|x|_i ≤ |y|_j`), `Lt_{i,j}`
  (`|x|_i < |y|_j`), and output `Out`, and prove soundness (via `OrderHom.lfp_le`) and completeness
  (by strong induction on stage rank) on all finite structures.
* **Theorem 2**: Combining `StratifiedFormula.ofDatalog`, `sdatalogR_to_foLFP`, `foLFP_to_multiIFP`,
  and `multiIFP_to_datalogR`, we prove that on all finite structures `DATALOG^r`, `S-DATALOG^r`,
  and `FO(LFP)` have identical expressive power.

## Main results

* `Papers.arxiv_2209_04837.multiIFP_to_datalogR`: Stage 2 (`MultiIFP ⊆ DATALOG^r` on finite
  structures).
* `Papers.arxiv_2209_04837.foLFP_to_datalogR`: Every checked `FO(LFP)` formula is equivalent on
  all finite structures to a `DATALOG^r` formula.
* `Papers.arxiv_2209_04837.thm2_datalogR_equiv_sdatalogR_equiv_foLFP`: **Theorem 2**.

## References

* S. Feng and X. Zhao, *The Complexity and Expressive Power of Second-Order Extended Logic*,
  Studies in Logic 5 (2012), 11–34, `arXiv:2209.04837`, Section 3, Theorem 2.
-/

public section

namespace Papers.arxiv_2209_04837

open FirstOrder Language Structure
open Cslib.Logic.FO

universe u v w

/-! ### Part 1: Gurevich–Shelah Stage Comparison (`MultiIFP ⊆ DATALOG^r` on Finite Structures) -/

section StageComparison

variable {L : Language.{u, v}}

/-- Cast a term in `addRels L ar` back to `L` (both languages share identical function symbols). -/
private def castAddRelsTerm {m : ℕ} {ar : Fin m → ℕ} {α : Type} :
    (addRels L ar).Term α → L.Term α
  | .var a => .var a
  | .func f ts => .func f (fun i => castAddRelsTerm (ts i))

private theorem realize_castAddRelsTerm {m : ℕ} {ar : Fin m → ℕ} {α : Type}
    {M : Type w} [L.Structure M] (R : RelInterp ar M) (v : α → M)
    (t : (addRels L ar).Term α) :
    (castAddRelsTerm t).realize v = @Term.realize (addRels L ar) M (addRelsStruct M R) α v t := by
  induction t with
  | var a => rfl
  | func f ts ih =>
      let _ : (addRels L ar).Structure M := addRelsStruct M R
      dsimp only [castAddRelsTerm, Term.realize]
      have hfun : ∀ xs, @Structure.funMap (addRels L ar) M (addRelsStruct M R) _ f xs =
          funMap f xs := fun _ => rfl
      rw [hfun]
      congr 1; funext i; exact ih i

/-- Convert an `(addRels L ar)` bounded formula to a `PosFOFormula` by pushing negation inward
and substituting `posAtom` / `negAtom` for positive / negative occurrences of added relations. -/
private def foToPosFO {m : ℕ} {ar : Fin m → ℕ} {V : Type} {baseAr : V → ℕ}
    (posAtom : ∀ {d : ℕ} (p : Fin m), (Fin (ar p) → L.Term (Fin d)) → PosFOFormula L baseAr d)
    (negAtom : ∀ {d : ℕ} (p : Fin m), (Fin (ar p) → L.Term (Fin d)) → PosFOFormula L baseAr d)
    {k : ℕ} (pos : Bool) :
    {n : ℕ} → (addRels L ar).BoundedFormula (Fin k) n → PosFOFormula L baseAr (k + n)
  | _, .falsum => if pos then .bot else .top
  | n, .equal t₁ t₂ =>
      let f : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
      .lit ⟨pos, .equal ((castAddRelsTerm t₁).relabel f) ((castAddRelsTerm t₂).relabel f)⟩
  | n, .rel r ts =>
      let f : Fin k ⊕ Fin n → Fin (k + n) := Sum.elim (Fin.castAdd n) (Fin.natAdd k)
      let ts' := fun j => (castAddRelsTerm (ts j)).relabel f
      match r with
      | .inl r₀ => .lit ⟨pos, .rel r₀ ts'⟩
      | .inr ⟨⟨p, hp⟩⟩ =>
          let args : Fin (ar p) → L.Term (Fin (k + n)) := fun j => ts' (Fin.cast hp j)
          if pos then posAtom p args else negAtom p args
  | n, .imp φ ψ =>
      if pos then
        .or (foToPosFO posAtom negAtom false (n := n) φ)
          (foToPosFO posAtom negAtom true (n := n) ψ)
      else
        .and (foToPosFO posAtom negAtom true (n := n) φ)
          (foToPosFO posAtom negAtom false (n := n) ψ)
  | n, .all φ =>
      if pos then .all (foToPosFO posAtom negAtom true (n := n + 1) φ)
      else .ex (foToPosFO posAtom negAtom false (n := n + 1) φ)

private theorem realize_foToPosFO {m : ℕ} {ar : Fin m → ℕ} {V : Type} {baseAr : V → ℕ}
    (posAtom : ∀ {d : ℕ} (p : Fin m), (Fin (ar p) → L.Term (Fin d)) → PosFOFormula L baseAr d)
    (negAtom : ∀ {d : ℕ} (p : Fin m), (Fin (ar p) → L.Term (Fin d)) → PosFOFormula L baseAr d)
    {M : Type w} [L.Structure M] (I : RelInterp baseAr M) (R : RelInterp ar M)
    {k : ℕ} (P : ∀ {n : ℕ}, (Fin (k + n) → M) → Prop)
    (hP_snoc : ∀ {n : ℕ} {w : Fin (k + n) → M} (y : M), P w → P (n := n + 1) (Fin.snoc w y))
    (hpos : ∀ {n : ℕ} (p : Fin m) (args : Fin (ar p) → L.Term (Fin (k + n)))
      (w : Fin (k + n) → M), P w →
      ((posAtom p args).Realize I w ↔ (fun j => (args j).realize w) ∈ R p))
    (hneg : ∀ {n : ℕ} (p : Fin m) (args : Fin (ar p) → L.Term (Fin (k + n)))
      (w : Fin (k + n) → M), P w →
      ((negAtom p args).Realize I w ↔ (fun j => (args j).realize w) ∉ R p)) :
    {n : ℕ} → (pos : Bool) → (φ : (addRels L ar).BoundedFormula (Fin k) n) →
    (v : Fin k → M) → (xs : Fin n → M) → P (Fin.append v xs) →
    ((foToPosFO posAtom negAtom pos φ).Realize I (Fin.append v xs) ↔
      (if pos then @BoundedFormula.Realize (addRels L ar) M (addRelsStruct M R) _ _ φ v xs
       else ¬ @BoundedFormula.Realize (addRels L ar) M (addRelsStruct M R) _ _ φ v xs))
  | _, pos, .falsum, _, _, _ => by
      let _ : (addRels L ar).Structure M := addRelsStruct M R
      cases pos <;>
        simp [foToPosFO, PosFOFormula.realize_top, PosFOFormula.realize_bot, BoundedFormula.Realize]
  | n, pos, .equal t₁ t₂, v, xs, _ => by
      let _ : (addRels L ar).Structure M := addRelsStruct M R
      have hf : Fin.append v xs ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd k) = Sum.elim v xs := by
        funext s; cases s <;> simp [Fin.append_left, Fin.append_right]
      cases pos <;>
        simp [foToPosFO, PosFOFormula.realize_lit, Literal.realize_mk, AtomFormula.realize_equal,
          BoundedFormula.Realize, Term.realize_relabel, hf, realize_castAddRelsTerm R]
  | n, pos, .rel r ts, v, xs, hPw => by
      let _ : (addRels L ar).Structure M := addRelsStruct M R
      have hf : Fin.append v xs ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd k) = Sum.elim v xs := by
        funext s; cases s <;> simp [Fin.append_left, Fin.append_right]
      cases r with
      | inl r₀ =>
          cases pos <;>
          · simp [foToPosFO, PosFOFormula.realize_lit, Literal.realize_mk, AtomFormula.realize_rel,
              BoundedFormula.Realize, Term.realize_relabel, hf, realize_castAddRelsTerm R]
            rfl
      | inr u =>
          rcases u with ⟨⟨p, hp⟩⟩
          subst hp
          have hargs : (fun j => (castAddRelsTerm (ts j)).realize
              (Fin.append v xs ∘ Sum.elim (Fin.castAdd n) (Fin.natAdd k))) =
              fun j => @Term.realize (addRels L ar) M (addRelsStruct M R) _
                (Sum.elim v xs) (ts j) := by
            funext j; rw [hf, realize_castAddRelsTerm R]
          cases pos
          · simp only [foToPosFO, Bool.false_eq_true, ↓reduceIte]
            rw [hneg p _ (Fin.append v xs) hPw]
            simp only [Term.realize_relabel, Fin.cast_refl, id_eq, hargs, BoundedFormula.Realize]
            rfl
          · simp only [foToPosFO, ↓reduceIte]
            rw [hpos p _ (Fin.append v xs) hPw]
            simp only [Term.realize_relabel, Fin.cast_refl, id_eq, hargs, BoundedFormula.Realize]
            rfl
  | n, pos, .imp φ ψ, v, xs, hPw => by
      cases pos
      · simp only [foToPosFO, Bool.false_eq_true, ↓reduceIte, PosFOFormula.realize_and]
        rw [realize_foToPosFO posAtom negAtom I R P hP_snoc hpos hneg true φ v xs hPw,
            realize_foToPosFO posAtom negAtom I R P hP_snoc hpos hneg false ψ v xs hPw]
        simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_imp]
        tauto
      · simp only [foToPosFO, ↓reduceIte, PosFOFormula.realize_or]
        rw [realize_foToPosFO posAtom negAtom I R P hP_snoc hpos hneg false φ v xs hPw,
            realize_foToPosFO posAtom negAtom I R P hP_snoc hpos hneg true ψ v xs hPw]
        simp only [Bool.false_eq_true, ↓reduceIte, BoundedFormula.realize_imp]
        tauto
  | n, pos, .all φ, v, xs, hPw => by
      cases pos
      · simp only [foToPosFO, Bool.false_eq_true, ↓reduceIte, PosFOFormula.realize_ex,
          BoundedFormula.realize_all, not_forall]
        refine exists_congr fun y => ?_
        rw [← PosFOFormula.append_snoc_eq]
        have hPy : P (Fin.append v (Fin.snoc xs y)) := by
          rw [PosFOFormula.append_snoc_eq]; exact hP_snoc y hPw
        simpa using realize_foToPosFO posAtom negAtom I R P hP_snoc hpos hneg false φ v
          (Fin.snoc xs y) hPy
      · simp only [foToPosFO, ↓reduceIte, PosFOFormula.realize_all, BoundedFormula.realize_all]
        refine forall_congr' fun y => ?_
        rw [← PosFOFormula.append_snoc_eq]
        have hPy : P (Fin.append v (Fin.snoc xs y)) := by
          rw [PosFOFormula.append_snoc_eq]; exact hP_snoc y hPw
        simpa using realize_foToPosFO posAtom negAtom I R P hP_snoc hpos hneg true φ v
          (Fin.snoc xs y) hPy

/-- Stage-comparison IDB symbols for a `MultiIFP` with `m` relations:
`Le (i, j)`, `Lt (i, j)`, and `Out`. -/
private abbrev SCVar (m : ℕ) : Type := (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ Unit

private abbrev scArity (free : ℕ) {m : ℕ} (ar : Fin m → ℕ) : SCVar m → ℕ
  | .inl (i, j) => free + ar i + ar j
  | .inr (.inl (i, j)) => free + ar i + ar j
  | .inr (.inr ()) => free

/-- Evaluate an `(addRels L ar)` formula at stage `0` (`R = ⊥`). -/
private def evalAtZero {m : ℕ} {ar : Fin m → ℕ} {V : Type} {baseAr : V → ℕ} {k : ℕ}
    (pos : Bool) (φ : (addRels L ar).Formula (Fin k)) : PosFOFormula L baseAr k :=
  foToPosFO (fun _ _ => .bot) (fun _ _ => .top) pos φ

private theorem realize_evalAtZero {m : ℕ} {ar : Fin m → ℕ} {V : Type} {baseAr : V → ℕ}
    {k : ℕ} {M : Type w} [L.Structure M] (I : RelInterp baseAr M)
    (pos : Bool) (φ : (addRels L ar).Formula (Fin k)) (v : Fin k → M) :
    (evalAtZero pos φ).Realize I v ↔
      (if pos then @Formula.Realize (addRels L ar) M (addRelsStruct M ⊥) _ φ v
       else ¬ @Formula.Realize (addRels L ar) M (addRelsStruct M ⊥) _ φ v) := by
  have h := realize_foToPosFO (baseAr := baseAr) (fun _ _ => .bot) (fun _ _ => .top)
    I (⊥ : RelInterp ar M) (k := k) (fun _ => True) (fun _ _ => trivial)
    (fun _ _ _ _ => by simp [PosFOFormula.realize_bot])
    (fun _ _ _ _ => by simp [PosFOFormula.realize_top])
    pos φ v Fin.elim0 trivial
  have happ : Fin.append v (Fin.elim0 : Fin 0 → M) = v := by
    funext i; exact Fin.append_left v Fin.elim0 i
  rw [happ] at h
  exact h

/-- Evaluate an `(addRels L ar)` formula `φ` (in `k` free variables) at the stage of witness
`(r, w)`, inside a variable context starting with `(v : Fin free, w : Fin (ar r), x : Fin k)`. -/
private def evalAt {free m : ℕ} {ar : Fin m → ℕ} (r : Fin m) {k : ℕ}
    (pos : Bool) (φ : (addRels L ar).Formula (Fin k)) :
    PosFOFormula L (scArity free ar) (free + ar r + k) :=
  let φ' : (addRels L ar).Formula (Fin (free + ar r + k)) :=
    φ.relabel (Fin.natAdd (free + ar r))
  foToPosFO
    (baseAr := scArity free ar)
    (k := free + ar r + k)
    (n := 0)
    (fun {d} p args =>
      if h : free + ar r ≤ d then
        .idb (.inl (p, r)) (fun idx =>
          Fin.addCases (m := free + ar p) (n := ar r)
            (fun ab => Fin.addCases (m := free) (n := ar p)
              (fun c => Term.var ⟨c.val, by omega⟩)
              (fun q => args q) ab)
            (fun q => Term.var ⟨free + q.val, by omega⟩) idx)
      else .bot)
    (fun {d} p args =>
      if h : free + ar r ≤ d then
        .idb (.inr (.inl (r, p))) (fun idx =>
          Fin.addCases (m := free + ar r) (n := ar p)
            (fun ab => Fin.addCases (m := free) (n := ar r)
              (fun c => Term.var ⟨c.val, by omega⟩)
              (fun q => Term.var ⟨free + q.val, by omega⟩) ab)
            (fun q => args q) idx)
      else .bot)
    pos φ'

/-- Convenience constructor for `Le_{i, j}(v, x, y)` in context `(v : Fin free, x : Fin (ar i),
y : Fin (ar j))`. -/
private def mkLe {free m : ℕ} {ar : Fin m → ℕ} {d : ℕ} (i j : Fin m)
    (tv : Fin free → L.Term (Fin d))
    (tx : Fin (ar i) → L.Term (Fin d))
    (ty : Fin (ar j) → L.Term (Fin d)) : PosFOFormula L (scArity free ar) d :=
  .idb (.inl (i, j)) (Fin.append (Fin.append tv tx) ty)

/-- Convenience constructor for `Lt_{i, j}(v, x, y)`. -/
private def mkLt {free m : ℕ} {ar : Fin m → ℕ} {d : ℕ} (i j : Fin m)
    (tv : Fin free → L.Term (Fin d))
    (tx : Fin (ar i) → L.Term (Fin d))
    (ty : Fin (ar j) → L.Term (Fin d)) : PosFOFormula L (scArity free ar) d :=
  .idb (.inr (.inl (i, j))) (Fin.append (Fin.append tv tx) ty)

/-- The Gurevich–Shelah Stage-Comparison `PosFOSystem` for `S : MultiIFP L (Fin free)`. -/
private def scSystem {free : ℕ} (S : MultiIFP L (Fin free)) :
    PosFOSystem L (SCVar S.numRel) where
  arity := scArity free S.arity
  body
    | .inl (i, j) =>
        -- Context: `(v : Fin free, x : Fin (ar i), y : Fin (ar j))`
        let stepI : (addRels L S.arity).Formula (Fin (free + S.arity i)) :=
          (S.stepForm i).relabel (Sum.elim (Fin.castAdd (S.arity i)) (Fin.natAdd free))
        let baseBranch : PosFOFormula L (scArity free S.arity) (free + S.arity i + S.arity j) :=
          (evalAtZero true stepI).relabel (Fin.castAdd (S.arity j))
        let indBranches := (List.finRange S.numRel).map fun k =>
          -- Context with `w : Fin (ar k)` appended: `free + ar i + ar j + ar k`
          let d := free + S.arity i + S.arity j + S.arity k
          let tv : Fin free → L.Term (Fin d) :=
            fun c => Term.var (Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
              (Fin.castAdd (S.arity i) c)))
          let tw : Fin (S.arity k) → L.Term (Fin d) :=
            fun q => Term.var (Fin.natAdd (free + S.arity i + S.arity j) q)
          let ty : Fin (S.arity j) → L.Term (Fin d) :=
            fun q => Term.var (Fin.castAdd (S.arity k) (Fin.natAdd (free + S.arity i) q))
          let mapEval : Fin (free + S.arity k + (free + S.arity i)) → Fin d :=
            Fin.addCases (m := free + S.arity k) (n := free + S.arity i)
              (Fin.addCases (m := free) (n := S.arity k)
                (fun c => Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
                  (Fin.castAdd (S.arity i) c)))
                (fun q => Fin.natAdd (free + S.arity i + S.arity j) q))
              (Fin.addCases (m := free) (n := S.arity i)
                (fun c => Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
                  (Fin.castAdd (S.arity i) c)))
                (fun q => Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
                  (Fin.natAdd free q))))
          PosFOFormula.exs (S.arity k)
            (.and (mkLt k j tv tw ty) ((evalAt k true stepI).relabel mapEval))
        .or baseBranch (PosFOFormula.bigOr indBranches)
    | .inr (.inl (i, j)) =>
        -- Context: `(v : Fin free, x : Fin (ar i), y : Fin (ar j))`
        let d0 := free + S.arity i + S.arity j
        let stepJ : (addRels L S.arity).Formula (Fin (free + S.arity j)) :=
          (S.stepForm j).relabel (Sum.elim (Fin.castAdd (S.arity j)) (Fin.natAdd free))
        let tv0 : Fin free → L.Term (Fin d0) :=
          fun c => Term.var (Fin.castAdd (S.arity j) (Fin.castAdd (S.arity i) c))
        let tx0 : Fin (S.arity i) → L.Term (Fin d0) :=
          fun q => Term.var (Fin.castAdd (S.arity j) (Fin.natAdd free q))
        let mapZero : Fin (free + S.arity j) → Fin d0 :=
          Fin.addCases (m := free) (n := S.arity j)
            (fun c => Fin.castAdd (S.arity j) (Fin.castAdd (S.arity i) c))
            (fun q => Fin.natAdd (free + S.arity i) q)
        let checks := (List.finRange S.numRel).map fun k =>
          let d := d0 + S.arity k
          let tv : Fin free → L.Term (Fin d) :=
            fun c => Term.var (Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
              (Fin.castAdd (S.arity i) c)))
          let tx : Fin (S.arity i) → L.Term (Fin d) :=
            fun q => Term.var (Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
              (Fin.natAdd free q)))
          let tw : Fin (S.arity k) → L.Term (Fin d) :=
            fun q => Term.var (Fin.natAdd d0 q)
          let mapEval : Fin (free + S.arity k + (free + S.arity j)) → Fin d :=
            Fin.addCases (m := free + S.arity k) (n := free + S.arity j)
              (Fin.addCases (m := free) (n := S.arity k)
                (fun c => Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
                  (Fin.castAdd (S.arity i) c)))
                (fun q => Fin.natAdd d0 q))
              (Fin.addCases (m := free) (n := S.arity j)
                (fun c => Fin.castAdd (S.arity k) (Fin.castAdd (S.arity j)
                  (Fin.castAdd (S.arity i) c)))
                (fun q => Fin.castAdd (S.arity k) (Fin.natAdd (free + S.arity i) q)))
          PosFOFormula.alls (S.arity k)
            (.or (mkLe i k tv tx tw) ((evalAt k false stepJ).relabel mapEval))
        .and (mkLe i i tv0 tx0 tx0)
          (.and ((evalAtZero false stepJ).relabel mapZero) (PosFOFormula.bigAnd checks))
    | .inr (.inr ()) =>
        -- Context: `(v : Fin free)`
        -- Branch 0: `R_∞ = ⊥` and `postForm` holds at `⊥`
        let allEmptyChecks := (List.finRange S.numRel).map fun k =>
          let stepK : (addRels L S.arity).Formula (Fin (free + S.arity k)) :=
            (S.stepForm k).relabel (Sum.elim (Fin.castAdd (S.arity k)) (Fin.natAdd free))
          PosFOFormula.alls (S.arity k) (evalAtZero false stepK)
        let branchZero : PosFOFormula L (scArity free S.arity) free :=
          .and (PosFOFormula.bigAnd allEmptyChecks) (evalAtZero true S.postForm)
        -- Branch 1: `∃ k w`, `w ∈ R_∞ k`, `R_{|w|_k}` is a fixed point with `postForm`
        let maxBranches := (List.finRange S.numRel).map fun k =>
          let d1 := free + S.arity k
          let tv1 : Fin free → L.Term (Fin d1) := fun c => Term.var (Fin.castAdd (S.arity k) c)
          let tw1 : Fin (S.arity k) → L.Term (Fin d1) := fun q => Term.var (Fin.natAdd free q)
          let closedChecks := (List.finRange S.numRel).map fun p =>
            let d2 := d1 + S.arity p
            let stepP : (addRels L S.arity).Formula (Fin (free + S.arity p)) :=
              (S.stepForm p).relabel (Sum.elim (Fin.castAdd (S.arity p)) (Fin.natAdd free))
            let tv2 : Fin free → L.Term (Fin d2) :=
              fun c => Term.var (Fin.castAdd (S.arity p) (Fin.castAdd (S.arity k) c))
            let tw2 : Fin (S.arity k) → L.Term (Fin d2) :=
              fun q => Term.var (Fin.castAdd (S.arity p) (Fin.natAdd free q))
            let tz2 : Fin (S.arity p) → L.Term (Fin d2) :=
              fun q => Term.var (Fin.natAdd d1 q)
            let mapEvalP : Fin (free + S.arity k + (free + S.arity p)) → Fin d2 :=
              Fin.addCases (m := free + S.arity k) (n := free + S.arity p)
                (Fin.addCases (m := free) (n := S.arity k)
                  (fun c => Fin.castAdd (S.arity p) (Fin.castAdd (S.arity k) c))
                  (fun q => Fin.castAdd (S.arity p) (Fin.natAdd free q)))
                (Fin.addCases (m := free) (n := S.arity p)
                  (fun c => Fin.castAdd (S.arity p) (Fin.castAdd (S.arity k) c))
                  (fun q => Fin.natAdd d1 q))
            PosFOFormula.alls (S.arity p)
              (.or (mkLe p k tv2 tz2 tw2) ((evalAt k false stepP).relabel mapEvalP))
          let mapPost : Fin (free + S.arity k + free) → Fin d1 :=
            Fin.addCases (m := free + S.arity k) (n := free)
              id (fun c => Fin.castAdd (S.arity k) c)
          PosFOFormula.exs (S.arity k)
            (.and (mkLe k k tv1 tw1 tw1)
              (.and (PosFOFormula.bigAnd closedChecks)
                ((evalAt k true S.postForm).relabel mapPost)))
        .or branchZero (PosFOFormula.bigOr maxBranches)

private theorem sc_append_split {M : Type w} {a b : ℕ} (t : Fin (a + b) → M) :
    t = Fin.append (t ∘ Fin.castAdd b) (t ∘ Fin.natAdd a) := by
  funext i
  refine Fin.addCases (m := a) (n := b) (fun p => by simp [Fin.append_left])
    (fun q => by simp [Fin.append_right]) i

private theorem sc_evalAt_realize {free m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (I : RelInterp (scArity free ar) M) (R : RelInterp ar M)
    (r : Fin m) (v : Fin free → M) (w : Fin (ar r) → M)
    (hLe : ∀ p (z : Fin (ar p) → M),
      Fin.append (Fin.append v z) w ∈ I (.inl (p, r)) ↔ z ∈ R p)
    (hLt : ∀ p (z : Fin (ar p) → M),
      Fin.append (Fin.append v w) z ∈ I (.inr (.inl (r, p))) ↔ z ∉ R p)
    {k : ℕ} (pos : Bool) (φ : (addRels L ar).Formula (Fin k)) (x : Fin k → M) :
    (evalAt r pos φ).Realize I (Fin.append (Fin.append v w) x) ↔
      (if pos then @Formula.Realize (addRels L ar) M (addRelsStruct M R) _ φ x
       else ¬ @Formula.Realize (addRels L ar) M (addRelsStruct M R) _ φ x) := by
  let P : ∀ {n : ℕ}, (Fin (free + ar r + k + n) → M) → Prop :=
    fun {n} u =>
      (∀ c : Fin free, u ⟨c.val, by omega⟩ = v c) ∧
      (∀ q : Fin (ar r), u ⟨free + q.val, by omega⟩ = w q)
  have hP_snoc : ∀ {n : ℕ} {u : Fin (free + ar r + k + n) → M} (y : M),
      P u → P (n := n + 1) (Fin.snoc u y) := by
    intro n u y ⟨hv, hw⟩
    refine ⟨fun c => ?_, fun q => ?_⟩
    · have h1 : (⟨c.val, by omega⟩ : Fin (free + ar r + k + n + 1)) =
          (⟨c.val, by omega⟩ : Fin (free + ar r + k + n)).castSucc := Fin.ext rfl
      rw [h1, Fin.snoc_castSucc]; exact hv c
    · have h2 : (⟨free + q.val, by omega⟩ : Fin (free + ar r + k + n + 1)) =
          (⟨free + q.val, by omega⟩ : Fin (free + ar r + k + n)).castSucc := Fin.ext rfl
      rw [h2, Fin.snoc_castSucc]; exact hw q
  have hP0 : P (Fin.append (Fin.append (Fin.append v w) x) (Fin.elim0 : Fin 0 → M)) := by
    refine ⟨fun c => ?_, fun q => ?_⟩
    · have hc : (⟨c.val, by omega⟩ : Fin (free + ar r + k + 0)) =
          Fin.castAdd 0 (Fin.castAdd k (Fin.castAdd (ar r) c)) := Fin.ext rfl
      rw [hc, Fin.append_left, Fin.append_left, Fin.append_left]
    · have hq : (⟨free + q.val, by omega⟩ : Fin (free + ar r + k + 0)) =
          Fin.castAdd 0 (Fin.castAdd k (Fin.natAdd free q)) := Fin.ext rfl
      rw [hq, Fin.append_left, Fin.append_left, Fin.append_right]
  have hmain := realize_foToPosFO
    (baseAr := scArity free ar)
    (fun {d} p args =>
      if h : free + ar r ≤ d then
        .idb (.inl (p, r)) (fun idx =>
          Fin.addCases (m := free + ar p) (n := ar r)
            (fun ab => Fin.addCases (m := free) (n := ar p)
              (fun c => Term.var ⟨c.val, by omega⟩)
              (fun q => args q) ab)
            (fun q => Term.var ⟨free + q.val, by omega⟩) idx)
      else .bot)
    (fun {d} p args =>
      if h : free + ar r ≤ d then
        .idb (.inr (.inl (r, p))) (fun idx =>
          Fin.addCases (m := free + ar r) (n := ar p)
            (fun ab => Fin.addCases (m := free) (n := ar r)
              (fun c => Term.var ⟨c.val, by omega⟩)
              (fun q => Term.var ⟨free + q.val, by omega⟩) ab)
            (fun q => args q) idx)
      else .bot)
    I R P hP_snoc
    (fun {n} p args u ⟨huv, huw⟩ => by
      have hd : free + ar r ≤ free + ar r + k + n := by omega
      simp only [hd, ↓reduceDIte]
      rw [PosFOFormula.realize_idb]
      have harg : (fun idx => Term.realize u
          (Fin.addCases (m := free + ar p) (n := ar r)
            (fun ab => Fin.addCases (m := free) (n := ar p)
              (fun c => Term.var ⟨c.val, by omega⟩) (fun q => args q) ab)
            (fun q => Term.var ⟨free + q.val, by omega⟩) idx)) =
          Fin.append (Fin.append v (fun q => (args q).realize u)) w := by
        funext idx
        refine Fin.addCases (m := free + ar p) (n := ar r) (fun ab => ?_) (fun q => ?_) idx
        · rw [Fin.addCases_left, Fin.append_left]
          refine Fin.addCases (m := free) (n := ar p) (fun c => ?_) (fun q => ?_) ab
          · simp [Fin.append_left, huv c]
          · simp [Fin.append_right]
        · simp [Fin.addCases_right, Fin.append_right, huw q]
      rw [harg, hLe p])
    (fun {n} p args u ⟨huv, huw⟩ => by
      have hd : free + ar r ≤ free + ar r + k + n := by omega
      simp only [hd, ↓reduceDIte]
      rw [PosFOFormula.realize_idb]
      have harg : (fun idx => Term.realize u
          (Fin.addCases (m := free + ar r) (n := ar p)
            (fun ab => Fin.addCases (m := free) (n := ar r)
              (fun c => Term.var ⟨c.val, by omega⟩)
              (fun q => Term.var ⟨free + q.val, by omega⟩) ab)
            (fun q => args q) idx)) =
          Fin.append (Fin.append v w) (fun q => (args q).realize u) := by
        funext idx
        refine Fin.addCases (m := free + ar r) (n := ar p) (fun ab => ?_) (fun q => ?_) idx
        · rw [Fin.addCases_left, Fin.append_left]
          refine Fin.addCases (m := free) (n := ar r) (fun c => ?_) (fun q => ?_) ab
          · simp [Fin.append_left, huv c]
          · simp [Fin.append_right, huw q]
        · simp [Fin.addCases_right, Fin.append_right]
      rw [harg, hLt p])
    pos (φ.relabel (Fin.natAdd (free + ar r))) (Fin.append (Fin.append v w) x) Fin.elim0 hP0
  have happ : Fin.append (Fin.append (Fin.append v w) x) (Fin.elim0 : Fin 0 → M) =
      Fin.append (Fin.append v w) x := by
    funext i; exact Fin.append_left _ Fin.elim0 i
  rw [happ] at hmain
  have hrel : @Formula.Realize (addRels L ar) M (addRelsStruct M R) _
      (φ.relabel (Fin.natAdd (free + ar r))) (Fin.append (Fin.append v w) x) ↔
      @Formula.Realize (addRels L ar) M (addRelsStruct M R) _ φ x := by
    rw [@Formula.realize_relabel (addRels L ar) M (addRelsStruct M R)]
    have hc : Fin.append (Fin.append v w) x ∘ Fin.natAdd (free + ar r) = x := by
      funext q; exact Fin.append_right (Fin.append v w) x q
    rw [hc]
  have h0 : (Fin.elim0 : Fin 0 → M) = default := Subsingleton.elim _ _
  rw [h0] at hmain
  dsimp only [evalAt]
  change (PosFOFormula.Realize I _ (Fin.append (Fin.append v w) x)) ↔ _ at hmain
  rw [show @BoundedFormula.Realize (addRels L ar) M (addRelsStruct M R) _ 0
      (φ.relabel (Fin.natAdd (free + ar r))) (Fin.append (Fin.append v w) x) default =
      @Formula.Realize (addRels L ar) M (addRelsStruct M R) _
        (φ.relabel (Fin.natAdd (free + ar r))) (Fin.append (Fin.append v w) x) from rfl,
    hrel] at hmain
  exact hmain

private theorem sc_evalAt_relabel_realize {free m : ℕ} {ar : Fin m → ℕ} {M : Type w} [L.Structure M]
    (I : RelInterp (scArity free ar) M) (R : RelInterp ar M)
    (r : Fin m) (v : Fin free → M) (w : Fin (ar r) → M)
    (hLe : ∀ p (z : Fin (ar p) → M),
      Fin.append (Fin.append v z) w ∈ I (.inl (p, r)) ↔ z ∈ R p)
    (hLt : ∀ p (z : Fin (ar p) → M),
      Fin.append (Fin.append v w) z ∈ I (.inr (.inl (r, p))) ↔ z ∉ R p)
    {k d : ℕ} (pos : Bool) (φ : (addRels L ar).Formula (Fin k))
    (f : Fin (free + ar r + k) → Fin d) (u : Fin d → M) (x : Fin k → M)
    (hf : u ∘ f = Fin.append (Fin.append v w) x) :
    ((evalAt r pos φ).relabel f).Realize I u ↔
      (if pos then @Formula.Realize (addRels L ar) M (addRelsStruct M R) _ φ x
       else ¬ @Formula.Realize (addRels L ar) M (addRelsStruct M R) _ φ x) := by
  rw [PosFOFormula.realize_relabel, hf]
  exact sc_evalAt_realize I R r v w hLe hLt pos φ x

private theorem realize_evalAtZero_relabel {m : ℕ} {ar : Fin m → ℕ} {V : Type} {baseAr : V → ℕ}
    {k d : ℕ} {M : Type w} [L.Structure M] (I : RelInterp baseAr M)
    (pos : Bool) (φ : (addRels L ar).Formula (Fin k))
    (f : Fin k → Fin d) (u : Fin d → M) (v : Fin k → M) (hf : u ∘ f = v) :
    ((evalAtZero pos φ).relabel f).Realize I u ↔
      (if pos then @Formula.Realize (addRels L ar) M (addRelsStruct M ⊥) _ φ v
       else ¬ @Formula.Realize (addRels L ar) M (addRelsStruct M ⊥) _ φ v) := by
  rw [PosFOFormula.realize_relabel, hf]
  exact realize_evalAtZero I pos φ v

private theorem sc_realize_mkLe {free m : ℕ} {ar : Fin m → ℕ} {d : ℕ} {M : Type w}
    [L.Structure M] (I : RelInterp (scArity free ar) M) (i j : Fin m)
    (tv : Fin free → L.Term (Fin d)) (tx : Fin (ar i) → L.Term (Fin d))
    (ty : Fin (ar j) → L.Term (Fin d)) (u : Fin d → M) :
    (mkLe i j tv tx ty).Realize I u ↔
      Fin.append (Fin.append (fun c => (tv c).realize u) (fun q => (tx q).realize u))
        (fun q => (ty q).realize u) ∈ I (.inl (i, j)) := by
  dsimp only [mkLe]
  rw [PosFOFormula.realize_idb]
  have h : (fun idx => (Fin.append (Fin.append tv tx) ty idx).realize u) =
      Fin.append (Fin.append (fun c => (tv c).realize u) (fun q => (tx q).realize u))
        (fun q => (ty q).realize u) := by
    funext idx
    refine Fin.addCases (m := free + ar i) (n := ar j) (fun ab => ?_) (fun q => ?_) idx
    · rw [Fin.append_left, Fin.append_left]
      refine Fin.addCases (m := free) (n := ar i) (fun c => by simp [Fin.append_left])
        (fun q => by simp [Fin.append_right]) ab
    · simp [Fin.append_right]
  rw [h]

private theorem sc_realize_mkLt {free m : ℕ} {ar : Fin m → ℕ} {d : ℕ} {M : Type w}
    [L.Structure M] (I : RelInterp (scArity free ar) M) (i j : Fin m)
    (tv : Fin free → L.Term (Fin d)) (tx : Fin (ar i) → L.Term (Fin d))
    (ty : Fin (ar j) → L.Term (Fin d)) (u : Fin d → M) :
    (mkLt i j tv tx ty).Realize I u ↔
      Fin.append (Fin.append (fun c => (tv c).realize u) (fun q => (tx q).realize u))
        (fun q => (ty q).realize u) ∈ I (.inr (.inl (i, j))) := by
  dsimp only [mkLt]
  rw [PosFOFormula.realize_idb]
  have h : (fun idx => (Fin.append (Fin.append tv tx) ty idx).realize u) =
      Fin.append (Fin.append (fun c => (tv c).realize u) (fun q => (tx q).realize u))
        (fun q => (ty q).realize u) := by
    funext idx
    refine Fin.addCases (m := free + ar i) (n := ar j) (fun ab => ?_) (fun q => ?_) idx
    · rw [Fin.append_left, Fin.append_left]
      refine Fin.addCases (m := free) (n := ar i) (fun c => by simp [Fin.append_left])
        (fun q => by simp [Fin.append_right]) ab
    · simp [Fin.append_right]
  rw [h]

/-- **Stage 2 (`MultiIFP ⊆ DATALOG^r` on finite structures)**: Every simultaneous inflationary
fixed-point system `MultiIFP L (Fin free)` is equivalent on all finite structures to a `DATALOG^r`
formula, via Gurevich–Shelah Stage Comparison. -/
theorem multiIFP_to_datalogR {free : ℕ} (S : MultiIFP L (Fin free)) :
    ∃ F : DatalogFormula L free,
      F.prog.IsDatalogR ∧
      ∀ (M : Type w) [L.Structure M] [Finite M] (v : Fin free → M),
        F.Realize v ↔ S.Realize v := by
  obtain ⟨F, hDR, hF⟩ := (scSystem S).to_datalogR (.inr (.inr ()))
  refine ⟨(F : DatalogFormula L free), hDR, fun M _ _ v => (hF M v).trans ?_⟩
  classical
  -- Canonical stage-comparison interpretation on `(M, v)`
  let st (v' : Fin free → M) (n : ℕ) : RelInterp S.arity M := S.stage M v' n
  let fix (v' : Fin free → M) : RelInterp S.arity M := S.fixpoint M v'
  have hst_mono : ∀ v', Monotone (st v') := fun v' => S.stage_monotone M v'
  have hst_le_fix : ∀ v' n, st v' n ≤ fix v' := fun v' n => S.stage_le_fixpoint M v' n
  have hmem_fix : ∀ v' i x, x ∈ fix v' i ↔ ∃ n, x ∈ st v' n i := by
    intro v' i x
    have hN := S.stage_eq_fixpoint_of_finite M v'
    exact ⟨fun hx => ⟨S.finiteBound M, by dsimp only [st, fix] at *; rw [hN]; exact hx⟩,
           fun ⟨n, hn⟩ => hst_le_fix v' n i hn⟩
  let Canon : RelInterp (scArity free S.arity) M
    | .inl (i, j) => {t |
        let vx := t ∘ Fin.castAdd (S.arity j)
        let v' := vx ∘ Fin.castAdd (S.arity i)
        let x := vx ∘ Fin.natAdd free
        let y := t ∘ Fin.natAdd (free + S.arity i)
        ∃ n : ℕ, x ∈ st v' (n + 1) i ∧ y ∉ st v' n j}
    | .inr (.inl (i, j)) => {t |
        let vx := t ∘ Fin.castAdd (S.arity j)
        let v' := vx ∘ Fin.castAdd (S.arity i)
        let x := vx ∘ Fin.natAdd free
        let y := t ∘ Fin.natAdd (free + S.arity i)
        ∃ n : ℕ, x ∈ st v' n i ∧ y ∉ st v' n j}
    | .inr (.inr ()) => {v' | S.Realize v'}
  have hCanonLe : ∀ i j v' x y,
      Fin.append (Fin.append v' x) y ∈ Canon (.inl (i, j)) ↔
        ∃ n : ℕ, x ∈ st v' (n + 1) i ∧ y ∉ st v' n j := by
    intro i j v' x y
    change (∃ n, _ ∧ _) ↔ _
    have h1 : (Fin.append (Fin.append v' x) y ∘ Fin.castAdd (S.arity j)) ∘
        Fin.castAdd (S.arity i) = v' := by funext c; simp [Fin.append_left]
    have h2 : (Fin.append (Fin.append v' x) y ∘ Fin.castAdd (S.arity j)) ∘
        Fin.natAdd free = x := by funext q; simp [Fin.append_left, Fin.append_right]
    have h3 : Fin.append (Fin.append v' x) y ∘ Fin.natAdd (free + S.arity i) = y := by
      funext q; simp [Fin.append_right]
    rw [h1, h2, h3]
  have hCanonLt : ∀ i j v' x y,
      Fin.append (Fin.append v' x) y ∈ Canon (.inr (.inl (i, j))) ↔
        ∃ n : ℕ, x ∈ st v' n i ∧ y ∉ st v' n j := by
    intro i j v' x y
    change (∃ n, _ ∧ _) ↔ _
    have h1 : (Fin.append (Fin.append v' x) y ∘ Fin.castAdd (S.arity j)) ∘
        Fin.castAdd (S.arity i) = v' := by funext c; simp [Fin.append_left]
    have h2 : (Fin.append (Fin.append v' x) y ∘ Fin.castAdd (S.arity j)) ∘
        Fin.natAdd free = x := by funext q; simp [Fin.append_left, Fin.append_right]
    have h3 : Fin.append (Fin.append v' x) y ∘ Fin.natAdd (free + S.arity i) = y := by
      funext q; simp [Fin.append_right]
    rw [h1, h2, h3]
  -- Exact rank helper: `hasRank v' i x n` means `x ∈ st v' n i` and `∀ m < n, x ∉ st v' m i`
  have hexists_rank : ∀ v' i x, x ∈ fix v' i →
      ∃ n : ℕ, x ∈ st v' (n + 1) i ∧ x ∉ st v' n i := by
    intro v' i x hx
    have hex := (hmem_fix v' i x).mp hx
    let r := Nat.find hex
    have hr_mem : x ∈ st v' r i := Nat.find_spec hex
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr_mem
      exact hr_mem
    refine ⟨r - 1, ?_, Nat.find_min hex (by omega)⟩
    have : r - 1 + 1 = r := by omega
    rwa [this]
  have hrank_eval : ∀ v' k w n, w ∈ st v' (n + 1) k → w ∉ st v' n k →
      (∀ p z, Fin.append (Fin.append v' z) w ∈ Canon (.inl (p, k)) ↔ z ∈ st v' (n + 1) p) ∧
      (∀ p z, Fin.append (Fin.append v' w) z ∈ Canon (.inr (.inl (k, p))) ↔
        z ∉ st v' (n + 1) p) := by
    intro v' k w n hw_in hw_out
    constructor
    · intro p z
      rw [hCanonLe]
      constructor
      · rintro ⟨r, hzr, hwr⟩
        have hr_le : r ≤ n := by
          by_contra hgt
          exact hwr (hst_mono v' (by omega) k hw_in)
        exact hst_mono v' (by omega) p hzr
      · intro hz
        exact ⟨n, hz, hw_out⟩
    · intro p z
      rw [hCanonLt]
      constructor
      · rintro ⟨r, hwr, hzr⟩ hz
        have hr_ge : n + 1 ≤ r := by
          by_contra hlt
          exact hw_out (hst_mono v' (by omega) k hwr)
        exact hzr (hst_mono v' hr_ge p hz)
      · intro hz
        exact ⟨n + 1, hw_in, hz⟩
  have hstep_rel : ∀ v' i x R,
      @Formula.Realize (addRels L S.arity) M (addRelsStruct M R) _
        ((S.stepForm i).relabel (Sum.elim (Fin.castAdd (S.arity i)) (Fin.natAdd free)))
        (Fin.append v' x) ↔
      @Formula.Realize (addRels L S.arity) M (addRelsStruct M R) _
        (S.stepForm i) (Sum.elim v' x) := by
    intro v' i x R
    rw [@Formula.realize_relabel (addRels L S.arity) M (addRelsStruct M R)]
    have hc : Fin.append v' x ∘ Sum.elim (Fin.castAdd (S.arity i)) (Fin.natAdd free) =
        Sum.elim v' x := by funext s; cases s <;> simp [Fin.append_left, Fin.append_right]
    rw [hc]
  -- Soundness: `(scSystem S).lfp M ≤ Canon`
  have hsound : (scSystem S).lfp M ≤ Canon := by
    apply ((scSystem S).step M).lfp_le
    intro s t ht
    rcases s with ⟨i, j⟩ | ⟨i, j⟩ | ⟨⟩
    · -- `Le (i, j)`
      change t ∈ Canon (.inl (i, j))
      let t' : Fin (free + S.arity i + S.arity j) → M := t
      let vx := t' ∘ Fin.castAdd (S.arity j)
      let v' := vx ∘ Fin.castAdd (S.arity i)
      let x := vx ∘ Fin.natAdd free
      let y := t' ∘ Fin.natAdd (free + S.arity i)
      have ht_eq : t' = Fin.append (Fin.append v' x) y := by
        calc t' = Fin.append (t' ∘ Fin.castAdd (S.arity j)) (t' ∘ Fin.natAdd (free + S.arity i)) :=
              sc_append_split t'
          _ = Fin.append (Fin.append v' x) y := by
              congr 1; exact sc_append_split vx
      change ((scSystem S).body (.inl (i, j))).Realize Canon t' at ht
      change t' ∈ Canon (.inl (i, j))
      rw [ht_eq] at ht ⊢
      rw [hCanonLe]
      dsimp only [scSystem] at ht
      rw [PosFOFormula.realize_or, PosFOFormula.realize_relabel, PosFOFormula.realize_bigOr] at ht
      simp only [List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with h0 | ⟨_, ⟨k, rfl⟩, hk⟩
      · have hc : Fin.append (Fin.append v' x) y ∘ Fin.castAdd (S.arity j) = Fin.append v' x := by
          funext a; simp [Fin.append_left]
        rw [hc, realize_evalAtZero] at h0
        simp only [↓reduceIte, hstep_rel] at h0
        exact ⟨0, Or.inr h0, fun hy => hy⟩
      · rw [PosFOFormula.realize_exs] at hk
        rcases hk with ⟨w, hwLt, hwEval⟩
        rw [sc_realize_mkLt] at hwLt
        have hLt' : Fin.append (Fin.append v' w) y ∈ Canon (.inr (.inl (k, j))) := by
          simpa [Fin.append_left, Fin.append_right] using hwLt
        rw [hCanonLt] at hLt'
        obtain ⟨r, hwr, hyr⟩ := hLt'
        obtain ⟨n, hwn1, hwn0⟩ := hexists_rank v' k w (hst_le_fix v' r k hwr)
        have hn1_le_r : n + 1 ≤ r := by
          by_contra hlt
          exact hwn0 (hst_mono v' (by omega) k hwr)
        have hyn1 : y ∉ st v' (n + 1) j := fun hy => hyr (hst_mono v' hn1_le_r j hy)
        obtain ⟨hLe_ev, hLt_ev⟩ := hrank_eval v' k w n hwn1 hwn0
        rw [sc_evalAt_relabel_realize Canon (st v' (n + 1)) k v' w hLe_ev hLt_ev _ _ _ _
          (Fin.append v' x) (by
            funext idx
            refine Fin.addCases (m := free + S.arity k) (n := free + S.arity i)
              (fun ab => ?_) (fun ab => ?_) idx
            · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left]
              refine Fin.addCases (m := free) (n := S.arity k) (fun c => ?_) (fun q => ?_) ab
              · simp [Fin.append_left]
              · simp [Fin.append_right]
            · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
              refine Fin.addCases (m := free) (n := S.arity i) (fun c => ?_) (fun q => ?_) ab
              · simp [Fin.append_left]
              · simp [Fin.append_left, Fin.append_right])] at hwEval
        simp only [↓reduceIte, hstep_rel] at hwEval
        exact ⟨n + 1, Or.inr hwEval, hyn1⟩
    · -- `Lt (i, j)`
      let t' : Fin (free + S.arity i + S.arity j) → M := t
      let vx := t' ∘ Fin.castAdd (S.arity j)
      let v' := vx ∘ Fin.castAdd (S.arity i)
      let x := vx ∘ Fin.natAdd free
      let y := t' ∘ Fin.natAdd (free + S.arity i)
      have ht_eq : t' = Fin.append (Fin.append v' x) y := by
        calc t' = Fin.append (t' ∘ Fin.castAdd (S.arity j)) (t' ∘ Fin.natAdd (free + S.arity i)) :=
              sc_append_split t'
          _ = Fin.append (Fin.append v' x) y := by
              congr 1; exact sc_append_split vx
      change ((scSystem S).body (.inr (.inl (i, j)))).Realize Canon t' at ht
      change t' ∈ Canon (.inr (.inl (i, j)))
      rw [ht_eq] at ht ⊢
      rw [hCanonLt]
      dsimp only [scSystem] at ht
      rw [PosFOFormula.realize_and, PosFOFormula.realize_and] at ht
      rcases ht with ⟨hLeSelf, hZero, hChecks⟩
      rw [sc_realize_mkLe] at hLeSelf
      have hLeSelf' : Fin.append (Fin.append v' x) x ∈ Canon (.inl (i, i)) := by
        simpa [Fin.append_left, Fin.append_right] using hLeSelf
      rw [hCanonLe] at hLeSelf'
      obtain ⟨r₀, hxr₀, _⟩ := hLeSelf'
      obtain ⟨n, hxn1, hxn0⟩ := hexists_rank v' i x (hst_le_fix v' (r₀ + 1) i hxr₀)
      refine ⟨n + 1, hxn1, fun hy_in => ?_⟩
      obtain ⟨m, hym1, hym0⟩ := hexists_rank v' j y (hst_le_fix v' (n + 1) j hy_in)
      have hm1_le_n1 : m + 1 ≤ n + 1 := by
        by_contra hgt
        exact hym0 (hst_mono v' (by omega) j hy_in)
      have hstepY : @Formula.Realize (addRels L S.arity) M (addRelsStruct M (st v' m)) _
          (S.stepForm j) (Sum.elim v' y) := by
        rcases hym1 with hy0 | hst
        · exact absurd hy0 hym0
        · exact hst
      by_cases hm0 : m = 0
      · subst hm0
        rw [realize_evalAtZero_relabel Canon _ _ _ _ (Fin.append v' y) (by
          funext idx
          refine Fin.addCases (m := free) (n := S.arity j) (fun c => ?_) (fun q => ?_) idx
          · simp [Fin.append_left]
          · simp [Fin.append_right])] at hZero
        simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel] at hZero
        exact hZero hstepY
      · have hprev_ne : st v' (m - 1) ≠ st v' m := by
          intro heq
          have hsucc : st v' (m + 1) = st v' m := by
            have hm_eq : m - 1 + 1 = m := by omega
            have h1 : st v' (m - 1 + 1) = S.step M v' (st v' (m - 1)) := rfl
            change S.step M v' (st v' m) = st v' m
            rw [← heq, ← h1, hm_eq]
            exact heq.symm
          exact hym0 (hsucc ▸ hym1)
        have hex_w : ∃ k w, w ∈ st v' m k ∧ w ∉ st v' (m - 1) k := by
          by_contra hall; push Not at hall
          apply hprev_ne
          funext k; ext w
          exact ⟨fun hw => hst_mono v' (by omega) k hw, fun hw => hall k w hw⟩
        obtain ⟨k, w, hwm, hwm1⟩ := hex_w
        rw [PosFOFormula.realize_bigAnd] at hChecks
        have hk := hChecks _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
        rw [PosFOFormula.realize_alls] at hk
        rcases hk w with hLeW | hEvalW
        · rw [sc_realize_mkLe] at hLeW
          have hLeW' : Fin.append (Fin.append v' x) w ∈ Canon (.inl (i, k)) := by
            simpa [Fin.append_left, Fin.append_right] using hLeW
          rw [hCanonLe] at hLeW'
          obtain ⟨q, hxq1, hwq⟩ := hLeW'
          have hq_lt_m : q < m := by
            by_contra hge
            exact hwq (hst_mono v' (by omega) k hwm)
          exact hxn0 (hst_mono v' (by omega) i hxq1)
        · have hm_eq : m - 1 + 1 = m := by omega
          obtain ⟨hLe_ev, hLt_ev⟩ := hrank_eval v' k w (m - 1) (hm_eq.symm ▸ hwm) hwm1
          rw [sc_evalAt_relabel_realize Canon (st v' (m - 1 + 1)) k v' w hLe_ev hLt_ev _ _ _ _
            (Fin.append v' y) (by
              funext idx
              refine Fin.addCases (m := free + S.arity k) (n := free + S.arity j)
                (fun ab => ?_) (fun ab => ?_) idx
              · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left]
                refine Fin.addCases (m := free) (n := S.arity k) (fun c => ?_) (fun q => ?_) ab
                · simp [Fin.append_left]
                · simp [Fin.append_right]
              · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
                refine Fin.addCases (m := free) (n := S.arity j) (fun c => ?_) (fun q => ?_) ab
                · simp [Fin.append_left]
                · simp [Fin.append_left, Fin.append_right])] at hEvalW
          simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel] at hEvalW
          rw [hm_eq] at hEvalW
          exact hEvalW hstepY
    · -- `Out`
      let t' : Fin free → M := t
      change ((scSystem S).body (.inr (.inr ()))).Realize Canon t' at ht
      change t' ∈ Canon (.inr (.inr ()))
      dsimp only [scSystem] at ht
      rw [PosFOFormula.realize_or, PosFOFormula.realize_and, PosFOFormula.realize_bigOr] at ht
      simp only [List.mem_map, List.mem_finRange, true_and] at ht
      rcases ht with ⟨hAllEmpty, hPost0⟩ | ⟨_, ⟨k, rfl⟩, hk⟩
      · rw [PosFOFormula.realize_bigAnd] at hAllEmpty
        have hstep0 : S.step M t' (st t' 0) = st t' 0 := by
          funext p; ext z
          refine ⟨fun hz => ?_, fun hz => Or.inl hz⟩
          rcases hz with hz0 | hstepZ
          · exact hz0
          · have hp := hAllEmpty _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
            rw [PosFOFormula.realize_alls] at hp
            have hpz := hp z
            rw [realize_evalAtZero] at hpz
            simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel] at hpz
            exact absurd hstepZ hpz
        have hfix0 : fix t' = st t' 0 := S.fixpoint_eq_stage_of_step_eq M t' hstep0
        rw [realize_evalAtZero] at hPost0
        simp only [↓reduceIte] at hPost0
        change @Formula.Realize (addRels L S.arity) M (addRelsStruct M (fix t')) _ S.postForm t'
        rw [hfix0]
        exact hPost0
      · rw [PosFOFormula.realize_exs] at hk
        rcases hk with ⟨w, hLeSelf, hClosed, hPost⟩
        rw [sc_realize_mkLe] at hLeSelf
        have hLeSelf' : Fin.append (Fin.append t' w) w ∈ Canon (.inl (k, k)) := by
          simpa [Fin.append_left, Fin.append_right] using hLeSelf
        rw [hCanonLe] at hLeSelf'
        obtain ⟨r₀, hwr₀, _⟩ := hLeSelf'
        obtain ⟨n, hwn1, hwn0⟩ := hexists_rank t' k w (hst_le_fix t' (r₀ + 1) k hwr₀)
        obtain ⟨hLe_ev, hLt_ev⟩ := hrank_eval t' k w n hwn1 hwn0
        rw [PosFOFormula.realize_bigAnd] at hClosed
        have hstepN : S.step M t' (st t' (n + 1)) = st t' (n + 1) := by
          funext p; ext z
          refine ⟨fun hz => ?_, fun hz => Or.inl hz⟩
          rcases hz with hz0 | hstepZ
          · exact hz0
          · have hp := hClosed _ (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)
            rw [PosFOFormula.realize_alls] at hp
            rcases hp z with hLeZ | hEvalZ
            · rw [sc_realize_mkLe] at hLeZ
              have hLeZ' : Fin.append (Fin.append t' z) w ∈ Canon (.inl (p, k)) := by
                simpa [Fin.append_left, Fin.append_right] using hLeZ
              exact (hLe_ev p z).mp hLeZ'
            · rw [sc_evalAt_relabel_realize Canon (st t' (n + 1)) k t' w hLe_ev hLt_ev _ _ _ _
                (Fin.append t' z) (by
                  funext idx
                  refine Fin.addCases (m := free + S.arity k) (n := free + S.arity p)
                    (fun ab => ?_) (fun ab => ?_) idx
                  · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left]
                    refine Fin.addCases (m := free) (n := S.arity k) (fun c => ?_) (fun q => ?_) ab
                    · simp [Fin.append_left]
                    · simp [Fin.append_left, Fin.append_right]
                  · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
                    refine Fin.addCases (m := free) (n := S.arity p) (fun c => ?_) (fun q => ?_) ab
                    · simp [Fin.append_left]
                    · simp [Fin.append_right])] at hEvalZ
              simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel] at hEvalZ
              exact absurd hstepZ hEvalZ
        have hfixN : fix t' = st t' (n + 1) := S.fixpoint_eq_stage_of_step_eq M t' hstepN
        rw [sc_evalAt_relabel_realize Canon (st t' (n + 1)) k t' w hLe_ev hLt_ev _ _ _ _ t' (by
          funext idx
          refine Fin.addCases (m := free + S.arity k) (n := free) (fun ab => ?_) (fun c => ?_) idx
          · simp [Fin.append_left]
          · simp [Fin.append_left, Fin.append_right])] at hPost
        simp only [↓reduceIte] at hPost
        change @Formula.Realize (addRels L S.arity) M (addRelsStruct M (fix t')) _ S.postForm t'
        rw [hfixN]
        exact hPost
  -- Completeness: `Canon ≤ (scSystem S).lfp M`
  let Lfp : RelInterp (scArity free S.arity) M := (scSystem S).lfp M
  have hLfp_fix : ∀ b (x : Fin (scArity free S.arity b) → M),
      ((scSystem S).body b).Realize Lfp x → x ∈ Lfp b := by
    intro b x hx
    have hfix := ((scSystem S).step M).map_lfp
    change x ∈ OrderHom.lfp ((scSystem S).step M) b
    rw [← hfix]
    exact hx
  -- Strong induction on `n`: for all `v'`, tuples with first component entering at stage `n + 1`
  -- are in `Lfp` for both `Le` and `Lt`.
  have hind : ∀ n : ℕ,
      (∀ v' i j x y, x ∈ st v' (n + 1) i → x ∉ st v' n i → y ∉ st v' n j →
        Fin.append (Fin.append v' x) y ∈ Lfp (.inl (i, j))) ∧
      (∀ v' i j x y, x ∈ st v' (n + 1) i → x ∉ st v' n i → y ∉ st v' (n + 1) j →
        Fin.append (Fin.append v' x) y ∈ Lfp (.inr (.inl (i, j)))) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        -- Helper: for `r < n` and `w` of rank `r + 1`, `Lfp` agrees with `st v' (r + 1)`
        have hLfp_eval_lt : ∀ v' r (hr : r < n) k w, w ∈ st v' (r + 1) k → w ∉ st v' r k →
            (∀ p z, Fin.append (Fin.append v' z) w ∈ Lfp (.inl (p, k)) ↔ z ∈ st v' (r + 1) p) ∧
            (∀ p z, Fin.append (Fin.append v' w) z ∈ Lfp (.inr (.inl (k, p))) ↔
              z ∉ st v' (r + 1) p) := by
          intro v' r hr k w hwr1 hwr0
          obtain ⟨hLeC, hLtC⟩ := hrank_eval v' k w r hwr1 hwr0
          refine ⟨fun p z => ⟨fun h => (hLeC p z).mp (hsound (.inl (p, k)) h), fun hz => ?_⟩,
                  fun p z => ⟨fun h => (hLtC p z).mp (hsound (.inr (.inl (k, p))) h),
                    fun hz => (ih r hr).2 v' k p w z hwr1 hwr0 hz⟩⟩
          obtain ⟨q, hzq1, hzq0⟩ := hexists_rank v' p z (hst_le_fix v' (r + 1) p hz)
          have hq_le_r : q ≤ r := by
            by_contra hgt
            exact hzq0 (hst_mono v' (by omega) p hz)
          have hwq : w ∉ st v' q k := fun hw => hwr0 (hst_mono v' hq_le_r k hw)
          exact (ih q (by omega)).1 v' p k z w hzq1 hzq0 hwq
        -- Step A: `Le` at rank `n + 1`
        have hLe_n : ∀ v' i j x y, x ∈ st v' (n + 1) i → x ∉ st v' n i → y ∉ st v' n j →
            Fin.append (Fin.append v' x) y ∈ Lfp (.inl (i, j)) := by
          intro v' i j x y hxn1 hxn0 hyn0
          apply hLfp_fix (.inl (i, j))
          have hstepX : @Formula.Realize (addRels L S.arity) M (addRelsStruct M (st v' n)) _
              (S.stepForm i) (Sum.elim v' x) := by
            rcases hxn1 with hx0 | hst
            · exact absurd hx0 hxn0
            · exact hst
          dsimp only [scSystem]
          rw [PosFOFormula.realize_or, PosFOFormula.realize_relabel, PosFOFormula.realize_bigOr]
          simp only [List.mem_map, List.mem_finRange, true_and]
          by_cases hn0 : n = 0
          · subst hn0
            left
            have hc : Fin.append (Fin.append v' x) y ∘ Fin.castAdd (S.arity j) =
                Fin.append v' x := by funext a; simp [Fin.append_left]
            rw [hc, realize_evalAtZero]
            simp only [↓reduceIte, hstep_rel]
            exact hstepX
          · right
            have hprev_ne : st v' (n - 1) ≠ st v' n := by
              intro heq
              have hsucc : st v' (n + 1) = st v' n := by
                have hn_eq : n - 1 + 1 = n := by omega
                have h1 : st v' (n - 1 + 1) = S.step M v' (st v' (n - 1)) := rfl
                change S.step M v' (st v' n) = st v' n
                rw [← heq, ← h1, hn_eq]
                exact heq.symm
              exact hxn0 (hsucc ▸ hxn1)
            have hex_w : ∃ k w, w ∈ st v' n k ∧ w ∉ st v' (n - 1) k := by
              by_contra hall; push Not at hall
              apply hprev_ne
              funext k; ext w
              exact ⟨fun hw => hst_mono v' (by omega) k hw, fun hw => hall k w hw⟩
            obtain ⟨k, w, hwn, hwn1⟩ := hex_w
            refine ⟨_, ⟨k, rfl⟩, ?_⟩
            rw [PosFOFormula.realize_exs]
            refine ⟨w, ?_, ?_⟩
            · rw [sc_realize_mkLt]
              have hn_eq : n - 1 + 1 = n := by omega
              have hLt_w := (ih (n - 1) (by omega)).2 v' k j w y (hn_eq.symm ▸ hwn) hwn1
                (hn_eq.symm ▸ hyn0)
              simpa [Fin.append_left, Fin.append_right] using hLt_w
            · have hn_eq : n - 1 + 1 = n := by omega
              obtain ⟨hLe_ev, hLt_ev⟩ := hLfp_eval_lt v' (n - 1) (by omega) k w
                (hn_eq.symm ▸ hwn) hwn1
              rw [sc_evalAt_relabel_realize Lfp (st v' (n - 1 + 1)) k v' w hLe_ev hLt_ev _ _ _ _
                (Fin.append v' x) (by
                  funext idx
                  refine Fin.addCases (m := free + S.arity k) (n := free + S.arity i)
                    (fun ab => ?_) (fun ab => ?_) idx
                  · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left]
                    refine Fin.addCases (m := free) (n := S.arity k) (fun c => ?_) (fun q => ?_) ab
                    · simp [Fin.append_left]
                    · simp [Fin.append_right]
                  · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
                    refine Fin.addCases (m := free) (n := S.arity i) (fun c => ?_) (fun q => ?_) ab
                    · simp [Fin.append_left]
                    · simp [Fin.append_left, Fin.append_right])]
              simp only [↓reduceIte, hstep_rel]
              rw [hn_eq]
              exact hstepX
        -- Step B: `Lt` at rank `n + 1`
        refine ⟨hLe_n, fun v' i j x y hxn1 hxn0 hyn1 => ?_⟩
        apply hLfp_fix (.inr (.inl (i, j)))
        dsimp only [scSystem]
        rw [PosFOFormula.realize_and, PosFOFormula.realize_and]
        refine ⟨?_, ?_, ?_⟩
        · rw [sc_realize_mkLe]
          have hself := hLe_n v' i i x x hxn1 hxn0 hxn0
          simpa [Fin.append_left, Fin.append_right] using hself
        · rw [realize_evalAtZero_relabel Lfp _ _ _ _ (Fin.append v' y) (by
            funext idx
            refine Fin.addCases (m := free) (n := S.arity j) (fun c => ?_) (fun q => ?_) idx
            · simp [Fin.append_left]
            · simp [Fin.append_right])]
          simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel]
          intro hstep0
          exact hyn1 (hst_mono v' (by omega : 1 ≤ n + 1) j (Or.inr hstep0))
        · rw [PosFOFormula.realize_bigAnd]
          intro ψ hψ
          simp only [List.mem_map, List.mem_finRange, true_and] at hψ
          rcases hψ with ⟨k, rfl⟩
          rw [PosFOFormula.realize_alls]
          intro w
          by_cases hw_lt : w ∈ st v' n k
          · right
            obtain ⟨r, hwr1, hwr0⟩ := hexists_rank v' k w (hst_le_fix v' n k hw_lt)
            have hr_lt_n : r < n := by
              by_contra hge
              exact hwr0 (hst_mono v' (by omega) k hw_lt)
            obtain ⟨hLe_ev, hLt_ev⟩ := hLfp_eval_lt v' r hr_lt_n k w hwr1 hwr0
            rw [sc_evalAt_relabel_realize Lfp (st v' (r + 1)) k v' w hLe_ev hLt_ev _ _ _ _
              (Fin.append v' y) (by
                funext idx
                refine Fin.addCases (m := free + S.arity k) (n := free + S.arity j)
                  (fun ab => ?_) (fun ab => ?_) idx
                · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left]
                  refine Fin.addCases (m := free) (n := S.arity k) (fun c => ?_) (fun q => ?_) ab
                  · simp [Fin.append_left]
                  · simp [Fin.append_right]
                · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
                  refine Fin.addCases (m := free) (n := S.arity j) (fun c => ?_) (fun q => ?_) ab
                  · simp [Fin.append_left]
                  · simp [Fin.append_left, Fin.append_right])]
            simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel]
            intro hstepY
            exact hyn1 (hst_mono v' (by omega : r + 1 + 1 ≤ n + 1) j (Or.inr hstepY))
          · left
            rw [sc_realize_mkLe]
            have hle := hLe_n v' i k x w hxn1 hxn0 hw_lt
            simpa [Fin.append_left, Fin.append_right] using hle
  -- Deduce `Canon (.inl _) ≤ Lfp (.inl _)` and `Canon (.inr (.inl _)) ≤ Lfp (.inr (.inl _))`
  have hLe_eq : ∀ i j v' x y,
      Fin.append (Fin.append v' x) y ∈ Lfp (.inl (i, j)) ↔
        Fin.append (Fin.append v' x) y ∈ Canon (.inl (i, j)) := by
    intro i j v' x y
    refine ⟨fun h => hsound (.inl (i, j)) h, fun h => ?_⟩
    rw [hCanonLe] at h
    obtain ⟨r, hxr1, hyr⟩ := h
    obtain ⟨n, hxn1, hxn0⟩ := hexists_rank v' i x (hst_le_fix v' (r + 1) i hxr1)
    have hn_le_r : n ≤ r := by
      by_contra hgt
      exact hxn0 (hst_mono v' (by omega) i hxr1)
    exact (hind n).1 v' i j x y hxn1 hxn0 (fun hy => hyr (hst_mono v' hn_le_r j hy))
  have hLt_eq : ∀ i j v' x y,
      Fin.append (Fin.append v' x) y ∈ Lfp (.inr (.inl (i, j))) ↔
        Fin.append (Fin.append v' x) y ∈ Canon (.inr (.inl (i, j))) := by
    intro i j v' x y
    refine ⟨fun h => hsound (.inr (.inl (i, j))) h, fun h => ?_⟩
    rw [hCanonLt] at h
    obtain ⟨r, hxr, hyr⟩ := h
    obtain ⟨n, hxn1, hxn0⟩ := hexists_rank v' i x (hst_le_fix v' r i hxr)
    have hn1_le_r : n + 1 ≤ r := by
      by_contra hgt
      exact hxn0 (hst_mono v' (by omega) i hxr)
    exact (hind n).2 v' i j x y hxn1 hxn0 (fun hy => hyr (hst_mono v' hn1_le_r j hy))
  -- Finally prove `v ∈ Lfp (.inr (.inr ())) ↔ S.Realize v`
  refine ⟨fun hv => hsound (.inr (.inr ())) hv, fun hreal => ?_⟩
  apply hLfp_fix (.inr (.inr ()))
  dsimp only [scSystem]
  rw [PosFOFormula.realize_or, PosFOFormula.realize_and, PosFOFormula.realize_bigOr]
  simp only [List.mem_map, List.mem_finRange, true_and]
  have hexN : ∃ n, st v n = fix v := ⟨S.finiteBound M, S.stage_eq_fixpoint_of_finite M v⟩
  let N := Nat.find hexN
  have hN_eq : st v N = fix v := Nat.find_spec hexN
  by_cases hN0 : N = 0
  · left
    refine ⟨?_, ?_⟩
    · rw [PosFOFormula.realize_bigAnd]
      intro ψ hψ
      simp only [List.mem_map, List.mem_finRange, true_and] at hψ
      rcases hψ with ⟨k, rfl⟩
      rw [PosFOFormula.realize_alls]
      intro w
      rw [realize_evalAtZero]
      simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel]
      intro hstep0
      have h1 : w ∈ fix v k := hst_le_fix v 1 k (Or.inr hstep0)
      rw [← hN_eq, hN0] at h1
      exact h1
    · rw [realize_evalAtZero]
      simp only [↓reduceIte]
      have hfix0 : fix v = st v 0 := by rw [← hN_eq, hN0]
      change @Formula.Realize (addRels L S.arity) M (addRelsStruct M (fix v)) _
        S.postForm v at hreal
      rwa [hfix0] at hreal
  · right
    have hprev_ne : st v (N - 1) ≠ st v N := by
      intro heq
      exact Nat.find_min hexN (by omega : N - 1 < N) (heq.trans hN_eq)
    have hex_w : ∃ k w, w ∈ st v N k ∧ w ∉ st v (N - 1) k := by
      by_contra hall; push Not at hall
      apply hprev_ne
      funext k; ext w
      exact ⟨fun hw => hst_mono v (by omega) k hw, fun hw => hall k w hw⟩
    obtain ⟨k, w, hwN, hwN1⟩ := hex_w
    have hN_succ : N - 1 + 1 = N := by omega
    obtain ⟨hLeC, hLtC⟩ := hrank_eval v k w (N - 1) (hN_succ.symm ▸ hwN) hwN1
    have hLeL : ∀ p z, Fin.append (Fin.append v z) w ∈ Lfp (.inl (p, k)) ↔ z ∈ st v N p := by
      intro p z
      rw [hLe_eq, hLeC, hN_succ]
    have hLtL : ∀ p z, Fin.append (Fin.append v w) z ∈ Lfp (.inr (.inl (k, p))) ↔ z ∉ st v N p := by
      intro p z
      rw [hLt_eq, hLtC, hN_succ]
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    rw [PosFOFormula.realize_exs]
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [sc_realize_mkLe]
      have hself : Fin.append (Fin.append v w) w ∈ Lfp (.inl (k, k)) := (hLeL k w).mpr hwN
      simpa [Fin.append_left, Fin.append_right] using hself
    · rw [PosFOFormula.realize_bigAnd]
      intro ψ hψ
      simp only [List.mem_map, List.mem_finRange, true_and] at hψ
      rcases hψ with ⟨p, rfl⟩
      rw [PosFOFormula.realize_alls]
      intro z
      by_cases hz : z ∈ st v N p
      · left
        rw [sc_realize_mkLe]
        have hlez := (hLeL p z).mpr hz
        simpa [Fin.append_left, Fin.append_right] using hlez
      · right
        rw [sc_evalAt_relabel_realize Lfp (st v N) k v w hLeL hLtL _ _ _ _ (Fin.append v z) (by
          funext idx
          refine Fin.addCases (m := free + S.arity k) (n := free + S.arity p)
            (fun ab => ?_) (fun ab => ?_) idx
          · rw [Function.comp_apply, Fin.addCases_left, Fin.append_left]
            refine Fin.addCases (m := free) (n := S.arity k) (fun c => ?_) (fun q => ?_) ab
            · simp [Fin.append_left]
            · simp [Fin.append_left, Fin.append_right]
          · rw [Function.comp_apply, Fin.addCases_right, Fin.append_right]
            refine Fin.addCases (m := free) (n := S.arity p) (fun c => ?_) (fun q => ?_) ab
            · simp [Fin.append_left]
            · simp [Fin.append_right])]
        simp only [Bool.false_eq_true, ↓reduceIte, hstep_rel]
        intro hstepZ
        have hz1 : z ∈ st v (N + 1) p := Or.inr hstepZ
        have hz_fix : z ∈ fix v p := hst_le_fix v (N + 1) p hz1
        rw [← hN_eq] at hz_fix
        exact hz hz_fix
    · rw [sc_evalAt_relabel_realize Lfp (st v N) k v w hLeL hLtL _ _ _ _ v (by
        funext idx
        refine Fin.addCases (m := free + S.arity k) (n := free) (fun ab => ?_) (fun c => ?_) idx
        · simp [Fin.append_left]
        · simp [Fin.append_left, Fin.append_right])]
      simp only [↓reduceIte]
      change @Formula.Realize (addRels L S.arity) M (addRelsStruct M (fix v)) _
        S.postForm v at hreal
      rwa [← hN_eq] at hreal

end StageComparison

/-! ### Part 2: Theorem 2 (`DATALOG^r ≡ S-DATALOG^r ≡ FO(LFP)` on Finite Structures) -/

section Theorem2

variable {L : Language.{u, v}}

/-- Every checked `FO(LFP)` formula in empty relation context is equivalent on all finite
structures to a `DATALOG^r` formula. -/
theorem foLFP_to_datalogR {free : ℕ} (φ : LFP.Formula L [] (Fin free)) :
    ∃ F : DatalogFormula L free,
      F.prog.IsDatalogR ∧
      ∀ (M : Type w) [L.Structure M] [Finite M] (v : Fin free → M),
        F.Realize v ↔ φ.Realize Operator.RelEnv.empty v := by
  obtain ⟨S, hS⟩ := foLFP_to_multiIFP.{u, v, w} φ
  obtain ⟨F, hDR, hF⟩ := multiIFP_to_datalogR.{u, v, w} S
  exact ⟨F, hDR, fun M _ _ v => (hF M v).trans (hS M v)⟩

/-- **Theorem 2 (`thm:D^rEqToS-D^rEqToLFP`, `revisedhorn.tex:753-832`)**:
On all finite structures, `DATALOG^r`, `S-DATALOG^r`, and `FO(LFP)` have the same expressive
power:
1. Every `DATALOG^r` formula is an `S-DATALOG^r` formula;
2. Every `S-DATALOG^r` formula is equivalent to a checked `FO(LFP)` formula (in fact on all
   structures);
3. Every checked `FO(LFP)` formula is equivalent on all finite structures to a `DATALOG^r`
   formula. -/
theorem thm2_datalogR_equiv_sdatalogR_equiv_foLFP {free : ℕ} :
    (∀ F : DatalogFormula L free, F.prog.IsDatalogR →
      ∃ G : StratifiedFormula L free, G.IsSDatalogR ∧
        ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
          G.Realize a ↔ F.Realize a) ∧
    (∀ G : StratifiedFormula L free, G.IsSDatalogR →
      ∃ φ : LFP.Formula L [] (Fin free),
        ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
          φ.Realize Operator.RelEnv.empty a ↔ G.Realize a) ∧
    (∀ φ : LFP.Formula L [] (Fin free),
      ∃ F : DatalogFormula L free, F.prog.IsDatalogR ∧
        ∀ (M : Type w) [L.Structure M] [Finite M] (a : Fin free → M),
          F.Realize a ↔ φ.Realize Operator.RelEnv.empty a) := by
  refine ⟨?_, ?_, ?_⟩
  · intro F hDR
    exact ⟨StratifiedFormula.ofDatalog F, ⟨trivial, hDR⟩,
      fun M _ _ a => StratifiedFormula.realize_ofDatalog F a⟩
  · intro G _
    obtain ⟨φ, hφ⟩ := sdatalogR_to_foLFP.{u, v, w} G
    exact ⟨φ, fun M _ _ a => hφ M a⟩
  · intro φ
    exact foLFP_to_datalogR.{u, v, w} φ

end Theorem2

end Papers.arxiv_2209_04837
