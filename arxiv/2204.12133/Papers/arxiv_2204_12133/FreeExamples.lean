module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12133.Examples

/-!
# `SOLUTIONS` and Free Rewriting Model Examples

Formalization of `SOLUTIONS` and all Section 4.3 free rewriting model examples from Răzvan
Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`), under
standard Lean axioms:

1. The `SOLUTIONS` specification (`solSig`, `solRule`) over `(ℤ, x ↦ x²)` (`solMS`) and its three
   preordered models: dyadic-power roots `solModelA`, reverse absolute-value order `solModelB`, and
   divisibility `solModelC` (`solRule_holdsIn_solModelA`, `solRule_holdsIn_solModelB`,
   `not_solRule_holdsIn_solModelC`).
2. Identification of the free rewriting preordered algebra `rewPOA {bubbleSortRule} bubbleSortMS`
   with `bubbleSwapPOA` (`rewPOA_bubbleSort_eq`), and separation from unguarded adjacent swaps
   (`UnguardedBubbleSwapStep`, `unguardedBubbleSwap_ne_rewRel`).
3. Identification of the free rewriting preordered algebra `rewPOA {solRule} solMS` with
   `solModelA` (`rewPOA_sol_eq`) and explicit non-deterministic transitions `4 ⇒* 2` and
   `4 ⇒* -2` (`sol_nondeterministic_four`).
4. User-defined equational `BUBBLE-SORT` (`userBubbleSig`, `userBubbleEqs`, `userBubbleMS`),
   initial-algebra isomorphism `initialAlgebra userBubbleEqs ≅ userBubbleMS`
   (`nonempty_msIso_initialAlgebra_userBubbleEqs`), induced `POA` isomorphism of free rewriting
   models (`nonempty_poaIso_rewPOA_initialAlgebra_userBubbleEqs`), and necessity of the monoid
   unit laws for `nil` (`isEmpty_msIso_initialAlgebra_userBubbleRawEqs`).

## Main declarations

- `Papers.arxiv_2204_12133.solSig`, `Papers.arxiv_2204_12133.solRule`,
  `Papers.arxiv_2204_12133.solMS`, `Papers.arxiv_2204_12133.solModelA`,
  `Papers.arxiv_2204_12133.solModelB`, `Papers.arxiv_2204_12133.solModelC`,
  `Papers.arxiv_2204_12133.rewPOA_bubbleSort_eq`,
  `Papers.arxiv_2204_12133.UnguardedBubbleSwapStep`,
  `Papers.arxiv_2204_12133.unguardedBubbleSwap_ne_rewRel`,
  `Papers.arxiv_2204_12133.rewPOA_sol_eq`, `Papers.arxiv_2204_12133.sol_nondeterministic_four`
- `Papers.arxiv_2204_12133.userBubbleSig`, `Papers.arxiv_2204_12133.userBubbleRawEqs`,
  `Papers.arxiv_2204_12133.userBubbleEqs`, `Papers.arxiv_2204_12133.userBubbleMS`,
  `Papers.arxiv_2204_12133.isEmpty_msIso_initialAlgebra_userBubbleRawEqs`,
  `Papers.arxiv_2204_12133.nonempty_msIso_initialAlgebra_userBubbleEqs`,
  `Papers.arxiv_2204_12133.nonempty_poaIso_rewPOA_initialAlgebra_userBubbleEqs`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`):
  - Section 3.1, Example (, lines 1092–1120): `solSig`, `solRule`, `solMS`,
    `solModelA`, `solModelB`, `solModelC`, `solRule_holdsIn_solModelA`,
    `solRule_holdsIn_solModelB`, `not_solRule_holdsIn_solModelC`.
  - Section 4.3, Example (, lines 1653–1660): `rewRel_bubbleSort_iff`,
    `rewPOA_bubbleSort_eq`, `not_rewRel_bubbleSort_sorted`, `unguardedBubbleSwap_ne_rewRel`.
  - Section 4.3, Example (, lines 1662–1683): `rewRel_sol_iff`, `rewPOA_sol_eq`,
    `sol_nondeterministic_four`.
  - Section 4.3, Example (, lines 1730–1759): `userBubbleSig`,
    `userBubbleRawEqs`, `userBubbleEqs`, `userBubbleMS`, `userBubbleSwapPOA`,
    `isEmpty_msIso_initialAlgebra_userBubbleRawEqs`,
    `nonempty_msIso_initialAlgebra_userBubbleEqs`,
    `nonempty_poaIso_rewPOA_initialAlgebra_userBubbleEqs`.

## Formalization Notes

See `README.md#formalization-notes` for Example  item 2 + Example
 (`unguardedBubbleSwap_ne_rewRel`) and Example
 (`isEmpty_msIso_initialAlgebra_userBubbleRawEqs`,
`nonempty_msIso_initialAlgebra_userBubbleEqs`).
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

universe u v v₁ v₂

/-! ### 4. `SOLUTIONS` Specification and Its Three Preordered Models -/

/-- Single unary system operation `f : s → s` of `SOLUTIONS`. -/
inductive SolOp : List (PEmpty ⊕ Unit) → PEmpty ⊕ Unit → Type where
  /-- Unary system endomap `f`. -/
  | f : SolOp [.inr ()] (.inr ())

/-- Preordered signature of `SOLUTIONS` (`D = ∅`, `S = {s}`, `f : s → s`). -/
@[reducible] def solSig : POASignature.{0} := ⟨PEmpty, Unit, SolOp⟩

/-- Sort-indexed carrier family `PEmpty` (data) and `ℤ` (system) for `solSig`. -/
abbrev SolCarrier : PEmpty ⊕ Unit → Type
  | .inl e => PEmpty.elim e
  | .inr _ => ℤ

/-- Sort-indexed variable family with a single system variable `x : s` over `solSig`. -/
abbrev SolVars : PEmpty ⊕ Unit → Type
  | .inl _ => PEmpty
  | .inr _ => Unit

/-- Unconditional transition `rl f(x) => x` of `SOLUTIONS`. -/
@[reducible] def solRule : CondTrans solSig where
  vars := SolVars
  premises := []
  sort := ()
  lhs := closePOATerm (sig := solSig) (X := SolVars) (.app SolOp.f (.cons (.var ()) .nil))
  rhs := closePOATerm (sig := solSig) (X := SolVars) (.var ())

/-- Underlying `MSAlgebra` of `SOLUTIONS` on `ℤ` interpreting `f(n) = n ^ 2`. -/
@[reducible] def solMS : MSAlgebra.{0, 0} solSig.toMS where
  carrier := SolCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .f, .cons n .nil => n ^ 2

/-- First `SOLUTIONS` model `(A, ≤_A)`: `m ≤_A n ↔ ∃ k : ℕ, n ^ (2 ^ k) = m`. -/
@[reducible] def solModelA : POAlgebra.{0, 0} solSig where
  toMS := solMS
  le _ := preorderOfRel (fun m n ↦ ∃ k : ℕ, n ^ (2 ^ k) = m)
    (fun n ↦ ⟨0, by simp⟩)
    (fun _ _ _ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ↦ ⟨k₂ + k₁, by rw [pow_add, pow_mul, hk₂, hk₁]⟩)
  monotone' {w s} fn xs ys hrel := by
    match w, s, fn, xs, ys, hrel with
    | _, _, .f, .cons a .nil, .cons b .nil, .cons ⟨k, hk⟩ .nil =>
        refine ⟨k, ?_⟩
        change (b ^ 2) ^ (2 ^ k) = a ^ 2
        rw [← pow_mul, mul_comm, pow_mul, hk]

/-- `solModelA` satisfies `solRule` (`(n ^ 1) ^ 2 = n ^ (2 ^ 1)`). -/
theorem solRule_holdsIn_solModelA : solRule.HoldsIn solModelA := by
  intro θ _ _
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
  exact ⟨1, rfl⟩

/-- Second `SOLUTIONS` model `(B, ≤_B)`: `m ≤_B n ↔ |n| ≤ |m|`. -/
@[reducible] def solModelB : POAlgebra.{0, 0} solSig where
  toMS := solMS
  le _ := preorderOfRel (fun m n ↦ |n| ≤ |m|)
    (fun _ ↦ le_rfl) (fun _ _ _ hxy hyz ↦ hyz.trans hxy)
  monotone' {w s} fn xs ys hrel := by
    match w, s, fn, xs, ys, hrel with
    | _, _, .f, .cons x .nil, .cons y .nil, .cons hxy .nil =>
        change |y| ≤ |x| at hxy
        change |y ^ 2| ≤ |x ^ 2|
        rw [abs_sq, abs_sq, sq_le_sq]
        exact hxy

/-- `solModelB` satisfies `solRule` (`|n| ≤ |n ^ 2|` for every `n : ℤ`). -/
theorem solRule_holdsIn_solModelB : solRule.HoldsIn solModelB := by
  intro θ _ _
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
  change |θ (.inr ()) ()| ≤ |(θ (.inr ()) ()) ^ 2|
  generalize θ (.inr ()) () = n
  rw [abs_sq, sq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have hmul : |n| * 1 ≤ |n| * |n| := Int.mul_le_mul_of_nonneg_left h1 (abs_nonneg n)
    rwa [mul_one, abs_mul_abs_self] at hmul

/-- Third `SOLUTIONS` model `(C, ≤_C)`: `m ≤_C n ↔ m ∣ n`. -/
@[reducible] def solModelC : POAlgebra.{0, 0} solSig where
  toMS := solMS
  le _ := preorderOfRel (· ∣ ·) dvd_refl (fun _ _ _ ↦ dvd_trans)
  monotone' {w s} fn xs ys hrel := by
    match w, s, fn, xs, ys, hrel with
    | _, _, .f, .cons _ .nil, .cons _ .nil, .cons hxy .nil =>
        exact pow_dvd_pow_of_dvd hxy 2

/-- `solModelC` refutes `solRule` (witnessed by `x = 3`, since `¬ (9 ∣ 3)` in `ℤ`). -/
theorem not_solRule_holdsIn_solModelC : ¬ solRule.HoldsIn solModelC := by
  intro h
  let θ : ∀ u, SolVars u → SolCarrier u
    | .inl e, _ => PEmpty.elim e
    | .inr _, () => (3 : ℤ)
  have hconcl := h θ (fun _ ha ↦ nomatch ha) (fun _ ha ↦ nomatch ha)
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at hconcl
  change ((3 : ℤ) ^ 2) ∣ 3 at hconcl
  rcases hconcl with ⟨k, hk⟩
  omega

/-! ### 5. Free Rewriting Model of `BUBBLE-SORT` -/

/-- The rewriting relation `rewRel {bubbleSortRule} bubbleSortMS ()` coincides with the
reflexive-transitive closure of `BubbleSwapStep`. -/
theorem rewRel_bubbleSort_iff (l l' : List ℕ) :
    rewRel {bubbleSortRule} bubbleSortMS () l l' ↔
      Relation.ReflTransGen BubbleSwapStep l l' := by
  constructor
  · intro hrew
    have hA : ∀ γ ∈ ({bubbleSortRule} : Set (CondTrans bubbleSortSig)),
        γ.HoldsIn bubbleSwapPOA := by
      intro γ hγ
      rw [Set.mem_singleton_iff.mp hγ]
      exact bubbleSortRule_holdsIn_bubbleSwapPOA
    let lift := rewLiftHom {bubbleSortRule} hA (MSHom.id bubbleSortMS)
    exact lift.monotone () hrew
  · intro hswap
    induction hswap with
    | refl => exact ((rewPOA {bubbleSortRule} bubbleSortMS).le ()).le_refl _
    | tail _ hs ih =>
        refine ((rewPOA {bubbleSortRule} bubbleSortMS).le ()).le_trans _ _ _ ih ?_
        cases hs with
        | @swap l₁ l₂ m n hnm =>
            let R := rewPOA {bubbleSortRule} bubbleSortMS
            have hrule := rewPOA_models {bubbleSortRule} bubbleSortMS bubbleSortRule
              (Set.mem_singleton _)
            let θ : ∀ u, TwoNatVars u → R.toMS.carrier u
              | .inl .nat, .m => m
              | .inl .nat, .n => n
              | .inl .bool, e => PEmpty.elim e
              | .inr _, e => PEmpty.elim e
            have hmn : (R.le ()).le ([m, n] : List ℕ) [n, m] := by
              have h0 := hrule θ
                (fun a ha ↦ by
                  rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
                  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
                  change decide (n < m) = true
                  exact decide_eq_true hnm)
                (fun _ ha ↦ nomatch ha)
              rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at h0
              exact h0
            have h₁ : (R.le ()).le (l₁ ++ [m, n]) (l₁ ++ [n, m]) :=
              R.monotone BubbleSortOp.append (.cons ((R.le ()).le_refl l₁) (.cons hmn .nil))
            exact R.monotone BubbleSortOp.append (.cons h₁ (.cons ((R.le ()).le_refl l₂) .nil))

/-- The free `(D, S, F, Γ)`-model `rewPOA {bubbleSortRule} bubbleSortMS` over `bubbleSortMS`
equals `bubbleSwapPOA`. -/
theorem rewPOA_bubbleSort_eq :
    rewPOA {bubbleSortRule} bubbleSortMS = bubbleSwapPOA := by
  refine POAlgebra.ext' rfl fun () l l' ↦ ?_
  exact rewRel_bubbleSort_iff l l'

/-- Sorted list `[1, 2]` does not rewrite to `[2, 1]` in `rewPOA {bubbleSortRule} bubbleSortMS`. -/
theorem not_rewRel_bubbleSort_sorted :
    ¬ rewRel {bubbleSortRule} bubbleSortMS () [1, 2] [2, 1] := by
  rw [rewRel_bubbleSort_iff]
  intro h
  have hle := bubbleSwapRel_inversions_le h
  revert hle
  decide

/-- Unguarded adjacent swap `(l₁ ++ [m, n] ++ l₂) → (l₁ ++ [n, m] ++ l₂)` omitting `n < m`,
matching the literal relation displayed in Example  item 2. -/
inductive UnguardedBubbleSwapStep : List ℕ → List ℕ → Prop where
  /-- Unconditionally swaps adjacent elements `m` and `n`. -/
  | swap (l₁ l₂ : List ℕ) (m n : ℕ) :
      UnguardedBubbleSwapStep (l₁ ++ [m, n] ++ l₂) (l₁ ++ [n, m] ++ l₂)

/-- Without the guard `n < m`, `[1, 2]` swaps to `[2, 1]`, so the unguarded swap preorder
differs from `rewPOA {bubbleSortRule} bubbleSortMS`. -/
theorem unguardedBubbleSwap_ne_rewRel :
    Relation.ReflTransGen UnguardedBubbleSwapStep [1, 2] [2, 1] ∧
      ¬ rewRel {bubbleSortRule} bubbleSortMS () [1, 2] [2, 1] :=
  ⟨Relation.ReflTransGen.single (UnguardedBubbleSwapStep.swap [] [] 1 2),
    not_rewRel_bubbleSort_sorted⟩

/-! ### 6. Free Rewriting Model of `SOLUTIONS` and Non-Determinism -/

/-- The rewriting relation `rewRel {solRule} solMS ()` coincides with `∃ k : ℕ, n ^ (2 ^ k) = m`. -/
theorem rewRel_sol_iff (m n : ℤ) :
    rewRel {solRule} solMS () m n ↔ ∃ k : ℕ, n ^ (2 ^ k) = m := by
  constructor
  · intro hrew
    have hA : ∀ γ ∈ ({solRule} : Set (CondTrans solSig)), γ.HoldsIn solModelA := by
      intro γ hγ
      rw [Set.mem_singleton_iff.mp hγ]
      exact solRule_holdsIn_solModelA
    let lift := rewLiftHom {solRule} hA (MSHom.id solMS)
    exact lift.monotone () hrew
  · rintro ⟨k, rfl⟩
    let R := rewPOA {solRule} solMS
    induction k generalizing n with
    | zero =>
        rw [pow_zero, pow_one]
        exact rewRel_refl {solRule} solMS () n
    | succ k ih =>
        have hstep : (R.le ()).le (n ^ 2) n := by
          let θ : ∀ u, SolVars u → R.toMS.carrier u
            | .inl e, _ => PEmpty.elim e
            | .inr _, () => n
          have h0 := rewPOA_models {solRule} solMS solRule (Set.mem_singleton _) θ
            (fun _ ha ↦ nomatch ha) (fun _ ha ↦ nomatch ha)
          rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at h0
          exact h0
        have hih : (R.le ()).le ((n ^ 2) ^ (2 ^ k)) (n ^ 2) := ih (n ^ 2)
        have hpow : n ^ (2 ^ (k + 1)) = (n ^ 2) ^ (2 ^ k) := by
          rw [pow_succ', pow_mul]
        rw [hpow]
        exact (R.le ()).le_trans _ _ _ hih hstep

/-- The free `(D, S, F, Γ)`-model `rewPOA {solRule} solMS` over `solMS` equals `solModelA`. -/
theorem rewPOA_sol_eq : rewPOA {solRule} solMS = solModelA := by
  refine POAlgebra.ext' rfl fun () m n ↦ ?_
  exact rewRel_sol_iff m n

/-- Non-deterministic algebraic rewriting in `SOLUTIONS`: `4` rewrites both to `2` and to `-2`. -/
theorem sol_nondeterministic_four :
    rewRel {solRule} solMS () 4 2 ∧ rewRel {solRule} solMS () 4 (-2) ∧ (2 : ℤ) ≠ -2 :=
  ⟨(rewRel_sol_iff 4 2).mpr ⟨1, rfl⟩, (rewRel_sol_iff 4 (-2)).mpr ⟨1, rfl⟩, by decide⟩

/-! ### 7. User-Defined `BUBBLE-SORT` and Initial Equational Semantics -/

/-- Functoriality of `rewPOA Γ` on `MSA` isomorphisms: any `MSIso A B` lifts to a `POAIso`
between `rewPOA Γ A` and `rewPOA Γ B`. -/
def rewPOAIsoOfMSIso {sig : POASignature.{u}} (Γ : Set (CondTrans sig))
    {A : MSAlgebra.{u, v₁} sig.toMS} {B : MSAlgebra.{u, v₂} sig.toMS} (e : MSIso A B) :
    POAIso (rewPOA Γ A) (rewPOA Γ B) where
  hom := rewLiftHom Γ (rewPOA_models Γ B) e.hom
  inv := rewLiftHom Γ (rewPOA_models Γ A) e.inv
  hom_inv_id := POAHom.ext e.hom_inv_id
  inv_hom_id := POAHom.ext e.inv_hom_id

/-- Operation symbols of user-defined `BUBBLE-SORT` with Peano constructors `0` and `succ`. -/
inductive UserBubbleOp : List (BubbleDataSort ⊕ Unit) → BubbleDataSort ⊕ Unit → Type where
  /-- Constant `0 : nat`. -/
  | zero : UserBubbleOp [] (.inl .nat)
  /-- Successor `succ : nat → nat`. -/
  | succ : UserBubbleOp [.inl .nat] (.inl .nat)
  /-- Underlying `BUBBLE-SORT` operation symbol. -/
  | base {w s} : BubbleSortOp w s → UserBubbleOp w s

/-- Signature of user-defined `BUBBLE-SORT`. -/
@[reducible] def userBubbleSig : POASignature.{0} := ⟨BubbleDataSort, Unit, UserBubbleOp⟩

/-- Equation `0 < succ(n) = true`. -/
@[reducible] def userEqLtZeroSucc : CondEq userBubbleSig.toMS where
  vars := OneNatVars
  premises := []
  sort := .inl .bool
  lhs := closeTerm (sig := userBubbleSig.toMS) (X := OneNatVars)
    (.app (UserBubbleOp.base .lt)
      (.cons (.app UserBubbleOp.zero .nil)
        (.cons (.app UserBubbleOp.succ (.cons (.var ()) .nil)) .nil)))
  rhs := closeTerm (sig := userBubbleSig.toMS) (X := OneNatVars)
    (.app (UserBubbleOp.base .btrue) .nil)

/-- Equation `n < 0 = false`. -/
@[reducible] def userEqLtZeroRight : CondEq userBubbleSig.toMS where
  vars := OneNatVars
  premises := []
  sort := .inl .bool
  lhs := closeTerm (sig := userBubbleSig.toMS) (X := OneNatVars)
    (.app (UserBubbleOp.base .lt)
      (.cons (.var ()) (.cons (.app UserBubbleOp.zero .nil) .nil)))
  rhs := closeTerm (sig := userBubbleSig.toMS) (X := OneNatVars)
    (.app (UserBubbleOp.base .bfalse) .nil)

/-- Equation `succ(m) < succ(n) = m < n`. -/
@[reducible] def userEqLtSuccSucc : CondEq userBubbleSig.toMS where
  vars := TwoNatVars
  premises := []
  sort := .inl .bool
  lhs := closeTerm (sig := userBubbleSig.toMS) (X := TwoNatVars)
    (.app (UserBubbleOp.base .lt)
      (.cons (.app UserBubbleOp.succ (.cons (.var TwoNatVar.m) .nil))
        (.cons (.app UserBubbleOp.succ (.cons (.var TwoNatVar.n) .nil)) .nil)))
  rhs := closeTerm (sig := userBubbleSig.toMS) (X := TwoNatVars)
    (.app (UserBubbleOp.base .lt)
      (.cons (.var TwoNatVar.m) (.cons (.var TwoNatVar.n) .nil)))

/-- Equation `(l₀ ++ l₁) ++ l₂ = l₀ ++ (l₁ ++ l₂)` over `userBubbleSig`. -/
@[reducible] def userEqAppendAssoc : CondEq userBubbleSig.toMS where
  vars := ThreeListVars
  premises := []
  sort := .inr ()
  lhs := closeTerm (sig := userBubbleSig.toMS) (X := ThreeListVars)
    (.app (UserBubbleOp.base .append)
      (.cons (.app (UserBubbleOp.base .append) (.cons (.var 0) (.cons (.var 1) .nil)))
        (.cons (.var 2) .nil)))
  rhs := closeTerm (sig := userBubbleSig.toMS) (X := ThreeListVars)
    (.app (UserBubbleOp.base .append)
      (.cons (.var 0)
        (.cons (.app (UserBubbleOp.base .append) (.cons (.var 1) (.cons (.var 2) .nil))) .nil)))

/-- Left unit equation `nil ++ l = l` over `userBubbleSig`. -/
@[reducible] def userEqAppendNilLeft : CondEq userBubbleSig.toMS where
  vars := OneListVars
  premises := []
  sort := .inr ()
  lhs := closeTerm (sig := userBubbleSig.toMS) (X := OneListVars)
    (.app (UserBubbleOp.base .append)
      (.cons (.app (UserBubbleOp.base .nil) .nil) (.cons (.var ()) .nil)))
  rhs := closeTerm (sig := userBubbleSig.toMS) (X := OneListVars) (.var ())

/-- Right unit equation `l ++ nil = l` over `userBubbleSig`. -/
@[reducible] def userEqAppendNilRight : CondEq userBubbleSig.toMS where
  vars := OneListVars
  premises := []
  sort := .inr ()
  lhs := closeTerm (sig := userBubbleSig.toMS) (X := OneListVars)
    (.app (UserBubbleOp.base .append)
      (.cons (.var ()) (.cons (.app (UserBubbleOp.base .nil) .nil) .nil)))
  rhs := closeTerm (sig := userBubbleSig.toMS) (X := OneListVars) (.var ())

/-- Four-equation specification omitting the monoid unit equations for `nil`. -/
def userBubbleRawEqs : Set (CondEq userBubbleSig.toMS) :=
  {userEqLtZeroSucc, userEqLtZeroRight, userEqLtSuccSucc, userEqAppendAssoc}

/-- Complete six-equation specification of Peano `<` and list concatenation monoid `(++, nil)`. -/
def userBubbleEqs : Set (CondEq userBubbleSig.toMS) :=
  {userEqLtZeroSucc, userEqLtZeroRight, userEqLtSuccSucc, userEqAppendAssoc,
    userEqAppendNilLeft, userEqAppendNilRight}

/-- Conditional transition `crl m n => n m if n < m` over `userBubbleSig`. -/
@[reducible] def userBubbleRule : CondTrans userBubbleSig where
  vars := TwoNatVars
  premises :=
    [ .inl
        { sort := .inl .bool
          lhs := closePOATerm (sig := userBubbleSig) (X := TwoNatVars)
            (.app (UserBubbleOp.base .lt)
              (.cons (.var TwoNatVar.n) (.cons (.var TwoNatVar.m) .nil)))
          rhs := closePOATerm (sig := userBubbleSig) (X := TwoNatVars)
            (.app (UserBubbleOp.base .btrue) .nil) } ]
  sort := ()
  lhs := closePOATerm (sig := userBubbleSig) (X := TwoNatVars)
    (.app (UserBubbleOp.base .append)
      (.cons (.app (UserBubbleOp.base .elem) (.cons (.var TwoNatVar.m) .nil))
        (.cons (.app (UserBubbleOp.base .elem) (.cons (.var TwoNatVar.n) .nil)) .nil)))
  rhs := closePOATerm (sig := userBubbleSig) (X := TwoNatVars)
    (.app (UserBubbleOp.base .append)
      (.cons (.app (UserBubbleOp.base .elem) (.cons (.var TwoNatVar.n) .nil))
        (.cons (.app (UserBubbleOp.base .elem) (.cons (.var TwoNatVar.m) .nil)) .nil)))

/-- Standard many-sorted algebra `(ℕ, Bool, List ℕ)` over `userBubbleSig.toMS`. -/
@[reducible] def userBubbleMS : MSAlgebra.{0, 0} userBubbleSig.toMS where
  carrier := BubbleCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .zero, .nil => (0 : ℕ)
    | _, _, .succ, .cons n .nil => n + 1
    | _, _, .base g, args => bubbleSortMS.op g args

/-- Ordered adjacent-swap `POAlgebra` over `userBubbleSig` with underlying algebra
`userBubbleMS`. -/
@[reducible] def userBubbleSwapPOA : POAlgebra.{0, 0} userBubbleSig where
  toMS := userBubbleMS
  le := bubbleSwapPOA.le
  monotone' {w s} fn _ _ hrel := match w, s, fn with
    | _, _, .base g => bubbleSwapPOA.monotone g (pointwiseRel_change_sig hrel)

private abbrev FreeSemigroupCarrier : BubbleDataSort ⊕ Unit → Type
  | .inl .nat => ℕ
  | .inl .bool => Bool
  | .inr _ => List (Option ℕ)

@[reducible] private def freeSemigroupBubbleMS : MSAlgebra.{0, 0} userBubbleSig.toMS where
  carrier := FreeSemigroupCarrier
  op {w s} fn args := match w, s, fn, args with
    | _, _, .zero, .nil => (0 : ℕ)
    | _, _, .succ, .cons n .nil => n + 1
    | _, _, .base .btrue, .nil => true
    | _, _, .base .bfalse, .nil => false
    | _, _, .base .lt, .cons m (.cons n .nil) => decide (m < n)
    | _, _, .base .elem, .cons n .nil => [some n]
    | _, _, .base .nil, .nil => [none]
    | _, _, .base .append, .cons l₁ (.cons l₂ .nil) => l₁ ++ l₂

private lemma userBubbleRawEqs_holdsIn_freeSemigroup :
    ∀ c ∈ userBubbleRawEqs, c.HoldsIn freeSemigroupBubbleMS := by
  intro c hc θ _
  rcases hc with rfl | rfl | rfl | rfl
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp [List.append_assoc]

/-- Without the unit laws `nil ++ l = l` and `l ++ nil = l`, `initialAlgebra userBubbleRawEqs` is
not isomorphic to `userBubbleMS` (`[nil] ≠ [append nil nil]`). -/
theorem isEmpty_msIso_initialAlgebra_userBubbleRawEqs :
    IsEmpty (MSIso (initialAlgebra userBubbleRawEqs) userBubbleMS) := by
  refine ⟨fun e ↦ ?_⟩
  let tNil : GroundTerm userBubbleSig.toMS (.inr ()) := .app (UserBubbleOp.base .nil) .nil
  let tNil2 : GroundTerm userBubbleSig.toMS (.inr ()) :=
    .app (UserBubbleOp.base .append) (.cons tNil (.cons tNil .nil))
  have hneq : (initialAlgebra userBubbleRawEqs).eval tNil ≠
      (initialAlgebra userBubbleRawEqs).eval tNil2 := by
    rw [initialAlgebra_eval_eq, initialAlgebra_eval_eq]
    intro heq
    have hcon := (initialAlgebra_mk_eq_iff userBubbleRawEqs).mp heq
    have hsound := eqCon_sound userBubbleRawEqs_holdsIn_freeSemigroup hcon
    change ([none] : List (Option ℕ)) = [none, none] at hsound
    exact absurd (congrArg List.length hsound) (by decide)
  have himg : e.hom (.inr ()) ((initialAlgebra userBubbleRawEqs).eval tNil) =
      e.hom (.inr ()) ((initialAlgebra userBubbleRawEqs).eval tNil2) := by
    rw [e.hom.term_pres tNil, e.hom.term_pres tNil2]
    rfl
  exact hneq ((e.bijective (.inr ())).1 himg)

lemma userBubbleEqs_holdsIn_userBubbleMS :
    ∀ c ∈ userBubbleEqs, c.HoldsIn userBubbleMS := by
  intro c hc θ _
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp [List.append_assoc]
  · rw [eval_closeTerm, eval_closeTerm]; simp
  · rw [eval_closeTerm, eval_closeTerm]; simp

private def natGround : ℕ → GroundTerm userBubbleSig.toMS (.inl .nat)
  | 0 => .app UserBubbleOp.zero .nil
  | n + 1 => .app UserBubbleOp.succ (.cons (natGround n) .nil)

private def boolGround : Bool → GroundTerm userBubbleSig.toMS (.inl .bool)
  | true => .app (UserBubbleOp.base .btrue) .nil
  | false => .app (UserBubbleOp.base .bfalse) .nil

private def listGround : List ℕ → GroundTerm userBubbleSig.toMS (.inr ())
  | [] => .app (UserBubbleOp.base .nil) .nil
  | n :: ns =>
      .app (UserBubbleOp.base .append)
        (.cons (.app (UserBubbleOp.base .elem) (.cons (natGround n) .nil))
          (.cons (listGround ns) .nil))

private def canonGround : ∀ u, BubbleCarrier u → GroundTerm userBubbleSig.toMS u
  | .inl .nat => natGround
  | .inl .bool => boolGround
  | .inr _ => listGround

private lemma eval_natGround : ∀ n : ℕ, userBubbleMS.eval (natGround n) = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (eval_natGround n)

private lemma eval_boolGround (b : Bool) : userBubbleMS.eval (boolGround b) = b := by
  cases b <;> rfl

private lemma eval_listGround : ∀ xs : List ℕ, userBubbleMS.eval (listGround xs) = xs
  | [] => rfl
  | n :: ns => congrArg₂ List.cons (eval_natGround n) (eval_listGround ns)

private lemma eval_canonGround (u : BubbleDataSort ⊕ Unit) (x : BubbleCarrier u) :
    userBubbleMS.eval (canonGround u x) = x := by
  rcases u with (_ | _) | ⟨⟩
  · exact eval_natGround x
  · exact eval_boolGround x
  · exact eval_listGround x

private lemma eqCon_lt_natGround : ∀ (m n : ℕ),
    EqCon userBubbleEqs (.inl .bool)
      (.app (UserBubbleOp.base .lt) (.cons (natGround m) (.cons (natGround n) .nil)))
      (boolGround (decide (m < n)))
  | m, 0 => by
      have hc : userEqLtZeroRight ∈ userBubbleEqs := Or.inr (Or.inl rfl)
      let σ : ∀ s, OneNatVars s → GroundTerm userBubbleSig.toMS s
        | .inl .nat, () => natGround m
        | .inl .bool, e => PEmpty.elim e
        | .inr _, e => PEmpty.elim e
      have hr := EqCon.rule hc σ (fun _ ha ↦ nomatch ha)
      rw [symm_closeTerm, symm_closeTerm] at hr
      have hdec : decide (m < 0) = false := by simp
      rw [hdec]
      exact hr
  | 0, n + 1 => by
      have hc : userEqLtZeroSucc ∈ userBubbleEqs := Or.inl rfl
      let σ : ∀ s, OneNatVars s → GroundTerm userBubbleSig.toMS s
        | .inl .nat, () => natGround n
        | .inl .bool, e => PEmpty.elim e
        | .inr _, e => PEmpty.elim e
      have hr := EqCon.rule hc σ (fun _ ha ↦ nomatch ha)
      rw [symm_closeTerm, symm_closeTerm] at hr
      have hdec : decide (0 < n + 1) = true := by simp
      rw [hdec]
      exact hr
  | m + 1, n + 1 => by
      have hc : userEqLtSuccSucc ∈ userBubbleEqs := Or.inr (Or.inr (Or.inl rfl))
      let σ : ∀ s, TwoNatVars s → GroundTerm userBubbleSig.toMS s
        | .inl .nat, .m => natGround m
        | .inl .nat, .n => natGround n
        | .inl .bool, e => PEmpty.elim e
        | .inr _, e => PEmpty.elim e
      have hr := EqCon.rule hc σ (fun _ ha ↦ nomatch ha)
      rw [symm_closeTerm, symm_closeTerm] at hr
      have hdec : decide (m + 1 < n + 1) = decide (m < n) := by simp
      rw [hdec]
      exact hr.trans (eqCon_lt_natGround m n)

private lemma eqCon_elem_natGround (m : ℕ) :
    EqCon userBubbleEqs (.inr ())
      (.app (UserBubbleOp.base .elem) (.cons (natGround m) .nil)) (listGround [m]) := by
  have hc : userEqAppendNilRight ∈ userBubbleEqs :=
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  let σ : ∀ s, OneListVars s → GroundTerm userBubbleSig.toMS s
    | .inl _, e => PEmpty.elim e
    | .inr _, () => .app (UserBubbleOp.base .elem) (.cons (natGround m) .nil)
  have hr := EqCon.rule hc σ (fun _ ha ↦ nomatch ha)
  rw [symm_closeTerm, symm_closeTerm] at hr
  exact hr.symm

private lemma eqCon_append_listGround : ∀ (xs ys : List ℕ),
    EqCon userBubbleEqs (.inr ())
      (.app (UserBubbleOp.base .append) (.cons (listGround xs) (.cons (listGround ys) .nil)))
      (listGround (xs ++ ys))
  | [], ys => by
      have hc : userEqAppendNilLeft ∈ userBubbleEqs :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      let σ : ∀ s, OneListVars s → GroundTerm userBubbleSig.toMS s
        | .inl _, e => PEmpty.elim e
        | .inr _, () => listGround ys
      have hr := EqCon.rule hc σ (fun _ ha ↦ nomatch ha)
      rw [symm_closeTerm, symm_closeTerm] at hr
      exact hr
  | m :: xs, ys => by
      have hc : userEqAppendAssoc ∈ userBubbleEqs := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      let em : GroundTerm userBubbleSig.toMS (.inr ()) :=
        .app (UserBubbleOp.base .elem) (.cons (natGround m) .nil)
      let σ : ∀ s, ThreeListVars s → GroundTerm userBubbleSig.toMS s
        | .inl _, e => PEmpty.elim e
        | .inr _, 0 => em
        | .inr _, 1 => listGround xs
        | .inr _, 2 => listGround ys
      have hr := EqCon.rule hc σ (fun _ ha ↦ nomatch ha)
      rw [symm_closeTerm, symm_closeTerm] at hr
      exact hr.trans (.cong (UserBubbleOp.base .append)
        (.cons (.refl em) (.cons (eqCon_append_listGround xs ys) .nil)))

private lemma eqCon_canonGround :
    ∀ {u : BubbleDataSort ⊕ Unit} (t : GroundTerm userBubbleSig.toMS u),
      EqCon userBubbleEqs u t (canonGround u (userBubbleMS.eval t)) := by
  refine MSTerm.recOn_term
    (P := fun u t ↦ EqCon userBubbleEqs u t (canonGround u (userBubbleMS.eval t)))
    (fun e ↦ PEmpty.elim e) (fun fn args ih ↦ ?_)
  match fn, args, ih with
  | .zero, .nil, .nil => exact .refl _
  | .succ, .cons _ .nil, .cons h₁ .nil =>
      exact .cong UserBubbleOp.succ (.cons h₁ .nil)
  | .base .btrue, .nil, .nil => exact .refl _
  | .base .bfalse, .nil, .nil => exact .refl _
  | .base .lt, .cons t₁ (.cons t₂ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact (EqCon.cong (UserBubbleOp.base .lt) (.cons h₁ (.cons h₂ .nil))).trans
        (eqCon_lt_natGround (userBubbleMS.eval t₁) (userBubbleMS.eval t₂))
  | .base .nil, .nil, .nil => exact .refl _
  | .base .elem, .cons t₁ .nil, .cons h₁ .nil =>
      exact (EqCon.cong (UserBubbleOp.base .elem) (.cons h₁ .nil)).trans
        (eqCon_elem_natGround (userBubbleMS.eval t₁))
  | .base .append, .cons t₁ (.cons t₂ .nil), .cons h₁ (.cons h₂ .nil) =>
      exact (EqCon.cong (UserBubbleOp.base .append) (.cons h₁ (.cons h₂ .nil))).trans
        (eqCon_append_listGround (userBubbleMS.eval t₁) (userBubbleMS.eval t₂))

/-- The initial algebra `initialAlgebra userBubbleEqs` is isomorphic to the standard list algebra
`userBubbleMS` (`(ℕ, Bool, List ℕ)`). -/
theorem nonempty_msIso_initialAlgebra_userBubbleEqs :
    Nonempty (MSIso (initialAlgebra userBubbleEqs) userBubbleMS) := by
  refine (msIso_iff_bijective (initialAlgebra userBubbleEqs) userBubbleMS).mpr
    ⟨initialAlgebra.lift userBubbleEqs userBubbleEqs_holdsIn_userBubbleMS, fun u ↦ ⟨?_, ?_⟩⟩
  · intro q₁ q₂ hq
    obtain ⟨t₁, rfl⟩ := Quot.exists_rep q₁
    obtain ⟨t₂, rfl⟩ := Quot.exists_rep q₂
    rw [initialAlgebra.lift_mk, initialAlgebra.lift_mk] at hq
    refine Quot.sound ?_
    have h₁ := eqCon_canonGround t₁
    have h₂ := eqCon_canonGround t₂
    rw [hq] at h₁
    exact h₁.trans h₂.symm
  · intro y
    refine ⟨Quot.mk _ (canonGround u y), ?_⟩
    rw [initialAlgebra.lift_mk]
    exact eval_canonGround u y

lemma userBubbleRule_holdsIn_userBubbleSwapPOA :
    userBubbleRule.HoldsIn userBubbleSwapPOA := by
  intro θ heq _
  have hp := heq _ (List.mem_singleton.mpr rfl)
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at hp
  have hlt : θ (.inl .nat) TwoNatVar.n < θ (.inl .nat) TwoNatVar.m :=
    of_decide_eq_true hp
  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
  exact Relation.ReflTransGen.single (BubbleSwapStep.swap [] [] hlt)

private lemma rewRel_userBubble_iff (l l' : List ℕ) :
    rewRel {userBubbleRule} userBubbleMS () l l' ↔
      Relation.ReflTransGen BubbleSwapStep l l' := by
  constructor
  · intro hrew
    have hA : ∀ γ ∈ ({userBubbleRule} : Set (CondTrans userBubbleSig)),
        γ.HoldsIn userBubbleSwapPOA := by
      intro γ hγ
      rw [Set.mem_singleton_iff.mp hγ]
      exact userBubbleRule_holdsIn_userBubbleSwapPOA
    let lift := rewLiftHom {userBubbleRule} hA (MSHom.id userBubbleMS)
    exact lift.monotone () hrew
  · intro hswap
    let R := rewPOA {userBubbleRule} userBubbleMS
    induction hswap with
    | refl => exact (R.le ()).le_refl _
    | tail _ hs ih =>
        refine (R.le ()).le_trans _ _ _ ih ?_
        cases hs with
        | @swap l₁ l₂ m n hnm =>
            let θ : ∀ u, TwoNatVars u → R.toMS.carrier u
              | .inl .nat, .m => m
              | .inl .nat, .n => n
              | .inl .bool, e => PEmpty.elim e
              | .inr _, e => PEmpty.elim e
            have hmn : (R.le ()).le ([m, n] : List ℕ) [n, m] := by
              have h0 := rewPOA_models {userBubbleRule} userBubbleMS userBubbleRule
                (Set.mem_singleton _) θ
                (fun a ha ↦ by
                  rcases Sum.inl.inj (List.mem_singleton.mp ha) with rfl
                  rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm]
                  change decide (n < m) = true
                  exact decide_eq_true hnm)
                (fun _ ha ↦ nomatch ha)
              rw [eval_expandConstants_closePOATerm, eval_expandConstants_closePOATerm] at h0
              exact h0
            have h₁ : (R.le ()).le (l₁ ++ [m, n]) (l₁ ++ [n, m]) :=
              R.monotone (UserBubbleOp.base .append)
                (.cons ((R.le ()).le_refl l₁) (.cons hmn .nil))
            exact R.monotone (UserBubbleOp.base .append)
              (.cons h₁ (.cons ((R.le ()).le_refl l₂) .nil))

/-- Rewriting over `userBubbleMS` via `userBubbleRule` equals `userBubbleSwapPOA`. -/
theorem rewPOA_userBubble_eq :
    rewPOA {userBubbleRule} userBubbleMS = userBubbleSwapPOA := by
  refine POAlgebra.ext' rfl fun () l l' ↦ ?_
  exact rewRel_userBubble_iff l l'

/-- The initial preordered rewriting model `rewPOA {userBubbleRule} (initialAlgebra userBubbleEqs)`
is isomorphic as a `POA` algebra to `userBubbleSwapPOA`. -/
theorem nonempty_poaIso_rewPOA_initialAlgebra_userBubbleEqs :
    Nonempty (POAIso (rewPOA {userBubbleRule} (initialAlgebra userBubbleEqs))
      userBubbleSwapPOA) := by
  obtain ⟨e⟩ := nonempty_msIso_initialAlgebra_userBubbleEqs
  rw [← rewPOA_userBubble_eq]
  exact ⟨rewPOAIsoOfMSIso {userBubbleRule} e⟩

end Papers.arxiv_2204_12133
