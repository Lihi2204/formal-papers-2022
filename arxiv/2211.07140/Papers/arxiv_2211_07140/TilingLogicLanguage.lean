module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.DecidabilityReduction
public import PaperLib.ModelTheory.Decidability.ProofSystem

/-!
# First-Order Tiling Language and Syntactic Sentences

Defines the multi-sorted first-order language `TilingLang d`, term constructors, bounded-formula
combinators, and syntactic tiling sentences `tilingSentenceZ` and `tilingSentenceG` used in the
formalization of Corollary 1.4 of Meyerovitch, Sanadhya, and
Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`).

## Main declarations

- `Papers.arxiv_2211_07140.TilingFunc`, `Papers.arxiv_2211_07140.TilingRel`,
  `Papers.arxiv_2211_07140.TilingLang`: first-order signature for internal integers, vectors in
  $\mathbb{Z}^d$, quotient group $\Gamma$, fundamental domain $D$, and internal subsets.
- `Papers.arxiv_2211_07140.tilingSentenceZ`, `Papers.arxiv_2211_07140.tilingSentenceG`:
  syntactic sentences encoding $\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k; \mathbb{Z}^d)
  \neq \emptyset$ and $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq \emptyset$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 196–201, proof lines 444–446): first-order syntax
    for translational tilings and base theory for `\eqref{eq:tiling_reduction1}`.

## Formalization Notes

None.
-/

public section

open Function Set FirstOrder FirstOrder.Language

namespace Papers.arxiv_2211_07140

/-! ### Signature and Term Constructors -/

section Signature

/-- Function symbols of the multi-sorted first-order language `TilingLang d`. -/
inductive TilingFunc (d : ℕ) : ℕ → Type
  | zeroInt : TilingFunc d 0
  | oneInt : TilingFunc d 0
  | negInt : TilingFunc d 1
  | addInt : TilingFunc d 2
  | mulInt : TilingFunc d 2
  | mkVec : TilingFunc d d
  | coord : Fin d → TilingFunc d 1
  | zeroGrp : TilingFunc d 0
  | negGrp : TilingFunc d 1
  | addGrp : TilingFunc d 2
  | pi : TilingFunc d 1

/-- Relation symbols of `TilingLang d` for sorts, order, fundamental domain, and membership. -/
inductive TilingRel : ℕ → Type
  | isInt : TilingRel 1
  | leInt : TilingRel 2
  | isZVec : TilingRel 1
  | isGrp : TilingRel 1
  | memD : TilingRel 1
  | isZSet : TilingRel 1
  | memZSet : TilingRel 2
  | isGSet : TilingRel 1
  | memGSet : TilingRel 2

/-- Concrete first-order language for translational tilings in $\mathbb{Z}^d$ and a quotient
$\Gamma = \mathbb{Z}^d / \ker(\pi)$. -/
@[expose]
def TilingLang (d : ℕ) : Language.{0, 0} :=
  ⟨TilingFunc d, TilingRel⟩

end Signature

section Terms

variable {d : ℕ} {α : Type*}

/-- Syntactic integer zero term. -/
@[expose] def zeroIntT : (TilingLang d).Term α := Term.func .zeroInt Fin.elim0

/-- Syntactic integer one term. -/
@[expose] def oneIntT : (TilingLang d).Term α := Term.func .oneInt Fin.elim0

/-- Syntactic integer negation term. -/
@[expose] def negIntT (t : (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func .negInt ![t]

/-- Syntactic integer addition term. -/
@[expose] def addIntT (t₁ t₂ : (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func .addInt ![t₁, t₂]

/-- Syntactic integer multiplication term. -/
@[expose] def mulIntT (t₁ t₂ : (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func .mulInt ![t₁, t₂]

/-- Syntactic vector constructor from $d$ coordinate terms. -/
@[expose] def mkVecT (ts : Fin d → (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func .mkVec ts

/-- Syntactic $i$-th coordinate projection of a vector term. -/
@[expose] def coordT (i : Fin d) (t : (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func (.coord i) ![t]

/-- Syntactic coordinatewise vector addition term. -/
@[expose] def vecAddT (u v : (TilingLang d).Term α) : (TilingLang d).Term α :=
  mkVecT fun i ↦ addIntT (coordT i u) (coordT i v)

/-- Syntactic scalar multiplication term on $\mathbb{Z}^d$. -/
@[expose] def vecSmulT (c v : (TilingLang d).Term α) : (TilingLang d).Term α :=
  mkVecT fun i ↦ mulIntT c (coordT i v)

/-- Syntactic group identity element $0_\Gamma$. -/
@[expose] def zeroGrpT : (TilingLang d).Term α := Term.func .zeroGrp Fin.elim0

/-- Syntactic group negation term. -/
@[expose] def negGrpT (t : (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func .negGrp ![t]

/-- Syntactic group addition term. -/
@[expose] def addGrpT (t₁ t₂ : (TilingLang d).Term α) : (TilingLang d).Term α :=
  Term.func .addGrp ![t₁, t₂]

/-- Syntactic quotient homomorphism $\pi : \mathbb{Z}^d \to \Gamma$. -/
@[expose] def piT (t : (TilingLang d).Term α) : (TilingLang d).Term α := Term.func .pi ![t]

/-- Syntactic numeral for $n \in \mathbb{N}$. -/
@[expose] def natTerm : ℕ → (TilingLang d).Term α
  | 0 => zeroIntT
  | n + 1 => addIntT (natTerm n) oneIntT

/-- Syntactic numeral for $z \in \mathbb{Z}$. -/
@[expose] def intTerm : ℤ → (TilingLang d).Term α
  | Int.ofNat n => natTerm n
  | Int.negSucc n => negIntT (natTerm (n + 1))

/-- Syntactic closed-form vector term for $v \in \mathbb{Z}^d$. -/
@[expose] def vecTerm (v : Fin d → ℤ) : (TilingLang d).Term α :=
  mkVecT fun i ↦ intTerm (v i)

/-- Syntactic group element term representing $\pi(v)$. -/
@[expose] def grpTerm (v : Fin d → ℤ) : (TilingLang d).Term α :=
  piT (vecTerm v)

/-- Syntactic finite sum of $r$ vector terms. -/
@[expose] def vecSumT : ∀ {r : ℕ}, (Fin r → (TilingLang d).Term α) → (TilingLang d).Term α
  | 0, _ => vecTerm 0
  | _ + 1, ts => vecAddT (vecSumT fun l ↦ ts l.castSucc) (ts (Fin.last _))

/-- Lift a closed term into bound-variable context `Empty ⊕ Fin n`. -/
@[expose] def liftEmptyTerm {n : ℕ} (t : (TilingLang d).Term Empty) :
    (TilingLang d).Term (Empty ⊕ Fin n) :=
  t.relabel Sum.inl

@[simp]
theorem realize_liftEmptyTerm {M' : Type*} [(TilingLang d).Structure M'] {n : ℕ}
    (t : (TilingLang d).Term Empty) (xs : Fin n → M') :
    (liftEmptyTerm t).realize (Sum.elim Empty.elim xs) = t.realize Empty.elim := by
  simp [liftEmptyTerm, Term.realize_relabel, Sum.elim_comp_inl]

end Terms

/-! ### Bounded Formula Combinators -/

section Combinators

variable {d : ℕ}

/-- Bound variable `i : Fin n` as a term in `Empty ⊕ Fin n`. -/
@[expose] def bvTerm {n : ℕ} (i : Fin n) : (TilingLang d).Term (Empty ⊕ Fin n) :=
  Term.var (.inr i)

/-- Atomic `isInt` predicate bounded formula. -/
@[expose] def isIntF {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .isInt ![t]

/-- Atomic order relation $t_1 \le t_2$ on `isInt`. -/
@[expose] def leIntF {α : Type*} {n : ℕ} (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .leInt ![t₁, t₂]

/-- Strict order $t_1 < t_2$ on `isInt`. -/
@[expose] def ltIntF {α : Type*} {n : ℕ} (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  leIntF t₁ t₂ ⊓ ∼(leIntF t₂ t₁)

/-- Atomic `isZVec` predicate bounded formula. -/
@[expose] def isZVecF {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .isZVec ![t]

/-- Atomic `isGrp` predicate bounded formula. -/
@[expose] def isGrpF {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .isGrp ![t]

/-- Atomic fundamental-domain predicate $t \in D$. -/
@[expose] def memDF {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .memD ![t]

/-- Atomic `isZSet` predicate bounded formula. -/
@[expose] def isZSetF {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .isZSet ![t]

/-- Atomic membership $v \in S$ for $S$ of sort `isZSet`. -/
@[expose] def memZSetF {α : Type*} {n : ℕ} (v s : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .memZSet ![v, s]

/-- Atomic `isGSet` predicate bounded formula. -/
@[expose] def isGSetF {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .isGSet ![t]

/-- Atomic membership $g \in A$ for $A$ of sort `isGSet`. -/
@[expose] def memGSetF {α : Type*} {n : ℕ} (g s : (TilingLang d).Term (α ⊕ Fin n)) :
    (TilingLang d).BoundedFormula α n :=
  BoundedFormula.rel .memGSet ![g, s]

/-- Finite conjunction of a list of bounded formulas. -/
@[expose] def listConj {L : Language.{0, 0}} {α : Type*} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => ⊤
  | φ :: l => φ ⊓ listConj l

@[simp]
theorem realize_listConj {L : Language.{0, 0}} {M' : Type*} [L.Structure M']
    {α : Type*} {n : ℕ} (l : List (L.BoundedFormula α n)) (v : α → M') (xs : Fin n → M') :
    (listConj l).Realize v xs ↔ ∀ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listConj]
  | cons φ l ih =>
    simp only [listConj, BoundedFormula.realize_inf, ih, List.mem_cons, forall_eq_or_imp]

/-- Finite disjunction of a list of bounded formulas. -/
@[expose] def listDisj {L : Language.{0, 0}} {α : Type*} {n : ℕ} :
    List (L.BoundedFormula α n) → L.BoundedFormula α n
  | [] => ⊥
  | φ :: l => φ ⊔ listDisj l

@[simp]
theorem realize_listDisj {L : Language.{0, 0}} {M' : Type*} [L.Structure M']
    {α : Type*} {n : ℕ} (l : List (L.BoundedFormula α n)) (v : α → M') (xs : Fin n → M') :
    (listDisj l).Realize v xs ↔ ∃ φ ∈ l, φ.Realize v xs := by
  induction l with
  | nil => simp [listDisj]
  | cons φ l ih =>
    simp only [listDisj, BoundedFormula.realize_sup, ih, List.mem_cons, exists_eq_or_imp]

/-- Existential closure over $k$ bound variables. -/
@[expose] def exs {L : Language.{0, 0}} :
    ∀ {k : ℕ}, L.BoundedFormula Empty k → L.Sentence
  | 0, φ => φ
  | _ + 1, φ => exs φ.ex

@[simp]
theorem realize_exs {L : Language.{0, 0}} {M' : Type*} [L.Structure M'] :
    ∀ {k : ℕ} (φ : L.BoundedFormula Empty k),
      M' ⊨ exs φ ↔ ∃ ys : Fin k → M', φ.Realize Empty.elim ys
  | 0, φ => by
    simp only [exs, Sentence.Realize, Formula.Realize]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 2
    · rintro ⟨ys, h⟩
      convert h using 2
  | k + 1, φ => by
    simp only [exs, realize_exs φ.ex, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, y, hy⟩; exact ⟨Fin.snoc ys y, hy⟩
    · rintro ⟨ys, hy⟩
      refine ⟨fun i ↦ ys i.castSucc, ys (Fin.last k), ?_⟩
      have hsnoc : Fin.snoc (fun i : Fin k ↦ ys i.castSucc) (ys (Fin.last k)) = ys := by
        ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
      rwa [hsnoc]

/-- Iterated existential quantification binding $k$ inner variables above context `n`. -/
@[expose] def exsLoop {L : Language.{0, 0}} :
    ∀ (k : ℕ) {n : ℕ}, L.BoundedFormula Empty (n + k) → L.BoundedFormula Empty n
  | 0, _, φ => φ
  | k + 1, _, φ => exsLoop k φ.ex

private lemma append_snoc_eq {M' : Type*} {n k : ℕ}
    (xs : Fin n → M') (ys : Fin k → M') (y : M') :
    Fin.append xs (Fin.snoc ys y) = Fin.snoc (Fin.append xs ys) y := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · rw [Fin.append_left]
    have hc : Fin.castAdd (k + 1) j = Fin.castSucc (Fin.castAdd k j) := rfl
    rw [hc, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [Fin.snoc]
    · have hc : Fin.natAdd n (Fin.castSucc j') = Fin.castSucc (Fin.natAdd n j') := rfl
      rw [Fin.snoc_castSucc, hc, Fin.snoc_castSucc, Fin.append_right]

@[simp]
theorem realize_exsLoop {L : Language.{0, 0}} {M' : Type*} [L.Structure M'] :
    ∀ (k : ℕ) {n : ℕ} (φ : L.BoundedFormula Empty (n + k)) (xs : Fin n → M'),
      (exsLoop k φ).Realize Empty.elim xs ↔
        ∃ ys : Fin k → M', φ.Realize Empty.elim (Fin.append xs ys)
  | 0, _, φ, xs => by
    simp only [exsLoop]
    constructor
    · intro h
      refine ⟨Fin.elim0, ?_⟩
      convert h using 2
      ext i
      have hcast : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_lhs => rw [hcast, Fin.append_left]
    · rintro ⟨ys, h⟩
      convert h using 2
      ext i
      have hcast : i = Fin.castAdd 0 i := Fin.ext rfl
      conv_rhs => rw [hcast, Fin.append_left]
  | k + 1, n, φ, xs => by
    simp only [exsLoop, realize_exsLoop k φ.ex xs, BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, y, hy⟩
      exact ⟨Fin.snoc ys y, (append_snoc_eq xs ys y).symm ▸ hy⟩
    · rintro ⟨ys, hy⟩
      refine ⟨fun i ↦ ys i.castSucc, ys (Fin.last k), ?_⟩
      have hsnoc : Fin.snoc (fun i : Fin k ↦ ys i.castSucc) (ys (Fin.last k)) = ys := by
        ext i; exact Fin.lastCases (by simp) (fun j ↦ by simp) i
      rwa [← append_snoc_eq, hsnoc]

theorem realize_liftAt_one_snoc_snoc {L : Language.{0, 0}} {M' : Type*} [L.Structure M']
    {n : ℕ} (φ : L.BoundedFormula Empty (n + 1)) (xs : Fin n → M') (a b : M') :
    (φ.liftAt 1 n).Realize Empty.elim (Fin.snoc (Fin.snoc xs a) b) ↔
      φ.Realize Empty.elim (Fin.snoc xs b) := by
  rw [BoundedFormula.realize_liftAt_one (Nat.le_succ n)]
  refine iff_of_eq (congrArg (φ.Realize Empty.elim) (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simp

end Combinators

/-! ### Syntactic Tiling Sentences -/

section TilingSentences

variable {d : ℕ}

/-- Generic closed first-order sentence expressing the existence of a $k$-tuple of internal sets
$(A_0, \dots, A_{k-1})$ tiling the universe of `sortElem` by `tiles`. -/
@[expose] def finTileListSentence {k : ℕ}
    (sortElem sortSet : TilingRel 1) (memPred : TilingRel 2)
    (addOp : ∀ {m : ℕ}, (TilingLang d).Term (Empty ⊕ Fin m) →
      (TilingLang d).Term (Empty ⊕ Fin m) → (TilingLang d).Term (Empty ⊕ Fin m))
    (tiles : Fin k → List ((TilingLang d).Term Empty)) : (TilingLang d).Sentence :=
  let sortF {m : ℕ} (t : (TilingLang d).Term (Empty ⊕ Fin m)) :
      (TilingLang d).BoundedFormula Empty m :=
    BoundedFormula.rel sortElem ![t]
  let setF {m : ℕ} (t : (TilingLang d).Term (Empty ⊕ Fin m)) :
      (TilingLang d).BoundedFormula Empty m :=
    BoundedFormula.rel sortSet ![t]
  let memF {m : ℕ} (x s : (TilingLang d).Term (Empty ⊕ Fin m)) :
      (TilingLang d).BoundedFormula Empty m :=
    BoundedFormula.rel memPred ![x, s]
  let a1 : (TilingLang d).Term (Empty ⊕ Fin (k + 2)) := bvTerm (Fin.castSucc (Fin.last k))
  let a2 : (TilingLang d).Term (Empty ⊕ Fin (k + 2)) := bvTerm (Fin.last (k + 1))
  let sortSets : (TilingLang d).BoundedFormula Empty k :=
    listConj (List.ofFn fun j : Fin k ↦ setF (bvTerm j))
  let directSumConj : (TilingLang d).BoundedFormula Empty k :=
    listConj (List.ofFn fun j : Fin k ↦
      listConj ((tiles j).flatMap fun t₁ ↦ (tiles j).map fun t₂ ↦
        ∀' ∀' (sortF a1 ⟹ sortF a2 ⟹
          memF a1 (bvTerm j.castSucc.castSucc) ⟹
          memF a2 (bvTerm j.castSucc.castSucc) ⟹
          (addOp (liftEmptyTerm t₁) a1 =' addOp (liftEmptyTerm t₂) a2) ⟹
          ((liftEmptyTerm t₁ =' liftEmptyTerm t₂) ⊓ (a1 =' a2)))))
  let disjConj : (TilingLang d).BoundedFormula Empty k :=
    listConj (List.ofFn fun i : Fin k ↦
      listConj (List.ofFn fun j : Fin k ↦
        if _ : i = j then ⊤
        else listConj ((tiles i).flatMap fun t₁ ↦ (tiles j).map fun t₂ ↦
          ∀' ∀' (sortF a1 ⟹ sortF a2 ⟹
            memF a1 (bvTerm i.castSucc.castSucc) ⟹
            memF a2 (bvTerm j.castSucc.castSucc) ⟹
            ∼(addOp (liftEmptyTerm t₁) a1 =' addOp (liftEmptyTerm t₂) a2)))))
  let xVar : (TilingLang d).Term (Empty ⊕ Fin (k + 1)) := bvTerm (Fin.last k)
  let xVar2 : (TilingLang d).Term (Empty ⊕ Fin (k + 2)) := bvTerm (Fin.castSucc (Fin.last k))
  let coverFormula : (TilingLang d).BoundedFormula Empty k :=
    ∀' (sortF xVar ⟹
      listDisj (List.ofFn fun j : Fin k ↦
        listDisj ((tiles j).map fun t ↦
          ∃' (sortF a2 ⊓ memF a2 (bvTerm j.castSucc.castSucc) ⊓
            (addOp (liftEmptyTerm t) a2 =' xVar2)))))
  exs (sortSets ⊓ directSumConj ⊓ disjConj ⊓ coverFormula)

/-- Syntactic first-order sentence encoding $\mathrm{Tile}(\tilde F_1, \dots, \tilde F_k;
\mathbb{Z}^d) \neq \emptyset$ in `TilingLang d`. -/
@[expose] noncomputable def tilingSentenceZ {k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ)) :
    (TilingLang d).Sentence :=
  finTileListSentence (d := d) .isZVec .isZSet .memZSet (fun u v ↦ vecAddT u v)
    (fun j ↦ (F_tilde j).toList.map vecTerm)

/-- Syntactic first-order sentence encoding $\mathrm{Tile}(F_1, \dots, F_k; \Gamma) \neq
\emptyset$ in `TilingLang d` via fundamental-domain representatives of $F_1, \dots, F_k$. -/
@[expose] noncomputable def tilingSentenceG {k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker)
    (F : Fin k → Finset Γ) : (TilingLang d).Sentence :=
  finTileListSentence (d := d) .isGrp .isGSet .memGSet (fun u v ↦ addGrpT u v)
    (fun j ↦ (F j).toList.map fun g ↦ grpTerm (cosetRep π hsurj hD g))

end TilingSentences

section LanguageAPI

variable {d : ℕ}

theorem natTerm_zero {α : Type*} : (natTerm 0 : (TilingLang d).Term α) = zeroIntT := rfl

theorem natTerm_succ {α : Type*} (n : ℕ) :
    (natTerm (n + 1) : (TilingLang d).Term α) = addIntT (natTerm n) oneIntT := rfl

theorem intTerm_ofNat {α : Type*} (n : ℕ) :
    (intTerm (Int.ofNat n) : (TilingLang d).Term α) = natTerm n := rfl

theorem intTerm_negSucc {α : Type*} (n : ℕ) :
    (intTerm (Int.negSucc n) : (TilingLang d).Term α) = negIntT (natTerm (n + 1)) := rfl

theorem vecTerm_def {α : Type*} (v : Fin d → ℤ) :
    (vecTerm v : (TilingLang d).Term α) = mkVecT fun i ↦ intTerm (v i) := rfl

theorem grpTerm_def {α : Type*} (v : Fin d → ℤ) :
    (grpTerm v : (TilingLang d).Term α) = piT (vecTerm v) := rfl

theorem vecSumT_zero {α : Type*} (ts : Fin 0 → (TilingLang d).Term α) :
    vecSumT ts = vecTerm 0 := rfl

theorem vecSumT_succ {α : Type*} {r : ℕ} (ts : Fin (r + 1) → (TilingLang d).Term α) :
    vecSumT ts = vecAddT (vecSumT fun l ↦ ts l.castSucc) (ts (Fin.last r)) := rfl

theorem bvTerm_def {n : ℕ} (i : Fin n) :
    (bvTerm (d := d) i) = Term.var (.inr i) := rfl

@[simp]
theorem realize_bvTerm {n : ℕ} {M' : Type*} [(TilingLang d).Structure M']
    (v : Empty → M') (xs : Fin n → M') (i : Fin n) :
    (bvTerm (d := d) i).realize (Sum.elim v xs) = xs i := rfl

theorem ltIntF_def {α : Type*} {n : ℕ} (t₁ t₂ : (TilingLang d).Term (α ⊕ Fin n)) :
    ltIntF t₁ t₂ = leIntF t₁ t₂ ⊓ ∼(leIntF t₂ t₁) := rfl

theorem isZSetF_def {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    isZSetF t = @BoundedFormula.rel (TilingLang d) α n 1 .isZSet ![t] := rfl

theorem memZSetF_def {α : Type*} {n : ℕ} (v s : (TilingLang d).Term (α ⊕ Fin n)) :
    memZSetF v s = @BoundedFormula.rel (TilingLang d) α n 2 .memZSet ![v, s] := rfl

theorem isGSetF_def {α : Type*} {n : ℕ} (t : (TilingLang d).Term (α ⊕ Fin n)) :
    isGSetF t = @BoundedFormula.rel (TilingLang d) α n 1 .isGSet ![t] := rfl

theorem memGSetF_def {α : Type*} {n : ℕ} (g s : (TilingLang d).Term (α ⊕ Fin n)) :
    memGSetF g s = @BoundedFormula.rel (TilingLang d) α n 2 .memGSet ![g, s] := rfl

theorem tilingSentenceZ_def {k : ℕ} (F_tilde : Fin k → Finset (Fin d → ℤ)) :
    tilingSentenceZ (d := d) F_tilde =
      finTileListSentence (d := d) .isZVec .isZSet .memZSet (fun u v ↦ vecAddT u v)
        (fun j ↦ (F_tilde j).toList.map vecTerm) := rfl

theorem tilingSentenceG_def {k : ℕ} {Γ : Type*} [AddCommGroup Γ]
    (π : (Fin d → ℤ) →+ Γ) (hsurj : Surjective π)
    {D : Set (Fin d → ℤ)} (hD : IsFundamentalDomain D π.ker) (F : Fin k → Finset Γ) :
    tilingSentenceG (d := d) π hsurj hD F =
      finTileListSentence (d := d) .isGrp .isGSet .memGSet (fun u v ↦ addGrpT u v)
        (fun j ↦ (F j).toList.map fun g ↦ grpTerm (cosetRep π hsurj hD g)) := rfl

theorem finTileListSentence_def {k : ℕ}
    (sortElem sortSet : TilingRel 1) (memPred : TilingRel 2)
    (addOp : ∀ {m : ℕ}, (TilingLang d).Term (Empty ⊕ Fin m) →
      (TilingLang d).Term (Empty ⊕ Fin m) → (TilingLang d).Term (Empty ⊕ Fin m))
    (tiles : Fin k → List ((TilingLang d).Term Empty)) :
    finTileListSentence (d := d) sortElem sortSet memPred addOp tiles =
      let sortF {m : ℕ} (t : (TilingLang d).Term (Empty ⊕ Fin m)) :
          (TilingLang d).BoundedFormula Empty m :=
        BoundedFormula.rel sortElem ![t]
      let setF {m : ℕ} (t : (TilingLang d).Term (Empty ⊕ Fin m)) :
          (TilingLang d).BoundedFormula Empty m :=
        BoundedFormula.rel sortSet ![t]
      let memF {m : ℕ} (x s : (TilingLang d).Term (Empty ⊕ Fin m)) :
          (TilingLang d).BoundedFormula Empty m :=
        BoundedFormula.rel memPred ![x, s]
      let a1 : (TilingLang d).Term (Empty ⊕ Fin (k + 2)) := bvTerm (Fin.castSucc (Fin.last k))
      let a2 : (TilingLang d).Term (Empty ⊕ Fin (k + 2)) := bvTerm (Fin.last (k + 1))
      let sortSets : (TilingLang d).BoundedFormula Empty k :=
        listConj (List.ofFn fun j : Fin k ↦ setF (bvTerm j))
      let directSumConj : (TilingLang d).BoundedFormula Empty k :=
        listConj (List.ofFn fun j : Fin k ↦
          listConj ((tiles j).flatMap fun t₁ ↦ (tiles j).map fun t₂ ↦
            ∀' ∀' (sortF a1 ⟹ sortF a2 ⟹
              memF a1 (bvTerm j.castSucc.castSucc) ⟹
              memF a2 (bvTerm j.castSucc.castSucc) ⟹
              (addOp (liftEmptyTerm t₁) a1 =' addOp (liftEmptyTerm t₂) a2) ⟹
              ((liftEmptyTerm t₁ =' liftEmptyTerm t₂) ⊓ (a1 =' a2)))))
      let disjConj : (TilingLang d).BoundedFormula Empty k :=
        listConj (List.ofFn fun i : Fin k ↦
          listConj (List.ofFn fun j : Fin k ↦
            if _ : i = j then ⊤
            else listConj ((tiles i).flatMap fun t₁ ↦ (tiles j).map fun t₂ ↦
              ∀' ∀' (sortF a1 ⟹ sortF a2 ⟹
                memF a1 (bvTerm i.castSucc.castSucc) ⟹
                memF a2 (bvTerm j.castSucc.castSucc) ⟹
                ∼(addOp (liftEmptyTerm t₁) a1 =' addOp (liftEmptyTerm t₂) a2)))))
      let xVar : (TilingLang d).Term (Empty ⊕ Fin (k + 1)) := bvTerm (Fin.last k)
      let xVar2 : (TilingLang d).Term (Empty ⊕ Fin (k + 2)) := bvTerm (Fin.castSucc (Fin.last k))
      let coverFormula : (TilingLang d).BoundedFormula Empty k :=
        ∀' (sortF xVar ⟹
          listDisj (List.ofFn fun j : Fin k ↦
            listDisj ((tiles j).map fun t ↦
              ∃' (sortF a2 ⊓ memF a2 (bvTerm j.castSucc.castSucc) ⊓
                (addOp (liftEmptyTerm t) a2 =' xVar2)))))
      exs (sortSets ⊓ directSumConj ⊓ disjConj ⊓ coverFormula) := rfl

end LanguageAPI

end Papers.arxiv_2211_07140
