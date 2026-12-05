module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Satisfiability degrees
   for BCK-algebras", arXiv:2209.13704, https://arxiv.org/abs/2209.13704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13704.Defs
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

/-!
# Algebraic Constructions and Standard Small BCK-Algebras

This module formalizes the general BCK-algebra constructions and small-order reference algebras from
Section 2 of C. Matthew Evans, *Satisfiability degrees for BCK-algebras* (`arXiv:2209.13704`):

- Direct products of bounded BCK-algebras (`instProdBoundedSubtractiveBCKAlgebra`,
  `instPiBoundedSubtractiveBCKAlgebra`).
- Indexed BCK-unions `IndexedBCKUnion` ($\bigsqcup_{\lambda \in \Lambda} A_\lambda$) and binary
  BCK-unions `BCKUnion` ($A \sqcup B$).
- Iséki's one-element top extension `IsekiExt` ($A \oplus \top$), which yields a bounded
  non-commutative BCK-algebra containing $A$ as a maximal ideal (`IsekiExt.baseIdeal_isMaximal`).
- The family of finite linear commutative BCK-chains `BCKChain` ($\mathbf{C}_n$) and the Table 1
  algebras `BCKTwo` ($\mathbf{2}$), `ThreeP` ($\mathbf{3}^{\mathrm{p}}$), and `ThreeC`
  ($\mathbf{3}^{\mathrm{c}}$).

## Main declarations

- `Papers.arxiv_2209_13704.IndexedBCKUnion`: indexed BCK-union
  $\bigsqcup_{\lambda \in \Lambda} A_\lambda$.
- `Papers.arxiv_2209_13704.BCKUnion`: binary BCK-union $A \sqcup B$.
- `Papers.arxiv_2209_13704.IsekiExt`, `Papers.arxiv_2209_13704.IsekiExt.baseIdeal`:
  Iséki's extension $A \oplus \top$ and its maximal ideal $A$.
- `Papers.arxiv_2209_13704.BCKChain`, `Papers.arxiv_2209_13704.BCKTwo`,
  `Papers.arxiv_2209_13704.ThreeP`, `Papers.arxiv_2209_13704.ThreeC`: finite BCK-chains
  $\mathbf{C}_n$ and Table 1 algebras $\mathbf{2}$, $\mathbf{3}^{\mathrm{p}}$,
  $\mathbf{3}^{\mathrm{c}}$.

## Source correspondence

- `Sat_deg_for_BCK_algs.tex:165-166`: `IndexedBCKUnion`, `BCKUnion`.
- `Sat_deg_for_BCK_algs.tex:168-173`: `IsekiExt`, `IsekiExt.not_isCommutative`,
  `IsekiExt.baseIdeal`, `IsekiExt.baseIdeal_isMaximal`.
- `Sat_deg_for_BCK_algs.tex:175-201` (Table `\label{tab:algs}` and $\mathbf{C}_n$): `BCKChain`,
  `BCKTwo`, `ThreeP`, `ThreeC`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_13704

open SubtractiveBCKAlgebra

/-! ### Direct Products of Bounded BCK-Algebras -/

/-- Direct product of two bounded subtractive BCK-algebras. -/
instance instProdBoundedSubtractiveBCKAlgebra (A B : Type*)
    [BoundedSubtractiveBCKAlgebra A] [BoundedSubtractiveBCKAlgebra B] :
    BoundedSubtractiveBCKAlgebra (A × B) where
  one := (1, 1)
  bckSub_one p := Prod.ext (BoundedSubtractiveBCKAlgebra.bckSub_one p.1)
    (BoundedSubtractiveBCKAlgebra.bckSub_one p.2)

@[simp]
theorem prod_one_fst {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] : ((1 : A × B).1) = 1 := by
  rfl

@[simp]
theorem prod_one_snd {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] : ((1 : A × B).2) = 1 := by
  rfl

@[simp]
theorem prod_bckNeg_fst {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (p : A × B) : (bckNeg p).1 = bckNeg p.1 := by
  rw [bckNeg_def, bckNeg_def]
  rfl

@[simp]
theorem prod_bckNeg_snd {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (p : A × B) : (bckNeg p).2 = bckNeg p.2 := by
  rw [bckNeg_def, bckNeg_def]
  rfl

@[simp]
theorem prod_bckJoin_fst {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (p q : A × B) : (bckJoin p q).1 = bckJoin p.1 q.1 := by
  rw [bckJoin_def, bckJoin_def, prod_bckNeg_fst, Prod.bckMeet_fst, prod_bckNeg_fst,
    prod_bckNeg_fst]

@[simp]
theorem prod_bckJoin_snd {A B : Type*} [BoundedSubtractiveBCKAlgebra A]
    [BoundedSubtractiveBCKAlgebra B] (p q : A × B) : (bckJoin p q).2 = bckJoin p.2 q.2 := by
  rw [bckJoin_def, bckJoin_def, prod_bckNeg_snd, Prod.bckMeet_snd, prod_bckNeg_snd,
    prod_bckNeg_snd]

/-- Direct product of an indexed family of bounded subtractive BCK-algebras. -/
instance instPiBoundedSubtractiveBCKAlgebra {ι : Type*} {A : ι → Type*}
    [∀ i, BoundedSubtractiveBCKAlgebra (A i)] :
    BoundedSubtractiveBCKAlgebra (∀ i, A i) where
  one _ := 1
  bckSub_one f := funext fun i ↦ BoundedSubtractiveBCKAlgebra.bckSub_one (f i)

@[simp]
theorem pi_one_apply {ι : Type*} {A : ι → Type*} [∀ i, BoundedSubtractiveBCKAlgebra (A i)]
    (i : ι) : (1 : ∀ i, A i) i = 1 := by
  rfl

@[simp]
theorem pi_bckNeg_apply {ι : Type*} {A : ι → Type*} [∀ i, BoundedSubtractiveBCKAlgebra (A i)]
    (f : ∀ i, A i) (i : ι) : bckNeg f i = bckNeg (f i) := by
  rw [bckNeg_def, bckNeg_def]
  rfl

@[simp]
theorem pi_bckJoin_apply {ι : Type*} {A : ι → Type*} [∀ i, BoundedSubtractiveBCKAlgebra (A i)]
    (f g : ∀ i, A i) (i : ι) : bckJoin f g i = bckJoin (f i) (g i) := by
  rw [bckJoin_def, bckJoin_def, pi_bckNeg_apply, SubtractiveBCKAlgebra.pi_bckMeet_apply,
    pi_bckNeg_apply, pi_bckNeg_apply]

/-! ### Section 2 Constructions: Indexed and Binary BCK-Unions -/

/-- The *indexed BCK-union* $\bigsqcup_{\lambda \in \Lambda} A_\lambda$ of a family of
BCK-algebras sharing a common $0$ and pairwise disjoint on nonzero elements. -/
inductive IndexedBCKUnion {Λ : Type*} (A : Λ → Type*) [∀ i, Zero (A i)] : Type _
  | zero : IndexedBCKUnion A
  | branch (i : Λ) (a : {x : A i // x ≠ 0}) : IndexedBCKUnion A

namespace IndexedBCKUnion

variable {Λ : Type*} {A : Λ → Type*}

instance instZero [∀ i, Zero (A i)] : Zero (IndexedBCKUnion A) := ⟨.zero⟩

theorem zero_def [∀ i, Zero (A i)] : (.zero : IndexedBCKUnion A) = 0 := by
  rfl

/-- Canonical embedding of the $i$-th component $A_i$ into
$\bigsqcup_{\lambda \in \Lambda} A_\lambda$. -/
def embed [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)] (i : Λ) (x : A i) : IndexedBCKUnion A :=
  if hx : x = 0 then 0 else .branch i ⟨x, hx⟩

@[simp]
theorem embed_zero [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)] (i : Λ) :
    embed (A := A) i 0 = 0 := by
  simp [embed]

@[simp]
theorem embed_ne_zero [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)] (i : Λ) {x : A i} (hx : x ≠ 0) :
    embed (A := A) i x = .branch i ⟨x, hx⟩ := by
  simp [embed, hx]

@[simp]
theorem embed_eq_zero_iff [∀ i, Zero (A i)] [∀ i, DecidableEq (A i)] (i : Λ) {x : A i} :
    embed (A := A) i x = 0 ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [embed, hx]

/-- BCK subtraction on $\bigsqcup_{\lambda \in \Lambda} A_\lambda$: agrees with $\cdot_\lambda$
when both arguments lie in $A_\lambda$, and equals $x$ otherwise. -/
def unionSub [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)] [∀ i, DecidableEq (A i)]
    (x y : IndexedBCKUnion A) : IndexedBCKUnion A :=
  match x, y with
  | .zero, _ => 0
  | u, .zero => u
  | .branch i a, .branch j b =>
    if h : i = j then
      embed i (bckSub a.1 (h ▸ b.1))
    else
      .branch i a

@[simp]
theorem zero_unionSub [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)] [∀ i, DecidableEq (A i)]
    (y : IndexedBCKUnion A) : unionSub (0 : IndexedBCKUnion A) y = 0 := by
  cases y <;> rfl

@[simp]
theorem zero_ctor_unionSub [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] (y : IndexedBCKUnion A) :
    unionSub (.zero : IndexedBCKUnion A) y = 0 := by
  cases y <;> rfl

@[simp]
theorem unionSub_zero [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)] [∀ i, DecidableEq (A i)]
    (x : IndexedBCKUnion A) : unionSub x (0 : IndexedBCKUnion A) = x := by
  cases x <;> rfl

@[simp]
theorem unionSub_zero_ctor [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] (x : IndexedBCKUnion A) :
    unionSub x (.zero : IndexedBCKUnion A) = x := by
  cases x <;> rfl

@[simp]
theorem branch_unionSub_same [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] (i : Λ) (a b : {x : A i // x ≠ 0}) :
    unionSub (.branch i a : IndexedBCKUnion A) (.branch i b) = embed i (bckSub a.1 b.1) := by
  simp [unionSub]

@[simp]
theorem branch_unionSub_ne [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] {i j : Λ} (hij : i ≠ j) (a : {x : A i // x ≠ 0})
    (b : {y : A j // y ≠ 0}) :
    unionSub (.branch i a : IndexedBCKUnion A) (.branch j b) = .branch i a := by
  simp [unionSub, hij]

@[simp]
theorem embed_unionSub [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)] [∀ i, DecidableEq (A i)]
    (i : Λ) (x y : A i) :
    unionSub (embed (A := A) i x) (embed (A := A) i y) = embed i (bckSub x y) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp [hx]
    · simp [hx, hy]

@[simp]
theorem embed_unionSub_ne [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] {i j : Λ} (hij : i ≠ j) (x : A i) (b : {y : A j // y ≠ 0}) :
    unionSub (embed (A := A) i x) (.branch j b) = embed i x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, hij]

instance instSubtractiveBCKAlgebra [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] : SubtractiveBCKAlgebra (IndexedBCKUnion A) where
  zero := 0
  le x y := unionSub x y = 0
  bckSub := unionSub
  bckSub_trans x y z := by
    cases x with
    | zero => simp
    | branch i a =>
      cases y with
      | zero =>
        cases z with
        | zero => simp
        | branch k c =>
          by_cases hik : i = k
          · subst hik
            rw [zero_def, unionSub_zero, unionSub_zero, ← embed_ne_zero i a.2,
              ← embed_ne_zero i c.2]
            simp only [embed_unionSub, bckSub_bckSub_self, embed_zero]
          · simp [hik]
      | branch j b =>
        by_cases hij : i = j
        · subst hij
          cases z with
          | zero =>
            rw [zero_def, unionSub_zero, zero_unionSub, unionSub_zero,
              ← embed_ne_zero i a.2, ← embed_ne_zero i b.2, embed_unionSub, embed_unionSub]
            have h := bckSub_trans a.1 b.1 0
            rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
            rw [h, embed_zero]
          | branch k c =>
            by_cases hik : i = k
            · subst hik
              rw [← embed_ne_zero i a.2, ← embed_ne_zero i b.2, ← embed_ne_zero i c.2]
              simp only [embed_unionSub, bckSub_trans, embed_zero]
            · have hki : k ≠ i := Ne.symm hik
              rw [branch_unionSub_same, branch_unionSub_ne hik, branch_unionSub_ne hki,
                ← embed_ne_zero i a.2, embed_unionSub]
              have h := bckSub_trans a.1 b.1 0
              rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
              rw [h, embed_zero, zero_unionSub]
        · cases z with
          | zero => simp [hij]
          | branch k c =>
            by_cases hik : i = k
            · subst hik
              rw [branch_unionSub_ne hij, branch_unionSub_same, branch_unionSub_ne hij,
                ← embed_ne_zero i a.2, ← embed_ne_zero i c.2, embed_unionSub, embed_unionSub,
                bckSub_bckSub_self, embed_zero]
            · simp [hij, hik]
  bckSub_bckSub_self x y := by
    cases x with
    | zero => simp
    | branch i a =>
      cases y with
      | zero => simp
      | branch j b =>
        by_cases hij : i = j
        · subst hij
          rw [← embed_ne_zero i a.2, ← embed_ne_zero i b.2]
          simp only [embed_unionSub, bckSub_bckSub_self, embed_zero]
        · simp [hij]
  bckSub_self x := by
    cases x with
    | zero => rfl
    | branch i a => simp
  zero_bckSub := zero_unionSub
  bckSub_antisymm {x y} hxy hyx := by
    cases x with
    | zero =>
      cases y with
      | zero => rfl
      | branch j b =>
        rw [zero_def, unionSub_zero] at hyx
        exact hyx.symm
    | branch i a =>
      cases y with
      | zero =>
        rw [zero_def, unionSub_zero] at hxy
        exact hxy
      | branch j b =>
        by_cases hij : i = j
        · subst hij
          rw [branch_unionSub_same, embed_eq_zero_iff] at hxy hyx
          exact congrArg (branch i) (Subtype.ext (bckSub_antisymm hxy hyx))
        · rw [branch_unionSub_ne hij] at hxy
          cases hxy
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

/-- Elements from distinct components $\lambda \neq \mu$ of an indexed BCK-union commute:
$a \wedge b = 0 = b \wedge a$. -/
theorem bckMeet_branch_ne [DecidableEq Λ] [∀ i, SubtractiveBCKAlgebra (A i)]
    [∀ i, DecidableEq (A i)] {i j : Λ} (hij : i ≠ j) (a : {x : A i // x ≠ 0})
    (b : {y : A j // y ≠ 0}) :
    bckMeet (.branch i a : IndexedBCKUnion A) (.branch j b) = 0 := by
  have hji : j ≠ i := Ne.symm hij
  change unionSub (.branch j b) (unionSub (.branch j b) (.branch i a)) = 0
  rw [branch_unionSub_ne hji, branch_unionSub_same, bckSub_self, embed_zero]

end IndexedBCKUnion

/-- The *binary BCK-union* $A \sqcup B$ of two BCK-algebras $A$ and $B$ sharing $0$ and disjoint
on nonzero elements. -/
inductive BCKUnion (A B : Type*) [Zero A] [Zero B] : Type _
  | zero : BCKUnion A B
  | inl (a : {x : A // x ≠ 0}) : BCKUnion A B
  | inr (b : {y : B // y ≠ 0}) : BCKUnion A B
  deriving DecidableEq

namespace BCKUnion

variable {A B : Type*}

instance instZero [Zero A] [Zero B] : Zero (BCKUnion A B) := ⟨.zero⟩

theorem zero_def [Zero A] [Zero B] : (.zero : BCKUnion A B) = 0 := by
  rfl

/-- Equivalence between `BCKUnion A B` and `Unit ⊕ {x : A // x ≠ 0} ⊕ {y : B // y ≠ 0}`. -/
def equivSum [Zero A] [Zero B] :
    BCKUnion A B ≃ Unit ⊕ {x : A // x ≠ 0} ⊕ {y : B // y ≠ 0} where
  toFun
    | .zero => Sum.inl ()
    | .inl a => Sum.inr (Sum.inl a)
    | .inr b => Sum.inr (Sum.inr b)
  invFun
    | Sum.inl () => .zero
    | Sum.inr (Sum.inl a) => .inl a
    | Sum.inr (Sum.inr b) => .inr b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | (a | b) <;> rfl

instance instFintype [Zero A] [Zero B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Fintype (BCKUnion A B) :=
  Fintype.ofEquiv _ equivSum.symm

/-- The cardinality of the binary BCK-union $A \sqcup B$ is $|A| + |B| - 1$. -/
theorem card_bckUnion [Zero A] [Zero B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    Fintype.card (BCKUnion A B) = Fintype.card A + Fintype.card B - 1 := by
  rw [Fintype.card_congr equivSum, Fintype.card_sum, Fintype.card_sum, Fintype.card_unit,
    Fintype.card_subtype_compl, Fintype.card_subtype_compl]
  have h0A : Fintype.card {x : A // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ ↦ Subtype.ext hx⟩
  have h0B : Fintype.card {y : B // y = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
  rw [h0A, h0B]
  have hA : 1 ≤ Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  have hB : 1 ≤ Fintype.card B := Fintype.card_pos_iff.mpr ⟨0⟩
  omega

/-- Embedding of the left factor $A$ into $A \sqcup B$. -/
def embedLeft [Zero A] [Zero B] [DecidableEq A] (x : A) : BCKUnion A B :=
  if hx : x = 0 then 0 else .inl ⟨x, hx⟩

/-- Embedding of the right factor $B$ into $A \sqcup B$. -/
def embedRight [Zero A] [Zero B] [DecidableEq B] (y : B) : BCKUnion A B :=
  if hy : y = 0 then 0 else .inr ⟨y, hy⟩

@[simp]
theorem embedLeft_zero [Zero A] [Zero B] [DecidableEq A] :
    embedLeft (0 : A) = (0 : BCKUnion A B) := by
  simp [embedLeft]

@[simp]
theorem embedLeft_ne_zero [Zero A] [Zero B] [DecidableEq A] {x : A} (hx : x ≠ 0) :
    embedLeft (B := B) x = .inl ⟨x, hx⟩ := by
  simp [embedLeft, hx]

@[simp]
theorem embedRight_zero [Zero A] [Zero B] [DecidableEq B] :
    embedRight (0 : B) = (0 : BCKUnion A B) := by
  simp [embedRight]

@[simp]
theorem embedRight_ne_zero [Zero A] [Zero B] [DecidableEq B] {y : B} (hy : y ≠ 0) :
    embedRight (A := A) y = .inr ⟨y, hy⟩ := by
  simp [embedRight, hy]

@[simp]
theorem embedLeft_eq_zero_iff [Zero A] [Zero B] [DecidableEq A] {x : A} :
    embedLeft (B := B) x = 0 ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [embedLeft, hx]

@[simp]
theorem embedRight_eq_zero_iff [Zero A] [Zero B] [DecidableEq B] {y : B} :
    embedRight (A := A) y = 0 ↔ y = 0 := by
  by_cases hy : y = 0 <;> simp [embedRight, hy]

/-- BCK subtraction on $A \sqcup B$. -/
def bckUnionSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B] [DecidableEq A] [DecidableEq B]
    (x y : BCKUnion A B) : BCKUnion A B :=
  match x, y with
  | .zero, _ => 0
  | u, .zero => u
  | .inl a, .inl a' => embedLeft (bckSub a.1 a'.1)
  | .inr b, .inr b' => embedRight (bckSub b.1 b'.1)
  | .inl a, .inr _ => .inl a
  | .inr b, .inl _ => .inr b

@[simp]
theorem zero_bckUnionSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (y : BCKUnion A B) :
    bckUnionSub (0 : BCKUnion A B) y = 0 := by
  cases y <;> rfl

@[simp]
theorem zero_ctor_bckUnionSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (y : BCKUnion A B) :
    bckUnionSub (.zero : BCKUnion A B) y = 0 := by
  cases y <;> rfl

@[simp]
theorem bckUnionSub_zero [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x : BCKUnion A B) :
    bckUnionSub x (0 : BCKUnion A B) = x := by
  cases x <;> rfl

@[simp]
theorem bckUnionSub_zero_ctor [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x : BCKUnion A B) :
    bckUnionSub x (.zero : BCKUnion A B) = x := by
  cases x <;> rfl

@[simp]
theorem inl_bckUnionSub_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (a a' : {x : A // x ≠ 0}) :
    bckUnionSub (.inl a : BCKUnion A B) (.inl a') = embedLeft (bckSub a.1 a'.1) := by
  rfl

@[simp]
theorem inr_bckUnionSub_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (b b' : {y : B // y ≠ 0}) :
    bckUnionSub (.inr b : BCKUnion A B) (.inr b') = embedRight (bckSub b.1 b'.1) := by
  rfl

@[simp]
theorem inl_bckUnionSub_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (a : {x : A // x ≠ 0}) (b : {y : B // y ≠ 0}) :
    bckUnionSub (.inl a : BCKUnion A B) (.inr b) = .inl a := by
  rfl

@[simp]
theorem inr_bckUnionSub_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (b : {y : B // y ≠ 0}) (a : {x : A // x ≠ 0}) :
    bckUnionSub (.inr b : BCKUnion A B) (.inl a) = .inr b := by
  rfl

@[simp]
theorem embedLeft_bckUnionSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x y : A) :
    bckUnionSub (embedLeft (B := B) x) (embedLeft (B := B) y) = embedLeft (bckSub x y) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp [hx]
    · simp [hx, hy]

@[simp]
theorem embedRight_bckUnionSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x y : B) :
    bckUnionSub (embedRight (A := A) x) (embedRight (A := A) y) = embedRight (bckSub x y) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp [hx]
    · simp [hx, hy]

@[simp]
theorem embedLeft_bckUnionSub_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x : A) (b : {y : B // y ≠ 0}) :
    bckUnionSub (embedLeft (B := B) x) (.inr b) = embedLeft x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp [hx]

@[simp]
theorem embedRight_bckUnionSub_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (y : B) (a : {x : A // x ≠ 0}) :
    bckUnionSub (embedRight (A := A) y) (.inl a) = embedRight y := by
  by_cases hy : y = 0
  · subst hy; simp
  · simp [hy]

instance instSubtractiveBCKAlgebra [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] : SubtractiveBCKAlgebra (BCKUnion A B) where
  zero := 0
  le x y := bckUnionSub x y = 0
  bckSub := bckUnionSub
  bckSub_trans x y z := by
    cases x with
    | zero => simp
    | inl a =>
      cases y with
      | zero =>
        cases z with
        | zero => simp
        | inl c =>
          rw [← embedLeft_ne_zero a.2, ← embedLeft_ne_zero c.2]
          simp only [zero_def, bckUnionSub_zero, embedLeft_bckUnionSub, bckSub_bckSub_self,
            embedLeft_zero]
        | inr c => simp
      | inl b =>
        cases z with
        | zero =>
          rw [zero_def, bckUnionSub_zero, zero_bckUnionSub, bckUnionSub_zero,
            ← embedLeft_ne_zero a.2, ← embedLeft_ne_zero b.2, embedLeft_bckUnionSub,
            embedLeft_bckUnionSub]
          have h := bckSub_trans a.1 b.1 0
          rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
          rw [h, embedLeft_zero]
        | inl c =>
          rw [← embedLeft_ne_zero a.2, ← embedLeft_ne_zero b.2, ← embedLeft_ne_zero c.2]
          simp only [embedLeft_bckUnionSub, bckSub_trans, embedLeft_zero]
        | inr c =>
          simp only [inl_bckUnionSub_inl, inl_bckUnionSub_inr, inr_bckUnionSub_inl]
          rw [← embedLeft_ne_zero a.2, embedLeft_bckUnionSub]
          have h := bckSub_trans a.1 b.1 0
          rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
          rw [h, embedLeft_zero, zero_bckUnionSub]
      | inr b =>
        cases z with
        | zero => simp
        | inl c =>
          simp only [inl_bckUnionSub_inr, inl_bckUnionSub_inl]
          rw [← embedLeft_ne_zero a.2, ← embedLeft_ne_zero c.2, embedLeft_bckUnionSub,
            embedLeft_bckUnionSub, bckSub_bckSub_self, embedLeft_zero]
        | inr c => simp
    | inr a =>
      cases y with
      | zero =>
        cases z with
        | zero => simp
        | inl c => simp
        | inr c =>
          rw [← embedRight_ne_zero a.2, ← embedRight_ne_zero c.2]
          simp only [zero_def, bckUnionSub_zero, embedRight_bckUnionSub, bckSub_bckSub_self,
            embedRight_zero]
      | inl b =>
        cases z with
        | zero => simp
        | inl c => simp
        | inr c =>
          simp only [inr_bckUnionSub_inl, inr_bckUnionSub_inr]
          rw [← embedRight_ne_zero a.2, ← embedRight_ne_zero c.2, embedRight_bckUnionSub,
            embedRight_bckUnionSub, bckSub_bckSub_self, embedRight_zero]
      | inr b =>
        cases z with
        | zero =>
          rw [zero_def, bckUnionSub_zero, zero_bckUnionSub, bckUnionSub_zero,
            ← embedRight_ne_zero a.2, ← embedRight_ne_zero b.2, embedRight_bckUnionSub,
            embedRight_bckUnionSub]
          have h := bckSub_trans a.1 b.1 0
          rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
          rw [h, embedRight_zero]
        | inl c =>
          simp only [inr_bckUnionSub_inr, inr_bckUnionSub_inl, inl_bckUnionSub_inr]
          rw [← embedRight_ne_zero a.2, embedRight_bckUnionSub]
          have h := bckSub_trans a.1 b.1 0
          rw [bckSub_zero, zero_bckSub, bckSub_zero] at h
          rw [h, embedRight_zero, zero_bckUnionSub]
        | inr c =>
          rw [← embedRight_ne_zero a.2, ← embedRight_ne_zero b.2, ← embedRight_ne_zero c.2]
          simp only [embedRight_bckUnionSub, bckSub_trans, embedRight_zero]
  bckSub_bckSub_self x y := by
    cases x with
    | zero => simp
    | inl a =>
      cases y with
      | zero => simp
      | inl b =>
        rw [← embedLeft_ne_zero a.2, ← embedLeft_ne_zero b.2]
        simp only [embedLeft_bckUnionSub, bckSub_bckSub_self, embedLeft_zero]
      | inr b => simp
    | inr a =>
      cases y with
      | zero => simp
      | inl b => simp
      | inr b =>
        rw [← embedRight_ne_zero a.2, ← embedRight_ne_zero b.2]
        simp only [embedRight_bckUnionSub, bckSub_bckSub_self, embedRight_zero]
  bckSub_self x := by
    cases x with
    | zero => rfl
    | inl a => simp
    | inr b => simp
  zero_bckSub := zero_bckUnionSub
  bckSub_antisymm {x y} hxy hyx := by
    cases x with
    | zero =>
      cases y with
      | zero => rfl
      | inl b => cases hyx
      | inr b => cases hyx
    | inl a =>
      cases y with
      | zero => cases hxy
      | inl b =>
        change embedLeft (bckSub a.1 b.1) = 0 at hxy
        change embedLeft (bckSub b.1 a.1) = 0 at hyx
        rw [embedLeft_eq_zero_iff] at hxy hyx
        exact congrArg inl (Subtype.ext (bckSub_antisymm hxy hyx))
      | inr b => cases hxy
    | inr a =>
      cases y with
      | zero => cases hxy
      | inl b => cases hxy
      | inr b =>
        change embedRight (bckSub a.1 b.1) = 0 at hxy
        change embedRight (bckSub b.1 a.1) = 0 at hyx
        rw [embedRight_eq_zero_iff] at hxy hyx
        exact congrArg inr (Subtype.ext (bckSub_antisymm hxy hyx))
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

@[simp]
theorem bckSub_inl_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (a a' : {x : A // x ≠ 0}) :
    bckSub (.inl a : BCKUnion A B) (.inl a') = embedLeft (bckSub a.1 a'.1) := by
  rfl

@[simp]
theorem bckSub_inr_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (b b' : {y : B // y ≠ 0}) :
    bckSub (.inr b : BCKUnion A B) (.inr b') = embedRight (bckSub b.1 b'.1) := by
  rfl

@[simp]
theorem bckSub_inl_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (a : {x : A // x ≠ 0}) (b : {y : B // y ≠ 0}) :
    bckSub (.inl a : BCKUnion A B) (.inr b) = .inl a := by
  rfl

@[simp]
theorem bckSub_inr_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (b : {y : B // y ≠ 0}) (a : {x : A // x ≠ 0}) :
    bckSub (.inr b : BCKUnion A B) (.inl a) = .inr b := by
  rfl

@[simp]
theorem embedLeft_bckSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x y : A) :
    bckSub (embedLeft (B := B) x) (embedLeft (B := B) y) = embedLeft (bckSub x y) :=
  embedLeft_bckUnionSub x y

@[simp]
theorem embedRight_bckSub [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x y : B) :
    bckSub (embedRight (A := A) x) (embedRight (A := A) y) = embedRight (bckSub x y) :=
  embedRight_bckUnionSub x y

@[simp]
theorem embedLeft_bckSub_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (x : A) (b : {y : B // y ≠ 0}) :
    bckSub (embedLeft (B := B) x) (.inr b) = embedLeft x :=
  embedLeft_bckUnionSub_inr x b

@[simp]
theorem embedRight_bckSub_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (y : B) (a : {x : A // x ≠ 0}) :
    bckSub (embedRight (A := A) y) (.inl a) = embedRight y :=
  embedRight_bckUnionSub_inl y a

/-- The left embedding $A \hookrightarrow A \sqcup B$ is injective. -/
theorem embedLeft_injective [Zero A] [Zero B] [DecidableEq A] :
    Function.Injective (embedLeft (A := A) (B := B)) := by
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · rw [hx, embedLeft_zero, embedLeft_ne_zero hy] at hxy; cases hxy
  · rw [hy, embedLeft_zero, embedLeft_ne_zero hx] at hxy; cases hxy
  · rw [embedLeft_ne_zero hx, embedLeft_ne_zero hy] at hxy
    injection hxy with hsub
    exact congrArg Subtype.val hsub

/-- The right embedding $B \hookrightarrow A \sqcup B$ is injective. -/
theorem embedRight_injective [Zero A] [Zero B] [DecidableEq B] :
    Function.Injective (embedRight (A := A) (B := B)) := by
  intro x y hxy
  by_cases hx : x = 0 <;> by_cases hy : y = 0
  · rw [hx, hy]
  · rw [hx, embedRight_zero, embedRight_ne_zero hy] at hxy; cases hxy
  · rw [hy, embedRight_zero, embedRight_ne_zero hx] at hxy; cases hxy
  · rw [embedRight_ne_zero hx, embedRight_ne_zero hy] at hxy
    injection hxy with hsub
    exact congrArg Subtype.val hsub

@[simp]
theorem bckMeet_inl_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (a a' : {x : A // x ≠ 0}) :
    bckMeet (.inl a : BCKUnion A B) (.inl a') = embedLeft (bckMeet a.1 a'.1) := by
  rw [bckMeet_def, bckSub_inl_inl, ← embedLeft_ne_zero a'.2, embedLeft_bckSub, ← bckMeet_def]

@[simp]
theorem bckMeet_inr_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (b b' : {y : B // y ≠ 0}) :
    bckMeet (.inr b : BCKUnion A B) (.inr b') = embedRight (bckMeet b.1 b'.1) := by
  rw [bckMeet_def, bckSub_inr_inr, ← embedRight_ne_zero b'.2, embedRight_bckSub, ← bckMeet_def]

@[simp]
theorem bckMeet_inl_inr [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (a : {x : A // x ≠ 0}) (b : {y : B // y ≠ 0}) :
    bckMeet (.inl a : BCKUnion A B) (.inr b) = 0 := by
  rw [bckMeet_def, bckSub_inr_inl, bckSub_self]

@[simp]
theorem bckMeet_inr_inl [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (b : {y : B // y ≠ 0}) (a : {x : A // x ≠ 0}) :
    bckMeet (.inr b : BCKUnion A B) (.inl a) = 0 := by
  rw [bckMeet_def, bckSub_inl_inr, bckSub_self]

/-- The BCK-union $A \sqcup B$ of two commutative BCK-algebras is commutative. -/
theorem isCommutative_of_isCommutative [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
    [DecidableEq A] [DecidableEq B] (hA : IsCommutative A) (hB : IsCommutative B) :
    IsCommutative (BCKUnion A B) := by
  intro x y
  cases x <;> cases y <;> simp [zero_def, hA _, hB _]

end BCKUnion

/-! ### Section 2 Constructions: Iséki's Extension $A \oplus \top$ -/

/-- *Iséki's extension* $A \oplus \top$ of a BCK-algebra $A$ by appending a new top element $\top$
with $x \cdot \top = 0$, $\top \cdot \top = 0$, and $\top \cdot x = \top$ for all $x \in A$. -/
inductive IsekiExt (A : Type*) : Type _
  | of (a : A) : IsekiExt A
  | top : IsekiExt A
  deriving DecidableEq

namespace IsekiExt

variable {A : Type*}

/-- Equivalence between `IsekiExt A` and `Option A`. -/
def equivOption : IsekiExt A ≃ Option A where
  toFun
    | .of a => some a
    | .top => none
  invFun
    | some a => .of a
    | none => .top
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintype [Fintype A] : Fintype (IsekiExt A) :=
  Fintype.ofEquiv _ equivOption.symm

@[simp]
theorem card_isekiExt [Fintype A] : Fintype.card (IsekiExt A) = Fintype.card A + 1 := by
  rw [Fintype.card_congr equivOption, Fintype.card_option]

/-- BCK subtraction on Iséki's extension $A \oplus \top$. -/
def isekiSub [SubtractiveBCKAlgebra A] (x y : IsekiExt A) : IsekiExt A :=
  match x, y with
  | .of a, .of b => .of (bckSub a b)
  | .of _, .top => .of 0
  | .top, .top => .of 0
  | .top, .of _ => .top

instance instBoundedSubtractiveBCKAlgebra [SubtractiveBCKAlgebra A] :
    BoundedSubtractiveBCKAlgebra (IsekiExt A) where
  zero := .of 0
  one := .top
  le x y := isekiSub x y = .of 0
  bckSub := isekiSub
  bckSub_trans x y z := by
    cases x <;> cases y <;> cases z <;> change isekiSub _ _ = .of 0 <;> simp [isekiSub]
  bckSub_bckSub_self x y := by
    cases x <;> cases y <;> change isekiSub _ _ = .of 0 <;> simp [isekiSub]
  bckSub_self x := by
    cases x <;> change isekiSub _ _ = .of 0 <;> simp [isekiSub]
  zero_bckSub x := by
    cases x <;> change isekiSub _ _ = .of 0 <;> simp [isekiSub]
  bckSub_antisymm {x y} hxy hyx := by
    cases x <;> cases y
    · change IsekiExt.of (bckSub _ _) = IsekiExt.of 0 at hxy hyx
      injection hxy with h1
      injection hyx with h2
      exact congrArg of (bckSub_antisymm h1 h2)
    · cases hyx
    · cases hxy
    · rfl
  le_iff_bckSub_eq_zero _ _ := Iff.rfl
  bckSub_one x := by
    cases x <;> rfl

@[simp]
theorem zero_def [SubtractiveBCKAlgebra A] : (0 : IsekiExt A) = .of 0 := by
  rfl

@[simp]
theorem one_def [SubtractiveBCKAlgebra A] : (1 : IsekiExt A) = .top := by
  rfl

@[simp]
theorem bckSub_of_of [SubtractiveBCKAlgebra A] (a b : A) :
    bckSub (.of a : IsekiExt A) (.of b) = .of (bckSub a b) := by
  rfl

@[simp]
theorem bckSub_of_top [SubtractiveBCKAlgebra A] (a : A) :
    bckSub (.of a : IsekiExt A) .top = 0 := by
  rfl

theorem bckSub_top_top [SubtractiveBCKAlgebra A] :
    bckSub (.top : IsekiExt A) .top = 0 := by
  rfl

@[simp]
theorem bckSub_top_of [SubtractiveBCKAlgebra A] (a : A) :
    bckSub (.top : IsekiExt A) (.of a) = .top := by
  rfl

@[simp]
theorem bckMeet_of_of [SubtractiveBCKAlgebra A] (a b : A) :
    bckMeet (.of a : IsekiExt A) (.of b) = .of (bckMeet a b) := by
  rfl

@[simp]
theorem bckMeet_of_top [SubtractiveBCKAlgebra A] (a : A) :
    bckMeet (.of a : IsekiExt A) .top = 0 := by
  simp [bckMeet_def]

@[simp]
theorem bckMeet_top_of [SubtractiveBCKAlgebra A] (a : A) :
    bckMeet (.top : IsekiExt A) (.of a) = .of a := by
  simp [bckMeet_def]

theorem bckMeet_top_top [SubtractiveBCKAlgebra A] :
    bckMeet (.top : IsekiExt A) .top = .top := by
  simp

@[simp]
theorem bckNeg_of [SubtractiveBCKAlgebra A] (a : A) :
    bckNeg (.of a : IsekiExt A) = .top := by
  rw [bckNeg_def, one_def, bckSub_top_of]

@[simp]
theorem bckNeg_top [SubtractiveBCKAlgebra A] :
    bckNeg (.top : IsekiExt A) = 0 := by
  rw [bckNeg_def, one_def, bckSub_top_top]

/-- If $A$ has a nonzero element (i.e. $|A| \ge 2$), Iséki's extension $A \oplus \top$ is
non-commutative. -/
theorem not_isCommutative [SubtractiveBCKAlgebra A] [Nontrivial A] :
    ¬ IsCommutative (IsekiExt A) := by
  intro hcomm
  obtain ⟨x, hx⟩ := exists_ne (0 : A)
  have h := hcomm (.of x) .top
  rw [bckMeet_of_top, bckMeet_top_of, zero_def, of.injEq] at h
  exact hx h.symm

/-- If $A$ is a linear BCK-algebra, then Iséki's extension $A \oplus \top$ is also linear. -/
theorem isLinearBCK_of_isLinearBCK [SubtractiveBCKAlgebra A] (hlin : IsLinearBCK A) :
    IsLinearBCK (IsekiExt A) := by
  rw [isLinearBCK_iff] at hlin ⊢
  intro x y
  cases x with
  | of a =>
    cases y with
    | of b =>
      rcases hlin a b with hab | hba
      · left
        rw [le_iff_bckSub_eq_zero] at hab ⊢
        simp [hab]
      · right
        rw [le_iff_bckSub_eq_zero] at hba ⊢
        simp [hba]
    | top => left; exact le_one _
  | top => right; exact le_one _

/-- The base algebra $A$ embedded inside $A \oplus \top$ forms a proper maximal `BCKIdeal` of
$A \oplus \top$. -/
def baseIdeal (A : Type*) [SubtractiveBCKAlgebra A] : BCKIdeal (IsekiExt A) where
  carrier := {x : IsekiExt A | x ≠ .top}
  zero_mem' := by simp
  mem_of_bckSub_mem' {x y} hxy hy := by
    cases x with
    | of a => simp
    | top =>
      cases y with
      | of b => simp at hxy
      | top => exact False.elim (hy rfl)

@[simp]
theorem mem_baseIdeal_iff [SubtractiveBCKAlgebra A] (x : IsekiExt A) :
    x ∈ baseIdeal A ↔ x ≠ .top := by
  rfl

/-- The base ideal $A \subset A \oplus \top$ is a proper ideal ($A \neq A \oplus \top$). -/
theorem baseIdeal_ne_top (A : Type*) [SubtractiveBCKAlgebra A] :
    baseIdeal A ≠ ⊤ := by
  intro h
  have hmem : (IsekiExt.top : IsekiExt A) ∈ baseIdeal A :=
    h.symm ▸ BCKIdeal.mem_top (IsekiExt.top : IsekiExt A)
  exact hmem rfl

/-- The base ideal $A \subset A \oplus \top$ is a maximal ideal: any strictly larger ideal of
$A \oplus \top$ equals $\top$. -/
theorem baseIdeal_isMaximal (A : Type*) [SubtractiveBCKAlgebra A] (I : BCKIdeal (IsekiExt A))
    (hI : baseIdeal A < I) : I = ⊤ := by
  have hnotle : ¬ I ≤ baseIdeal A := not_le_of_gt hI
  have htop : (IsekiExt.top : IsekiExt A) ∈ I := by
    by_contra hnot
    apply hnotle
    intro x hx
    cases x with
    | of a =>
      change IsekiExt.of a ≠ .top
      exact nofun
    | top => exact False.elim (hnot hx)
  ext x
  simp only [BCKIdeal.mem_top, iff_true]
  exact I.mem_of_le (le_one x) htop

end IsekiExt

/-! ### Section 2 Standard Algebras -/

/-- The finite commutative BCK-chain $\mathbf{C}_n = \{0, 1, \dots, n-1\}$ with operation
$x \cdot y = \max\{x - y, 0\}$. -/
@[ext]
structure BCKChain (n : ℕ) where
  /-- Underlying index in `Fin n`. -/
  toFin : Fin n
  deriving DecidableEq

namespace BCKChain

/-- Equivalence between `BCKChain n` and `Fin n`. -/
def equivFin (n : ℕ) : BCKChain n ≃ Fin n where
  toFun := toFin
  invFun := mk
  left_inv x := by cases x; rfl
  right_inv x := rfl

instance instFintype (n : ℕ) : Fintype (BCKChain n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

@[simp]
theorem card_bckChain (n : ℕ) : Fintype.card (BCKChain n) = n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

instance instSubtractiveBCKAlgebra (n : ℕ) [NeZero n] :
    SubtractiveBCKAlgebra (BCKChain n) where
  zero := ⟨⟨0, Nat.pos_of_neZero n⟩⟩
  le x y := x.toFin.1 ≤ y.toFin.1
  bckSub x y := ⟨⟨x.toFin.1 - y.toFin.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.toFin.2⟩⟩
  bckSub_trans x y z := by
    ext
    change (x.toFin.1 - y.toFin.1 - (x.toFin.1 - z.toFin.1)) - (z.toFin.1 - y.toFin.1) = 0
    omega
  bckSub_bckSub_self x y := by
    ext
    change (x.toFin.1 - (x.toFin.1 - y.toFin.1)) - y.toFin.1 = 0
    omega
  bckSub_self x := by
    ext
    change x.toFin.1 - x.toFin.1 = 0
    omega
  zero_bckSub x := by
    ext
    change 0 - x.toFin.1 = 0
    omega
  bckSub_antisymm {x y} hxy hyx := by
    have h1 : x.toFin.1 - y.toFin.1 = 0 := congrArg (fun z ↦ z.toFin.1) hxy
    have h2 : y.toFin.1 - x.toFin.1 = 0 := congrArg (fun z ↦ z.toFin.1) hyx
    ext
    omega
  le_iff_bckSub_eq_zero x y := by
    rw [BCKChain.ext_iff, Fin.ext_iff]
    change x.toFin.1 ≤ y.toFin.1 ↔ x.toFin.1 - y.toFin.1 = 0
    omega

instance instBoundedSubtractiveBCKAlgebra (n : ℕ) [NeZero n] :
    BoundedSubtractiveBCKAlgebra (BCKChain n) where
  toSubtractiveBCKAlgebra := instSubtractiveBCKAlgebra n
  one := ⟨⟨n - 1, Nat.sub_lt (Nat.pos_of_neZero n) Nat.one_pos⟩⟩
  bckSub_one x := by
    ext
    change x.toFin.1 - (n - 1) = 0
    have hx := x.toFin.2
    omega

@[simp]
theorem val_zero (n : ℕ) [NeZero n] : (0 : BCKChain n).toFin.1 = 0 := by
  rfl

@[simp]
theorem val_one (n : ℕ) [NeZero n] : (1 : BCKChain n).toFin.1 = n - 1 := by
  rfl

@[simp]
theorem val_bckSub (n : ℕ) [NeZero n] (x y : BCKChain n) :
    (bckSub x y).toFin.1 = x.toFin.1 - y.toFin.1 := by
  rfl

@[simp]
theorem le_iff_val_le {n : ℕ} [NeZero n] (x y : BCKChain n) :
    x ≤ y ↔ x.toFin.1 ≤ y.toFin.1 := by
  rfl

@[simp]
theorem val_bckMeet (n : ℕ) [NeZero n] (x y : BCKChain n) :
    (bckMeet x y).toFin.1 = min x.toFin.1 y.toFin.1 := by
  rw [bckMeet_def, val_bckSub, val_bckSub]
  omega

@[simp]
theorem val_bckNeg (n : ℕ) [NeZero n] (x : BCKChain n) :
    (bckNeg x).toFin.1 = n - 1 - x.toFin.1 := by
  rw [bckNeg_def, val_bckSub, val_one]

@[simp]
theorem val_bckJoin (n : ℕ) [NeZero n] (x y : BCKChain n) :
    (bckJoin x y).toFin.1 = max x.toFin.1 y.toFin.1 := by
  rw [bckJoin_def, val_bckNeg, val_bckMeet, val_bckNeg, val_bckNeg]
  have hx := x.toFin.2
  have hy := y.toFin.2
  omega

/-- Every BCK-chain $\mathbf{C}_n$ is linear. -/
theorem isLinearBCK (n : ℕ) [NeZero n] : IsLinearBCK (BCKChain n) := by
  rw [isLinearBCK_iff]
  intro x y
  rw [le_iff_val_le, le_iff_val_le]
  omega

/-- Every BCK-chain $\mathbf{C}_n$ is commutative. -/
theorem isCommutative (n : ℕ) [NeZero n] : IsCommutative (BCKChain n) := by
  intro x y
  ext
  simp [Nat.min_comm]

end BCKChain

/-- The unique 2-element BCK-algebra $\mathbf{2} = \mathbf{C}_2$. -/
abbrev BCKTwo := BCKChain 2

/-- The 2-element BCK-algebra $\mathbf{2}$ is implicative. -/
theorem bckTwo_isImplicative : IsImplicative BCKTwo := by
  rw [isImplicative_iff]
  intro x y
  ext
  have hx := x.toFin.2
  have hy := y.toFin.2
  simp only [BCKChain.val_bckSub]
  omega

/-- The 2-element BCK-algebra $\mathbf{2}$ is positive implicative. -/
theorem bckTwo_isPositiveImplicative : IsPositiveImplicative BCKTwo :=
  (isImplicative_iff_isCommutative_and_isPositiveImplicative BCKTwo).mp bckTwo_isImplicative |>.2

/-- The 2-element BCK-algebra $\mathbf{2}$ is commutative. -/
theorem bckTwo_isCommutative : IsCommutative BCKTwo :=
  BCKChain.isCommutative 2

/-- The 2-element BCK-algebra $\mathbf{2}$ is linear. -/
theorem bckTwo_isLinearBCK : IsLinearBCK BCKTwo :=
  BCKChain.isLinearBCK 2

/-- Up to BCK isomorphism, $\mathbf{2}$ is the unique 2-element BCK-algebra. -/
theorem nonempty_bckEquiv_bckTwo_of_card_eq_two (A : Type*) [SubtractiveBCKAlgebra A] [Fintype A]
    (hcard : Fintype.card A = 2) :
    ∃ (f : A ≃ BCKTwo), f 0 = 0 ∧ ∀ x y : A, f (bckSub x y) = bckSub (f x) (f y) := by
  classical
  have hnt : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  have huniv : ∀ x : A, x = 0 ∨ x = a := by
    intro x
    by_contra hnot
    push Not at hnot
    have hcard3 : 3 ≤ Fintype.card A := by
      have h0a : (0 : A) ∉ ({a, x} : Finset A) := by
        simp [ha.symm, hnot.1.symm]
      have hax : a ∉ ({x} : Finset A) := by
        simp [hnot.2.symm]
      have hsub : ({0, a, x} : Finset A).card = 3 := by
        rw [Finset.card_insert_of_notMem h0a, Finset.card_insert_of_notMem hax,
          Finset.card_singleton]
      calc 3 = ({0, a, x} : Finset A).card := hsub.symm
        _ ≤ Fintype.card A := Finset.card_le_univ _
    omega
  let toFun : A → BCKTwo := fun x ↦ if x = 0 then 0 else 1
  let invFun : BCKTwo → A := fun y ↦ if y = 0 then 0 else a
  have h10 : (1 : BCKTwo) ≠ 0 := by decide
  refine ⟨⟨toFun, invFun, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    rcases huniv x with rfl | rfl <;> simp [toFun, invFun, ha, h10]
  · intro y
    rcases y with ⟨⟨_ | _ | n, hn⟩⟩
    · change (if (if (0 : BCKTwo) = 0 then (0 : A) else a) = 0 then (0 : BCKTwo) else 1) = 0
      simp
    · change (if (if (1 : BCKTwo) = 0 then (0 : A) else a) = 0 then (0 : BCKTwo) else 1) = 1
      simp [h10, ha]
    · omega
  · change toFun 0 = 0
    simp [toFun]
  · intro x y
    change toFun (bckSub x y) = bckSub (toFun x) (toFun y)
    rcases huniv x with rfl | rfl <;> rcases huniv y with rfl | rfl <;>
      simp [toFun, ha]

/-- The 3-element commutative non-positive-implicative linear BCK-algebra
$\mathbf{3}^{\mathrm{c}} = \mathbf{C}_3$. -/
abbrev ThreeC := BCKChain 3

/-- The 3-element algebra $\mathbf{3}^{\mathrm{c}}$ is commutative. -/
theorem threeC_isCommutative : IsCommutative ThreeC :=
  BCKChain.isCommutative 3

/-- The 3-element algebra $\mathbf{3}^{\mathrm{c}}$ is linear. -/
theorem threeC_isLinearBCK : IsLinearBCK ThreeC :=
  BCKChain.isLinearBCK 3

/-- The 3-element algebra $\mathbf{3}^{\mathrm{c}}$ is not positive implicative. -/
theorem threeC_not_isPositiveImplicative : ¬ IsPositiveImplicative ThreeC := by
  rw [isPositiveImplicative_iff]
  push Not
  refine ⟨⟨⟨2, by decide⟩⟩, ⟨⟨1, by decide⟩⟩, by decide⟩

/-- The 3-element positive implicative non-commutative linear BCK-algebra
$\mathbf{3}^{\mathrm{p}}$ from Table 1. -/
inductive ThreeP : Type
  | zero : ThreeP
  | one : ThreeP
  | two : ThreeP
  deriving DecidableEq

namespace ThreeP

/-- Equivalence between `ThreeP` and `Fin 3`. -/
def equivFin3 : ThreeP ≃ Fin 3 where
  toFun
    | .zero => 0
    | .one => 1
    | .two => 2
  invFun
    | ⟨0, _⟩ => .zero
    | ⟨1, _⟩ => .one
    | ⟨2, _⟩ => .two
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_ | _ | _ | n, h⟩ <;> try rfl
    omega

instance instFintype : Fintype ThreeP :=
  Fintype.ofEquiv (Fin 3) equivFin3.symm

/-- Cayley table of $\mathbf{3}^{\mathrm{p}}$. -/
def sub : ThreeP → ThreeP → ThreeP
  | .zero, _ => .zero
  | x, .zero => x
  | .one, .one => .zero
  | .one, .two => .zero
  | .two, .one => .two
  | .two, .two => .zero

instance instBoundedSubtractiveBCKAlgebra : BoundedSubtractiveBCKAlgebra ThreeP where
  zero := .zero
  one := .two
  le x y := sub x y = .zero
  bckSub := sub
  bckSub_trans x y z := by cases x <;> cases y <;> cases z <;> rfl
  bckSub_bckSub_self x y := by cases x <;> cases y <;> rfl
  bckSub_self x := by cases x <;> rfl
  zero_bckSub x := by cases x <;> rfl
  bckSub_antisymm {x y} hxy hyx := by
    cases x <;> cases y <;> first | rfl | contradiction
  le_iff_bckSub_eq_zero _ _ := Iff.rfl
  bckSub_one x := by cases x <;> rfl

@[simp]
theorem card_threeP : Fintype.card ThreeP = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- The 3-element algebra $\mathbf{3}^{\mathrm{p}}$ is positive implicative. -/
theorem isPositiveImplicative : IsPositiveImplicative ThreeP := by
  rw [isPositiveImplicative_iff]
  intro x y
  cases x <;> cases y <;> rfl

/-- The 3-element algebra $\mathbf{3}^{\mathrm{p}}$ is not commutative. -/
theorem not_isCommutative : ¬ IsCommutative ThreeP := by
  intro h
  have h12 : bckMeet ThreeP.one ThreeP.two = bckMeet ThreeP.two ThreeP.one := h .one .two
  revert h12
  decide

/-- The 3-element algebra $\mathbf{3}^{\mathrm{p}}$ is linear. -/
theorem isLinearBCK : IsLinearBCK ThreeP := by
  rw [isLinearBCK_iff]
  intro x y
  cases x <;> cases y <;> first | (left; rfl) | (right; rfl)

end ThreeP

end Papers.arxiv_2209_13704
