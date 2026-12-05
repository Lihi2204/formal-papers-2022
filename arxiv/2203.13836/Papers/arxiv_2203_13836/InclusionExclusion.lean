module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Order.Interval.Finset.Defs
public import Papers.arxiv_2203_13836.Subtraction

import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Poset Inclusion-Exclusion for Bijections

Formalizes Section 4 ("Inclusion-exclusion") of Peter G. Doyle, *Let's reinvent subtraction*
(`arXiv:2203.13836`). Let $P$ be a partially ordered set in which every principal lower set
$\{q : q \le p\}$ is finite, and let $A_p, B_p$ be families of finite types over $P$. Writing
$A_{\le p} = \sum_{q \le p} A_q$, any family of matchings $g_p : A_{\le p} \equiv B_{\le p}$
yields matchings $f_p : A_p \equiv B_p$ both by well-founded induction with bijection subtraction
and directly via the explicit mutual recursion for $F$ and $\bar{F}$.

## Main declarations

- `Papers.arxiv_2203_13836.LowerSum`, `Papers.arxiv_2203_13836.StrictLowerSum`: the
  graded disjoint sums $A_{\le p} = \sum_{q \le p} A_q$ and $A_{< p} = \sum_{q < p} A_q$.
- `Papers.arxiv_2203_13836.totalProj`, `Papers.arxiv_2203_13836.lowerProj`: the projection
  map $\pi_A : \sum_p A_p \to P$ (`lrs.tex:452-456`) and its restriction to $A_{\le p}$.
- `Papers.arxiv_2203_13836.lowerSumSplit`: canonical equivalence
  $A_{\le p} \simeq A_p \oplus A_{< p}$.
- `Papers.arxiv_2203_13836.inclusionExclusionEquiv`,
  `Papers.arxiv_2203_13836.inclusionExclusionEquiv_of_finite_Iic`: Proposition,
  $(\forall p,\, A_{\le p} \equiv B_{\le p}) \implies (\forall p,\, A_p \equiv B_p)$.
- `Papers.arxiv_2203_13836.inclExclBijection`: explicit bijection family $f_p : A_p \simeq B_p$
  constructed by well-founded induction and subtraction on any poset with finite principal
  lower sets.
- `Papers.arxiv_2203_13836.InclExclF`, `Papers.arxiv_2203_13836.InclExclFBar`,
  `Papers.arxiv_2203_13836.inclExclFPFun`, `Papers.arxiv_2203_13836.inclExclFBarPFun`,
  `Papers.arxiv_2203_13836.inclExclRecEquiv`: mutually recursive partial functions $F(p, \cdot)$
  and $\bar{F}(p, \cdot)$ defined directly by the equations of `lrs.tex:474-495`, proved to
  terminate on $A_p$ and $B_p$ as a bijection $A_p \simeq B_p$ equal to `inclExclBijection`.

## Source correspondence

- `lrs.tex:401-409` (Section 4 setup): `LowerSum`, `StrictLowerSum`, `lowerSumSplit`.
- `lrs.tex:411-447` (, Proposition: Inclusion-exclusion):
  `inclusionExclusionEquiv_of_finite_Iic`, `inclusionExclusionEquiv`, `inclExclBijection`.
- `lrs.tex:450-457` (projection map $\pi_A$): `totalProj`, `totalProj_eq_iff`, `lowerProj`.
- `lrs.tex:459-501` (Proposition, explicit mutual recursion): `InclExclF`, `InclExclFBar`,
  `inclExclFPFun`, `inclExclFBarPFun`, `inclExclFPFun_eq_of_eq`, `inclExclFPFun_eq_of_lt`,
  `inclExclFBarPFun_eq_of_eq`, `inclExclFBarPFun_eq_of_lt`, `part_some_inclExclBijection`,
  `part_some_inclExclBijection_symm`, `inclExclRecEquiv`, `inclExclRecEquiv_eq_inclExclBijection`.

## Formalization Notes

None. Note that `F(p, x)` is total on $A_p$ (computing `f_p(x)`) and on all states reachable
from $A_p$, while on arbitrary inputs in $A_{\le p}$ it is formalized as a partial function
`LowerSum A p →. B p` since `g_p` can fix elements of $A_{< p}$ in cycles.
-/

public section

namespace Papers.arxiv_2203_13836

section PosetLowerSums

/-- The lower disjoint sum $A_{\le p} = \sum_{q \le p} A_q$. -/
abbrev LowerSum {P : Type*} [Preorder P] (A : P → Type*) (p : P) : Type _ :=
  Σ q : {q : P // q ≤ p}, A q.1

/-- The strict lower disjoint sum $A_{< p} = \sum_{q < p} A_q$. -/
abbrev StrictLowerSum {P : Type*} [Preorder P] (A : P → Type*) (p : P) : Type _ :=
  Σ q : {q : P // q < p}, A q.1

/-- The global projection $\pi_A : \sum_p A_p \to P$ (`lrs.tex:452-456`). -/
@[expose] def totalProj {P : Type*} {A : P → Type*} (x : Σ p : P, A p) : P :=
  x.1

@[simp]
theorem totalProj_mk {P : Type*} {A : P → Type*} (p : P) (a : A p) :
    totalProj (⟨p, a⟩ : Σ q : P, A q) = p := rfl

/-- Characterization $\pi_A(x) = p \iff x \in A_p$ (`lrs.tex:455`). -/
theorem totalProj_eq_iff {P : Type*} {A : P → Type*} (x : Σ q : P, A q) (p : P) :
    totalProj x = p ↔ ∃ a : A p, x = ⟨p, a⟩ := by
  rcases x with ⟨q, a⟩
  constructor
  · intro h
    dsimp only [totalProj] at h
    subst h
    exact ⟨a, rfl⟩
  · rintro ⟨a', h⟩
    exact congrArg Sigma.fst h

/-- The canonical projection $\pi_A : A_{\le p} \to P$ sending an element of $A_q$ to $q$. -/
@[expose] def lowerProj {P : Type*} [Preorder P] {A : P → Type*} {p : P} (x : LowerSum A p) :
    P :=
  totalProj ⟨x.1.1, x.2⟩

@[simp]
theorem lowerProj_mk {P : Type*} [Preorder P] {A : P → Type*} {p : P}
    (q : {q : P // q ≤ p}) (a : A q.1) : lowerProj (⟨q, a⟩ : LowerSum A p) = q.1 := rfl

theorem lowerProj_le {P : Type*} [Preorder P] {A : P → Type*} {p : P} (x : LowerSum A p) :
    lowerProj x ≤ p :=
  x.1.2

private noncomputable def lowerSumSplitFun {P : Type*} [PartialOrder P] (A : P → Type*)
    (p : P) (x : LowerSum A p) : A p ⊕ StrictLowerSum A p := by
  classical
  exact if h : x.1.1 = p then Sum.inl (h ▸ x.2)
    else Sum.inr ⟨⟨x.1.1, lt_of_le_of_ne x.1.2 h⟩, x.2⟩

private def lowerSumUnsplitFun {P : Type*} [PartialOrder P] (A : P → Type*) (p : P) :
    A p ⊕ StrictLowerSum A p → LowerSum A p
  | Sum.inl a => ⟨⟨p, le_rfl⟩, a⟩
  | Sum.inr ⟨⟨q, hq⟩, a⟩ => ⟨⟨q, le_of_lt hq⟩, a⟩

private lemma lowerSumSplit_left_inv {P : Type*} [PartialOrder P] (A : P → Type*) (p : P)
    (x : LowerSum A p) : lowerSumUnsplitFun A p (lowerSumSplitFun A p x) = x := by
  classical
  rcases x with ⟨⟨q, hq⟩, a⟩
  dsimp only [lowerSumSplitFun]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma lowerSumSplit_right_inv {P : Type*} [PartialOrder P] (A : P → Type*) (p : P)
    (y : A p ⊕ StrictLowerSum A p) :
    lowerSumSplitFun A p (lowerSumUnsplitFun A p y) = y := by
  classical
  cases y with
  | inl a =>
    dsimp only [lowerSumUnsplitFun, lowerSumSplitFun]
    simp
  | inr y =>
    rcases y with ⟨⟨q, hq⟩, a⟩
    dsimp only [lowerSumUnsplitFun, lowerSumSplitFun]
    simp [ne_of_lt hq]

/-- Canonical decomposition $A_{\le p} \simeq A_p \oplus A_{< p}$. -/
noncomputable def lowerSumSplit {P : Type*} [PartialOrder P] (A : P → Type*) (p : P) :
    LowerSum A p ≃ A p ⊕ StrictLowerSum A p where
  toFun := lowerSumSplitFun A p
  invFun := lowerSumUnsplitFun A p
  left_inv := lowerSumSplit_left_inv A p
  right_inv := lowerSumSplit_right_inv A p

@[simp]
theorem lowerSumSplit_inl {P : Type*} [PartialOrder P] (A : P → Type*) (p : P) (a : A p) :
    lowerSumSplit A p ⟨⟨p, le_rfl⟩, a⟩ = Sum.inl a := by
  change lowerSumSplitFun A p (lowerSumUnsplitFun A p (Sum.inl a)) = Sum.inl a
  exact lowerSumSplit_right_inv A p (Sum.inl a)

@[simp]
theorem lowerSumSplit_inr {P : Type*} [PartialOrder P] (A : P → Type*) {p q : P}
    (hq : q < p) (a : A q) :
    lowerSumSplit A p ⟨⟨q, le_of_lt hq⟩, a⟩ = Sum.inr ⟨⟨q, hq⟩, a⟩ := by
  change lowerSumSplitFun A p (lowerSumUnsplitFun A p (Sum.inr ⟨⟨q, hq⟩, a⟩)) =
    Sum.inr ⟨⟨q, hq⟩, a⟩
  exact lowerSumSplit_right_inv A p (Sum.inr ⟨⟨q, hq⟩, a⟩)

@[simp]
theorem lowerSumSplit_symm_inl {P : Type*} [PartialOrder P] (A : P → Type*) (p : P)
    (a : A p) : (lowerSumSplit A p).symm (Sum.inl a) = ⟨⟨p, le_rfl⟩, a⟩ := by
  unfold lowerSumSplit lowerSumUnsplitFun
  rfl

@[simp]
theorem lowerSumSplit_symm_inr {P : Type*} [PartialOrder P] (A : P → Type*) (p : P)
    (x : StrictLowerSum A p) :
    (lowerSumSplit A p).symm (Sum.inr x) = ⟨⟨x.1.1, le_of_lt x.1.2⟩, x.2⟩ := by
  unfold lowerSumSplit lowerSumUnsplitFun
  rfl

theorem lowerSumSplit_apply_eq {P : Type*} [PartialOrder P] (A : P → Type*) (p : P)
    {x : LowerSum A p} (h : lowerProj x = p) :
    lowerSumSplit A p x = Sum.inl (h ▸ x.2) := by
  rcases x with ⟨⟨q, hq⟩, a⟩
  dsimp only [lowerProj, totalProj] at h
  subst h
  exact lowerSumSplit_inl A q a

theorem lowerSumSplit_apply_ne {P : Type*} [PartialOrder P] (A : P → Type*) (p : P)
    {x : LowerSum A p} (h : lowerProj x ≠ p) :
    lowerSumSplit A p x = Sum.inr ⟨⟨lowerProj x, lt_of_le_of_ne x.1.2 h⟩, x.2⟩ := by
  rcases x with ⟨⟨q, hq⟩, a⟩
  dsimp only [lowerProj, totalProj] at h ⊢
  have hlt : q < p := lt_of_le_of_ne hq h
  exact lowerSumSplit_inr A hlt a

private lemma card_Iic_lt_of_lt {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {r p : P} (hrp : r < p) :
    Nat.card {q : P // q ≤ r} < Nat.card {q : P // q ≤ p} := by
  classical
  let _ : Finite {q : P // q ≤ r} := hP r
  let _ : Finite {q : P // q ≤ p} := hP p
  let _ : Fintype {q : P // q ≤ r} := Fintype.ofFinite _
  let _ : Fintype {q : P // q ≤ p} := Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card]
  let emb : {q : P // q ≤ r} ↪ {q : P // q ≤ p} :=
    ⟨fun q ↦ ⟨q.1, le_trans q.2 (le_of_lt hrp)⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsub : Finset.univ.map emb ⊂ (Finset.univ : Finset {q : P // q ≤ p}) := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    refine ⟨⟨p, le_rfl⟩, Finset.mem_univ _, fun hmem ↦ ?_⟩
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨⟨q, hqr⟩, _, hqp⟩
    have heq : q = p := Subtype.mk.inj hqp
    subst heq
    exact not_le_of_gt hrp hqr
  simpa using Finset.card_lt_card hsub

private lemma wellFounded_lt_of_finite_Iic {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) : WellFounded ((· < ·) : P → P → Prop) :=
  Subrelation.wf (r := InvImage (· < ·) (fun p : P ↦ Nat.card {q : P // q ≤ p}))
    (fun {_ _} h ↦ card_Iic_lt_of_lt hP h)
    (InvImage.wf _ Nat.lt_wfRel.wf)

private lemma finite_strictLowerSum_of_finite_Iic {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {B : P → Type*} {p : P}
    (hB : ∀ q : P, q < p → Finite (B q)) : Finite (StrictLowerSum B p) := by
  let _ : Finite {q : P // q ≤ p} := hP p
  have : Finite {q : P // q < p} :=
    Finite.of_injective (fun q : {q : P // q < p} ↦ (⟨q.1, le_of_lt q.2⟩ : {q : P // q ≤ p}))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have : ∀ q : {q : P // q < p}, Finite (B q.1) := fun q ↦ hB q.1 q.2
  infer_instance

/-- Every `[LocallyFiniteOrderBot P]` poset satisfies `Finite {q : P // q ≤ p}` for all `p`. -/
theorem finite_Iic_of_locallyFiniteOrderBot {P : Type*} [PartialOrder P]
    [LocallyFiniteOrderBot P] (p : P) : Finite {q : P // q ≤ p} := by
  have : Fintype {q : P // q ∈ Finset.Iic p} := inferInstance
  exact Finite.of_equiv {q : P // q ∈ Finset.Iic p}
    { toFun := fun q ↦ ⟨q.1, Finset.mem_Iic.mp q.2⟩
      invFun := fun q ↦ ⟨q.1, Finset.mem_Iic.mpr q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end PosetLowerSums

section InclusionExclusionConstruction

private def strictLowerCongr {P : Type*} [PartialOrder P] {A B : P → Type*} (p : P)
    (ih : ∀ q, q < p → A q ≃ B q) : StrictLowerSum A p ≃ StrictLowerSum B p where
  toFun x := ⟨x.1, ih x.1.1 x.1.2 x.2⟩
  invFun y := ⟨y.1, (ih y.1.1 y.1.2).symm y.2⟩
  left_inv x := by rcases x with ⟨⟨q, hq⟩, a⟩; simp
  right_inv y := by rcases y with ⟨⟨q, hq⟩, b⟩; simp

private noncomputable def splitMatching {P : Type*} [PartialOrder P] {A B : P → Type*} (p : P)
    (gp : LowerSum A p ≃ LowerSum B p) :
    A p ⊕ StrictLowerSum A p ≃ B p ⊕ StrictLowerSum B p :=
  (lowerSumSplit A p).symm.trans (gp.trans (lowerSumSplit B p))

private noncomputable def inclExclStepOfFinite {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (ih : ∀ q, q < p → A q ≃ B q) :
    A p ≃ B p :=
  have : Finite (StrictLowerSum B p) :=
    finite_strictLowerSum_of_finite_Iic hP fun q hq ↦ Finite.of_equiv (A q) (ih q hq)
  sdiff (splitMatching p (g p)) (strictLowerCongr p ih)

/-- **Proposition (Inclusion-exclusion, propositional lower-finiteness form)** (,
`lrs.tex:402-422`): on any poset `P` where `{q : q ≤ p}` is finite for every `p`, if
$A_{\le p} \equiv B_{\le p}$ for all $p \in P$ with each $A_p$ finite, then $A_p \equiv B_p$ for
all $p \in P$. -/
theorem inclusionExclusionEquiv_of_finite_Iic {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) (A B : P → Type*) [∀ p, Finite (A p)]
    (h : ∀ p : P, Matching (LowerSum A p) (LowerSum B p)) :
    ∀ p : P, Matching (A p) (B p) := by
  intro p
  let g : ∀ q : P, LowerSum A q ≃ LowerSum B q := fun q ↦ Classical.choice (h q)
  exact ⟨WellFounded.fix (wellFounded_lt_of_finite_Iic hP) (inclExclStepOfFinite hP g) p⟩

/-- **Explicit inclusion-exclusion bijection family** (`lrs.tex:424-447`):
given `g p : A_{≤ p} ≃ B_{≤ p}` for all `p : P` on any poset with finite principal lower sets
`{q : q ≤ p}`, constructs `f_p : A_p ≃ B_p` by well-founded induction and bijection subtraction
along `P`. -/
noncomputable def inclExclBijection {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) : A p ≃ B p :=
  WellFounded.fix (wellFounded_lt_of_finite_Iic hP) (inclExclStepOfFinite hP g) p

private theorem inclExclBijection_eq_step {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) :
    inclExclBijection hP g p =
      inclExclStepOfFinite hP g p (fun q _ ↦ inclExclBijection hP g q) :=
  WellFounded.fix_eq (wellFounded_lt_of_finite_Iic hP) (inclExclStepOfFinite hP g) p

/-- **Proposition (Inclusion-exclusion)** (, `lrs.tex:411-422`):
if $A_{\le p} \equiv B_{\le p}$ for all $p \in P$, then $A_p \equiv B_p$ for all $p \in P$. -/
theorem inclusionExclusionEquiv {P : Type*} [PartialOrder P] [LocallyFiniteOrderBot P]
    (A B : P → Type*) [∀ p, Finite (A p)]
    (h : ∀ p : P, Matching (LowerSum A p) (LowerSum B p)) :
    ∀ p : P, Matching (A p) (B p) :=
  inclusionExclusionEquiv_of_finite_Iic finite_Iic_of_locallyFiniteOrderBot A B h

section MutualRecursion

variable {P : Type*} [PartialOrder P] {A B : P → Type*}

mutual
  /-- Big-step evaluation relation for the explicit mutual recursion `F(p, x) = b`
  (`lrs.tex:474-482`), defined directly from `g` without presupposing `inclExclBijection`. -/
  inductive InclExclF (g : ∀ p, LowerSum A p ≃ LowerSum B p) :
      ∀ p : P, LowerSum A p → B p → Prop
    | base {p : P} {x : LowerSum A p} (h : lowerProj (g p x) = p) :
        InclExclF g p x (h ▸ (g p x).2)
    | step {p : P} {x : LowerSum A p} {a' : A (lowerProj (g p x))} {b : B p}
        (h : lowerProj (g p x) < p) :
        InclExclFBar g (lowerProj (g p x)) ⟨⟨lowerProj (g p x), le_rfl⟩, (g p x).2⟩ a' →
        InclExclF g p ⟨⟨lowerProj (g p x), le_of_lt h⟩, a'⟩ b →
        InclExclF g p x b

  /-- Big-step evaluation relation for the explicit mutual recursion `\bar{F}(p, y) = a`
  (`lrs.tex:486-495`), defined directly from `g` without presupposing `inclExclBijection`. -/
  inductive InclExclFBar (g : ∀ p, LowerSum A p ≃ LowerSum B p) :
      ∀ p : P, LowerSum B p → A p → Prop
    | base {p : P} {y : LowerSum B p} (h : lowerProj ((g p).symm y) = p) :
        InclExclFBar g p y (h ▸ ((g p).symm y).2)
    | step {p : P} {y : LowerSum B p} {b' : B (lowerProj ((g p).symm y))} {a : A p}
        (h : lowerProj ((g p).symm y) < p) :
        InclExclF g (lowerProj ((g p).symm y))
          ⟨⟨lowerProj ((g p).symm y), le_rfl⟩, ((g p).symm y).2⟩ b' →
        InclExclFBar g p ⟨⟨lowerProj ((g p).symm y), le_of_lt h⟩, b'⟩ a →
        InclExclFBar g p y a
end

mutual
  /-- Determinism of `InclExclF`. -/
  theorem inclExclF_unique {g : ∀ p, LowerSum A p ≃ LowerSum B p} {p : P} {x : LowerSum A p}
      {b₁ b₂ : B p} (h₁ : InclExclF g p x b₁) (h₂ : InclExclF g p x b₂) : b₁ = b₂ :=
    match h₁, h₂ with
    | .base _, .base _ => rfl
    | .base heq, .step hlt _ _ => absurd heq (ne_of_lt hlt)
    | .step hlt _ _, .base heq => absurd heq (ne_of_lt hlt)
    | .step _ hbar₁ hf₁, .step _ hbar₂ hf₂ => by
      obtain rfl := inclExclFBar_unique hbar₁ hbar₂
      exact inclExclF_unique hf₁ hf₂
  termination_by structural h₁

  /-- Determinism of `InclExclFBar`. -/
  theorem inclExclFBar_unique {g : ∀ p, LowerSum A p ≃ LowerSum B p} {p : P} {y : LowerSum B p}
      {a₁ a₂ : A p} (h₁ : InclExclFBar g p y a₁) (h₂ : InclExclFBar g p y a₂) : a₁ = a₂ :=
    match h₁, h₂ with
    | .base _, .base _ => rfl
    | .base heq, .step hlt _ _ => absurd heq (ne_of_lt hlt)
    | .step hlt _ _, .base heq => absurd heq (ne_of_lt hlt)
    | .step _ hf₁ hbar₁, .step _ hf₂ hbar₂ => by
      obtain rfl := inclExclF_unique hf₁ hf₂
      exact inclExclFBar_unique hbar₁ hbar₂
  termination_by structural h₁
end

end MutualRecursion

/-- The forward partial function $F(p, \cdot) : A_{\le p} \to. B_p$ defined directly by the
mutual recursion of `lrs.tex:474-482`. -/
noncomputable def inclExclFPFun {P : Type*} [PartialOrder P] {A B : P → Type*}
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) : LowerSum A p →. B p :=
  fun x ↦ ⟨∃ b : B p, InclExclF g p x b, fun h ↦ Classical.choose h⟩

/-- The inverse partial function $\bar{F}(p, \cdot) : B_{\le p} \to. A_p$ defined directly by the
mutual recursion of `lrs.tex:486-495`. -/
noncomputable def inclExclFBarPFun {P : Type*} [PartialOrder P] {A B : P → Type*}
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) : LowerSum B p →. A p :=
  fun y ↦ ⟨∃ a : A p, InclExclFBar g p y a, fun h ↦ Classical.choose h⟩

@[simp]
theorem mem_inclExclFPFun_iff {P : Type*} [PartialOrder P] {A B : P → Type*}
    {g : ∀ p, LowerSum A p ≃ LowerSum B p} {p : P} {x : LowerSum A p} {b : B p} :
    b ∈ inclExclFPFun g p x ↔ InclExclF g p x b := by
  unfold inclExclFPFun
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro h; exact ⟨⟨b, h⟩, inclExclF_unique (Classical.choose_spec ⟨b, h⟩) h⟩

@[simp]
theorem mem_inclExclFBarPFun_iff {P : Type*} [PartialOrder P] {A B : P → Type*}
    {g : ∀ p, LowerSum A p ≃ LowerSum B p} {p : P} {y : LowerSum B p} {a : A p} :
    a ∈ inclExclFBarPFun g p y ↔ InclExclFBar g p y a := by
  unfold inclExclFBarPFun
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨h, rfl⟩; exact Classical.choose_spec h
  · intro h; exact ⟨⟨a, h⟩, inclExclFBar_unique (Classical.choose_spec ⟨a, h⟩) h⟩

/-- **Base case of the recurrence equation for $F$** (`lrs.tex:479`):
when $\pi_B(g_p(x)) = p$, $F(p, x)$ returns the $B_p$-element $g_p(x)$ directly. -/
theorem inclExclFPFun_eq_of_eq {P : Type*} [PartialOrder P] {A B : P → Type*}
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) {p : P} {x : LowerSum A p}
    (h : lowerProj (g p x) = p) :
    inclExclFPFun g p x = Part.some (h ▸ (g p x).2) := by
  ext b
  simp only [mem_inclExclFPFun_iff, Part.mem_some_iff]
  constructor
  · intro hf
    cases hf with
    | base h' => rfl
    | step hlt => exact absurd h (ne_of_lt hlt)
  · rintro rfl; exact InclExclF.base h

/-- **Recursive step of the recurrence equation for $F$** (`lrs.tex:480-482`):
when $q := \pi_B(g_p(x)) < p$, $F(p, x) = F(p, \bar{F}(q, g_p(x)))$. -/
theorem inclExclFPFun_eq_of_lt {P : Type*} [PartialOrder P] {A B : P → Type*}
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) {p : P} {x : LowerSum A p}
    (h : lowerProj (g p x) < p) :
    inclExclFPFun g p x =
      (inclExclFBarPFun g (lowerProj (g p x))
        ⟨⟨lowerProj (g p x), le_rfl⟩, (g p x).2⟩).bind
        fun a' ↦ inclExclFPFun g p ⟨⟨lowerProj (g p x), le_of_lt h⟩, a'⟩ := by
  ext b
  simp only [mem_inclExclFPFun_iff, Part.mem_bind_iff, mem_inclExclFBarPFun_iff]
  constructor
  · intro hf
    cases hf with
    | base heq => exact absurd heq (ne_of_lt h)
    | step _ hbar hf' => exact ⟨_, hbar, hf'⟩
  · rintro ⟨a', hbar, hf'⟩
    exact InclExclF.step h hbar hf'

/-- **Base case of the recurrence equation for $\bar{F}$** (`lrs.tex:491`):
when $\pi_A(g_p^{-1}(y)) = p$, $\bar{F}(p, y)$ returns $g_p^{-1}(y)$ directly. -/
theorem inclExclFBarPFun_eq_of_eq {P : Type*} [PartialOrder P] {A B : P → Type*}
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) {p : P} {y : LowerSum B p}
    (h : lowerProj ((g p).symm y) = p) :
    inclExclFBarPFun g p y = Part.some (h ▸ ((g p).symm y).2) := by
  ext a
  simp only [mem_inclExclFBarPFun_iff, Part.mem_some_iff]
  constructor
  · intro hbar
    cases hbar with
    | base h' => rfl
    | step hlt => exact absurd h (ne_of_lt hlt)
  · rintro rfl; exact InclExclFBar.base h

/-- **Recursive step of the recurrence equation for $\bar{F}$** (`lrs.tex:492-494`):
when $q := \pi_A(g_p^{-1}(y)) < p$, $\bar{F}(p, y) = \bar{F}(p, F(q, g_p^{-1}(y)))$. -/
theorem inclExclFBarPFun_eq_of_lt {P : Type*} [PartialOrder P] {A B : P → Type*}
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) {p : P} {y : LowerSum B p}
    (h : lowerProj ((g p).symm y) < p) :
    inclExclFBarPFun g p y =
      (inclExclFPFun g (lowerProj ((g p).symm y))
        ⟨⟨lowerProj ((g p).symm y), le_rfl⟩, ((g p).symm y).2⟩).bind
        fun b' ↦ inclExclFBarPFun g p ⟨⟨lowerProj ((g p).symm y), le_of_lt h⟩, b'⟩ := by
  ext a
  simp only [mem_inclExclFBarPFun_iff, Part.mem_bind_iff, mem_inclExclFPFun_iff]
  constructor
  · intro hbar
    cases hbar with
    | base heq => exact absurd heq (ne_of_lt h)
    | step _ hf hbar' => exact ⟨_, hf, hbar'⟩
  · rintro ⟨b', hf, hbar'⟩
    exact InclExclFBar.step h hf hbar'

private noncomputable def strictLowerMap {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) :
    StrictLowerSum A p ≃ StrictLowerSum B p :=
  strictLowerCongr p (fun q _ ↦ inclExclBijection hP g q)

private lemma subPFun_top_eq_inclExclBijection {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (x : A p) :
    subPFun (splitMatching p (g p)) (strictLowerMap hP g p)
      (lowerSumSplit B p (g p ⟨⟨p, le_rfl⟩, x⟩)) =
      Part.some (inclExclBijection hP g p x) := by
  have : Finite (StrictLowerSum B p) :=
    finite_strictLowerSum_of_finite_Iic hP
      fun q _ ↦ Finite.of_equiv (A q) (inclExclBijection hP g q)
  rw [inclExclBijection_eq_step]
  unfold inclExclStepOfFinite
  have h1 : splitMatching p (g p) (Sum.inl x) = lowerSumSplit B p (g p ⟨⟨p, le_rfl⟩, x⟩) := by
    simp [splitMatching]
  rw [← h1]
  exact (part_some_sdiff (splitMatching p (g p)) (strictLowerMap hP g p) x).symm

private lemma subPFun_top_eq_inclExclBijection_symm {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (y : B p) :
    subPFun (splitMatching p (g p)).symm (strictLowerMap hP g p).symm
      (lowerSumSplit A p ((g p).symm ⟨⟨p, le_rfl⟩, y⟩)) =
      Part.some ((inclExclBijection hP g p).symm y) := by
  have : Finite (StrictLowerSum B p) :=
    finite_strictLowerSum_of_finite_Iic hP
      fun q _ ↦ Finite.of_equiv (A q) (inclExclBijection hP g q)
  have : Finite (StrictLowerSum A p) :=
    finite_strictLowerSum_of_finite_Iic hP fun _ _ ↦ inferInstance
  rw [inclExclBijection_eq_step]
  unfold inclExclStepOfFinite
  rw [sdiff_symm]
  have h1 : (splitMatching p (g p)).symm (Sum.inl y) =
      lowerSumSplit A p ((g p).symm ⟨⟨p, le_rfl⟩, y⟩) := by
    simp [splitMatching]
  rw [← h1]
  exact (part_some_sdiff (splitMatching p (g p)).symm (strictLowerMap hP g p).symm y).symm

section SoundnessMutual

variable {P : Type*} [PartialOrder P] (hP : ∀ p : P, Finite {q : P // q ≤ p})
  {A B : P → Type*} [∀ p, Finite (A p)] {g : ∀ p, LowerSum A p ≃ LowerSum B p}

mutual
  private theorem inclExclF_mem_subPFun {p : P} {x : LowerSum A p} {b : B p}
      (hf₀ : InclExclF g p x b) :
      b ∈ subPFun (splitMatching p (g p)) (strictLowerMap hP g p) (lowerSumSplit B p (g p x)) :=
    match hf₀ with
    | .base h => by
      rw [lowerSumSplit_apply_eq B p h, subPFun_inl]
      exact Part.mem_some _
    | .step (a' := a') hlt hbar hf => by
      have ha' := inclExclFBar_mem_subPFun hbar
      rw [subPFun_top_eq_inclExclBijection_symm hP g (lowerProj (g p x)) (g p x).2,
        Part.mem_some_iff] at ha'
      have hb := inclExclF_mem_subPFun hf
      rw [lowerSumSplit_apply_ne B p (ne_of_lt hlt), subPFun_inr]
      have hstep : splitMatching p (g p)
          (Sum.inr ((strictLowerMap hP g p).symm ⟨⟨lowerProj (g p x), hlt⟩, (g p x).2⟩)) =
          lowerSumSplit B p (g p ⟨⟨lowerProj (g p x), le_of_lt hlt⟩, a'⟩) := by
        simp [splitMatching, strictLowerMap, strictLowerCongr, ha']
      rwa [hstep]
  termination_by structural hf₀

  private theorem inclExclFBar_mem_subPFun {p : P} {y : LowerSum B p} {a : A p}
      (hb₀ : InclExclFBar g p y a) :
      a ∈ subPFun (splitMatching p (g p)).symm (strictLowerMap hP g p).symm
        (lowerSumSplit A p ((g p).symm y)) :=
    match hb₀ with
    | .base h => by
      rw [lowerSumSplit_apply_eq A p h, subPFun_inl]
      exact Part.mem_some _
    | .step (b' := b') hlt hf hbar => by
      have hb' := inclExclF_mem_subPFun hf
      rw [subPFun_top_eq_inclExclBijection hP g (lowerProj ((g p).symm y)) ((g p).symm y).2,
        Part.mem_some_iff] at hb'
      have ha := inclExclFBar_mem_subPFun hbar
      rw [lowerSumSplit_apply_ne A p (ne_of_lt hlt), subPFun_inr]
      have hstep : (splitMatching p (g p)).symm
          (Sum.inr ((strictLowerMap hP g p).symm.symm
            ⟨⟨lowerProj ((g p).symm y), hlt⟩, ((g p).symm y).2⟩)) =
          lowerSumSplit A p ((g p).symm ⟨⟨lowerProj ((g p).symm y), le_of_lt hlt⟩, b'⟩) := by
        simp [splitMatching, strictLowerMap, strictLowerCongr, hb']
      rwa [hstep]
  termination_by structural hb₀
end

end SoundnessMutual

private lemma subStep_reaches_inclExclF {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    {g : ∀ p, LowerSum A p ≃ LowerSum B p} {p : P}
    (ihBar : ∀ q, q < p → ∀ y₀ : B q,
      InclExclFBar g q ⟨⟨q, le_rfl⟩, y₀⟩ ((inclExclBijection hP g q).symm y₀)) :
    ∀ (n : ℕ) (x : LowerSum A p) (b : B p),
      (subStep (splitMatching p (g p)) (strictLowerMap hP g p))^[n]
        (lowerSumSplit B p (g p x)) = Sum.inl b →
      InclExclF g p x b := by
  intro n
  induction n with
  | zero =>
    intro x b hn
    rw [Function.iterate_zero_apply] at hn
    by_cases h : lowerProj (g p x) = p
    · rw [lowerSumSplit_apply_eq B p h] at hn
      cases hn
      exact InclExclF.base h
    · rw [lowerSumSplit_apply_ne B p h] at hn
      cases hn
  | succ n ihn =>
    intro x b hn
    rw [Function.iterate_succ_apply] at hn
    by_cases h : lowerProj (g p x) = p
    · rw [lowerSumSplit_apply_eq B p h, subStep_inl, subStep_iterate_inl] at hn
      cases hn
      exact InclExclF.base h
    · have hlt : lowerProj (g p x) < p := lt_of_le_of_ne (lowerProj_le (g p x)) h
      rw [lowerSumSplit_apply_ne B p h, subStep_inr] at hn
      let q := lowerProj (g p x)
      let a' := (inclExclBijection hP g q).symm (g p x).2
      have hstep : splitMatching p (g p)
          (Sum.inr ((strictLowerMap hP g p).symm ⟨⟨q, hlt⟩, (g p x).2⟩)) =
          lowerSumSplit B p (g p ⟨⟨q, le_of_lt hlt⟩, a'⟩) := by
        simp [splitMatching, strictLowerMap, strictLowerCongr, q, a']
      rw [hstep] at hn
      exact InclExclF.step hlt (ihBar q hlt (g p x).2) (ihn _ b hn)

private lemma subStep_reaches_inclExclFBar {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    {g : ∀ p, LowerSum A p ≃ LowerSum B p} {p : P}
    (ihF : ∀ q, q < p → ∀ x₀ : A q,
      InclExclF g q ⟨⟨q, le_rfl⟩, x₀⟩ (inclExclBijection hP g q x₀)) :
    ∀ (n : ℕ) (y : LowerSum B p) (a : A p),
      (subStep (splitMatching p (g p)).symm (strictLowerMap hP g p).symm)^[n]
        (lowerSumSplit A p ((g p).symm y)) = Sum.inl a →
      InclExclFBar g p y a := by
  intro n
  induction n with
  | zero =>
    intro y a hn
    rw [Function.iterate_zero_apply] at hn
    by_cases h : lowerProj ((g p).symm y) = p
    · rw [lowerSumSplit_apply_eq A p h] at hn
      cases hn
      exact InclExclFBar.base h
    · rw [lowerSumSplit_apply_ne A p h] at hn
      cases hn
  | succ n ihn =>
    intro y a hn
    rw [Function.iterate_succ_apply] at hn
    by_cases h : lowerProj ((g p).symm y) = p
    · rw [lowerSumSplit_apply_eq A p h, subStep_inl, subStep_iterate_inl] at hn
      cases hn
      exact InclExclFBar.base h
    · have hlt : lowerProj ((g p).symm y) < p := lt_of_le_of_ne (lowerProj_le ((g p).symm y)) h
      rw [lowerSumSplit_apply_ne A p h, subStep_inr] at hn
      let q := lowerProj ((g p).symm y)
      let b' := inclExclBijection hP g q ((g p).symm y).2
      have hstep : (splitMatching p (g p)).symm
          (Sum.inr ((strictLowerMap hP g p).symm.symm ⟨⟨q, hlt⟩, ((g p).symm y).2⟩)) =
          lowerSumSplit A p ((g p).symm ⟨⟨q, le_of_lt hlt⟩, b'⟩) := by
        simp [splitMatching, strictLowerMap, strictLowerCongr, q, b']
      rw [hstep] at hn
      exact InclExclFBar.step hlt (ihF q hlt ((g p).symm y).2) (ihn _ a hn)

private theorem subPFun_eq_inclExclPFun_pair {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) :
    (∀ x : LowerSum A p,
      inclExclFPFun g p x =
        subPFun (splitMatching p (g p)) (strictLowerMap hP g p) (lowerSumSplit B p (g p x))) ∧
    (∀ y : LowerSum B p,
      inclExclFBarPFun g p y =
        subPFun (splitMatching p (g p)).symm (strictLowerMap hP g p).symm
          (lowerSumSplit A p ((g p).symm y))) := by
  refine WellFounded.induction (C := fun p ↦
    (∀ x : LowerSum A p,
      inclExclFPFun g p x =
        subPFun (splitMatching p (g p)) (strictLowerMap hP g p) (lowerSumSplit B p (g p x))) ∧
    (∀ y : LowerSum B p,
      inclExclFBarPFun g p y =
        subPFun (splitMatching p (g p)).symm (strictLowerMap hP g p).symm
          (lowerSumSplit A p ((g p).symm y)))) (wellFounded_lt_of_finite_Iic hP) p fun p ih ↦ ?_
  have ihBar : ∀ q, q < p → ∀ y₀ : B q,
      InclExclFBar g q ⟨⟨q, le_rfl⟩, y₀⟩ ((inclExclBijection hP g q).symm y₀) := by
    intro q hq y₀
    have heq := (ih q hq).2 ⟨⟨q, le_rfl⟩, y₀⟩
    rw [subPFun_top_eq_inclExclBijection_symm] at heq
    exact mem_inclExclFBarPFun_iff.mp (heq.symm ▸ Part.mem_some _)
  have ihF : ∀ q, q < p → ∀ x₀ : A q,
      InclExclF g q ⟨⟨q, le_rfl⟩, x₀⟩ (inclExclBijection hP g q x₀) := by
    intro q hq x₀
    have heq := (ih q hq).1 ⟨⟨q, le_rfl⟩, x₀⟩
    rw [subPFun_top_eq_inclExclBijection] at heq
    exact mem_inclExclFPFun_iff.mp (heq.symm ▸ Part.mem_some _)
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · ext b
    rw [mem_inclExclFPFun_iff]
    refine ⟨inclExclF_mem_subPFun hP, fun hm ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_subPFun_iff.mp hm
    exact subStep_reaches_inclExclF hP ihBar n x b hn
  · ext a
    rw [mem_inclExclFBarPFun_iff]
    refine ⟨inclExclFBar_mem_subPFun hP, fun hm ↦ ?_⟩
    obtain ⟨n, hn⟩ := mem_subPFun_iff.mp hm
    exact subStep_reaches_inclExclFBar hP ihF n y a hn

/-- On $A_p$, `inclExclFPFun g p` (defined directly by the mutual recursion of `lrs.tex:474-482`)
is total and agrees with `inclExclBijection hP g p` (`lrs.tex:470`: $f_p(x) = F(p, x)$). -/
theorem part_some_inclExclBijection {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (x : A p) :
    Part.some (inclExclBijection hP g p x) = inclExclFPFun g p ⟨⟨p, le_rfl⟩, x⟩ := by
  rw [(subPFun_eq_inclExclPFun_pair hP g p).1, subPFun_top_eq_inclExclBijection]

/-- On $B_p$, `inclExclFBarPFun g p` (defined directly by the mutual recursion of
`lrs.tex:486-495`) is total and agrees with `(inclExclBijection hP g p).symm`. -/
theorem part_some_inclExclBijection_symm {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (y : B p) :
    Part.some ((inclExclBijection hP g p).symm y) =
      inclExclFBarPFun g p ⟨⟨p, le_rfl⟩, y⟩ := by
  rw [(subPFun_eq_inclExclPFun_pair hP g p).2, subPFun_top_eq_inclExclBijection_symm]

private noncomputable def inclExclRecFwd {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (x : A p) : B p :=
  (inclExclFPFun g p ⟨⟨p, le_rfl⟩, x⟩).get
    (Part.dom_iff_mem.mpr ⟨inclExclBijection hP g p x,
      (part_some_inclExclBijection hP g p x) ▸ Part.mem_some _⟩)

private noncomputable def inclExclRecBwd {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (y : B p) : A p :=
  (inclExclFBarPFun g p ⟨⟨p, le_rfl⟩, y⟩).get
    (Part.dom_iff_mem.mpr ⟨(inclExclBijection hP g p).symm y,
      (part_some_inclExclBijection_symm hP g p y) ▸ Part.mem_some _⟩)

private lemma inclExclRecFwd_eq {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (x : A p) :
    inclExclRecFwd hP g p x = inclExclBijection hP g p x :=
  Part.mem_unique (Part.get_mem _)
    ((part_some_inclExclBijection hP g p x) ▸ Part.mem_some _)

private lemma inclExclRecBwd_eq {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) (y : B p) :
    inclExclRecBwd hP g p y = (inclExclBijection hP g p).symm y :=
  Part.mem_unique (Part.get_mem _)
    ((part_some_inclExclBijection_symm hP g p y) ▸ Part.mem_some _)

/-- **Proposition (`lrs.tex:459-497`)**: evaluating the mutually recursive partial functions
`F(p, x)` and `\bar{F}(p, y)` on `A_p` and `B_p` directly yields a bijection `A_p ≃ B_p`
on any poset with finite principal lower sets. -/
noncomputable def inclExclRecEquiv {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) : A p ≃ B p where
  toFun := inclExclRecFwd hP g p
  invFun := inclExclRecBwd hP g p
  left_inv x := by rw [inclExclRecFwd_eq, inclExclRecBwd_eq, Equiv.symm_apply_apply]
  right_inv y := by rw [inclExclRecBwd_eq, inclExclRecFwd_eq, Equiv.apply_symm_apply]

/-- The bijection `inclExclRecEquiv hP g p` defined via `F` and `\bar{F}` equals the inductive
subtraction bijection `inclExclBijection hP g p` ("This is what you get if you trace it through",
`lrs.tex:500`). -/
theorem inclExclRecEquiv_eq_inclExclBijection {P : Type*} [PartialOrder P]
    (hP : ∀ p : P, Finite {q : P // q ≤ p}) {A B : P → Type*} [∀ p, Finite (A p)]
    (g : ∀ p, LowerSum A p ≃ LowerSum B p) (p : P) :
    inclExclRecEquiv hP g p = inclExclBijection hP g p := by
  ext x
  exact inclExclRecFwd_eq hP g p x

end InclusionExclusionConstruction

section Witness

/-- Non-trivial poset inclusion-exclusion witness on `ℕ` where `g 1` swaps across levels
(`A 1` and `A 0`), forcing the recursive step `InclExclF.step` of `F` to execute. -/
example :
    let A : ℕ → Type := fun _ ↦ Unit
    let g : ∀ p : ℕ, LowerSum A p ≃ LowerSum A p := fun p ↦
      match p with
      | 1 => Equiv.swap ⟨⟨1, le_rfl⟩, ()⟩ ⟨⟨0, Nat.zero_le 1⟩, ()⟩
      | _ => Equiv.refl _
    InclExclF g 1 ⟨⟨1, le_rfl⟩, ()⟩ () ∧
      inclExclRecEquiv finite_Iic_of_locallyFiniteOrderBot g 1 () = () := by
  intro A g
  have hg1 : g 1 ⟨⟨1, le_rfl⟩, ()⟩ = ⟨⟨0, Nat.zero_le 1⟩, ()⟩ := by
    simp [g]
  have hg0 : (g 0).symm ⟨⟨0, le_rfl⟩, ()⟩ = ⟨⟨0, le_rfl⟩, ()⟩ := rfl
  have hg1' : g 1 ⟨⟨0, Nat.zero_le 1⟩, ()⟩ = ⟨⟨1, le_rfl⟩, ()⟩ := by
    simp [g]
  have hbar0 : InclExclFBar g 0 ⟨⟨0, le_rfl⟩, ()⟩ () :=
    InclExclFBar.base (by simp [hg0])
  have hf_base : InclExclF g 1 ⟨⟨0, Nat.zero_le 1⟩, ()⟩ () := by
    have hproj : lowerProj (g 1 ⟨⟨0, Nat.zero_le 1⟩, ()⟩) = 1 := by simp [hg1']
    exact InclExclF.base hproj
  have hlt : lowerProj (g 1 ⟨⟨1, le_rfl⟩, ()⟩) < 1 := by simp [hg1]
  have hgen : ∀ (z : LowerSum A 1), z = g 1 ⟨⟨1, le_rfl⟩, ()⟩ →
      ∀ (hzlt : lowerProj z < 1),
      InclExclFBar g (lowerProj z) ⟨⟨lowerProj z, le_rfl⟩, z.2⟩ () ∧
      InclExclF g 1 ⟨⟨lowerProj z, le_of_lt hzlt⟩, ()⟩ () := by
    rintro ⟨⟨q, hq⟩, ⟨⟩⟩ hzeq hzlt
    have hq0 : q = 0 := congrArg (fun w : LowerSum A 1 ↦ w.1.1) (hzeq.trans hg1)
    subst hq0
    exact ⟨hbar0, hf_base⟩
  have hf : InclExclF g 1 ⟨⟨1, le_rfl⟩, ()⟩ () :=
    InclExclF.step (a' := ()) hlt (hgen _ rfl hlt).1 (hgen _ rfl hlt).2
  exact ⟨hf, rfl⟩

/-- Non-`OrderBot` poset witness: `{s : Finset (Fin 3) // s.Nonempty}` has multiple minimal
elements and satisfies finite principal lower sets without having a global minimum. -/
example (p : {s : Finset (Fin 3) // s.Nonempty}) :
    Nonempty ((inclExclRecEquiv (fun _ ↦ Subtype.finite)
      (fun q ↦ Equiv.refl (LowerSum (fun _ ↦ Unit) q)) p) () = ()) := by
  exact ⟨rfl⟩

end Witness

end Papers.arxiv_2203_13836
