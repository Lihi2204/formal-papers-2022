module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dixon, "Basic Elements of Logical
   Graphs", arXiv:2208.03194, https://arxiv.org/abs/2208.03194. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.MapFold

import Mathlib.Tactic.Abel

/-!
# Multiplicative Intuitionistic Linear Logic (MILL)

Formalizes Section 2 (and the motivating Section 1 equivalences) of Lucas Dixon,
"Basic Elements of Logical Graphs" (`arXiv:2208.03194`, `paper.md`).

## Main definitions

- `Formula`: formulas of MILL built from atomic propositions, the multiplicative unit `1`,
  tensor `⊗`, and linear implication `⊸`.
- `Term`: proof terms of MILL from Section 2 (`paper.md:49`).
- `HasType`: term-annotated typing judgment for MILL (`paper.md:62-86`, including the standard
  identity rule and both premises of `(⊸L)` following Abramsky [1]).
- `Provable`: multiset-context sequent calculus for MILL.
- `MillEquiv`: provable bi-implication (`A ⊢ B` and `B ⊢ A`).
- `Formula.weight`: additive `ℤ`-valued atom balance preserved by all MILL derivations.
- `Formula.OneFree` and `Formula.ValidUnit`: fragments on which the graph translation admits a
  faithful left inverse.

## Main results

- `HasType.toProvable`: erasure from typed proof terms to pure MILL sequents.
- `intro_eq4_interderivable`: pairwise MILL equivalence of the four formulas in Equation (4)
  (`paper.md:19-24`).
- `Provable.weight_eq`: every derivable MILL sequent balances atom weights.
- `not_millEquiv_atom_lolli_one`: `atom a ⊸ 1` is not MILL-equivalent to `atom a`.
-/

namespace Papers.arxiv_2208_03194

public section

universe u v

/-- Formulas (types) of Multiplicative Intuitionistic Linear Logic (MILL) over an arbitrary
type of atomic propositions `L` (`paper.md:53`, with atoms from Sections 3 and 6). -/
public inductive Formula (L : Type u) : Type u where
  /-- Propositional atom (label). -/
  | atom (l : L) : Formula L
  /-- Multiplicative unit `1`. -/
  | one : Formula L
  /-- Multiplicative conjunction (tensor) `A ⊗ B`. -/
  | tensor (A B : Formula L) : Formula L
  /-- Linear implication `A ⊸ B`. -/
  | lolli (A B : Formula L) : Formula L
  deriving DecidableEq, Repr

/-- Proof terms of MILL over a variable type `Var` (`paper.md:49`). -/
public inductive Term (Var : Type u) : Type u where
  /-- Variable `x`. -/
  | var (x : Var) : Term Var
  /-- Abstraction `λ x. t`. -/
  | lam (x : Var) (t : Term Var) : Term Var
  /-- Application `t₁ t₂`. -/
  | app (t₁ t₂ : Term Var) : Term Var
  /-- Unit value `()`. -/
  | unit : Term Var
  /-- Unit elimination `t₁ ↦ () t₂`. -/
  | letUnit (t₁ t₂ : Term Var) : Term Var
  /-- Tensor pair `(t₁, t₂)`. -/
  | pair (t₁ t₂ : Term Var) : Term Var
  /-- Tensor elimination `t₁ ↦ (x₁, x₂) t₂`. -/
  | letPair (t₁ : Term Var) (x₁ x₂ : Var) (t₂ : Term Var) : Term Var
  deriving DecidableEq, Repr

/-- Capture-avoiding-free (raw) substitution `t[s / x]` used in the MILL typing rules
(`paper.md:81,85`) under the paper's disjoint-context freshness convention (`paper.md:88`). -/
@[expose]
public def Term.subst {Var : Type u} [DecidableEq Var] (t : Term Var) (x : Var) (s : Term Var) :
    Term Var :=
  match t with
  | .var y => if y = x then s else .var y
  | .lam y t' => if y = x then .lam y t' else .lam y (t'.subst x s)
  | .app t₁ t₂ => .app (t₁.subst x s) (t₂.subst x s)
  | .unit => .unit
  | .letUnit t₁ t₂ => .letUnit (t₁.subst x s) (t₂.subst x s)
  | .pair t₁ t₂ => .pair (t₁.subst x s) (t₂.subst x s)
  | .letPair t₁ y₁ y₂ t₂ =>
      if y₁ = x ∨ y₂ = x then .letPair (t₁.subst x s) y₁ y₂ t₂
      else .letPair (t₁.subst x s) y₁ y₂ (t₂.subst x s)

/-- A named typing context for MILL: a finite multiset of `(variable, formula)` pairs
(`paper.md:56`, with disjointness enforced at each binding rule as noted at `paper.md:88`). -/
public abbrev NamedContext (Var : Type u) (L : Type v) := Multiset (Var × Formula L)

/-- The set of variable names occurring in a named context. -/
@[expose]
public def NamedContext.vars {Var : Type u} {L : Type v} (Γ : NamedContext Var L) : Multiset Var :=
  Γ.map Prod.fst

/-- Term-annotated MILL typing judgment `Γ ⊢ t : A` (`paper.md:62-86`), including the standard
variable identity rule and both premises of `(⊸L)` (Abramsky [1]). -/
public inductive HasType {Var : Type u} {L : Type v} [DecidableEq Var] :
    NamedContext Var L → Term Var → Formula L → Prop where
  /-- Identity / variable rule `x : A ⊢ x : A`. -/
  | ax (x : Var) (A : Formula L) : HasType {(x, A)} (.var x) A
  /-- Unit left rule (`paper.md:64`). -/
  | oneL {Γ : NamedContext Var L} {t : Term Var} {C : Formula L} (x : Var)
      (hx : x ∉ Γ.vars) (ht : HasType Γ t C) :
      HasType ((x, .one) ::ₘ Γ) (.letUnit (.var x) t) C
  /-- Unit right rule (`paper.md:67`). -/
  | oneR : HasType 0 .unit .one
  /-- Tensor left rule (`paper.md:71`). -/
  | tensorL {Γ : NamedContext Var L} {t : Term Var} {A B C : Formula L} (x y z : Var)
      (hxy : x ≠ y) (hx : x ∉ Γ.vars) (hy : y ∉ Γ.vars) (hz : z ∉ Γ.vars)
      (ht : HasType ((x, A) ::ₘ (y, B) ::ₘ Γ) t C) :
      HasType ((z, .tensor A B) ::ₘ Γ) (.letPair (.var z) x y t) C
  /-- Tensor right rule (`paper.md:74`). -/
  | tensorR {Γ Δ : NamedContext Var L} {t₁ t₂ : Term Var} {A B : Formula L}
      (hdisj : ∀ v, v ∈ Γ.vars → v ∉ Δ.vars)
      (h₁ : HasType Γ t₁ A) (h₂ : HasType Δ t₂ B) :
      HasType (Γ + Δ) (.pair t₁ t₂) (.tensor A B)
  /-- Linear implication right rule (`paper.md:78`). -/
  | lolliR {Γ : NamedContext Var L} {t : Term Var} {A B : Formula L} (x : Var)
      (hx : x ∉ Γ.vars) (ht : HasType ((x, A) ::ₘ Γ) t B) :
      HasType Γ (.lam x t) (.lolli A B)
  /-- Linear implication left rule (`paper.md:81`, with standard second premise `Δ, x:B ⊢ t₂:C`). -/
  | lolliL {Γ Δ : NamedContext Var L} {t₁ t₂ : Term Var} {A B C : Formula L} (f x : Var)
      (hdisj : ∀ v, v ∈ Γ.vars → v ∉ Δ.vars)
      (hfΓ : f ∉ Γ.vars) (hfΔ : f ∉ Δ.vars) (hx : x ∉ Δ.vars)
      (h₁ : HasType Γ t₁ A) (h₂ : HasType ((x, B) ::ₘ Δ) t₂ C) :
      HasType ((f, .lolli A B) ::ₘ (Γ + Δ)) (t₂.subst x (.app (.var f) t₁)) C
  /-- Cut rule (`paper.md:85`). -/
  | cut {Γ Δ : NamedContext Var L} {t₁ t₂ : Term Var} {A B : Formula L} (x : Var)
      (hdisj : ∀ v, v ∈ Γ.vars → v ∉ Δ.vars) (hx : x ∉ Δ.vars)
      (h₁ : HasType Γ t₁ A) (h₂ : HasType ((x, A) ::ₘ Δ) t₂ B) :
      HasType (Γ + Δ) (t₂.subst x t₁) B

/-- Pure multiset-context sequent calculus for MILL (`Γ ⊢ A`), corresponding to erasing proof
terms and variable names from `HasType` (exchange is built into `Multiset`). -/
public inductive Provable {L : Type u} : Multiset (Formula L) → Formula L → Prop where
  /-- Identity rule `A ⊢ A`. -/
  | ax (A : Formula L) : Provable {A} A
  /-- Unit left rule `Γ ⊢ C ⟹ Γ, 1 ⊢ C`. -/
  | oneL {Γ : Multiset (Formula L)} {C : Formula L} (h : Provable Γ C) :
      Provable (.one ::ₘ Γ) C
  /-- Unit right rule `∅ ⊢ 1`. -/
  | oneR : Provable 0 .one
  /-- Tensor left rule `Γ, A, B ⊢ C ⟹ Γ, A ⊗ B ⊢ C`. -/
  | tensorL {Γ : Multiset (Formula L)} {A B C : Formula L}
      (h : Provable (A ::ₘ B ::ₘ Γ) C) :
      Provable (.tensor A B ::ₘ Γ) C
  /-- Tensor right rule `Γ ⊢ A, Δ ⊢ B ⟹ Γ, Δ ⊢ A ⊗ B`. -/
  | tensorR {Γ Δ : Multiset (Formula L)} {A B : Formula L}
      (h₁ : Provable Γ A) (h₂ : Provable Δ B) :
      Provable (Γ + Δ) (.tensor A B)
  /-- Linear implication right rule `Γ, A ⊢ B ⟹ Γ ⊢ A ⊸ B`. -/
  | lolliR {Γ : Multiset (Formula L)} {A B : Formula L}
      (h : Provable (A ::ₘ Γ) B) :
      Provable Γ (.lolli A B)
  /-- Linear implication left rule `Γ ⊢ A, Δ, B ⊢ C ⟹ Γ, Δ, A ⊸ B ⊢ C`. -/
  | lolliL {Γ Δ : Multiset (Formula L)} {A B C : Formula L}
      (h₁ : Provable Γ A) (h₂ : Provable (B ::ₘ Δ) C) :
      Provable (.lolli A B ::ₘ (Γ + Δ)) C
  /-- Cut rule `Γ ⊢ A, Δ, A ⊢ B ⟹ Γ, Δ ⊢ B`. -/
  | cut {Γ Δ : Multiset (Formula L)} {A B : Formula L}
      (h₁ : Provable Γ A) (h₂ : Provable (A ::ₘ Δ) B) :
      Provable (Γ + Δ) B

/-- Erasing proof terms and variable names from a typed MILL derivation yields a pure MILL
sequent derivation. -/
public theorem HasType.toProvable {Var : Type u} {L : Type v} [DecidableEq Var]
    {Γ : NamedContext Var L} {t : Term Var} {A : Formula L} (h : HasType Γ t A) :
    Provable (Γ.map Prod.snd) A := by
  induction h with
  | ax _ A => exact .ax A
  | oneL _ _ _ ih =>
      rw [Multiset.map_cons]
      exact .oneL ih
  | oneR => exact .oneR
  | tensorL _ _ _ _ _ _ _ _ ih =>
      simp only [Multiset.map_cons] at ih ⊢
      exact .tensorL ih
  | tensorR _ _ _ ih₁ ih₂ =>
      rw [Multiset.map_add]
      exact .tensorR ih₁ ih₂
  | lolliR _ _ _ ih =>
      simp only [Multiset.map_cons] at ih
      exact .lolliR ih
  | lolliL _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons] at ih₂
      simpa only [Multiset.map_cons, Multiset.map_add] using Provable.lolliL ih₁ ih₂
  | cut _ _ _ _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons] at ih₂
      rw [Multiset.map_add]
      exact .cut ih₁ ih₂

/-- Provable equivalence of two MILL formulas (`A ⇔ B`): `A ⊢ B` and `B ⊢ A`. -/
public def MillEquiv {L : Type u} (A B : Formula L) : Prop :=
  Provable {A} B ∧ Provable {B} A

/-- Characterization of `MillEquiv` in terms of mutual provability. -/
public theorem millEquiv_iff {L : Type u} {A B : Formula L} :
    MillEquiv A B ↔ Provable {A} B ∧ Provable {B} A :=
  Iff.rfl

/-- Reflexivity of MILL formula equivalence. -/
public theorem MillEquiv.refl {L : Type u} (A : Formula L) : MillEquiv A A :=
  ⟨.ax A, .ax A⟩

/-- Symmetry of MILL formula equivalence. -/
public theorem MillEquiv.symm {L : Type u} {A B : Formula L} (h : MillEquiv A B) :
    MillEquiv B A :=
  ⟨h.2, h.1⟩

/-- Transitivity of MILL formula equivalence via cut. -/
public theorem MillEquiv.trans {L : Type u} {A B C : Formula L}
    (h₁ : MillEquiv A B) (h₂ : MillEquiv B C) : MillEquiv A C := by
  refine ⟨?_, ?_⟩
  · have hcut := Provable.cut h₁.1 (show Provable (B ::ₘ 0) C from h₂.1)
    simpa only [add_zero] using hcut
  · have hcut := Provable.cut h₂.2 (show Provable (B ::ₘ 0) A from h₁.2)
    simpa only [add_zero] using hcut

/-- `MillEquiv` is an equivalence relation on `Formula L`. -/
public theorem millEquiv_equivalence (L : Type u) : Equivalence (@MillEquiv L) :=
  ⟨MillEquiv.refl, MillEquiv.symm, MillEquiv.trans⟩

/-- Congruence of tensor `⊗` with respect to `MillEquiv`. -/
public theorem MillEquiv.tensor {L : Type u} {A₁ A₂ B₁ B₂ : Formula L}
    (hA : MillEquiv A₁ A₂) (hB : MillEquiv B₁ B₂) :
    MillEquiv (.tensor A₁ B₁) (.tensor A₂ B₂) := by
  constructor
  · apply Provable.tensorL
    have h := Provable.tensorR hA.1 hB.1
    simpa only [Multiset.singleton_add, Multiset.cons_zero] using h
  · apply Provable.tensorL
    have h := Provable.tensorR hA.2 hB.2
    simpa only [Multiset.singleton_add, Multiset.cons_zero] using h

/-- Congruence of linear implication `⊸` with respect to `MillEquiv`. -/
public theorem MillEquiv.lolli {L : Type u} {A₁ A₂ B₁ B₂ : Formula L}
    (hA : MillEquiv A₁ A₂) (hB : MillEquiv B₁ B₂) :
    MillEquiv (.lolli A₁ B₁) (.lolli A₂ B₂) := by
  constructor
  · apply Provable.lolliR
    have h := Provable.lolliL hA.2 (show Provable (B₁ ::ₘ 0) B₂ from hB.1)
    rw [add_zero] at h
    have heq :
        (Formula.lolli A₁ B₁ ::ₘ {A₂} : Multiset (Formula L)) = A₂ ::ₘ {Formula.lolli A₁ B₁} := by
      rw [← Multiset.cons_zero A₂, ← Multiset.cons_zero (Formula.lolli A₁ B₁)]
      exact (Multiset.cons_swap A₂ (Formula.lolli A₁ B₁) 0).symm
    rwa [heq] at h
  · apply Provable.lolliR
    have h := Provable.lolliL hA.1 (show Provable (B₂ ::ₘ 0) B₁ from hB.2)
    rw [add_zero] at h
    have heq :
        (Formula.lolli A₂ B₂ ::ₘ {A₁} : Multiset (Formula L)) = A₁ ::ₘ {Formula.lolli A₂ B₂} := by
      rw [← Multiset.cons_zero A₁, ← Multiset.cons_zero (Formula.lolli A₂ B₂)]
      exact (Multiset.cons_swap A₁ (Formula.lolli A₂ B₂) 0).symm
    rwa [heq] at h

/-- Commutativity of tensor in MILL: `A ⊗ B ⇔ B ⊗ A`. -/
public theorem millEquiv_tensor_comm {L : Type u} (A B : Formula L) :
    MillEquiv (.tensor A B) (.tensor B A) := by
  constructor
  · apply Provable.tensorL
    have h := Provable.tensorR (Provable.ax B) (Provable.ax A)
    have heq : ({B} + {A} : Multiset (Formula L)) = A ::ₘ B ::ₘ 0 := by
      rw [Multiset.singleton_add, ← Multiset.cons_zero A]
      exact (Multiset.cons_swap A B 0).symm
    rwa [heq] at h
  · apply Provable.tensorL
    have h := Provable.tensorR (Provable.ax A) (Provable.ax B)
    have heq : ({A} + {B} : Multiset (Formula L)) = B ::ₘ A ::ₘ 0 := by
      rw [Multiset.singleton_add, ← Multiset.cons_zero B]
      exact (Multiset.cons_swap B A 0).symm
    rwa [heq] at h

/-- Associativity of tensor in MILL: `(A ⊗ B) ⊗ C ⇔ A ⊗ (B ⊗ C)`. -/
public theorem millEquiv_tensor_assoc {L : Type u} (A B C : Formula L) :
    MillEquiv (.tensor (.tensor A B) C) (.tensor A (.tensor B C)) := by
  constructor
  · apply Provable.tensorL
    apply Provable.tensorL
    have hBC := Provable.tensorR (Provable.ax B) (Provable.ax C)
    have h := Provable.tensorR (Provable.ax A) hBC
    simpa only [Multiset.singleton_add, Multiset.cons_zero] using h
  · apply Provable.tensorL
    rw [Multiset.cons_swap]
    apply Provable.tensorL
    have hAB := Provable.tensorR (Provable.ax A) (Provable.ax B)
    have h := Provable.tensorR hAB (Provable.ax C)
    have heq : (({A} + {B}) + {C} : Multiset (Formula L)) = B ::ₘ C ::ₘ {A} := by
      rw [add_assoc, Multiset.singleton_add, Multiset.singleton_add,
        ← Multiset.cons_zero C, ← Multiset.cons_zero A,
        Multiset.cons_swap A B, Multiset.cons_swap A C]
    rwa [heq] at h

/-- Left unit law for `1` under tensor: `1 ⊗ A ⇔ A`. -/
public theorem millEquiv_one_tensor {L : Type u} (A : Formula L) :
    MillEquiv (.tensor .one A) A := by
  constructor
  · apply Provable.tensorL
    exact .oneL (.ax A)
  · have h := Provable.tensorR Provable.oneR (Provable.ax A)
    simpa only [zero_add] using h

/-- Right unit law for `1` under tensor: `A ⊗ 1 ⇔ A`. -/
public theorem millEquiv_tensor_one {L : Type u} (A : Formula L) :
    MillEquiv (.tensor A .one) A :=
  (millEquiv_tensor_comm A .one).trans (millEquiv_one_tensor A)

/-- Left unit law for `1` under linear implication: `1 ⊸ A ⇔ A`. -/
public theorem millEquiv_one_lolli {L : Type u} (A : Formula L) :
    MillEquiv (.lolli .one A) A := by
  constructor
  · have h := Provable.lolliL Provable.oneR (show Provable (A ::ₘ 0) A from .ax A)
    simpa only [add_zero, Multiset.cons_zero] using h
  · apply Provable.lolliR
    exact .oneL (.ax A)

/-- Currying equivalence in MILL: `(A ⊗ B) ⊸ C ⇔ A ⊸ (B ⊸ C)`. -/
public theorem millEquiv_curry {L : Type u} (A B C : Formula L) :
    MillEquiv (.lolli (.tensor A B) C) (.lolli A (.lolli B C)) := by
  constructor
  · apply Provable.lolliR
    apply Provable.lolliR
    have hAB := Provable.tensorR (Provable.ax A) (Provable.ax B)
    have h := Provable.lolliL hAB (show Provable (C ::ₘ 0) C from .ax C)
    rw [add_zero] at h
    have heq :
        (Formula.lolli (.tensor A B) C ::ₘ ({A} + {B}) : Multiset (Formula L)) =
          B ::ₘ A ::ₘ {Formula.lolli (.tensor A B) C} := by
      rw [Multiset.singleton_add, ← Multiset.cons_zero B,
        ← Multiset.cons_zero (Formula.lolli (.tensor A B) C)]
      rw [Multiset.cons_swap (Formula.lolli (.tensor A B) C) A,
        Multiset.cons_swap (Formula.lolli (.tensor A B) C) B, Multiset.cons_swap A B]
    rwa [heq] at h
  · apply Provable.lolliR
    apply Provable.tensorL
    have h₁ := Provable.lolliL (Provable.ax B) (show Provable (C ::ₘ 0) C from .ax C)
    rw [add_zero] at h₁
    have h₂ := Provable.lolliL (Provable.ax A) h₁
    have heq :
        (Formula.lolli A (.lolli B C) ::ₘ ({A} + {B}) : Multiset (Formula L)) =
          A ::ₘ B ::ₘ {Formula.lolli A (.lolli B C)} := by
      rw [Multiset.singleton_add, ← Multiset.cons_zero B,
        ← Multiset.cons_zero (Formula.lolli A (.lolli B C))]
      rw [Multiset.cons_swap (Formula.lolli A (.lolli B C)) A,
        Multiset.cons_swap (Formula.lolli A (.lolli B C)) B]
    rwa [heq] at h₂

/-- Section 1, Equation (4) (`paper.md:19-24`): the four MILL formulas
`(p₁ ⊗ p₂) ⊸ q`, `(p₂ ⊗ p₁) ⊸ q`, `p₂ ⊸ (p₁ ⊸ q)`, and `p₁ ⊸ (p₂ ⊸ q)` are pairwise
interderivable (provably equivalent in MILL). -/
public theorem intro_eq4_interderivable {L : Type u} (p₁ p₂ q : Formula L) :
    MillEquiv (.lolli (.tensor p₁ p₂) q) (.lolli (.tensor p₂ p₁) q) ∧
    MillEquiv (.lolli (.tensor p₂ p₁) q) (.lolli p₂ (.lolli p₁ q)) ∧
    MillEquiv (.lolli p₂ (.lolli p₁ q)) (.lolli p₁ (.lolli p₂ q)) := by
  have h12 : MillEquiv (.lolli (.tensor p₁ p₂) q) (.lolli (.tensor p₂ p₁) q) :=
    MillEquiv.lolli (millEquiv_tensor_comm p₁ p₂) (.refl q)
  have h23 : MillEquiv (.lolli (.tensor p₂ p₁) q) (.lolli p₂ (.lolli p₁ q)) :=
    millEquiv_curry p₂ p₁ q
  have h14 : MillEquiv (.lolli (.tensor p₁ p₂) q) (.lolli p₁ (.lolli p₂ q)) :=
    millEquiv_curry p₁ p₂ q
  exact ⟨h12, h23, h23.symm.trans (h12.symm.trans h14)⟩

/-- Additive `ℤ`-valued atom-balance weight of a MILL formula:
`weight(atom l) = δ_l`, `weight(1) = 0`, `weight(A ⊗ B) = weight(A) + weight(B)`,
`weight(A ⊸ B) = weight(B) - weight(A)`. -/
public noncomputable def Formula.weight {L : Type u} : Formula L → (L →₀ ℤ)
  | .atom l => Finsupp.single l 1
  | .one => 0
  | .tensor A B => A.weight + B.weight
  | .lolli A B => B.weight - A.weight

@[simp]
public theorem Formula.weight_atom {L : Type u} (l : L) :
    (Formula.atom l).weight = Finsupp.single l 1 := by
  rw [Formula.weight]

@[simp]
public theorem Formula.weight_one {L : Type u} :
    (Formula.one : Formula L).weight = 0 := by
  rw [Formula.weight]

@[simp]
public theorem Formula.weight_tensor {L : Type u} (A B : Formula L) :
    (Formula.tensor A B).weight = A.weight + B.weight := by
  rw [Formula.weight]

@[simp]
public theorem Formula.weight_lolli {L : Type u} (A B : Formula L) :
    (Formula.lolli A B).weight = B.weight - A.weight := by
  rw [Formula.weight]

/-- Soundness of the additive atom-weight invariant: every derivable MILL sequent `Γ ⊢ A`
satisfies `∑_{B ∈ Γ} B.weight = A.weight`. -/
public theorem Provable.weight_eq {L : Type u} {Γ : Multiset (Formula L)} {A : Formula L}
    (h : Provable Γ A) : (Γ.map Formula.weight).sum = A.weight := by
  induction h with
  | ax A => simp only [Multiset.map_singleton, Multiset.sum_singleton]
  | oneL _ ih => simp only [Multiset.map_cons, Formula.weight_one, Multiset.sum_cons, zero_add, ih]
  | oneR => simp only [Multiset.map_zero, Multiset.sum_zero, Formula.weight_one]
  | tensorL _ ih =>
      simp only [Multiset.map_cons, Formula.weight_tensor, Multiset.sum_cons] at ih ⊢
      abel_nf at ih ⊢
      exact ih
  | tensorR _ _ ih₁ ih₂ =>
      simp only [Multiset.map_add, Multiset.sum_add, Formula.weight_tensor, ih₁, ih₂]
  | lolliR _ ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons] at ih
      simp only [Formula.weight_lolli, ← ih, add_sub_cancel_left]
  | lolliL _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.sum_cons] at ih₂
      simp only [Multiset.map_cons, Multiset.map_add, Multiset.sum_cons, Multiset.sum_add,
        Formula.weight_lolli, ih₁]
      rw [← ih₂]
      abel
  | cut _ _ ih₁ ih₂ =>
      simp only [Multiset.map_cons, Multiset.sum_cons] at ih₂
      simp only [Multiset.map_add, Multiset.sum_add, ih₁]
      exact ih₂

/-- Provably equivalent MILL formulas have identical additive atom weights. -/
public theorem MillEquiv.weight_eq {L : Type u} {A B : Formula L} (h : MillEquiv A B) :
    A.weight = B.weight := by
  simpa only [Multiset.map_singleton, Multiset.sum_singleton] using h.1.weight_eq

/-- In MILL, `atom a ⊸ 1` is not provably equivalent to `atom a` (for any atom `a`). -/
public theorem not_millEquiv_atom_lolli_one {L : Type u} (a : L) :
    ¬ MillEquiv (.lolli (.atom a) .one) (.atom a) := by
  intro h
  have hw := congr_arg (fun f : L →₀ ℤ => f a) h.weight_eq
  simp only [Formula.weight_lolli, Formula.weight_one, Formula.weight_atom, zero_sub,
    Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at hw
  omega

/-- A MILL formula is `1`-free if it does not contain the unit constant `1`. -/
@[expose]
public def Formula.OneFree {L : Type u} : Formula L → Prop
  | .atom _ => True
  | .one => False
  | .tensor A B => A.OneFree ∧ B.OneFree
  | .lolli A B => A.OneFree ∧ B.OneFree

/-- Whether a MILL formula contains at least one atomic proposition. -/
@[expose]
public def Formula.hasAtom {L : Type u} : Formula L → Bool
  | .atom _ => true
  | .one => false
  | .tensor A B => A.hasAtom || B.hasAtom
  | .lolli A B => A.hasAtom || B.hasAtom

/-- An atomic formula contains an atom. -/
public theorem Formula.hasAtom_atom {L : Type u} (l : L) : (Formula.atom l).hasAtom = true := rfl

/-- The unit formula `1` contains no atoms. -/
public theorem Formula.hasAtom_one {L : Type u} : (Formula.one (L := L)).hasAtom = false := rfl

/-- `A ⊗ B` contains an atom iff `A` or `B` does. -/
public theorem Formula.hasAtom_tensor {L : Type u} (A B : Formula L) :
    (Formula.tensor A B).hasAtom = (A.hasAtom || B.hasAtom) := rfl

/-- `A ⊸ B` contains an atom iff `A` or `B` does. -/
public theorem Formula.hasAtom_lolli {L : Type u} (A B : Formula L) :
    (Formula.lolli A B).hasAtom = (A.hasAtom || B.hasAtom) := rfl

/-- Every `1`-free formula contains at least one atom. -/
public theorem Formula.OneFree.hasAtom {L : Type u} {F : Formula L} (h : F.OneFree) :
    F.hasAtom = true := by
  induction F with
  | atom _ => rfl
  | one => exact h.elim
  | tensor A B ihA _ =>
      simp only [Formula.hasAtom, ihA h.1, Bool.true_or]
  | lolli A B ihA _ =>
      simp only [Formula.hasAtom, ihA h.1, Bool.true_or]

/-- A MILL formula with no atoms is provably equivalent to `1`. -/
public theorem Formula.millEquiv_one_of_hasAtom_false {L : Type u} {F : Formula L}
    (h : F.hasAtom = false) : MillEquiv F .one := by
  induction F with
  | atom _ => simp only [Formula.hasAtom, Bool.true_eq_false] at h
  | one => exact .refl .one
  | tensor A B ihA ihB =>
      simp only [Formula.hasAtom, Bool.or_eq_false_iff] at h
      exact (MillEquiv.tensor (ihA h.1) (ihB h.2)).trans (millEquiv_one_tensor .one)
  | lolli A B ihA ihB =>
      simp only [Formula.hasAtom, Bool.or_eq_false_iff] at h
      exact (MillEquiv.lolli (ihA h.1) (ihB h.2)).trans (millEquiv_one_lolli .one)

/-- A MILL formula satisfies `ValidUnit` if it contains no subformula `A ⊸ B` whose antecedent
`A` contains an atom while its consequent `B` has no atoms (i.e. `B ⇔ 1`). This is the exact
fragment on which the logical-graph translation `⟦·⟧_G` (`paper.md:347-350`) is lossless. -/
@[expose]
public def Formula.ValidUnit {L : Type u} : Formula L → Prop
  | .atom _ => True
  | .one => True
  | .tensor A B => A.ValidUnit ∧ B.ValidUnit
  | .lolli A B => A.ValidUnit ∧ B.ValidUnit ∧ (A.hasAtom = true → B.hasAtom = true)

/-- Every `1`-free MILL formula satisfies `ValidUnit`. -/
public theorem Formula.OneFree.validUnit {L : Type u} {F : Formula L} (h : F.OneFree) :
    F.ValidUnit := by
  induction F with
  | atom _ => trivial
  | one => trivial
  | tensor A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | lolli A B ihA ihB => exact ⟨ihA h.1, ihB h.2, fun _ => h.2.hasAtom⟩

/-- Eliminate units from a `ValidUnit` formula that contains at least one atom, returning a
`1`-free MILL formula (defaults to `.one` when `hasAtom = false`). -/
@[expose]
public def Formula.stripOne {L : Type u} : Formula L → Formula L
  | .atom l => .atom l
  | .one => .one
  | .tensor A B =>
      match A.hasAtom, B.hasAtom with
      | false, false => .one
      | false, true => B.stripOne
      | true, false => A.stripOne
      | true, true => .tensor A.stripOne B.stripOne
  | .lolli A B =>
      match A.hasAtom, B.hasAtom with
      | false, false => .one
      | false, true => B.stripOne
      | true, false => .one
      | true, true => .lolli A.stripOne B.stripOne

/-- `stripOne` of `A ⊗ B` when neither side contains an atom. -/
public theorem Formula.stripOne_tensor_ff {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = false) (hB : B.hasAtom = false) :
    (Formula.tensor A B).stripOne = .one := by
  simp only [Formula.stripOne, hA, hB]

/-- `stripOne` of `A ⊗ B` when only `B` contains an atom. -/
public theorem Formula.stripOne_tensor_ft {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = false) (hB : B.hasAtom = true) :
    (Formula.tensor A B).stripOne = B.stripOne := by
  simp only [Formula.stripOne, hA, hB]

/-- `stripOne` of `A ⊗ B` when only `A` contains an atom. -/
public theorem Formula.stripOne_tensor_tf {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = true) (hB : B.hasAtom = false) :
    (Formula.tensor A B).stripOne = A.stripOne := by
  simp only [Formula.stripOne, hA, hB]

/-- `stripOne` of `A ⊗ B` when both sides contain atoms. -/
public theorem Formula.stripOne_tensor_tt {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = true) (hB : B.hasAtom = true) :
    (Formula.tensor A B).stripOne = .tensor A.stripOne B.stripOne := by
  simp only [Formula.stripOne, hA, hB]

/-- `stripOne` of `A ⊸ B` when neither side contains an atom. -/
public theorem Formula.stripOne_lolli_ff {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = false) (hB : B.hasAtom = false) :
    (Formula.lolli A B).stripOne = .one := by
  simp only [Formula.stripOne, hA, hB]

/-- `stripOne` of `A ⊸ B` when only `B` contains an atom. -/
public theorem Formula.stripOne_lolli_ft {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = false) (hB : B.hasAtom = true) :
    (Formula.lolli A B).stripOne = B.stripOne := by
  simp only [Formula.stripOne, hA, hB]

/-- `stripOne` of `A ⊸ B` when both sides contain atoms. -/
public theorem Formula.stripOne_lolli_tt {L : Type u} {A B : Formula L}
    (hA : A.hasAtom = true) (hB : B.hasAtom = true) :
    (Formula.lolli A B).stripOne = .lolli A.stripOne B.stripOne := by
  simp only [Formula.stripOne, hA, hB]

/-- On a `ValidUnit` formula containing at least one atom, `stripOne` produces a `1`-free
formula. -/
public theorem Formula.stripOne_oneFree {L : Type u} {F : Formula L}
    (hV : F.ValidUnit) (hA : F.hasAtom = true) : F.stripOne.OneFree := by
  induction F with
  | atom _ => trivial
  | one => simp only [Formula.hasAtom, Bool.false_eq_true] at hA
  | tensor A B ihA ihB =>
      simp only [Formula.hasAtom, Bool.or_eq_true] at hA
      cases hAa : A.hasAtom <;> cases hAb : B.hasAtom
      · simp only [hAa, hAb, Bool.false_eq_true, or_self] at hA
      · simpa only [Formula.stripOne, hAa, hAb] using ihB hV.2 hAb
      · simpa only [Formula.stripOne, hAa, hAb] using ihA hV.1 hAa
      · simpa only [Formula.stripOne, hAa, hAb] using ⟨ihA hV.1 hAa, ihB hV.2 hAb⟩
  | lolli A B ihA ihB =>
      simp only [Formula.hasAtom, Bool.or_eq_true] at hA
      cases hAa : A.hasAtom <;> cases hAb : B.hasAtom
      · simp only [hAa, hAb, Bool.false_eq_true, or_self] at hA
      · simpa only [Formula.stripOne, hAa, hAb] using ihB hV.2.1 hAb
      · exact absurd (hV.2.2 hAa) (by rw [hAb]; decide)
      · simpa only [Formula.stripOne, hAa, hAb] using ⟨ihA hV.1 hAa, ihB hV.2.1 hAb⟩

/-- Every `ValidUnit` formula is provably equivalent in MILL to its unit-stripped form. -/
public theorem Formula.millEquiv_stripOne {L : Type u} {F : Formula L} (hV : F.ValidUnit) :
    MillEquiv F F.stripOne := by
  induction F with
  | atom l => exact .refl (.atom l)
  | one => exact .refl .one
  | tensor A B ihA ihB =>
      cases hAa : A.hasAtom <;> cases hAb : B.hasAtom
      · simp only [Formula.stripOne, hAa, hAb]
        exact Formula.millEquiv_one_of_hasAtom_false (by simp only [Formula.hasAtom, hAa, hAb]; rfl)
      · simp only [Formula.stripOne, hAa, hAb]
        exact (MillEquiv.tensor (Formula.millEquiv_one_of_hasAtom_false hAa) (ihB hV.2)).trans
          (millEquiv_one_tensor B.stripOne)
      · simp only [Formula.stripOne, hAa, hAb]
        exact (MillEquiv.tensor (ihA hV.1) (Formula.millEquiv_one_of_hasAtom_false hAb)).trans
          (millEquiv_tensor_one A.stripOne)
      · simp only [Formula.stripOne, hAa, hAb]
        exact MillEquiv.tensor (ihA hV.1) (ihB hV.2)
  | lolli A B ihA ihB =>
      cases hAa : A.hasAtom <;> cases hAb : B.hasAtom
      · simp only [Formula.stripOne, hAa, hAb]
        exact Formula.millEquiv_one_of_hasAtom_false (by simp only [Formula.hasAtom, hAa, hAb]; rfl)
      · simp only [Formula.stripOne, hAa, hAb]
        exact (MillEquiv.lolli (Formula.millEquiv_one_of_hasAtom_false hAa) (ihB hV.2.1)).trans
          (millEquiv_one_lolli B.stripOne)
      · exact absurd (hV.2.2 hAa) (by rw [hAb]; decide)
      · simp only [Formula.stripOne, hAa, hAb]
        exact MillEquiv.lolli (ihA hV.1) (ihB hV.2.1)

/-- Concrete non-vacuity witness for `HasType` (typing the identity function `λ x. x : a ⊸ a`)
and `OneFree`/`ValidUnit`. -/
public theorem hasType_nonvacuity_witness :
    HasType (0 : NamedContext String String) (.lam "x" (.var "x")) (.lolli (.atom "a") (.atom "a"))
    ∧ (Formula.lolli (.atom "a") (.atom "a")).OneFree := by
  refine ⟨.lolliR "x" (by simp only [NamedContext.vars, Multiset.map_zero,
      Multiset.notMem_zero, not_false_eq_true]) (.ax "x" (.atom "a")), ⟨trivial, trivial⟩⟩

end

end Papers.arxiv_2208_03194
