module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. Laskowski, Douglas S. Ulrich, "A
   proof of the Borel completeness of torsion free abelian groups", arXiv:2202.07452,
   https://arxiv.org/abs/2202.07452. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Encoding.BorelCompleteness.GraphCompleteness
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Definitions for Tagged Abelian Groups and Lifting of Quotient Permutations (`arXiv:2202.07452`)

This module formalizes the foundational definitions of Michael C. Laskowski and Douglas S. Ulrich,
*A proof of the Borel completeness of torsion free abelian groups* (`arXiv:2202.07452v1`):

- **Definition 1.1 (, `main.tex:230-233`)**: The language
  $L = \{+, 0\} \cup \{U_n : n \in \omega\}$ (`taggedLanguage`), the algebraic carrier
  `TaggedAbelianGroup`, its isomorphisms `TaggedAbelianGroup.Iso` and automorphisms
  `TaggedAbelianGroup.Aut`, and the bridge to `FirstOrder.Language.StructureCode`.
- **Remark 1.2 (, `main.tex:237-243`)**: Predicate reshuffling
  (`TaggedAbelianGroup.reindex`) and expansion by one (`TaggedAbelianGroup.expandOne`) or countably
  many new subgroups (`TaggedAbelianGroup.expandCountable`).
- **Section 3 definitions (, `main.tex:331-346`)**: Automorphism-invariant sets
  (`TaggedAbelianGroup.IsAutInvariantSet`), invariance of
  $X^M := M \setminus \bigcup \{U_n^M : n \in \omega\}$
  (`TaggedAbelianGroup.isAutInvariantSet_complementUnion`), and lifting of quotient permutations
  $h \in \mathrm{Sym}(X/E)$ to automorphisms (`TaggedAbelianGroup.LiftsToAut`).
-/

public section

namespace Papers.arxiv_2202_07452

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language Function MeasureTheory Set
  TopologicalSpace

universe u v

/-! ### 1. First-order languages $L_{\mathrm{ab}} = \{+, 0\}$ and $L = \{+, 0\} \cup \{U_n\}$ -/

/-- Function symbols of the additive group signature $\{+, 0\}$: a single `0`-ary constant symbol
for $0$ and a single `2`-ary function symbol for $+$. -/
inductive AddGroupFunctions : ℕ → Type
  | zero : AddGroupFunctions 0
  | add : AddGroupFunctions 2
  deriving DecidableEq

instance instSubsingletonAddGroupFunctions (n : ℕ) : Subsingleton (AddGroupFunctions n) where
  allEq a b := by cases a <;> cases b <;> rfl

instance instCountableAddGroupFunctions (n : ℕ) : Countable (AddGroupFunctions n) :=
  Finite.to_countable

/-- Relation symbols of the tagged abelian group language $L = \{+, 0\} \cup \{U_n : n \in \omega\}$
(Definition 1.1, `main.tex:230-233`): countably many unary predicate symbols $U_n$
($n \in \mathbb{N}$). -/
inductive TaggedRelations : ℕ → Type
  | pred (n : ℕ) : TaggedRelations 1
  deriving DecidableEq

instance instCountableTaggedRelations : ∀ n, Countable (TaggedRelations n)
  | 1 => Function.Injective.countable
      (f := fun (r : TaggedRelations 1) ↦ match r with | .pred n => n)
      (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg TaggedRelations.pred h)
  | 0 => @Finite.to_countable _ (@Finite.of_subsingleton _ ⟨fun a _ ↦ nomatch a⟩)
  | _ + 2 => @Finite.to_countable _ (@Finite.of_subsingleton _ ⟨fun a _ ↦ nomatch a⟩)

/-- The first-order language $L_{\mathrm{ab}} = \{+, 0\}$ of abelian groups. -/
@[expose] def addGroupLanguage : FirstOrder.Language.{0, 0} where
  Functions := AddGroupFunctions
  Relations _ := Empty

/-- Constant symbol $0$ in `addGroupLanguage`. -/
abbrev addGroupZeroSym : addGroupLanguage.Functions 0 := AddGroupFunctions.zero

/-- Binary function symbol $+$ in `addGroupLanguage`. -/
abbrev addGroupAddSym : addGroupLanguage.Functions 2 := AddGroupFunctions.add

instance instCountableAddGroupLanguageFunctions (n : ℕ) :
    Countable (addGroupLanguage.Functions n) :=
  inferInstanceAs (Countable (AddGroupFunctions n))

instance instCountableAddGroupLanguageRelations (n : ℕ) :
    Countable (addGroupLanguage.Relations n) :=
  inferInstanceAs (Countable Empty)

/-- The first-order language $L = \{+, 0\} \cup \{U_n : n \in \omega\}$ of tagged abelian groups
(Definition 1.1, , `main.tex:230-233`). -/
@[expose] def taggedLanguage : FirstOrder.Language.{0, 0} where
  Functions := AddGroupFunctions
  Relations := TaggedRelations

/-- Constant symbol $0$ in `taggedLanguage`. -/
abbrev taggedZeroSym : taggedLanguage.Functions 0 := AddGroupFunctions.zero

/-- Binary function symbol $+$ in `taggedLanguage`. -/
abbrev taggedAddSym : taggedLanguage.Functions 2 := AddGroupFunctions.add

/-- Unary predicate symbol $U_n$ in `taggedLanguage`. -/
abbrev taggedPredSym (n : ℕ) : taggedLanguage.Relations 1 := TaggedRelations.pred n

instance instCountableTaggedLanguageFunctions (n : ℕ) :
    Countable (taggedLanguage.Functions n) :=
  inferInstanceAs (Countable (AddGroupFunctions n))

instance instCountableTaggedLanguageRelations (n : ℕ) :
    Countable (taggedLanguage.Relations n) :=
  inferInstanceAs (Countable (TaggedRelations n))

/-! ### 2. Algebraic carrier `TaggedAbelianGroup` (Definition 1.1 & Remark 1.2) -/

/-- **Definition 1.1 (, `main.tex:230-233`)**: A **tagged abelian group** on an
abelian group $(M, +, 0)$ consists of a countable family of distinguished subgroups
$(U_n^M)_{n \in \mathbb{N}}$. -/
structure TaggedAbelianGroup (M : Type u) [AddCommGroup M] where
  /-- The $n$-th distinguished subgroup $U_n^M \le M$. -/
  subgroups : ℕ → AddSubgroup M

namespace TaggedAbelianGroup

variable {M : Type u} {N : Type v} {P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

@[ext]
theorem ext {T₁ T₂ : TaggedAbelianGroup M}
    (h : ∀ (n : ℕ) (x : M), x ∈ T₁.subgroups n ↔ x ∈ T₂.subgroups n) : T₁ = T₂ := by
  cases T₁; cases T₂; congr; ext n x; exact h n x

/-- The complement $X^M := M \setminus \bigcup \{U_n^M : n \in \omega\}$ of all distinguished
subgroups (`main.tex:332`). -/
def complementUnion (T : TaggedAbelianGroup M) : Set M :=
  (⋃ n : ℕ, (T.subgroups n : Set M))ᶜ

theorem complementUnion_def (T : TaggedAbelianGroup M) :
    T.complementUnion = (⋃ n : ℕ, (T.subgroups n : Set M))ᶜ := by rfl

@[simp]
theorem mem_complementUnion_iff {T : TaggedAbelianGroup M} {x : M} :
    x ∈ T.complementUnion ↔ ∀ n : ℕ, x ∉ T.subgroups n := by
  simp [complementUnion]

theorem zero_notMem_complementUnion (T : TaggedAbelianGroup M) :
    (0 : M) ∉ T.complementUnion := by
  rw [mem_complementUnion_iff, not_forall]
  exact ⟨0, not_not.mpr (T.subgroups 0).zero_mem⟩

/-- An $L$-isomorphism between tagged abelian groups $(M, (U_n^M)_n)$ and $(N, (U_n^N)_n)$:
an additive group equivalence preserving and reflecting every predicate $U_n$. -/
structure Iso (T₁ : TaggedAbelianGroup M) (T₂ : TaggedAbelianGroup N) where
  /-- Underlying additive group isomorphism $M \simeq_+ N$. -/
  toAddEquiv : M ≃+ N
  /-- Setwise preservation of every distinguished subgroup $U_n$. -/
  map_mem_iff' : ∀ (n : ℕ) (x : M), toAddEquiv x ∈ T₂.subgroups n ↔ x ∈ T₁.subgroups n

namespace Iso

instance instEquivLike (T₁ : TaggedAbelianGroup M) (T₂ : TaggedAbelianGroup N) :
    EquivLike (Iso T₁ T₂) M N where
  coe f := f.toAddEquiv
  inv f := f.toAddEquiv.symm
  left_inv f := f.toAddEquiv.left_inv
  right_inv f := f.toAddEquiv.right_inv
  coe_injective' f g h _ := by
    cases f; cases g; congr; exact DFunLike.coe_injective h

@[ext]
theorem ext {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    {f g : Iso T₁ T₂} (h : ∀ x : M, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toAddEquiv {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (x : M) : (f.toAddEquiv : M → N) x = f x := by rfl

@[simp]
theorem map_zero {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) : f 0 = 0 :=
  f.toAddEquiv.map_zero

@[simp]
theorem map_add {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (x y : M) : f (x + y) = f x + f y :=
  f.toAddEquiv.map_add x y

@[simp]
theorem map_neg {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (x : M) : f (-x) = -f x :=
  f.toAddEquiv.map_neg x

@[simp]
theorem map_sub {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (x y : M) : f (x - y) = f x - f y :=
  f.toAddEquiv.map_sub x y

@[simp]
theorem map_mem_iff {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (n : ℕ) (x : M) : f x ∈ T₂.subgroups n ↔ x ∈ T₁.subgroups n :=
  f.map_mem_iff' n x

/-- Identity isomorphism on a tagged abelian group. -/
def refl (T : TaggedAbelianGroup M) : Iso T T where
  toAddEquiv := AddEquiv.refl M
  map_mem_iff' _ _ := Iff.rfl

@[simp]
theorem refl_apply (T : TaggedAbelianGroup M) (x : M) : Iso.refl T x = x := by rfl

/-- Inverse of an isomorphism of tagged abelian groups. -/
def symm {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) : Iso T₂ T₁ where
  toAddEquiv := f.toAddEquiv.symm
  map_mem_iff' n y := by
    have h := f.map_mem_iff' n (f.toAddEquiv.symm y)
    rw [AddEquiv.apply_symm_apply] at h
    exact h.symm

@[simp]
theorem symm_apply_apply {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (x : M) : f.symm (f x) = x :=
  f.toAddEquiv.symm_apply_apply x

@[simp]
theorem apply_symm_apply {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (y : N) : f (f.symm y) = y :=
  f.toAddEquiv.apply_symm_apply y

/-- Composition of isomorphisms of tagged abelian groups. -/
def trans {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    {T₃ : TaggedAbelianGroup P} (f : Iso T₁ T₂) (g : Iso T₂ T₃) : Iso T₁ T₃ where
  toAddEquiv := f.toAddEquiv.trans g.toAddEquiv
  map_mem_iff' n x := (g.map_mem_iff n (f x)).trans (f.map_mem_iff n x)

@[simp]
theorem trans_apply {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    {T₃ : TaggedAbelianGroup P} (f : Iso T₁ T₂) (g : Iso T₂ T₃) (x : M) :
    (f.trans g) x = g (f x) := by rfl

theorem map_mem_complementUnion_iff {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    (f : Iso T₁ T₂) (x : M) : f x ∈ T₂.complementUnion ↔ x ∈ T₁.complementUnion := by
  simp only [mem_complementUnion_iff, f.map_mem_iff]

end Iso

/-- The automorphism type $\mathrm{Aut}(M)$ of a tagged abelian group $T$. -/
abbrev Aut (T : TaggedAbelianGroup M) : Type u := Iso T T

/-- **Section 3 (`main.tex:331-332`)**: A subset $Y \subseteq M$ is $\mathrm{Aut}(M)$-invariant if
every automorphism $\sigma \in \mathrm{Aut}(M)$ fixes $Y$ setwise. -/
def IsAutInvariantSet (T : TaggedAbelianGroup M) (Y : Set M) : Prop :=
  ∀ (σ : T.Aut) (x : M), σ x ∈ Y ↔ x ∈ Y

theorem isAutInvariantSet_def (T : TaggedAbelianGroup M) (Y : Set M) :
    T.IsAutInvariantSet Y = ∀ (σ : T.Aut) (x : M), σ x ∈ Y ↔ x ∈ Y := by rfl

@[simp]
theorem isAutInvariantSet_iff {T : TaggedAbelianGroup M} {Y : Set M} :
    T.IsAutInvariantSet Y ↔ ∀ (σ : T.Aut) (x : M), σ x ∈ Y ↔ x ∈ Y := by rfl

/-- **Section 3 (`main.tex:332`)**: For any tagged abelian group $M$, each distinguished subgroup
$U_n^M$ is $\mathrm{Aut}(M)$-invariant. -/
theorem isAutInvariantSet_subgroup (T : TaggedAbelianGroup M) (n : ℕ) :
    T.IsAutInvariantSet (T.subgroups n : Set M) :=
  fun σ x ↦ σ.map_mem_iff n x

/-- **Section 3 (`main.tex:332`)**: For any tagged abelian group $M$, the set
$X^M := M \setminus \bigcup \{U_n^M : n \in \omega\}$ is $\mathrm{Aut}(M)$-invariant. -/
theorem isAutInvariantSet_complementUnion (T : TaggedAbelianGroup M) :
    T.IsAutInvariantSet T.complementUnion :=
  fun σ x ↦ σ.map_mem_complementUnion_iff x

/-- Induced permutation of an $\mathrm{Aut}(M)$-invariant subset $Y \subseteq M$ by
$\sigma \in \mathrm{Aut}(M)$. -/
def Aut.restrictToInvariantSet {T : TaggedAbelianGroup M} {Y : Set M}
    (hY : T.IsAutInvariantSet Y) (σ : T.Aut) : Equiv.Perm Y where
  toFun x := ⟨σ x.1, (hY σ x.1).2 x.2⟩
  invFun x := ⟨σ.symm x.1, (hY σ.symm x.1).2 x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x.1)
  right_inv x := Subtype.ext (σ.apply_symm_apply x.1)

@[simp]
theorem Aut.coe_restrictToInvariantSet {T : TaggedAbelianGroup M} {Y : Set M}
    (hY : T.IsAutInvariantSet Y) (σ : T.Aut) (x : Y) :
    (σ.restrictToInvariantSet hY x : M) = σ x.1 := by rfl

/-- An equivalence relation $E$ on an $\mathrm{Aut}(M)$-invariant set $Y \subseteq M$ is
$\mathrm{Aut}(M)$-invariant if every $\sigma \in \mathrm{Aut}(M)$ preserves $E$. -/
def IsAutInvariantSetoid (T : TaggedAbelianGroup M) {Y : Set M}
    (hY : T.IsAutInvariantSet Y) (E : Setoid Y) : Prop :=
  ∀ (σ : T.Aut) (x y : Y),
    E (σ.restrictToInvariantSet hY x) (σ.restrictToInvariantSet hY y) ↔ E x y

theorem isAutInvariantSetoid_def (T : TaggedAbelianGroup M) {Y : Set M}
    (hY : T.IsAutInvariantSet Y) (E : Setoid Y) :
    T.IsAutInvariantSetoid hY E =
      ∀ (σ : T.Aut) (x y : Y),
        E (σ.restrictToInvariantSet hY x) (σ.restrictToInvariantSet hY y) ↔ E x y := by rfl

@[simp]
theorem isAutInvariantSetoid_iff {T : TaggedAbelianGroup M} {Y : Set M}
    {hY : T.IsAutInvariantSet Y} {E : Setoid Y} :
    T.IsAutInvariantSetoid hY E ↔
      ∀ (σ : T.Aut) (x y : Y),
        E (σ.restrictToInvariantSet hY x) (σ.restrictToInvariantSet hY y) ↔ E x y := by rfl

/-- **Definition 3.2 (`main.tex:340-346`)**: Given a tagged abelian group $M$, a subset
$X \subseteq M$, and an equivalence relation $E$ on $X$, a permutation
$h \in \mathrm{Sym}(X/E)$ **lifts to an automorphism of $M$** if there is
$\sigma \in \mathrm{Aut}(M)$ fixing $X$ setwise and satisfying $\sigma(x)/E = h(x/E)$ for every
$x \in X$. -/
def LiftsToAut (T : TaggedAbelianGroup M) {X : Set M} (E : Setoid X)
    (h : Equiv.Perm (Quotient E)) : Prop :=
  ∃ (σ : T.Aut) (hX : ∀ x : M, σ x ∈ X ↔ x ∈ X),
    ∀ x : X, Quotient.mk E ⟨σ x.1, (hX x.1).2 x.2⟩ = h (Quotient.mk E x)

theorem liftsToAut_def (T : TaggedAbelianGroup M) {X : Set M} (E : Setoid X)
    (h : Equiv.Perm (Quotient E)) :
    T.LiftsToAut E h =
      ∃ (σ : T.Aut) (hX : ∀ x : M, σ x ∈ X ↔ x ∈ X),
        ∀ x : X, Quotient.mk E ⟨σ x.1, (hX x.1).2 x.2⟩ = h (Quotient.mk E x) := by rfl

@[simp]
theorem liftsToAut_iff {T : TaggedAbelianGroup M} {X : Set M} {E : Setoid X}
    {h : Equiv.Perm (Quotient E)} :
    T.LiftsToAut E h ↔
      ∃ (σ : T.Aut) (hX : ∀ x : M, σ x ∈ X ↔ x ∈ X),
        ∀ x : X, Quotient.mk E ⟨σ x.1, (hX x.1).2 x.2⟩ = h (Quotient.mk E x) := by rfl

/-- **Remark 1.2 (, `main.tex:237-243`)**: Reassigning the names of the predicate
symbols of a tagged abelian group along a bijection $e : \mathbb{N} \simeq \mathbb{N}$. -/
def reindex (T : TaggedAbelianGroup M) (e : ℕ ≃ ℕ) : TaggedAbelianGroup M where
  subgroups n := T.subgroups (e n)

@[simp]
theorem reindex_subgroups (T : TaggedAbelianGroup M) (e : ℕ ≃ ℕ) (n : ℕ) :
    (T.reindex e).subgroups n = T.subgroups (e n) := by rfl

@[simp]
theorem complementUnion_reindex (T : TaggedAbelianGroup M) (e : ℕ ≃ ℕ) :
    (T.reindex e).complementUnion = T.complementUnion := by
  ext x
  simp only [mem_complementUnion_iff, reindex_subgroups]
  exact ⟨fun h n ↦ by simpa using h (e.symm n), fun h n ↦ h (e n)⟩

/-- **Remark 1.2 (, `main.tex:237-243`)**: An expansion $M^* = (M, U_+)$ of a
tagged abelian group $M$ by naming one new subgroup $U_+ \le M$, construed as a tagged abelian
group by setting $U_0^{M^*} = U_+$ and $U_{n+1}^{M^*} = U_n^M$. -/
def expandOne (T : TaggedAbelianGroup M) (U_plus : AddSubgroup M) : TaggedAbelianGroup M where
  subgroups
    | 0 => U_plus
    | n + 1 => T.subgroups n

@[simp]
theorem expandOne_subgroups_zero (T : TaggedAbelianGroup M) (U_plus : AddSubgroup M) :
    (T.expandOne U_plus).subgroups 0 = U_plus := by rfl

@[simp]
theorem expandOne_subgroups_succ (T : TaggedAbelianGroup M) (U_plus : AddSubgroup M) (n : ℕ) :
    (T.expandOne U_plus).subgroups (n + 1) = T.subgroups n := by rfl

/-- **Remark 1.2 (, `main.tex:237-243`)**: An additive isomorphism
$f : M \simeq_+ N$ is an isomorphism between $(T_1, U_1)$ and $(T_2, U_2)$ (viewed as tagged
abelian groups via `expandOne`) iff $f$ is an isomorphism $T_1 \simeq T_2$ and $f[U_1] = U_2$. -/
theorem expandOne_iso_iff {T₁ : TaggedAbelianGroup M} {T₂ : TaggedAbelianGroup N}
    {U₁ : AddSubgroup M} {U₂ : AddSubgroup N} (f : M ≃+ N) :
    (∀ (n : ℕ) (x : M),
      f x ∈ (T₂.expandOne U₂).subgroups n ↔ x ∈ (T₁.expandOne U₁).subgroups n) ↔
      (∀ x : M, f x ∈ U₂ ↔ x ∈ U₁) ∧
        (∀ (n : ℕ) (x : M), f x ∈ T₂.subgroups n ↔ x ∈ T₁.subgroups n) := by
  refine ⟨fun h ↦ ⟨h 0, fun n x ↦ h (n + 1) x⟩, fun ⟨h0, hn⟩ n x ↦ ?_⟩
  cases n with
  | zero => exact h0 x
  | succ n => exact hn n x

/-- **Remark 1.2 (, `main.tex:237-243`)**: Expanding a tagged abelian group by
countably many new subgroups $W_k \le M$ ($k \in \mathbb{N}$) via a pairing bijection
$e : \mathbb{N} \simeq \mathbb{N} \oplus \mathbb{N}$. -/
def expandCountable (T : TaggedAbelianGroup M) (W : ℕ → AddSubgroup M)
    (e : ℕ ≃ ℕ ⊕ ℕ) : TaggedAbelianGroup M where
  subgroups m :=
    match e m with
    | Sum.inl n => T.subgroups n
    | Sum.inr k => W k

@[simp]
theorem expandCountable_subgroups (T : TaggedAbelianGroup M) (W : ℕ → AddSubgroup M)
    (e : ℕ ≃ ℕ ⊕ ℕ) (m : ℕ) :
    (T.expandCountable W e).subgroups m =
      match e m with
      | Sum.inl n => T.subgroups n
      | Sum.inr k => W k := by rfl

/-! ### 3. Bridge between `TaggedAbelianGroup`, `L.Structure`, and `StructureCode` -/

/-- Canonical `taggedLanguage.Structure` induced by a `TaggedAbelianGroup M`. -/
@[instance_reducible]
def toStructure (T : TaggedAbelianGroup M) : taggedLanguage.Structure M where
  funMap {n} f a :=
    match n, f with
    | 0, .zero => 0
    | 2, .add => a 0 + a 1
  RelMap {n} R a :=
    match n, R with
    | 1, .pred k => a 0 ∈ T.subgroups k

/-- Classical encoding of a `TaggedAbelianGroup M` into `StructureCode taggedLanguage V` along
$e : M \simeq V$. -/
noncomputable def encodeCode {V : Type*} (T : TaggedAbelianGroup M) (e : M ≃ V) :
    StructureCode taggedLanguage V where
  funCode
    | 0, .zero, _ => e 0
    | 2, .add, a => e (e.symm (a 0) + e.symm (a 1))
  relCode
    | 1, .pred n, a => @decide (e.symm (a 0) ∈ T.subgroups n) (Classical.propDecidable _)

@[simp]
theorem encodeCode_funCode_zero {V : Type*} (T : TaggedAbelianGroup M) (e : M ≃ V)
    (a : Fin 0 → V) : (T.encodeCode e).funCode 0 taggedZeroSym a = e 0 := by rfl

@[simp]
theorem encodeCode_funCode_add {V : Type*} (T : TaggedAbelianGroup M) (e : M ≃ V)
    (a : Fin 2 → V) :
    (T.encodeCode e).funCode 2 taggedAddSym a =
      e (e.symm (a 0) + e.symm (a 1)) := by rfl

@[simp]
theorem encodeCode_relCode_pred_eq_true {V : Type*} (T : TaggedAbelianGroup M) (e : M ≃ V)
    (n : ℕ) (a : Fin 1 → V) :
    (T.encodeCode e).relCode 1 (taggedPredSym n) a = true ↔
      e.symm (a 0) ∈ T.subgroups n := by
  dsimp [encodeCode]
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Two encoded `TaggedAbelianGroup`s are related by `structureCodeIsoSetoid` iff they are
isomorphic as `TaggedAbelianGroup`s. -/
theorem structureCodeIsoSetoid_encodeCode_iff {T₁ : TaggedAbelianGroup M}
    {T₂ : TaggedAbelianGroup N} {V : Type*} (e₁ : M ≃ V) (e₂ : N ≃ V) :
    structureCodeIsoSetoid taggedLanguage V (T₁.encodeCode e₁) (T₂.encodeCode e₂) ↔
      Nonempty (T₁.Iso T₂) := by
  rw [structureCodeIsoSetoid_iff_exists_perm_smul_eq]
  constructor
  · rintro ⟨σ, hσ⟩
    let φ : M ≃ N := (e₁.trans σ).trans e₂.symm
    have hadd (x y : M) : φ (x + y) = φ x + φ y := by
      have h2 := congrArg
        (fun z : StructureCode taggedLanguage V ↦
          z.funCode 2 taggedAddSym ![σ (e₁ x), σ (e₁ y)]) hσ
      have hcomp : (σ.symm ∘ ![σ (e₁ x), σ (e₁ y)] : Fin 2 → V) = ![e₁ x, e₁ y] := by
        ext i; fin_cases i <;> simp
      rw [StructureCode.funCode_perm_smul, hcomp] at h2
      simp only [encodeCode_funCode_add, Matrix.cons_val_zero, Matrix.cons_val_one,
        Equiv.symm_apply_apply] at h2
      simpa [φ] using congrArg e₂.symm h2
    have hmem (n : ℕ) (x : M) : φ x ∈ T₂.subgroups n ↔ x ∈ T₁.subgroups n := by
      have hr := congrArg
        (fun z : StructureCode taggedLanguage V ↦
          z.relCode 1 (taggedPredSym n) ![σ (e₁ x)]) hσ
      have hcomp : (σ.symm ∘ ![σ (e₁ x)] : Fin 1 → V) = ![e₁ x] := by
        ext i; fin_cases i; simp
      rw [StructureCode.relCode_perm_smul, hcomp] at hr
      have hr' : (T₂.encodeCode e₂).relCode 1 (taggedPredSym n) ![σ (e₁ x)] = true ↔
          (T₁.encodeCode e₁).relCode 1 (taggedPredSym n) ![e₁ x] = true := by
        rw [hr]
      simpa [φ] using hr'
    exact ⟨{ toAddEquiv := { φ with map_add' := hadd }, map_mem_iff' := hmem }⟩
  · rintro ⟨f⟩
    let σ : Equiv.Perm V := (e₁.symm.trans f.toAddEquiv.toEquiv).trans e₂
    refine ⟨σ, ?_⟩
    ext n s a
    · cases s with
      | zero =>
        change σ ((T₁.encodeCode e₁).funCode 0 taggedZeroSym (σ.symm ∘ a)) =
          (T₂.encodeCode e₂).funCode 0 taggedZeroSym a
        simp [σ, f.map_zero]
      | add =>
        change σ ((T₁.encodeCode e₁).funCode 2 taggedAddSym (σ.symm ∘ a)) =
          (T₂.encodeCode e₂).funCode 2 taggedAddSym a
        have h0 : f (f.toAddEquiv.symm (e₂.symm (a 0))) = e₂.symm (a 0) :=
          f.apply_symm_apply (e₂.symm (a 0))
        have h1 : f (f.toAddEquiv.symm (e₂.symm (a 1))) = e₂.symm (a 1) :=
          f.apply_symm_apply (e₂.symm (a 1))
        simp [σ, f.map_add, h0, h1]
    · cases s with
      | pred k =>
        change (T₁.encodeCode e₁).relCode 1 (taggedPredSym k) (σ.symm ∘ a) =
          (T₂.encodeCode e₂).relCode 1 (taggedPredSym k) a
        rw [Bool.eq_iff_iff, encodeCode_relCode_pred_eq_true, encodeCode_relCode_pred_eq_true]
        dsimp [σ]
        rw [e₁.symm_apply_apply]
        exact f.symm.map_mem_iff k (e₂.symm (a 0))

end TaggedAbelianGroup

end Papers.arxiv_2202_07452
