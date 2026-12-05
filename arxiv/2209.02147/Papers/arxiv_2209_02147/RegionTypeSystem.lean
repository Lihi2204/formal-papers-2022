module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schöpp, Chuangjie Xu, "Inferring
   Region Types via an Abstract Notion of Environment Transformation", arXiv:2209.02147,
   https://arxiv.org/abs/2209.02147. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_2209_02147.FeatherweightJava

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Region Type System of Beringer et al. and Operational Soundness

This module formalizes Section 4.1 (`sec:region`, `main.tex:692-770`, Figure 2 `fig:typing`) of
Ulrich Schöpp and Chuangjie Xu, *Inferring Region Types via an Abstract Notion of Environment
Transformation* (`arXiv:2209.02147`), together with an unconditional proof of the Beringer et al.
region type soundness theorem (`[BGH:pointer, Theorem 1]`, `main.tex:769, 823`) under standard Lean
axioms.

## Main definitions

- `Papers.arxiv_2209_02147.Region`: regions `Null | CreatedAt ℓ` (`main.tex:700`).
- `Papers.arxiv_2209_02147.ClassTable`, `Papers.arxiv_2209_02147.ClassTable.SubWellFormed`,
  `Papers.arxiv_2209_02147.ClassTable.NullClosed`,
  `Papers.arxiv_2209_02147.ClassTable.WellFormed`: region class tables `(F, M)`
  (`main.tex:707-712`).
- `Papers.arxiv_2209_02147.RegionHasType`: all 10 region typing rules of Figure 2
  (`fig:typing`, `main.tex:716-767`).
- `Papers.arxiv_2209_02147.FJProgram.RegionWellTyped`: region well-typedness of an FJ program
  with respect to a class table `(F, M)` (`main.tex:769`).
- `Papers.arxiv_2209_02147.InRegion`, `Papers.arxiv_2209_02147.HeapRegionWellTyped`,
  `Papers.arxiv_2209_02147.StackRegionWellTyped`: runtime region residency and heap/stack
  well-typedness.

## Main results

- `Papers.arxiv_2209_02147.RegionHasType.mono_env`: narrowing property of Figure 2 typing.
- `Papers.arxiv_2209_02147.region_type_soundness`,
  `Papers.arxiv_2209_02147.region_type_soundness_call`:
  soundness of the region type system (`[BGH:pointer, Theorem 1]`, `main.tex:769, 823`), proved
  unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Regions and Region Class Tables (`main.tex:699-715`) -/

/-- Regions (`main.tex:700`): `Null` for the null value, and `CreatedAt(ℓ)` for objects
allocated at label `ℓ ∈ Pos`. -/
inductive Region (Pos : Type*)
  /-- Region containing `null`. -/
  | null : Region Pos
  /-- Region containing objects allocated by `new^ℓ C`. -/
  | createdAt (ℓ : Pos) : Region Pos
  deriving DecidableEq

namespace Region

instance instFinite {Pos : Type*} [Finite Pos] : Finite (Region Pos) := by
  classical
  have : Fintype Pos := Fintype.ofFinite Pos
  refine Finite.of_injective
    (fun r : Region Pos ↦ match r with | .null => (none : Option Pos) | .createdAt ℓ => some ℓ) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

end Region

/-- A region class table `(F, M)` (`main.tex:707-712`). -/
@[ext]
structure ClassTable (Cls Fld Mtd Pos : Type*) where
  /-- Field typing `F(C, r, f) ⊆ Reg`. -/
  F : Cls → Region Pos → Fld → Set (Region Pos)
  /-- Method typing `M(C, r, m, s̄) ⊆ Reg`. -/
  M : Cls → Region Pos → Mtd → List (Region Pos) → Set (Region Pos)

namespace ClassTable

variable {Cls Fld Mtd Pos : Type*}

instance instCompleteLattice : CompleteLattice (ClassTable Cls Fld Mtd Pos) where
  le ct₁ ct₂ :=
    (∀ C r f, ct₁.F C r f ⊆ ct₂.F C r f) ∧ (∀ C r m ss, ct₁.M C r m ss ⊆ ct₂.M C r m ss)
  le_refl _ := ⟨fun _ _ _ ↦ Set.Subset.rfl, fun _ _ _ _ ↦ Set.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨fun C r f ↦ Set.Subset.trans (h₁.1 C r f) (h₂.1 C r f),
     fun C r m ss ↦ Set.Subset.trans (h₁.2 C r m ss) (h₂.2 C r m ss)⟩
  le_antisymm _ _ h₁ h₂ :=
    ClassTable.ext
      (funext fun C ↦ funext fun r ↦ funext fun f ↦ Set.Subset.antisymm (h₁.1 C r f) (h₂.1 C r f))
      (funext fun C ↦ funext fun r ↦ funext fun m ↦ funext fun ss ↦
        Set.Subset.antisymm (h₁.2 C r m ss) (h₂.2 C r m ss))
  sup ct₁ ct₂ :=
    ⟨fun C r f ↦ ct₁.F C r f ∪ ct₂.F C r f, fun C r m ss ↦ ct₁.M C r m ss ∪ ct₂.M C r m ss⟩
  le_sup_left _ _ := ⟨fun _ _ _ ↦ Set.subset_union_left, fun _ _ _ _ ↦ Set.subset_union_left⟩
  le_sup_right _ _ := ⟨fun _ _ _ ↦ Set.subset_union_right, fun _ _ _ _ ↦ Set.subset_union_right⟩
  sup_le _ _ _ h₁ h₂ :=
    ⟨fun C r f ↦ Set.union_subset (h₁.1 C r f) (h₂.1 C r f),
     fun C r m ss ↦ Set.union_subset (h₁.2 C r m ss) (h₂.2 C r m ss)⟩
  inf ct₁ ct₂ :=
    ⟨fun C r f ↦ ct₁.F C r f ∩ ct₂.F C r f, fun C r m ss ↦ ct₁.M C r m ss ∩ ct₂.M C r m ss⟩
  inf_le_left _ _ := ⟨fun _ _ _ ↦ Set.inter_subset_left, fun _ _ _ _ ↦ Set.inter_subset_left⟩
  inf_le_right _ _ := ⟨fun _ _ _ ↦ Set.inter_subset_right, fun _ _ _ _ ↦ Set.inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ :=
    ⟨fun C r f ↦ Set.subset_inter (h₁.1 C r f) (h₂.1 C r f),
     fun C r m ss ↦ Set.subset_inter (h₁.2 C r m ss) (h₂.2 C r m ss)⟩
  sSup S :=
    ⟨fun C r f ↦ ⋃ ct ∈ S, ct.F C r f, fun C r m ss ↦ ⋃ ct ∈ S, ct.M C r m ss⟩
  isLUB_sSup S := by
    refine ⟨fun ct hct ↦
      ⟨fun _ _ _ _ h ↦ Set.mem_biUnion hct h, fun _ _ _ _ _ h ↦ Set.mem_biUnion hct h⟩,
      fun u hu ↦ ⟨fun C r f x hx ↦ ?_, fun C r m ss x hx ↦ ?_⟩⟩
    · rcases Set.mem_iUnion₂.mp hx with ⟨ct, hct, hxct⟩
      exact (hu hct).1 C r f hxct
    · rcases Set.mem_iUnion₂.mp hx with ⟨ct, hct, hxct⟩
      exact (hu hct).2 C r m ss hxct
  sInf S :=
    ⟨fun C r f ↦ ⋂ ct ∈ S, ct.F C r f, fun C r m ss ↦ ⋂ ct ∈ S, ct.M C r m ss⟩
  isGLB_sInf S := by
    refine ⟨fun ct hct ↦
      ⟨fun _ _ _ _ h ↦ Set.mem_iInter₂.mp h ct hct,
       fun _ _ _ _ _ h ↦ Set.mem_iInter₂.mp h ct hct⟩,
      fun l hl ↦
        ⟨fun C r f x hx ↦ Set.mem_iInter₂.mpr fun ct hct ↦ (hl hct).1 C r f hx,
         fun C r m ss x hx ↦ Set.mem_iInter₂.mpr fun ct hct ↦ (hl hct).2 C r m ss hx⟩⟩
  top := ⟨fun _ _ _ ↦ Set.univ, fun _ _ _ _ ↦ Set.univ⟩
  le_top _ := ⟨fun _ _ _ _ _ ↦ Set.mem_univ _, fun _ _ _ _ _ _ ↦ Set.mem_univ _⟩
  bot := ⟨fun _ _ _ ↦ ∅, fun _ _ _ _ ↦ ∅⟩
  bot_le _ := ⟨fun _ _ _ _ h ↦ False.elim h, fun _ _ _ _ _ h ↦ False.elim h⟩

/-- Subtyping well-formedness of a class table `(F, M)` (`main.tex:712, 812`):
inherited field typings agree across subclasses and method typings are covariant in subclasses. -/
structure SubWellFormed {Var : Type*} (P : FJProgram Var Cls Fld Mtd Pos)
    (ct : ClassTable Cls Fld Mtd Pos) : Prop where
  /-- Inherited field types agree across subclasses. -/
  field_sub_eq : ∀ {C D} r f, P.Sub D C → f ∈ P.fields C → ct.F D r f = ct.F C r f
  /-- Overriding method typings are bounded by superclass method typings. -/
  method_sub_le : ∀ {C D} r m ss, P.Sub D C → m ∈ P.methods C → ct.M D r m ss ⊆ ct.M C r m ss

/-- Null-initialization closure of field typing `F`: every field of every class may hold `Null`
(required because `new^ℓ C` initializes all fields to `null`, `main.tex:321`). -/
def NullClosed {Var : Type*} (P : FJProgram Var Cls Fld Mtd Pos)
    (ct : ClassTable Cls Fld Mtd Pos) : Prop :=
  ∀ C r f, f ∈ P.fields C → Region.null ∈ ct.F C r f

/-- Characterization of `ClassTable.NullClosed`. -/
theorem nullClosed_iff {Var : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {ct : ClassTable Cls Fld Mtd Pos} :
    ct.NullClosed P ↔ ∀ C r f, f ∈ P.fields C → Region.null ∈ ct.F C r f := by
  rfl

/-- Full well-formedness of a region class table `(F, M)` for operational soundness. -/
def WellFormed {Var : Type*} (P : FJProgram Var Cls Fld Mtd Pos)
    (ct : ClassTable Cls Fld Mtd Pos) : Prop :=
  ct.SubWellFormed P ∧ ct.NullClosed P

/-- Characterization of full class-table well-formedness. -/
theorem wellFormed_iff {Var : Type*} {P : FJProgram Var Cls Fld Mtd Pos}
    {ct : ClassTable Cls Fld Mtd Pos} :
    ct.WellFormed P ↔ ct.SubWellFormed P ∧ ct.NullClosed P := by
  rfl

end ClassTable

/-! ### Figure 2 Region Typing Rules (`fig:typing`, `main.tex:716-769`) -/

/-- Region typing judgment `Γ ⊢_{F, M} e : R` (Figure 2 `fig:typing`, `main.tex:716-767`),
encoding all 10 typing rules of Beringer et al. -/
inductive RegionHasType {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    (ct : ClassTable Cls Fld Mtd Pos) :
    (Var → Set (Region Pos)) → Expr Var Cls Fld Mtd Pos → Set (Region Pos) → Prop
  /-- Rule `[var]`: `Γ, x : R ⊢ x : R`. -/
  | var {Γ x} : RegionHasType ct Γ (.var x) (Γ x)
  /-- Rule `[null]`: `Γ ⊢ null : {Null}`. -/
  | null {Γ} : RegionHasType ct Γ .null {.null}
  /-- Rule `[new]`: `Γ ⊢ new^ℓ C : {CreatedAt(ℓ)}`. -/
  | new {Γ ℓ C} : RegionHasType ct Γ (.new ℓ C) {.createdAt ℓ}
  /-- Rule `[sub]`: subsumption `R ⊆ R'`. -/
  | sub {Γ e R R'} : RegionHasType ct Γ e R → R ⊆ R' → RegionHasType ct Γ e R'
  /-- Rule `[cast]`: `Γ ⊢ e : R ⟹ Γ ⊢ (D) e : R`. -/
  | cast {Γ D e R} : RegionHasType ct Γ e R → RegionHasType ct Γ (.cast D e) R
  /-- Rule `[if]`: refines `x` and `y` to `R ∩ S` in the true branch. -/
  | ifEq {Γ x y e₁ e₂ T₁ T₂} :
      RegionHasType ct
        (updateVar (updateVar Γ x (Γ x ∩ Γ y)) y (Γ x ∩ Γ y)) e₁ T₁ →
      RegionHasType ct Γ e₂ T₂ →
      RegionHasType ct Γ (.ifEq x y e₁ e₂) (T₁ ∪ T₂)
  /-- Rule `[let]`: `Γ ⊢ e₁ : R` and `Γ, x : R ⊢ e₂ : T`. -/
  | letIn {Γ x e₁ e₂ R T} :
      RegionHasType ct Γ e₁ R →
      RegionHasType ct (updateVar Γ x R) e₂ T →
      RegionHasType ct Γ (.letIn x e₁ e₂) T
  /-- Rule `[call]`: joins `M(C, r, m, s̄)` over `r ∈ Γ(x)` and `s̄ ∈ Γ(ȳ)`. -/
  | call {Γ x C m ys} :
      RegionHasType ct Γ (.call x C m ys)
        (⋃ r ∈ Γ x,
          ⋃ ss ∈ { ss : List (Region Pos) | List.Forall₂ (fun s y ↦ s ∈ Γ y) ss ys },
            ct.M C r m ss)
  /-- Rule `[get]`: joins `F(C, r, f)` over `r ∈ Γ(x)`. -/
  | getField {Γ x C f} :
      RegionHasType ct Γ (.getField x C f) (⋃ r ∈ Γ x, ct.F C r f)
  /-- Rule `[set]`: requires `Γ(y) ⊆ F(C, r, f)` for all `r ∈ Γ(x)`. -/
  | setField {Γ x C f y} :
      (∀ r ∈ Γ x, Γ y ⊆ ct.F C r f) →
      RegionHasType ct Γ (.setField x C f y) (Γ y)

/-- Narrowing lemma for Figure 2: if `Γ₁ ⊆ Γ₂` pointwise and `Γ₂ ⊢ e : R`, then `Γ₁ ⊢ e : R`. -/
theorem RegionHasType.mono_env {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    {ct : ClassTable Cls Fld Mtd Pos} {Γ₁ Γ₂ : Var → Set (Region Pos)}
    {e : Expr Var Cls Fld Mtd Pos} {R : Set (Region Pos)}
    (h : RegionHasType ct Γ₂ e R) (hle : ∀ x, Γ₁ x ⊆ Γ₂ x) :
    RegionHasType ct Γ₁ e R := by
  induction h generalizing Γ₁ with
  | var => exact RegionHasType.sub RegionHasType.var (hle _)
  | null => exact RegionHasType.null
  | new => exact RegionHasType.new
  | sub _ hsub ih => exact RegionHasType.sub (ih hle) hsub
  | cast _ ih => exact RegionHasType.cast (ih hle)
  | @ifEq Γ x y e₁ e₂ T₁ T₂ _ _ ih1 ih2 =>
    refine RegionHasType.ifEq (ih1 fun z ↦ ?_) (ih2 hle)
    by_cases hzy : z = y
    · subst hzy
      simpa using Set.inter_subset_inter (hle x) (hle z)
    · simp only [updateVar_ne _ hzy]
      by_cases hzx : z = x
      · subst hzx
        simpa using Set.inter_subset_inter (hle z) (hle y)
      · simp only [updateVar_ne _ hzx]
        exact hle z
  | @letIn Γ x e₁ e₂ R T _ _ ih1 ih2 =>
    refine RegionHasType.letIn (ih1 hle) (ih2 fun z ↦ ?_)
    by_cases hzx : z = x
    · subst hzx
      simp
    · simp only [updateVar_ne _ hzx]
      exact hle z
  | @call Γ x C m ys =>
    refine RegionHasType.sub RegionHasType.call ?_
    intro r' hr'
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr' ⊢
    rcases hr' with ⟨r, hr, ss, hss, hmem⟩
    exact ⟨r, hle x hr, ss, hss.imp (fun _ _ h ↦ hle _ h), hmem⟩
  | @getField Γ x C f =>
    refine RegionHasType.sub RegionHasType.getField ?_
    intro r' hr'
    simp only [Set.mem_iUnion, exists_prop] at hr' ⊢
    rcases hr' with ⟨r, hr, hmem⟩
    exact ⟨r, hle x hr, hmem⟩
  | @setField Γ x C f y hset =>
    refine RegionHasType.sub (RegionHasType.setField ?_) (hle y)
    intro r hr
    exact Set.Subset.trans (hle y) (hset r (hle x hr))

/-- Region environment `[this ↦ {r}, x̄ ↦ {s̄}]` for typing a method body (`main.tex:769`). -/
def methodRegionEnv {Var Pos : Type*} [DecidableEq Var] (thisVar : Var)
    (r : Region Pos) (xs : List Var) (ss : List (Region Pos)) : Var → Set (Region Pos) :=
  updateVar (bindVars (fun _ ↦ ∅) xs (ss.map fun s ↦ {s})) thisVar {r}

@[simp]
lemma methodRegionEnv_this {Var Pos : Type*} [DecidableEq Var] (thisVar : Var)
    (r : Region Pos) (xs : List Var) (ss : List (Region Pos)) :
    methodRegionEnv thisVar r xs ss thisVar = {r} := by
  simp [methodRegionEnv]

lemma methodRegionEnv_ne {Var Pos : Type*} [DecidableEq Var] {thisVar z : Var}
    (hne : z ≠ thisVar) (r : Region Pos) (xs : List Var) (ss : List (Region Pos)) :
    methodRegionEnv thisVar r xs ss z =
      bindVars (fun _ ↦ ∅) xs (ss.map fun s ↦ {s}) z := by
  simp [methodRegionEnv, hne]

/-- An FJ program `P` is well-typed with respect to a region class table `(F, M)`
(`main.tex:769`) if for every `(C, r, m, s̄)` with `mtable(C, m) = (x̄, e)`,
`this : {r}, x̄ : {s̄} ⊢_{F, M} e : M(C, r, m, s̄)` is derivable. -/
def FJProgram.RegionWellTyped {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    (P : FJProgram Var Cls Fld Mtd Pos) (ct : ClassTable Cls Fld Mtd Pos) : Prop :=
  ∀ C r m ss xs e,
    P.mtable C m = some (xs, e) →
    ss.length = xs.length →
    RegionHasType ct (methodRegionEnv P.thisVar r xs ss) e (ct.M C r m ss)

/-- Characterization of `FJProgram.RegionWellTyped`. -/
theorem FJProgram.regionWellTyped_iff {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var]
    {P : FJProgram Var Cls Fld Mtd Pos} {ct : ClassTable Cls Fld Mtd Pos} :
    P.RegionWellTyped ct ↔
      ∀ C r m ss xs e,
        P.mtable C m = some (xs, e) →
        ss.length = xs.length →
        RegionHasType ct (methodRegionEnv P.thisVar r xs ss) e (ct.M C r m ss) := by
  rfl

/-! ### Operational Soundness of the Region Type System (`[BGH:pointer, Theorem 1]`) -/

/-- A runtime value `v` resides in region `r` in heap `H` (`main.tex:703, 769`). -/
def InRegion {Cls Fld Pos : Type*} (H : Heap Cls Fld Pos) (v : Val) (r : Region Pos) : Prop :=
  match v with
  | .null => r = .null
  | .loc l => ∃ o, H l = some o ∧ r = .createdAt o.allocPos

lemma inRegion_null {Cls Fld Pos : Type*} {H : Heap Cls Fld Pos} {r : Region Pos} :
    InRegion H .null r ↔ r = .null := by rfl

lemma inRegion_loc {Cls Fld Pos : Type*} {H : Heap Cls Fld Pos} {l : ℕ} {r : Region Pos} :
    InRegion H (.loc l) r ↔ ∃ o, H l = some o ∧ r = .createdAt o.allocPos := by rfl

lemma inRegion_unique {Cls Fld Pos : Type*} {H : Heap Cls Fld Pos} {v : Val}
    {r₁ r₂ : Region Pos} (h1 : InRegion H v r₁) (h2 : InRegion H v r₂) : r₁ = r₂ := by
  cases v with
  | null => exact h1.trans h2.symm
  | loc l =>
    rcases h1 with ⟨o₁, h1, rfl⟩
    rcases h2 with ⟨o₂, h2, rfl⟩
    rw [h1] at h2
    cases h2
    rfl

lemma inRegion_heapExtends {Cls Fld Pos : Type*} {H₁ H₂ : Heap Cls Fld Pos}
    {v : Val} {r : Region Pos} (hext : HeapExtends H₁ H₂) (h : InRegion H₁ v r) :
    InRegion H₂ v r := by
  cases v with
  | null => exact h
  | loc l =>
    rcases h with ⟨o₁, h₁, rfl⟩
    obtain ⟨o₂, h₂, _, hp2⟩ := heapExtends_iff.mp hext l o₁ h₁
    exact ⟨o₂, h₂, hp2 ▸ rfl⟩

/-- Heap region well-typedness: every allocated object's fields store values residing in a region
permitted by `F`. -/
def HeapRegionWellTyped {Var Cls Fld Mtd Pos : Type*}
    (P : FJProgram Var Cls Fld Mtd Pos) (ct : ClassTable Cls Fld Mtd Pos)
    (H : Heap Cls Fld Pos) : Prop :=
  ∀ l o, H l = some o → ∀ f ∈ P.fields o.cls,
    ∃ r ∈ ct.F o.cls (.createdAt o.allocPos) f, InRegion H (o.fieldVal f) r

lemma heapRegionWellTyped_iff {Var Cls Fld Mtd Pos : Type*}
    {P : FJProgram Var Cls Fld Mtd Pos} {ct : ClassTable Cls Fld Mtd Pos}
    {H : Heap Cls Fld Pos} :
    HeapRegionWellTyped P ct H ↔
      ∀ l o, H l = some o → ∀ f ∈ P.fields o.cls,
        ∃ r ∈ ct.F o.cls (.createdAt o.allocPos) f, InRegion H (o.fieldVal f) r := by rfl

/-- Stack region well-typedness on a set of variables `S`. -/
def StackRegionWellTyped {Var Cls Fld Pos : Type*}
    (H : Heap Cls Fld Pos) (Γ : Var → Set (Region Pos)) (ρ : Stack Var) (S : Set Var) : Prop :=
  ∀ x ∈ S, ∃ r ∈ Γ x, InRegion H (ρ x) r

private lemma exists_list_forall₂ {α β : Type*} {p : α → β → Prop} :
    ∀ (bs : List β), (∀ b ∈ bs, ∃ a, p a b) → ∃ as : List α, List.Forall₂ p as bs
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | b :: bs, h => by
    obtain ⟨a, ha⟩ := h b (List.mem_cons_self ..)
    obtain ⟨as, has⟩ := exists_list_forall₂ bs (fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb'))
    exact ⟨a :: as, List.Forall₂.cons ha has⟩

/-- **Soundness of the Region Type System** (`[BGH:pointer, Theorem 1]`, `main.tex:769`):
in a well-formed, class-well-typed, and region-well-typed FJ program, if `Γ ⊢_{F, M} e : R` and
`⟨H, ρ, e⟩ ⇓ ⟨H', v⟩` from well-typed heap `H` and stack `ρ`, then `H'` remains region-well-typed
and `v` resides in some region `r ∈ R`. Proved unconditionally under standard Lean axioms. -/
theorem region_type_soundness {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld]
    {P : FJProgram Var Cls Fld Mtd Pos} {ft : FJClassTypes Cls Fld Mtd}
    {ct : ClassTable Cls Fld Mtd Pos}
    (hP : P.WellFormed) (hCT : P.ClassWellTyped ft)
    (hctWF : ct.WellFormed P) (hRWT : P.RegionWellTyped ct)
    {H H' : Heap Cls Fld Pos} {ρ : Stack Var} {e : Expr Var Cls Fld Mtd Pos} {v : Val}
    (heval : Eval P H ρ e H' v) :
    ∀ {Δ : Var → Cls} {C : Cls} {Γ : Var → Set (Region Pos)} {R : Set (Region Pos)},
      FJExprHasType P ft Δ e C →
      RegionHasType ct Γ e R →
      HeapClassWellTyped P ft H →
      StackClassWellTyped P H Δ ρ e.freeVars →
      HeapRegionWellTyped P ct H →
      StackRegionWellTyped H Γ ρ e.freeVars →
      HeapRegionWellTyped P ct H' ∧ ∃ r ∈ R, InRegion H' v r := by
  induction heval with
  | @var H ρ x =>
    intro Δ C Γ R _ hreg _ _ hHR hρR
    have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.var x) R' →
        (∃ r ∈ Γ' x, InRegion H (ρ x) r) → ∃ r ∈ R', InRegion H (ρ x) r := by
      intro Γ' R' h
      generalize heq : Expr.var x = e' at h
      induction h with
      | var =>
        cases heq
        exact id
      | sub _ hsub ih =>
        intro hx
        obtain ⟨r, hr, hin⟩ := ih heq hx
        exact ⟨r, hsub hr, hin⟩
      | _ => cases heq
    exact ⟨hHR, haux hreg (hρR x (by simp))⟩
  | @letIn H H₁ H₂ ρ x e₁ e₂ v₁ v₂ he1 he2 ih1 ih2 =>
    intro Δ C Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | @letIn _ _ _ _ C₁ _ hfj1 hfj2 =>
      have hρC1 : StackClassWellTyped P H Δ ρ e₁.freeVars :=
        stackClassWellTyped_iff.mpr fun z hz ↦
          stackClassWellTyped_iff.mp hρC z (by simp [hz])
      obtain ⟨hHC1, hv1C⟩ := fj_class_soundness hP hCT he1 hfj1 hHC hρC1
      have hρC2 : StackClassWellTyped P H₁ (updateVar Δ x C₁) (updateVar ρ x v₁) e₂.freeVars := by
        rw [stackClassWellTyped_iff]
        intro z hz
        by_cases hzx : z = x
        · subst hzx; simpa using hv1C
        · simp only [updateVar_ne _ hzx]
          exact valHasClass_heapExtends he1.heapExtends
            (stackClassWellTyped_iff.mp hρC z (by simp [hz, hzx]))
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.letIn x e₁ e₂) R' →
          StackRegionWellTyped H Γ' ρ (Expr.letIn x e₁ e₂).freeVars →
          HeapRegionWellTyped P ct H₂ ∧ ∃ r ∈ R', InRegion H₂ v₂ r := by
        intro Γ' R' h
        generalize heq : Expr.letIn x e₁ e₂ = e' at h
        induction h with
        | @letIn Γ₀ _ _ _ R₁ _ h1 h2 =>
          cases heq
          intro hρ'
          obtain ⟨hHR1, r₁, hr₁, hin1⟩ :=
            ih1 hfj1 h1 hHC hρC1 hHR (fun z hz ↦ hρ' z (by simp [hz]))
          have hρ'2 : StackRegionWellTyped H₁ (updateVar Γ₀ x R₁)
              (updateVar ρ x v₁) e₂.freeVars := by
            intro z hz
            by_cases hzx : z = x
            · subst hzx
              exact ⟨r₁, by simpa using hr₁, by simpa using hin1⟩
            · simp only [updateVar_ne _ hzx]
              obtain ⟨rz, hrz, hinz⟩ := hρ' z (by simp [hz, hzx])
              exact ⟨rz, hrz, inRegion_heapExtends he1.heapExtends hinz⟩
          exact ih2 hfj2 h2 hHC1 hρC2 hHR1 hρ'2
        | sub _ hsub ih =>
          intro hρ'
          obtain ⟨hHR2, r, hr, hin⟩ := ih heq hρ'
          exact ⟨hHR2, r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg hρR
  | @ifEqTrue H H' ρ x y e₁ e₂ v hxy he1 ih =>
    intro Δ C Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | ifEq hfj1 _ _ _ =>
      have hρC1 : StackClassWellTyped P H Δ ρ e₁.freeVars :=
        stackClassWellTyped_iff.mpr fun z hz ↦
          stackClassWellTyped_iff.mp hρC z (by simp [hz])
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.ifEq x y e₁ e₂) R' →
          StackRegionWellTyped H Γ' ρ (Expr.ifEq x y e₁ e₂).freeVars →
          HeapRegionWellTyped P ct H' ∧ ∃ r ∈ R', InRegion H' v r := by
        intro Γ' R' h
        generalize heq : Expr.ifEq x y e₁ e₂ = e' at h
        induction h with
        | @ifEq Γ₀ _ _ _ _ _ _ h1 _ =>
          cases heq
          intro hρ'
          have hρ'1 : StackRegionWellTyped H
              (updateVar (updateVar Γ₀ x (Γ₀ x ∩ Γ₀ y)) y (Γ₀ x ∩ Γ₀ y)) ρ e₁.freeVars := by
            intro z hz
            obtain ⟨rx, hrx, hinx⟩ := hρ' x (by simp)
            obtain ⟨ry, hry, hiny⟩ := hρ' y (by simp)
            have hrxEq : rx = ry := inRegion_unique hinx (hxy ▸ hiny)
            subst hrxEq
            by_cases hzy : z = y
            · subst hzy
              exact ⟨rx, by simp [hrx, hry], hiny⟩
            · simp only [updateVar_ne _ hzy]
              by_cases hzx : z = x
              · subst hzx
                exact ⟨rx, by simp [hrx, hry], hinx⟩
              · simp only [updateVar_ne _ hzx]
                exact hρ' z (by simp [hz])
          obtain ⟨hHR', r, hr, hin⟩ := ih hfj1 h1 hHC hρC1 hHR hρ'1
          exact ⟨hHR', r, Or.inl hr, hin⟩
        | sub _ hsub ihs =>
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ihs heq hρ'
          exact ⟨hHR', r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg hρR
  | @ifEqFalse H H' ρ x y e₁ e₂ v _ he2 ih =>
    intro Δ C Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | ifEq _ hfj2 _ _ =>
      have hρC2 : StackClassWellTyped P H Δ ρ e₂.freeVars :=
        stackClassWellTyped_iff.mpr fun z hz ↦
          stackClassWellTyped_iff.mp hρC z (by simp [hz])
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.ifEq x y e₁ e₂) R' →
          StackRegionWellTyped H Γ' ρ (Expr.ifEq x y e₁ e₂).freeVars →
          HeapRegionWellTyped P ct H' ∧ ∃ r ∈ R', InRegion H' v r := by
        intro Γ' R' h
        generalize heq : Expr.ifEq x y e₁ e₂ = e' at h
        induction h with
        | ifEq _ h2 =>
          cases heq
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ih hfj2 h2 hHC hρC2 hHR (fun z hz ↦ hρ' z (by simp [hz]))
          exact ⟨hHR', r, Or.inr hr, hin⟩
        | sub _ hsub ihs =>
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ihs heq hρ'
          exact ⟨hHR', r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg hρR
  | null =>
    intro Δ C Γ R _ hreg _ _ hHR _
    have haux : ∀ {Γ' : Var → Set (Region Pos)} {R'},
        RegionHasType ct Γ' .null R' → Region.null ∈ R' := by
      intro Γ' R' h
      generalize heq : (Expr.null : Expr Var Cls Fld Mtd Pos) = e' at h
      induction h with
      | null => exact Set.mem_singleton _
      | sub _ hsub ih => exact hsub (ih heq)
      | _ => cases heq
    exact ⟨hHR, .null, haux hreg, rfl⟩
  | @new H ρ ℓ C l hnone =>
    intro Δ C' Γ R _ hreg _ _ hHR _
    have haux : ∀ {Γ' : Var → Set (Region Pos)} {R'},
        RegionHasType ct Γ' (.new ℓ C) R' → Region.createdAt ℓ ∈ R' := by
      intro Γ' R' h
      generalize heq : Expr.new ℓ C = e' at h
      induction h with
      | new => cases heq; exact Set.mem_singleton _
      | sub _ hsub ih => exact hsub (ih heq)
      | _ => cases heq
    have hext : HeapExtends H (updateHeap H l ⟨C, ℓ, fun _ ↦ .null⟩) :=
      (Eval.new hnone (P := P) (ρ := ρ) (ℓ := ℓ) (C := C)).heapExtends
    refine ⟨?_, .createdAt ℓ, haux hreg, ⟨⟨C, ℓ, fun _ ↦ .null⟩, by simp, rfl⟩⟩
    intro l' o' h' f hf
    by_cases hEq : l' = l
    · subst hEq
      simp only [updateHeap_self, Option.some.injEq] at h'
      subst h'
      exact ⟨.null, hctWF.2 C (.createdAt ℓ) f hf, rfl⟩
    · simp only [updateHeap_ne _ hEq] at h'
      obtain ⟨r, hr, hin⟩ := hHR l' o' h' f hf
      exact ⟨r, hr, inRegion_heapExtends hext hin⟩
  | @castNull H H' ρ D e he ih =>
    intro Δ C Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | cast _ hfje =>
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.cast D e) R' →
          StackRegionWellTyped H Γ' ρ e.freeVars →
          HeapRegionWellTyped P ct H' ∧ ∃ r ∈ R', InRegion H' .null r := by
        intro Γ' R' h
        generalize heq : Expr.cast D e = e' at h
        induction h with
        | cast h1 =>
          cases heq
          intro hρ'
          exact ih hfje h1 hHC (by simpa using hρC) hHR hρ'
        | sub _ hsub ihs =>
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ihs heq hρ'
          exact ⟨hHR', r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg (by simpa using hρR)
  | @castLoc H H' ρ D e l o he _ _ ih =>
    intro Δ C Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | cast _ hfje =>
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.cast D e) R' →
          StackRegionWellTyped H Γ' ρ e.freeVars →
          HeapRegionWellTyped P ct H' ∧ ∃ r ∈ R', InRegion H' (.loc l) r := by
        intro Γ' R' h
        generalize heq : Expr.cast D e = e' at h
        induction h with
        | cast h1 =>
          cases heq
          intro hρ'
          exact ih hfje h1 hHC (by simpa using hρC) hHR hρ'
        | sub _ hsub ihs =>
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ihs heq hρ'
          exact ⟨hHR', r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg (by simpa using hρR)
  | @call H H' ρ x C m ys l o xs body v hρx hl hmt hlen hbody ih =>
    intro Δ C' Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | call hxsub hm hys =>
      have hox : ValHasClass P H (.loc l) (Δ x) :=
        hρx ▸ stackClassWellTyped_iff.mp hρC x (by simp)
      rcases valHasClass_loc.mp hox with ⟨o', hl', ho'sub⟩
      rw [hl] at hl'
      cases hl'
      have hocls : P.Sub o.cls C := P.sub_trans ho'sub hxsub
      obtain ⟨Cbody, htyBody, _⟩ := hCT.method_body_typed o.cls m xs body hmt
      have hnodup := hP.args_nodup o.cls m xs body hmt
      have hptlen := hCT.paramTypes_length o.cls m xs body hmt
      have hptEq : ft.paramTypes o.cls m = ft.paramTypes C m := hCT.paramTypes_sub hocls hm
      have hρCbody : StackClassWellTyped P H
          (updateVar (bindVars (fun _ ↦ P.object) xs (ft.paramTypes o.cls m)) P.thisVar o.cls)
          (updateVar (bindVars (fun _ ↦ .null) xs (ys.map ρ)) P.thisVar (.loc l))
          body.freeVars := by
        rw [stackClassWellTyped_iff]
        intro z hz
        have hzmem := hP.body_closed o.cls m xs body hmt hz
        rcases hzmem with rfl | hzx
        · simp only [updateVar_self]
          exact valHasClass_loc.mpr ⟨o, hl, P.sub_refl _⟩
        · have hne : z ≠ P.thisVar := fun hEq ↦ hnodup.2 (hEq ▸ hzx)
          simp only [updateVar_ne _ hne]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzx
          rw [bindVars_getElem _ xs (ys.map ρ) hnodup.1 (by simp [hlen]) i hi,
            bindVars_getElem _ xs (ft.paramTypes o.cls m) hnodup.1 hptlen i hi,
            List.getElem_map]
          have hysi : P.Sub (Δ ys[i]) ((ft.paramTypes C m)[i]'(by rw [← hptEq]; omega)) := by
            have := List.forall₂_iff_get.mp hys
            exact this.2 i (by omega) (by rw [← hptEq]; omega)
          have hysmem : ys[i] ∈ (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars := by
            simp
          have hsub' : P.Sub (Δ ys[i]) ((ft.paramTypes o.cls m)[i]'(by omega)) := by
            simpa [hptEq] using hysi
          exact valHasClass_mono (stackClassWellTyped_iff.mp hρC ys[i] hysmem) hsub'
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.call x C m ys) R' →
          StackRegionWellTyped H Γ' ρ (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars →
          HeapRegionWellTyped P ct H' ∧ ∃ r ∈ R', InRegion H' v r := by
        intro Γ' R' h
        generalize heq : Expr.call x C m ys = e' at h
        induction h with
        | @call Γ₀ _ _ _ _ =>
          cases heq
          intro hρ'
          obtain ⟨rx, hrx, hinx⟩ := hρ' x (by simp)
          rw [hρx] at hinx
          rcases hinx with ⟨o'', hl'', rfl⟩
          rw [hl] at hl''
          cases hl''
          have hchoose : ∀ y ∈ ys, ∃ s, s ∈ Γ₀ y ∧ InRegion H (ρ y) s :=
            fun y hy ↦ hρ' y (by simp [hy])
          obtain ⟨ss, hss⟩ := exists_list_forall₂ ys hchoose
          have hsslen : ss.length = xs.length := (List.Forall₂.length_eq hss).trans hlen
          have hregBody := hRWT o.cls (.createdAt o.allocPos) m ss xs body hmt hsslen
          have hρRbody : StackRegionWellTyped H
              (methodRegionEnv P.thisVar (.createdAt o.allocPos) xs ss)
              (updateVar (bindVars (fun _ ↦ .null) xs (ys.map ρ)) P.thisVar (.loc l))
              body.freeVars := by
            intro z hz
            have hzmem := hP.body_closed o.cls m xs body hmt hz
            rcases hzmem with rfl | hzx
            · simp only [methodRegionEnv, updateVar_self]
              exact ⟨.createdAt o.allocPos, Set.mem_singleton _, ⟨o, hl, rfl⟩⟩
            · have hne : z ≠ P.thisVar := fun hEq ↦ hnodup.2 (hEq ▸ hzx)
              simp only [methodRegionEnv, updateVar_ne _ hne]
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzx
              rw [bindVars_getElem (fun _ ↦ .null) xs (ys.map ρ) hnodup.1 (by simp [hlen]) i hi,
                bindVars_getElem (fun _ ↦ (∅ : Set (Region Pos))) xs
                  (ss.map fun s ↦ ({s} : Set (Region Pos))) hnodup.1 (by simp [hsslen]) i hi,
                List.getElem_map, List.getElem_map]
              have hpair := (List.forall₂_iff_get.mp hss).2 i (by omega) (by omega)
              exact ⟨ss[i]'(by omega), Set.mem_singleton _, hpair.2⟩
          obtain ⟨hHR', r, hr, hin⟩ := ih htyBody hregBody hHC hρCbody hHR hρRbody
          refine ⟨hHR', r, ?_, hin⟩
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
          exact ⟨.createdAt o.allocPos, hrx, ss, hss.imp (fun _ _ hp ↦ hp.1),
            hctWF.1.method_sub_le _ _ _ hocls hm hr⟩
        | sub _ hsub ihs =>
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ihs heq hρ'
          exact ⟨hHR', r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg hρR
  | @getField H ρ x C f l o hρx hl =>
    intro Δ C' Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | getField hxsub hf =>
      have hox : ValHasClass P H (.loc l) (Δ x) :=
        hρx ▸ stackClassWellTyped_iff.mp hρC x (by simp)
      rcases valHasClass_loc.mp hox with ⟨o', hl', ho'sub⟩
      rw [hl] at hl'
      cases hl'
      have hocls : P.Sub o.cls C := P.sub_trans ho'sub hxsub
      have hfo : f ∈ P.fields o.cls := hP.fields_mono hocls hf
      obtain ⟨rf, hrf, hinf⟩ := hHR l o hl f hfo
      rw [hctWF.1.field_sub_eq _ _ hocls hf] at hrf
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.getField x C f) R' →
          (∃ r ∈ Γ' x, InRegion H (ρ x) r) → ∃ r ∈ R', InRegion H (o.fieldVal f) r := by
        intro Γ' R' h
        generalize heq : Expr.getField x C f = e' at h
        induction h with
        | getField =>
          cases heq
          intro ⟨rx, hrx, hinx⟩
          rw [hρx] at hinx
          rcases hinx with ⟨o'', hl'', rfl⟩
          rw [hl] at hl''
          cases hl''
          refine ⟨rf, ?_, hinf⟩
          simp only [Set.mem_iUnion, exists_prop]
          exact ⟨.createdAt o.allocPos, hrx, hrf⟩
        | sub _ hsub ihs =>
          intro hx
          obtain ⟨r, hr, hin⟩ := ihs heq hx
          exact ⟨r, hsub hr, hin⟩
        | _ => cases heq
      exact ⟨hHR, haux hreg (hρR x (by simp))⟩
  | @setField H ρ x C f y l o hρx hl =>
    intro Δ C' Γ R hfj hreg hHC hρC hHR hρR
    cases hfj with
    | setField hxsub hf _ =>
      have hox : ValHasClass P H (.loc l) (Δ x) :=
        hρx ▸ stackClassWellTyped_iff.mp hρC x (by simp)
      rcases valHasClass_loc.mp hox with ⟨o', hl', ho'sub⟩
      rw [hl] at hl'
      cases hl'
      have hocls : P.Sub o.cls C := P.sub_trans ho'sub hxsub
      have hext : HeapExtends H
          (updateHeap H l ⟨o.cls, o.allocPos, updateVar o.fieldVal f (ρ y)⟩) :=
        (Eval.setField hρx hl (P := P) (C := C) (f := f) (y := y)).heapExtends
      have haux : ∀ {Γ' R'}, RegionHasType ct Γ' (.setField x C f y) R' →
          StackRegionWellTyped H Γ' ρ
            (Expr.setField x C f y : Expr Var Cls Fld Mtd Pos).freeVars →
          HeapRegionWellTyped P ct
            (updateHeap H l ⟨o.cls, o.allocPos, updateVar o.fieldVal f (ρ y)⟩) ∧
            ∃ r ∈ R', InRegion
              (updateHeap H l ⟨o.cls, o.allocPos, updateVar o.fieldVal f (ρ y)⟩) (ρ y) r := by
        intro Γ' R' h
        generalize heq : Expr.setField x C f y = e' at h
        induction h with
        | setField hset =>
          cases heq
          intro hρ'
          obtain ⟨rx, hrx, hinx⟩ := hρ' x (by simp)
          rw [hρx] at hinx
          rcases hinx with ⟨o'', hl'', rfl⟩
          rw [hl] at hl''
          cases hl''
          obtain ⟨ry, hry, hiny⟩ := hρ' y (by simp)
          refine ⟨?_, ry, hry, inRegion_heapExtends hext hiny⟩
          intro l' o' h' f' hf'
          by_cases hEq : l' = l
          · subst hEq
            simp only [updateHeap_self, Option.some.injEq] at h'
            subst h'
            by_cases hff : f' = f
            · subst hff
              simp only [updateVar_self]
              have hmem : ry ∈ ct.F o.cls (.createdAt o.allocPos) f' := by
                rw [hctWF.1.field_sub_eq _ _ hocls hf]
                exact hset (.createdAt o.allocPos) hrx hry
              exact ⟨ry, hmem, inRegion_heapExtends hext hiny⟩
            · simp only [updateVar_ne _ hff]
              obtain ⟨r', hr', hin'⟩ := hHR l' o hl f' hf'
              exact ⟨r', hr', inRegion_heapExtends hext hin'⟩
          · simp only [updateHeap_ne _ hEq] at h'
            obtain ⟨r', hr', hin'⟩ := hHR l' o' h' f' hf'
            exact ⟨r', hr', inRegion_heapExtends hext hin'⟩
        | sub _ hsub ihs =>
          intro hρ'
          obtain ⟨hHR', r, hr, hin⟩ := ihs heq hρ'
          exact ⟨hHR', r, hsub hr, hin⟩
        | _ => cases heq
      exact haux hreg hρR

/-- Method-call specialization of `region_type_soundness` matching the second sentence of
Theorem 3 (`main.tex:823`): if `x : r` and `ȳ : s̄`, and `x^C.m(ȳ)` evaluates to `v`, then `v`
resides in some region in `M(C, r, m, s̄)`. -/
theorem region_type_soundness_call {Var Cls Fld Mtd Pos : Type*} [DecidableEq Var] [DecidableEq Fld]
    {P : FJProgram Var Cls Fld Mtd Pos} {ft : FJClassTypes Cls Fld Mtd}
    {ct : ClassTable Cls Fld Mtd Pos}
    (hP : P.WellFormed) (hCT : P.ClassWellTyped ft)
    (hctWF : ct.WellFormed P) (hRWT : P.RegionWellTyped ct)
    {H H' : Heap Cls Fld Pos} {ρ : Stack Var} {Δ : Var → Cls}
    {x : Var} {C : Cls} {m : Mtd} {ys : List Var}
    {r : Region Pos} {ss : List (Region Pos)} {v : Val}
    (hfj : FJExprHasType P ft Δ (.call x C m ys) (ft.retType C m))
    (hHC : HeapClassWellTyped P ft H)
    (hρC : StackClassWellTyped P H Δ ρ (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars)
    (hHR : HeapRegionWellTyped P ct H)
    (hr : InRegion H (ρ x) r)
    (hss : List.Forall₂ (fun s y ↦ InRegion H (ρ y) s) ss ys)
    (heval : Eval P H ρ (.call x C m ys) H' v) :
    ∃ r' ∈ ct.M C r m ss, InRegion H' v r' := by
  set Γ : Var → Set (Region Pos) := fun z ↦ { s | InRegion H (ρ z) s }
  have hρR : StackRegionWellTyped H Γ ρ
      (Expr.call x C m ys : Expr Var Cls Fld Mtd Pos).freeVars := by
    intro z hz
    simp only [Expr.freeVars_call, Set.mem_insert_iff, Set.mem_ofPred_eq] at hz
    rcases hz with rfl | hzy
    · exact ⟨r, hr, hr⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzy
      have hpair := (List.forall₂_iff_get.mp hss).2 i (by
        have := List.Forall₂.length_eq hss; omega) hi
      exact ⟨ss[i]'(by have := List.Forall₂.length_eq hss; omega), hpair, hpair⟩
  obtain ⟨_, r', hr', hin'⟩ :=
    region_type_soundness hP hCT hctWF hRWT heval hfj RegionHasType.call hHC hρC hHR hρR
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, Γ] at hr'
  rcases hr' with ⟨rx, hrx, ss', hss', hmem⟩
  have hrxEq : rx = r := inRegion_unique hrx hr
  have hssEq : ss' = ss := by
    clear hmem hrxEq hrx hρR hfj hHC hρC hHR hr heval
    induction hss generalizing ss' with
    | nil =>
      cases hss'
      rfl
    | cons hhead _ ih =>
      cases hss' with
      | cons hhead' htail' =>
        rw [inRegion_unique hhead' hhead, ih _ htail']
  subst hrxEq
  subst hssEq
  exact ⟨r', hmem, hin'⟩

end Papers.arxiv_2209_02147

end
