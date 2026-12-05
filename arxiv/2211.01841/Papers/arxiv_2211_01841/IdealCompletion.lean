module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérémie Koenig, "Grounding Game Semantics
   in Categorical Algebra", arXiv:2211.01841, https://arxiv.org/abs/2211.01841, DOI:
   https://doi.org/10.4204/EPTCS.372.26. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Ideal
public import Mathlib.Order.Category.PartOrd
public import Papers.arxiv_2211_01841.Signatures
public import Papers.arxiv_2211_01841.PointedDCPO

/-!
# Ideal Completion, the Four-Adjunction Square, and Partial Terms

This module formalizes the first half of Section 3.5 (`main.tex:1291-1401`) of Jérémie Koenig,
*"Grounding Game Semantics in Categorical Algebra"* (`arXiv:2211.01841`):

## Main definitions

* `Papers.arxiv_2211_01841.DCPOObj`, `Papers.arxiv_2211_01841.PointedPartOrd`,
  `Papers.arxiv_2211_01841.StrictOrderHom`: the categories $\mathbf{DCPO}$ and
  $\mathbf{Pos}_\bot$ completing the square with Mathlib's `PartOrd` ($\mathbf{Pos}$) and
  `PointedDCPO` ($\mathbf{DCPO}_{\bot!}$).
* `Papers.arxiv_2211_01841.IdealCompletion`: ideal completion $\mathcal{I} A$ backed by
  Mathlib's `Order.Ideal`, carrying `IsDCPO` for any partial order and `CompletePartialOrder`
  for any pointed partial order (`main.tex:1291-1304`).
* `Papers.arxiv_2211_01841.OrderedSigObj`, `Papers.arxiv_2211_01841.PartialTerm`:
  partial orders on $E X$ and on partial terms $E^* X$ (Definition "Ordering terms",
  `main.tex:1342-1384`).
* `Papers.arxiv_2211_01841.PartialTerm.boundedSup`: binary join $t_1 \sqcup t_2$ of two
  compatible partial terms $t_1, t_2 \sqsubseteq t$ in $E^*(X_\bot)$ (`main.tex:1390-1397`).

## Main results

* `Papers.arxiv_2211_01841.idealCompletionDCPOAdj`: $\mathcal{I} \dashv U : \mathbf{DCPO} \to
  \mathbf{Pos}$ (`main.tex:1305-1327`).
* `Papers.arxiv_2211_01841.idealCompletionPointedAdj`: $\mathcal{I} \dashv U :
  \mathbf{DCPO}_{\bot!} \to \mathbf{Pos}_\bot$ (`main.tex:1305-1327`).
* `Papers.arxiv_2211_01841.liftDCPOAdj`: $(-)_\bot \dashv U : \mathbf{DCPO}_{\bot!} \to
  \mathbf{DCPO}$ (`main.tex:1305-1327`).
* `Papers.arxiv_2211_01841.liftPartOrdAdj`: $(-)_\bot \dashv U : \mathbf{Pos}_\bot \to
  \mathbf{Pos}$ (`main.tex:1305-1327`).
* `Papers.arxiv_2211_01841.PartialTerm.isLUB_pair_boundedSup`: $t_1 \sqcup t_2$ is the least
  upper bound of $\{t_1, t_2\}$ whenever $t_1, t_2 \sqsubseteq t$ (`main.tex:1390-1397`).
-/

public section

universe u

open CategoryTheory

namespace Papers.arxiv_2211_01841

/-! ### Categories $\mathbf{DCPO}$ and $\mathbf{Pos}_\bot$ -/

/-- Identity Scott-continuous function. -/
@[expose]
def ScottHom.id {α : Type u} [PartialOrder α] : ScottHom α α where
  toFun a := a
  scottContinuous' := fun _ _ _ _ ha ↦ by simpa using ha

/-- Composition of Scott-continuous functions. -/
@[expose]
def ScottHom.comp {α β γ : Type u} [PartialOrder α] [PartialOrder β] [PartialOrder γ]
    (g : ScottHom β γ) (f : ScottHom α β) : ScottHom α γ where
  toFun a := g (f a)
  scottContinuous' := f.scottContinuous'.comp g.scottContinuous'

/-- Underlying `ScottHom` of a strict Scott-continuous function. -/
@[expose]
def StrictScottHom.toScottHom {α β : Type u} [CompletePartialOrder α] [CompletePartialOrder β]
    (f : StrictScottHom α β) : ScottHom α β where
  toFun := f
  scottContinuous' := f.scottContinuous'

/-- Bundled object of the category $\mathbf{DCPO}$ of directed-complete partial orders and
Scott-continuous functions (`main.tex:1307`). -/
structure DCPOObj : Type (u + 1) where
  /-- Underlying dcpo carrier. -/
  carrier : Type u
  /-- Partial order on the carrier. -/
  [partialOrder : PartialOrder carrier]
  /-- Directed-completeness of the carrier. -/
  [isDCPO : IsDCPO carrier]

namespace DCPOObj

instance (A : DCPOObj.{u}) : PartialOrder A.carrier :=
  A.partialOrder

instance (A : DCPOObj.{u}) : IsDCPO A.carrier :=
  A.isDCPO

instance : CoeSort DCPOObj.{u} (Type u) :=
  ⟨DCPOObj.carrier⟩

/-- Construct a `DCPOObj` from a type carrying `PartialOrder` and `IsDCPO`. -/
abbrev of (α : Type u) [PartialOrder α] [IsDCPO α] : DCPOObj.{u} :=
  ⟨α⟩

instance : Category DCPOObj.{u} where
  Hom A B := ScottHom A B
  id _ := ScottHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance {A B : DCPOObj.{u}} : FunLike (A ⟶ B) A B :=
  inferInstanceAs (FunLike (ScottHom A B) A B)

@[ext]
lemma hom_ext {A B : DCPOObj.{u}} {f g : A ⟶ B} (h : ∀ a, f a = g a) : f = g :=
  ScottHom.ext (funext h)

lemma hom_monotone {A B : DCPOObj.{u}} (f : A ⟶ B) : Monotone f :=
  ScottHom.monotone f

@[simp]
lemma id_apply {A : DCPOObj.{u}} (a : A) : (𝟙 A : A ⟶ A) a = a :=
  rfl

@[simp]
lemma comp_apply {A B C : DCPOObj.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) :=
  rfl

end DCPOObj

/-- Strict monotone map between pointed partial orders (`f ⊥ = ⊥`). -/
@[ext]
structure StrictOrderHom (α β : Type u) [PartialOrder α] [OrderBot α]
    [PartialOrder β] [OrderBot β] : Type u where
  /-- Underlying monotone function. -/
  toOrderHom : α →o β
  /-- Preservation of the bottom element. -/
  map_bot' : toOrderHom ⊥ = ⊥

namespace StrictOrderHom

variable {α β γ : Type u} [PartialOrder α] [OrderBot α]
  [PartialOrder β] [OrderBot β] [PartialOrder γ] [OrderBot γ]

instance : FunLike (StrictOrderHom α β) α β where
  coe f := f.toOrderHom
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact OrderHom.ext _ _ h

lemma monotone (f : StrictOrderHom α β) : Monotone f :=
  f.toOrderHom.monotone'

@[simp]
lemma map_bot (f : StrictOrderHom α β) : f ⊥ = ⊥ :=
  f.map_bot'

/-- Identity strict monotone map. -/
@[expose]
def id : StrictOrderHom α α where
  toOrderHom := OrderHom.id
  map_bot' := rfl

/-- Composition of strict monotone maps. -/
@[expose]
def comp (g : StrictOrderHom β γ) (f : StrictOrderHom α β) : StrictOrderHom α γ where
  toOrderHom := g.toOrderHom.comp f.toOrderHom
  map_bot' := by
    change g (f ⊥) = ⊥
    rw [f.map_bot, g.map_bot]

end StrictOrderHom

/-- Bundled object of the category $\mathbf{Pos}_\bot$ of pointed partial orders and strict
monotone maps (`main.tex:1323`). -/
structure PointedPartOrd : Type (u + 1) where
  /-- Underlying pointed poset carrier. -/
  carrier : Type u
  /-- Partial order on the carrier. -/
  [partialOrder : PartialOrder carrier]
  /-- Bottom element on the carrier. -/
  [orderBot : OrderBot carrier]

namespace PointedPartOrd

instance (A : PointedPartOrd.{u}) : PartialOrder A.carrier :=
  A.partialOrder

instance (A : PointedPartOrd.{u}) : OrderBot A.carrier :=
  A.orderBot

instance : CoeSort PointedPartOrd.{u} (Type u) :=
  ⟨PointedPartOrd.carrier⟩

/-- Construct a `PointedPartOrd` from a pointed partial order. -/
abbrev of (α : Type u) [PartialOrder α] [OrderBot α] : PointedPartOrd.{u} :=
  ⟨α⟩

instance : Category PointedPartOrd.{u} where
  Hom A B := StrictOrderHom A B
  id _ := StrictOrderHom.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance {A B : PointedPartOrd.{u}} : FunLike (A ⟶ B) A B :=
  inferInstanceAs (FunLike (StrictOrderHom A B) A B)

@[ext]
lemma hom_ext {A B : PointedPartOrd.{u}} {f g : A ⟶ B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

lemma hom_monotone {A B : PointedPartOrd.{u}} (f : A ⟶ B) : Monotone f :=
  StrictOrderHom.monotone f

lemma hom_map_bot {A B : PointedPartOrd.{u}} (f : A ⟶ B) : f ⊥ = ⊥ :=
  StrictOrderHom.map_bot f

@[simp]
lemma id_apply {A : PointedPartOrd.{u}} (a : A) : (𝟙 A : A ⟶ A) a = a :=
  rfl

@[simp]
lemma comp_apply {A B C : PointedPartOrd.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) :=
  rfl

end PointedPartOrd

/-! ### Ideal Completion $\mathcal{I} A$ Backed by `Order.Ideal` -/

/-- Wrapper around Mathlib's `Order.Ideal P` providing `IsDCPO` (for any partial order `P`) and
`CompletePartialOrder` (for any pointed partial order `P`) without orphan instances
(`main.tex:1291-1304`). -/
@[ext]
structure IdealCompletion (P : Type u) [PartialOrder P] : Type u where
  /-- Underlying order ideal in `Order.Ideal P`. -/
  toIdeal : Order.Ideal P

namespace IdealCompletion

section

variable {P : Type u} [PartialOrder P]

instance : SetLike (IdealCompletion P) P where
  coe I := (I.toIdeal : Set P)
  coe_injective _ _ h := IdealCompletion.ext (Order.Ideal.ext h)

instance : PartialOrder (IdealCompletion P) :=
  PartialOrder.lift IdealCompletion.toIdeal fun _ _ h ↦ IdealCompletion.ext h

lemma le_iff {I J : IdealCompletion P} : I ≤ J ↔ ∀ p, p ∈ I → p ∈ J :=
  Iff.rfl

end

/-- Canonical order isomorphism between `IdealCompletion P` and Mathlib's `Order.Ideal P`. -/
@[expose]
def equivOrderIdeal (P : Type u) [PartialOrder P] : IdealCompletion P ≃o Order.Ideal P where
  toFun := IdealCompletion.toIdeal
  invFun := IdealCompletion.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable {P : Type u} [PartialOrder P]

/-- Principal ideal ${\downarrow} p \in \mathcal{I} P$ (`main.tex:1328`). -/
@[expose]
def principal (p : P) : IdealCompletion P :=
  ⟨Order.Ideal.principal p⟩

@[simp]
lemma mem_principal_iff {p q : P} : q ∈ principal p ↔ q ≤ p :=
  Iff.rfl

@[simp]
lemma principal_le_iff {p : P} {I : IdealCompletion P} : principal p ≤ I ↔ p ∈ I :=
  Order.Ideal.principal_le_iff

lemma principal_mono : Monotone (principal (P := P)) :=
  fun _ _ h _ hq ↦ hq.trans h

/-- Union of a nonempty directed family of ideals is an ideal (`main.tex:1299`). -/
@[expose]
def directedUnion {D : Set (IdealCompletion P)} (hne : D.Nonempty)
    (hD : DirectedOn (· ≤ ·) D) : IdealCompletion P where
  toIdeal :=
    { carrier := ⋃ I ∈ D, (I.toIdeal : Set P)
      lower' := fun _ _ hle hy ↦ by
        rcases Set.mem_iUnion₂.mp hy with ⟨I, hID, hyI⟩
        exact Set.mem_iUnion₂.mpr ⟨I, hID, I.toIdeal.lower hle hyI⟩
      nonempty' := by
        obtain ⟨I, hID⟩ := hne
        obtain ⟨p, hpI⟩ := I.toIdeal.nonempty
        exact ⟨p, Set.mem_iUnion₂.mpr ⟨I, hID, hpI⟩⟩
      directed' := fun p hp q hq ↦ by
        rcases Set.mem_iUnion₂.mp hp with ⟨I₁, hI₁D, hpI⟩
        rcases Set.mem_iUnion₂.mp hq with ⟨I₂, hI₂D, hqI⟩
        obtain ⟨I, hID, h₁, h₂⟩ := hD I₁ hI₁D I₂ hI₂D
        obtain ⟨r, hrI, hpr, hqr⟩ := I.toIdeal.directed p (h₁ hpI) q (h₂ hqI)
        exact ⟨r, Set.mem_iUnion₂.mpr ⟨I, hID, hrI⟩, hpr, hqr⟩ }

lemma mem_directedUnion_iff {D : Set (IdealCompletion P)} (hne : D.Nonempty)
    (hD : DirectedOn (· ≤ ·) D) (p : P) :
    p ∈ directedUnion hne hD ↔ ∃ I ∈ D, p ∈ I := by
  change p ∈ ⋃ I ∈ D, (I.toIdeal : Set P) ↔ _
  simp only [Set.mem_iUnion, exists_prop]
  rfl

theorem isLUB_directedUnion {D : Set (IdealCompletion P)} (hne : D.Nonempty)
    (hD : DirectedOn (· ≤ ·) D) : IsLUB D (directedUnion hne hD) := by
  refine ⟨?_, ?_⟩
  · intro I hID p hp
    exact (mem_directedUnion_iff hne hD p).mpr ⟨I, hID, hp⟩
  · intro J hJ p hp
    obtain ⟨I, hID, hpI⟩ := (mem_directedUnion_iff hne hD p).mp hp
    exact hJ hID hpI

/-- $\mathcal{I} P$ is a dcpo for every partial order $P$ (`main.tex:1299`). -/
instance : IsDCPO (IdealCompletion P) where
  exists_lub_of_directed _ hne hD := ⟨directedUnion hne hD, isLUB_directedUnion hne hD⟩

/-- Every ideal is the directed supremum of the principal ideals of its elements. -/
theorem isLUB_principals (I : IdealCompletion P) :
    IsLUB (principal '' (I.toIdeal : Set P)) I := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact principal_le_iff.mpr hp
  · intro J hJ p hp
    exact hJ ⟨p, hp, rfl⟩ (le_refl p)

lemma directedOn_principals (I : IdealCompletion P) :
    DirectedOn (· ≤ ·) (principal '' (I.toIdeal : Set P)) := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
  obtain ⟨r, hr, hpr, hqr⟩ := I.toIdeal.directed p hp q hq
  exact ⟨principal r, ⟨r, hr, rfl⟩, principal_mono hpr, principal_mono hqr⟩

/-! #### Pointed DCPO Structure on $\mathcal{I} P$ (`main.tex:1300-1301`) -/

section Pointed

variable [OrderBot P]

instance : OrderBot (IdealCompletion P) where
  bot := principal ⊥
  bot_le I _ hp := by
    have hbot : _ = (⊥ : P) := le_bot_iff.mp hp
    rw [hbot]
    obtain ⟨p, hpI⟩ := I.toIdeal.nonempty
    exact I.toIdeal.lower bot_le hpI

@[simp]
lemma bot_eq : (⊥ : IdealCompletion P) = principal (⊥ : P) :=
  rfl

lemma bot_mem (I : IdealCompletion P) : (⊥ : P) ∈ I :=
  principal_le_iff.mp bot_le

noncomputable instance : SupSet (IdealCompletion P) where
  sSup D := by
    classical
    exact if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then directedUnion h.1 h.2 else ⊥

theorem mem_sSup_iff {D : Set (IdealCompletion P)} (hne : D.Nonempty)
    (hD : DirectedOn (· ≤ ·) D) (p : P) :
    p ∈ sSup D ↔ ∃ I ∈ D, p ∈ I := by
  classical
  change p ∈ (if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then directedUnion h.1 h.2 else ⊥) ↔ _
  rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hD⟩)]
  exact mem_directedUnion_iff hne hD p

noncomputable instance : CompletePartialOrder (IdealCompletion P) where
  lubOfDirected D hD := by
    by_cases hne : D.Nonempty
    · classical
      change IsLUB D (if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then directedUnion h.1 h.2 else ⊥)
      rw [dite_eq_left_of_eq_true (eq_true ⟨hne, hD⟩)]
      exact isLUB_directedUnion hne hD
    · have hDe : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hDe
      classical
      change IsLUB ∅ (if h : (∅ : Set (IdealCompletion P)).Nonempty ∧ _ then _ else ⊥)
      rw [dite_eq_right_of_eq_false (eq_false fun h ↦ hne h.1)]
      exact isLUB_empty_iff.mpr isBot_bot

end Pointed

/-! #### Universal Extension of Monotone Maps to $\mathcal{I} P$ -/

/-- Universal Scott-continuous extension $\mathcal{I} P \to B$ of a monotone map $f : P \to B$
into any dcpo $B$ (`main.tex:1331-1336`). -/
@[expose]
noncomputable def extend {B : Type u} [PartialOrder B] [IsDCPO B] (f : P →o B) :
    ScottHom (IdealCompletion P) B where
  toFun I := Classical.choose (IsDCPO.exists_lub_of_directed (f '' (I.toIdeal : Set P))
    (I.toIdeal.nonempty.image f) (I.toIdeal.directed.mono_comp f.monotone'))
  scottContinuous' := by
    intro D hneD hD J hJ
    have hJeq : J = directedUnion hneD hD := hJ.unique (isLUB_directedUnion hneD hD)
    subst hJeq
    have hLub : ∀ I : IdealCompletion P, IsLUB (f '' (I.toIdeal : Set P))
        (Classical.choose (IsDCPO.exists_lub_of_directed (f '' (I.toIdeal : Set P))
          (I.toIdeal.nonempty.image f) (I.toIdeal.directed.mono_comp f.monotone'))) :=
      fun I ↦ Classical.choose_spec _
    refine ⟨?_, ?_⟩
    · rintro _ ⟨I, hID, rfl⟩
      apply (hLub I).2
      rintro _ ⟨p, hpI, rfl⟩
      exact (hLub (directedUnion hneD hD)).1
        ⟨p, (mem_directedUnion_iff hneD hD p).mpr ⟨I, hID, hpI⟩, rfl⟩
    · intro b hb
      apply (hLub (directedUnion hneD hD)).2
      rintro _ ⟨p, hpU, rfl⟩
      obtain ⟨I, hID, hpI⟩ := (mem_directedUnion_iff hneD hD p).mp hpU
      exact ((hLub I).1 ⟨p, hpI, rfl⟩).trans (hb ⟨I, hID, rfl⟩)

@[simp]
theorem extend_principal {B : Type u} [PartialOrder B] [IsDCPO B] (f : P →o B) (p : P) :
    extend f (principal p) = f p := by
  have hLub : IsLUB (f '' ((principal p).toIdeal : Set P)) (extend f (principal p)) :=
    Classical.choose_spec _
  have hFp : IsLUB (f '' ((principal p).toIdeal : Set P)) (f p) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact f.monotone' hq
    · intro b hb
      exact hb ⟨p, le_refl p, rfl⟩
  exact hLub.unique hFp

theorem extend_unique {B : Type u} [PartialOrder B] [IsDCPO B] (f : P →o B)
    (g : ScottHom (IdealCompletion P) B) (h : ∀ p, g (principal p) = f p) :
    g = extend f := by
  apply ScottHom.ext
  funext I
  have hglub : IsLUB (g '' (principal '' (I.toIdeal : Set P))) (g I) :=
    g.scottContinuous' (I.toIdeal.nonempty.image _) (directedOn_principals I) (isLUB_principals I)
  have hflub : IsLUB (f '' (I.toIdeal : Set P)) (extend f I) := Classical.choose_spec _
  have hset : g '' (principal '' (I.toIdeal : Set P)) = f '' (I.toIdeal : Set P) := by
    ext b
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, (h p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨principal p, ⟨p, hp, rfl⟩, h p⟩
  rw [hset] at hglub
  exact hglub.unique hflub

/-- Functorial map $\mathcal{I} f : \mathcal{I} P \to \mathcal{I} Q$ induced by a monotone map
$f : P \to Q$. -/
@[expose]
noncomputable def map {Q : Type u} [PartialOrder Q] (f : P →o Q) :
    ScottHom (IdealCompletion P) (IdealCompletion Q) :=
  extend ⟨fun p ↦ principal (f p), fun _ _ h ↦ principal_mono (f.monotone' h)⟩

lemma map_principal {Q : Type u} [PartialOrder Q] (f : P →o Q) (p : P) :
    map f (principal p) = principal (f p) :=
  extend_principal _ p

/-- Universal strict Scott-continuous extension $\mathcal{I} P \to B$ of a strict monotone map
$f : P \to B$ (`main.tex:1331-1336`). -/
@[expose]
noncomputable def strictExtend [OrderBot P] {B : Type u} [CompletePartialOrder B]
    (f : StrictOrderHom P B) : StrictScottHom (IdealCompletion P) B where
  toFun := extend f.toOrderHom
  map_bot' := by
    change extend f.toOrderHom (principal ⊥) = ⊥
    rw [extend_principal]
    exact f.map_bot
  scottContinuous' := (extend f.toOrderHom).scottContinuous'

@[simp]
theorem strictExtend_principal [OrderBot P] {B : Type u} [CompletePartialOrder B]
    (f : StrictOrderHom P B) (p : P) :
    strictExtend f (principal p) = f p :=
  extend_principal f.toOrderHom p

/-- Functorial map $\mathcal{I} f : \mathcal{I} P \to \mathcal{I} Q$ in $\mathbf{DCPO}_{\bot!}$
for a strict monotone map $f : P \to Q$. -/
@[expose]
noncomputable def strictMap [OrderBot P] {Q : Type u} [PartialOrder Q] [OrderBot Q]
    (f : StrictOrderHom P Q) : StrictScottHom (IdealCompletion P) (IdealCompletion Q) :=
  strictExtend
    { toOrderHom := ⟨fun p ↦ principal (f p), fun _ _ h ↦ principal_mono (f.monotone h)⟩
      map_bot' := by change principal (f ⊥) = principal ⊥; rw [f.map_bot] }

@[simp]
lemma strictMap_principal [OrderBot P] {Q : Type u} [PartialOrder Q] [OrderBot Q]
    (f : StrictOrderHom P Q) (p : P) :
    strictMap f (principal p) = principal (f p) :=
  strictExtend_principal _ p

end IdealCompletion

/-! ### The Four-Adjunction Square (`main.tex:1305-1327`) -/

/-- The ideal-completion functor $\mathcal{I} : \mathbf{Pos} \to \mathbf{DCPO}$. -/
@[expose]
noncomputable def idealCompletionDCPOFunctor : PartOrd.{u} ⥤ DCPOObj.{u} where
  obj P := DCPOObj.of (IdealCompletion P)
  map f := IdealCompletion.map f.hom
  map_id P := by
    symm
    exact IdealCompletion.extend_unique _ ScottHom.id fun _ ↦ rfl
  map_comp f g := by
    symm
    apply IdealCompletion.extend_unique
    intro p
    change IdealCompletion.map g.hom (IdealCompletion.map f.hom (IdealCompletion.principal p)) = _
    rw [IdealCompletion.map_principal, IdealCompletion.map_principal]
    rfl

/-- Forgetful functor $U : \mathbf{DCPO} \to \mathbf{Pos}$. -/
@[expose]
def forgetDCPOToPartOrd : DCPOObj.{u} ⥤ PartOrd.{u} where
  obj A := PartOrd.of A
  map f := PartOrd.ofHom ⟨f, DCPOObj.hom_monotone f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Adjunction $\mathcal{I} \dashv U : \mathbf{DCPO} \to \mathbf{Pos}$ (`main.tex:1305-1314`). -/
@[expose]
noncomputable def idealCompletionDCPOAdj :
    idealCompletionDCPOFunctor.{u} ⊣ forgetDCPOToPartOrd.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P B ↦
        { toFun := fun g ↦ PartOrd.ofHom
            ⟨fun p ↦ g (IdealCompletion.principal p),
              fun _ _ h ↦ DCPOObj.hom_monotone g (IdealCompletion.principal_mono h)⟩
          invFun := fun f ↦ IdealCompletion.extend (B := B) ⟨fun p ↦ f p, f.hom.monotone'⟩
          left_inv := fun g ↦ (IdealCompletion.extend_unique _ g fun _ ↦ rfl).symm
          right_inv := fun f ↦ by
            ext p
            exact IdealCompletion.extend_principal (B := B) ⟨fun q ↦ f q, f.hom.monotone'⟩ p }
      homEquiv_naturality_left_symm := fun {P Q B} f g ↦ by
        symm
        apply IdealCompletion.extend_unique
        intro p
        change IdealCompletion.extend (B := B) ⟨fun q ↦ g q, g.hom.monotone'⟩
            (IdealCompletion.map f.hom (IdealCompletion.principal p)) = _
        rw [IdealCompletion.map_principal, IdealCompletion.extend_principal]
        rfl
      homEquiv_naturality_right := fun _ _ ↦ by
        ext p
        rfl }

/-- The ideal-completion functor $\mathcal{I} : \mathbf{Pos}_\bot \to \mathbf{DCPO}_{\bot!}$. -/
@[expose]
noncomputable def idealCompletionPointedFunctor : PointedPartOrd.{u} ⥤ PointedDCPO.{u} where
  obj P := PointedDCPO.of (IdealCompletion P)
  map f := IdealCompletion.strictMap f
  map_id P := by
    apply StrictScottHom.ext
    exact congrArg (fun φ : ScottHom (IdealCompletion P) (IdealCompletion P) ↦ (φ : _ → _))
      (IdealCompletion.extend_unique _ ScottHom.id fun _ ↦ rfl).symm
  map_comp {P Q R} f g := by
    apply StrictScottHom.ext
    have hcomp : ((IdealCompletion.strictMap g).toScottHom.comp
        (IdealCompletion.strictMap f).toScottHom) =
        IdealCompletion.extend
          ⟨fun p ↦ IdealCompletion.principal (g (f p)),
            fun _ _ hle ↦ IdealCompletion.principal_mono
              (PointedPartOrd.hom_monotone g (PointedPartOrd.hom_monotone f hle))⟩ :=
      IdealCompletion.extend_unique _ _ fun p ↦ by
        change IdealCompletion.strictMap g
            (IdealCompletion.strictMap f (IdealCompletion.principal p)) = _
        rw [IdealCompletion.strictMap_principal, IdealCompletion.strictMap_principal]
        rfl
    exact congrArg (fun φ : ScottHom (IdealCompletion P) (IdealCompletion R) ↦ (φ : _ → _))
      hcomp.symm

/-- Forgetful functor $U : \mathbf{DCPO}_{\bot!} \to \mathbf{Pos}_\bot$. -/
@[expose]
def forgetPointedDCPOToPointedPartOrd : PointedDCPO.{u} ⥤ PointedPartOrd.{u} where
  obj A := PointedPartOrd.of A
  map f := ⟨⟨f, PointedDCPO.hom_monotone f⟩, PointedDCPO.hom_map_bot f⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Adjunction $\mathcal{I} \dashv U : \mathbf{DCPO}_{\bot!} \to \mathbf{Pos}_\bot$
(`main.tex:1318-1326`). -/
@[expose]
noncomputable def idealCompletionPointedAdj :
    idealCompletionPointedFunctor.{u} ⊣ forgetPointedDCPOToPointedPartOrd.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P B ↦
        { toFun := fun g ↦
            { toOrderHom := ⟨fun p ↦ g (IdealCompletion.principal p),
                fun _ _ h ↦ PointedDCPO.hom_monotone g (IdealCompletion.principal_mono h)⟩
              map_bot' := PointedDCPO.hom_map_bot g }
          invFun := fun f ↦ IdealCompletion.strictExtend (B := B)
            { toOrderHom := ⟨fun p ↦ f p, PointedPartOrd.hom_monotone f⟩
              map_bot' := PointedPartOrd.hom_map_bot f }
          left_inv := fun g ↦ by
            apply StrictScottHom.ext
            exact congrArg (fun φ : ScottHom (IdealCompletion P) B ↦ (φ : _ → _))
              (IdealCompletion.extend_unique _ (StrictScottHom.toScottHom g) fun _ ↦ rfl).symm
          right_inv := fun f ↦ by
            ext p
            exact IdealCompletion.strictExtend_principal (B := B)
              { toOrderHom := ⟨fun q ↦ f q, PointedPartOrd.hom_monotone f⟩
                map_bot' := PointedPartOrd.hom_map_bot f } p }
      homEquiv_naturality_left_symm := fun {P Q B} f g ↦ by
        apply StrictScottHom.ext
        let g' : StrictOrderHom Q B :=
          { toOrderHom := ⟨fun q ↦ g q, PointedPartOrd.hom_monotone g⟩
            map_bot' := PointedPartOrd.hom_map_bot g }
        have hcomp : ((IdealCompletion.strictExtend g').toScottHom.comp
            (IdealCompletion.strictMap f).toScottHom) =
            IdealCompletion.extend (B := B)
              ⟨fun p ↦ g' (f p),
                fun _ _ hle ↦ g'.monotone (PointedPartOrd.hom_monotone f hle)⟩ :=
          IdealCompletion.extend_unique (B := B) _ _ fun p ↦ by
            change IdealCompletion.strictExtend g'
                (IdealCompletion.strictMap f (IdealCompletion.principal p)) = _
            rw [IdealCompletion.strictMap_principal, IdealCompletion.strictExtend_principal]
            rfl
        exact congrArg (fun φ : ScottHom (IdealCompletion P) B ↦ (φ : _ → _)) hcomp.symm
      homEquiv_naturality_right := fun _ _ ↦ by
        ext p
        rfl }

/-- Lifting functor $(-)_\bot : \mathbf{DCPO} \to \mathbf{DCPO}_{\bot!}$ (`main.tex:1307-1319`). -/
@[expose]
noncomputable def liftDCPOFunctor : DCPOObj.{u} ⥤ PointedDCPO.{u} where
  obj A := PointedDCPO.of (Lifted A)
  map f := Lifted.map f
  map_id _ := StrictScottHom.ext (funext fun x ↦ by cases x <;> rfl)
  map_comp _ _ := StrictScottHom.ext (funext fun x ↦ by cases x <;> rfl)

/-- Forgetful functor $U : \mathbf{DCPO}_{\bot!} \to \mathbf{DCPO}$ (`main.tex:1318-1320`). -/
@[expose]
def forgetPointedDCPOToDCPO : PointedDCPO.{u} ⥤ DCPOObj.{u} where
  obj A := DCPOObj.of A
  map f := StrictScottHom.toScottHom f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Adjunction $(-)_\bot \dashv U : \mathbf{DCPO}_{\bot!} \to \mathbf{DCPO}$
(`main.tex:1307-1320`). -/
@[expose]
noncomputable def liftDCPOAdj : liftDCPOFunctor.{u} ⊣ forgetPointedDCPOToDCPO.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun A B ↦
        { toFun := fun g ↦
            { toFun := fun a ↦ g (Lifted.up a)
              scottContinuous' := by
                intro D hne hD a ha
                have hup : IsLUB (Lifted.up '' D) (Lifted.up a) := by
                  refine ⟨?_, ?_⟩
                  · rintro _ ⟨x, hx, rfl⟩
                    exact Lifted.Le.up (ha.1 hx)
                  · intro y hy
                    obtain ⟨x₀, hx₀⟩ := hne
                    have hle₀ := hy ⟨x₀, hx₀, rfl⟩
                    cases hle₀ with
                    | up _ =>
                      refine Lifted.Le.up (ha.2 fun x hx ↦ ?_)
                      have hle := hy ⟨x, hx, rfl⟩
                      cases hle; assumption
                have hdir : DirectedOn (· ≤ ·) (Lifted.up '' D) :=
                  hD.mono_comp fun _ _ h ↦ Lifted.Le.up h
                have hglub := PointedDCPO.hom_scottContinuous g (hne.image _) hdir hup
                have hset : g '' (Lifted.up '' D) = (fun x ↦ g (Lifted.up x)) '' D := by
                  ext b
                  constructor
                  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
                  · rintro ⟨x, hx, rfl⟩; exact ⟨Lifted.up x, ⟨x, hx, rfl⟩, rfl⟩
                rwa [hset] at hglub }
          invFun := fun f ↦ Lifted.extend f
          left_inv := fun g ↦ StrictScottHom.ext (funext fun x ↦ by
            cases x with
            | bot => exact (PointedDCPO.hom_map_bot g).symm
            | up _ => rfl)
          right_inv := fun _ ↦ ScottHom.ext rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        StrictScottHom.ext (funext fun x ↦ by cases x <;> rfl)
      homEquiv_naturality_right := fun _ _ ↦ ScottHom.ext rfl }

/-- Lifting functor $(-)_\bot : \mathbf{Pos} \to \mathbf{Pos}_\bot$ (`main.tex:1311-1325`). -/
@[expose]
def liftPartOrdFunctor : PartOrd.{u} ⥤ PointedPartOrd.{u} where
  obj P := PointedPartOrd.of (Lifted P)
  map f :=
    { toOrderHom :=
        { toFun
            | .bot => .bot
            | .up p => .up (f p)
          monotone' := fun x y h ↦ by
            cases h with
            | bot _ => exact Lifted.Le.bot _
            | up hle => exact Lifted.Le.up (f.hom.monotone' hle) }
      map_bot' := rfl }
  map_id _ := PointedPartOrd.hom_ext fun x ↦ by cases x <;> rfl
  map_comp _ _ := PointedPartOrd.hom_ext fun x ↦ by cases x <;> rfl

/-- Forgetful functor $U : \mathbf{Pos}_\bot \to \mathbf{Pos}$ (`main.tex:1323-1326`). -/
@[expose]
def forgetPointedPartOrdToPartOrd : PointedPartOrd.{u} ⥤ PartOrd.{u} where
  obj P := PartOrd.of P
  map f := PartOrd.ofHom f.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Adjunction $(-)_\bot \dashv U : \mathbf{Pos}_\bot \to \mathbf{Pos}$ (`main.tex:1311-1326`). -/
@[expose]
def liftPartOrdAdj : liftPartOrdFunctor.{u} ⊣ forgetPointedPartOrdToPartOrd.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P Q ↦
        { toFun := fun g ↦ PartOrd.ofHom
            ⟨fun p ↦ g (Lifted.up p),
              fun _ _ h ↦ PointedPartOrd.hom_monotone g (Lifted.Le.up h)⟩
          invFun := fun f ↦
            { toOrderHom :=
                { toFun
                    | .bot => ⊥
                    | .up p => f p
                  monotone' := fun x y h ↦ by
                    cases h with
                    | bot _ => exact bot_le
                    | up hle => exact f.hom.monotone' hle }
              map_bot' := rfl }
          left_inv := fun g ↦ PointedPartOrd.hom_ext fun x ↦ by
            cases x with
            | bot => exact (PointedPartOrd.hom_map_bot g).symm
            | up _ => rfl
          right_inv := fun _ ↦ by ext; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        PointedPartOrd.hom_ext fun x ↦ by cases x <;> rfl
      homEquiv_naturality_right := fun _ _ ↦ by ext; rfl }

/-! ### Ordering $E X$ and Partial Terms $E^* X$ (`main.tex:1342-1398`) -/

/-- Wrapper equipping $E X$ with the pointwise partial order
$\underline{m}\langle x_n \rangle \sqsubseteq \underline{m}\langle y_n \rangle$
(`main.tex:1342-1358`). -/
@[ext]
structure OrderedSigObj (E : EffectSignature.{u}) (X : Type u) : Type u where
  /-- Underlying element of `E.Obj X`. -/
  val : E.Obj X

namespace OrderedSigObj

/-- Inductive partial order on $E X$ (`main.tex:1348-1358`). -/
inductive Le {E : EffectSignature.{u}} {X : Type u} [LE X] :
    OrderedSigObj E X → OrderedSigObj E X → Prop
  | mk {m : E.A} {f g : E.B m → X} (h : ∀ n, f n ≤ g n) : Le ⟨⟨m, f⟩⟩ ⟨⟨m, g⟩⟩

instance {E : EffectSignature.{u}} {X : Type u} [LE X] : LE (OrderedSigObj E X) :=
  ⟨Le⟩

instance {E : EffectSignature.{u}} {X : Type u} [PartialOrder X] :
    PartialOrder (OrderedSigObj E X) where
  le_refl x := by
    rcases x with ⟨⟨m, f⟩⟩
    exact Le.mk fun _ ↦ le_rfl
  le_trans _ _ _ h1 h2 := by
    cases h1 with
    | mk hf =>
      cases h2 with
      | mk hg => exact Le.mk fun n ↦ (hf n).trans (hg n)
  le_antisymm _ _ h1 h2 := by
    cases h1 with
    | mk hf =>
      cases h2 with
      | mk hg =>
        congr 1
        exact Sigma.ext rfl (heq_of_eq (funext fun n ↦ (hf n).antisymm (hg n)))

end OrderedSigObj

/-- Wrapper equipping finite terms $E^* X$ with the partial-term order $\sqsubseteq$ for a
pointed partial order $X$ (Definition "Ordering terms", `main.tex:1359-1384`). -/
@[ext]
structure PartialTerm (E : EffectSignature.{u}) (X : Type u) : Type u where
  /-- Underlying finite term in `Term E X`. -/
  term : Term E X

namespace PartialTerm

variable {E : EffectSignature.{u}} {X : Type u}

/-- Return (variable) partial term $\underline{x} \in E^* X$. -/
@[expose]
def ret (x : X) : PartialTerm E X :=
  ⟨PFunctor.FreeM.pure x⟩

/-- Operation partial term $\underline{m}(t_n)_{n \in \mathsf{ar}(m)} \in E^* X$. -/
@[expose]
def op (m : E.A) (k : E.B m → PartialTerm E X) : PartialTerm E X :=
  ⟨PFunctor.FreeM.liftBind m fun n ↦ (k n).term⟩

/-- Inductive partial-term ordering $\sqsubseteq$ on underlying `Term E X`
(`main.tex:1364-1383`). -/
inductive TermLe [LE X] [Bot X] : Term E X → Term E X → Prop
  | bot (t : Term E X) : TermLe (.pure ⊥) t
  | var {x y : X} (h : x ≤ y) : TermLe (.pure x) (.pure y)
  | op {m : E.A} {k₁ k₂ : E.B m → Term E X} (h : ∀ n, TermLe (k₁ n) (k₂ n)) :
      TermLe (.liftBind m k₁) (.liftBind m k₂)

instance [LE X] [Bot X] : LE (PartialTerm E X) :=
  ⟨fun t₁ t₂ ↦ TermLe t₁.term t₂.term⟩

/-- Structural induction principle for `PartialTerm E X`. -/
theorem inductionOn {motive : PartialTerm E X → Prop}
    (hret : ∀ x, motive (ret x))
    (hop : ∀ m k, (∀ n, motive (k n)) → motive (op m k))
    (t : PartialTerm E X) : motive t := by
  rcases t with ⟨u⟩
  induction u with
  | pure x => exact hret x
  | liftBind m k ih => exact hop m (fun n ↦ ⟨k n⟩) ih

lemma termLe_refl [PartialOrder X] [OrderBot X] (t : Term E X) : TermLe t t := by
  induction t with
  | pure _ => exact TermLe.var le_rfl
  | liftBind _ _ ih => exact TermLe.op ih

lemma termLe_trans [PartialOrder X] [OrderBot X] {t₁ t₂ t₃ : Term E X}
    (h12 : TermLe t₁ t₂) (h23 : TermLe t₂ t₃) : TermLe t₁ t₃ := by
  induction h12 generalizing t₃ with
  | bot _ => exact TermLe.bot t₃
  | var hxy =>
    cases h23 with
    | bot _ =>
      have hx : _ = (⊥ : X) := le_bot_iff.mp hxy
      rw [hx]
      exact TermLe.bot t₃
    | var hyz => exact TermLe.var (hxy.trans hyz)
  | op _ ih =>
    cases h23 with
    | op h2 => exact TermLe.op fun n ↦ ih n (h2 n)

lemma termLe_antisymm [PartialOrder X] [OrderBot X] {t₁ t₂ : Term E X}
    (h12 : TermLe t₁ t₂) (h21 : TermLe t₂ t₁) : t₁ = t₂ := by
  induction h12 with
  | bot _ =>
    cases h21 with
    | bot _ => rfl
    | var hle =>
      have hEq : _ = (⊥ : X) := le_bot_iff.mp hle
      rw [hEq]
  | var hxy =>
    cases h21 with
    | bot _ =>
      have hEq : _ = (⊥ : X) := le_bot_iff.mp hxy
      rw [hEq]
    | var hyx => exact congrArg PFunctor.FreeM.pure (hxy.antisymm hyx)
  | op _ ih =>
    cases h21 with
    | op h2 => exact congrArg (PFunctor.FreeM.liftBind _) (funext fun n ↦ ih n (h2 n))

instance [PartialOrder X] [OrderBot X] : PartialOrder (PartialTerm E X) where
  le_refl t := termLe_refl t.term
  le_trans _ _ _ := termLe_trans
  le_antisymm _ _ h1 h2 := PartialTerm.ext (termLe_antisymm h1 h2)

instance [PartialOrder X] [OrderBot X] : OrderBot (PartialTerm E X) where
  bot := ret ⊥
  bot_le t := TermLe.bot t.term

@[simp]
lemma bot_eq [PartialOrder X] [OrderBot X] : (⊥ : PartialTerm E X) = ret ⊥ :=
  rfl

lemma op_ne_bot [PartialOrder X] [OrderBot X] (m : E.A) (k : E.B m → PartialTerm E X) :
    op m k ≠ ⊥ := by
  intro h
  have h' := congrArg PartialTerm.term h
  cases h'

lemma ret_inj {x y : X} (h : ret (E := E) x = ret y) : x = y := by
  have h' := congrArg PartialTerm.term h
  cases h'
  rfl

lemma op_inj_head {m₁ m₂ : E.A} {k₁ : E.B m₁ → PartialTerm E X} {k₂ : E.B m₂ → PartialTerm E X}
    (h : op m₁ k₁ = op m₂ k₂) : m₁ = m₂ := by
  have h' : PFunctor.FreeM.liftBind m₁ (fun n ↦ (k₁ n).term) =
      PFunctor.FreeM.liftBind m₂ (fun n ↦ (k₂ n).term) :=
    congrArg PartialTerm.term h
  injection h'

lemma op_inj_tail {m : E.A} {k₁ k₂ : E.B m → PartialTerm E X}
    (h : op m k₁ = op m k₂) (n : E.B m) : k₁ n = k₂ n := by
  have h' : PFunctor.FreeM.liftBind m (fun i ↦ (k₁ i).term) =
      PFunctor.FreeM.liftBind m (fun i ↦ (k₂ i).term) :=
    congrArg PartialTerm.term h
  have hk : (fun i ↦ (k₁ i).term) = (fun i ↦ (k₂ i).term) := by
    injection h'
  exact PartialTerm.ext (congrFun hk n)

lemma op_le_op_iff [PartialOrder X] [OrderBot X] {m : E.A}
    {k₁ k₂ : E.B m → PartialTerm E X} :
    op m k₁ ≤ op m k₂ ↔ ∀ n, k₁ n ≤ k₂ n := by
  constructor
  · intro h
    cases h with
    | op hk => exact hk
  · exact TermLe.op

/-- Depth-$k$ truncation of a partial term in $E^*(X_\bot)$, replacing all subtrees at depth $k$
by $\underline{\bot}$. -/
@[expose]
def trunc (k : ℕ) (t : PartialTerm E (Flat X)) : PartialTerm E (Flat X) :=
  match k, t with
  | 0, _ => ⊥
  | _ + 1, ⟨.pure v⟩ => ⟨.pure v⟩
  | k + 1, ⟨.liftBind m f⟩ => op m fun n ↦ trunc k ⟨f n⟩

@[simp]
lemma trunc_zero (t : PartialTerm E (Flat X)) : trunc 0 t = ⊥ :=
  rfl

@[simp]
lemma trunc_succ_ret (k : ℕ) (v : Flat X) : trunc (k + 1) (ret (E := E) v) = ret v :=
  rfl

@[simp]
lemma trunc_succ_op (k : ℕ) (m : E.A) (f : E.B m → PartialTerm E (Flat X)) :
    trunc (k + 1) (op m f) = op m (fun n ↦ trunc k (f n)) :=
  rfl

lemma trunc_le_self (k : ℕ) (t : PartialTerm E (Flat X)) : trunc k t ≤ t := by
  induction k generalizing t with
  | zero => exact bot_le
  | succ k ih =>
    rcases t with ⟨u⟩
    cases u with
    | pure v => exact le_rfl
    | liftBind m f => exact TermLe.op fun n ↦ ih ⟨f n⟩

lemma trunc_mono_left {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (t : PartialTerm E (Flat X)) :
    trunc k₁ t ≤ trunc k₂ t := by
  induction k₁ generalizing k₂ t with
  | zero => exact bot_le
  | succ k₁ ih =>
    cases k₂ with
    | zero => exact (Nat.not_succ_le_zero _ hk).elim
    | succ k₂ =>
      rcases t with ⟨u⟩
      cases u with
      | pure v => exact le_rfl
      | liftBind m f => exact TermLe.op fun n ↦ ih (Nat.succ_le_succ_iff.mp hk) ⟨f n⟩

lemma trunc_mono_right (k : ℕ) {t₁ t₂ : PartialTerm E (Flat X)} (h : t₁ ≤ t₂) :
    trunc k t₁ ≤ trunc k t₂ := by
  induction k generalizing t₁ t₂ with
  | zero => exact le_rfl
  | succ k ih =>
    rcases t₁ with ⟨u₁⟩
    rcases t₂ with ⟨u₂⟩
    cases h with
    | bot _ => exact bot_le
    | var hxy => exact TermLe.var hxy
    | op hk => exact TermLe.op fun n ↦ ih (hk n)

/-- Underlying binary join on `Term E (Flat X)` (agrees with the least upper bound whenever
the two terms have a common upper bound). -/
@[expose]
noncomputable def boundedSupTerm : Term E (Flat X) → Term E (Flat X) → Term E (Flat X)
  | .pure .bot, t₂ => t₂
  | t₁, .pure .bot => t₁
  | .pure (.up x), .pure (.up _) => .pure (.up x)
  | .liftBind m₁ k₁, .liftBind m₂ k₂ => by
      classical
      exact if h : m₁ = m₂ then
        .liftBind m₁ fun n ↦ boundedSupTerm (k₁ n) (k₂ (h ▸ n))
      else .liftBind m₁ k₁
  | t₁, _ => t₁

/-- Binary join $t_1 \sqcup t_2$ of two partial terms in $E^*(X_\bot)$ (`main.tex:1390-1397`);
when $t_1, t_2 \sqsubseteq t$, this is their least upper bound. -/
@[expose]
noncomputable def boundedSup (t₁ t₂ : PartialTerm E (Flat X)) : PartialTerm E (Flat X) :=
  ⟨boundedSupTerm t₁.term t₂.term⟩

private lemma boundedSupTerm_bot_left (t₂ : Term E (Flat X)) :
    boundedSupTerm (.pure ⊥) t₂ = t₂ :=
  rfl

private lemma boundedSupTerm_bot_right (t₁ : Term E (Flat X)) :
    boundedSupTerm t₁ (.pure ⊥) = t₁ := by
  cases t₁ with
  | pure v => cases v <;> rfl
  | liftBind _ _ => rfl

private lemma boundedSupTerm_op_same (m : E.A) (k₁ k₂ : E.B m → Term E (Flat X)) :
    boundedSupTerm (.liftBind m k₁) (.liftBind m k₂) =
      .liftBind m fun n ↦ boundedSupTerm (k₁ n) (k₂ n) := by
  classical
  change (if h : m = m then
      PFunctor.FreeM.liftBind m fun n ↦ boundedSupTerm (k₁ n) (k₂ (h ▸ n))
    else _) = _
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

private lemma le_boundedSupTerm_left {t₁ t₂ t : Term E (Flat X)}
    (h₁ : TermLe t₁ t) (h₂ : TermLe t₂ t) : TermLe t₁ (boundedSupTerm t₁ t₂) := by
  induction h₁ generalizing t₂ with
  | bot _ => exact TermLe.bot _
  | var hx =>
    cases h₂ with
    | bot _ =>
      rw [boundedSupTerm_bot_right]
      exact termLe_refl _
    | var hy =>
      cases hx with
      | bot _ => exact TermLe.bot _
      | up _ =>
        cases hy with
        | bot _ => exact termLe_refl _
        | up _ => exact termLe_refl _
  | op hk₁ ih =>
    cases h₂ with
    | bot _ =>
      rw [boundedSupTerm_bot_right]
      exact termLe_refl _
    | op hk₂ =>
      rw [boundedSupTerm_op_same]
      exact TermLe.op fun n ↦ ih n (hk₂ n)

private lemma le_boundedSupTerm_right {t₁ t₂ t : Term E (Flat X)}
    (h₁ : TermLe t₁ t) (h₂ : TermLe t₂ t) : TermLe t₂ (boundedSupTerm t₁ t₂) := by
  induction h₁ generalizing t₂ with
  | bot _ =>
    rw [boundedSupTerm_bot_left]
    exact termLe_refl _
  | var hx =>
    cases h₂ with
    | bot _ => exact TermLe.bot _
    | var hy =>
      cases hx with
      | bot _ => exact termLe_refl _
      | up hx' =>
        cases hy with
        | bot _ => exact TermLe.bot _
        | up hy' =>
          have hEq : _ = _ := hy'.trans hx'.symm
          exact TermLe.var (Lifted.Le.up (DiscreteOrder.le_iff.mpr hEq))
  | op hk₁ ih =>
    cases h₂ with
    | bot _ => exact TermLe.bot _
    | op hk₂ =>
      rw [boundedSupTerm_op_same]
      exact TermLe.op fun n ↦ ih n (hk₂ n)

private lemma boundedSupTerm_le {t₁ t₂ t u : Term E (Flat X)}
    (h₁ : TermLe t₁ t) (h₂ : TermLe t₂ t) (hu₁ : TermLe t₁ u) (hu₂ : TermLe t₂ u) :
    TermLe (boundedSupTerm t₁ t₂) u := by
  induction h₁ generalizing t₂ u with
  | bot _ =>
    rw [boundedSupTerm_bot_left]
    exact hu₂
  | var hx =>
    cases h₂ with
    | bot _ =>
      rw [boundedSupTerm_bot_right]
      exact hu₁
    | var hy =>
      cases hx with
      | bot _ => exact hu₂
      | up _ =>
        cases hy with
        | bot _ => exact hu₁
        | up _ => exact hu₁
  | op hk₁ ih =>
    cases h₂ with
    | bot _ =>
      rw [boundedSupTerm_bot_right]
      exact hu₁
    | op hk₂ =>
      rw [boundedSupTerm_op_same]
      cases hu₁ with
      | op hu₁' =>
        cases hu₂ with
        | op hu₂' => exact TermLe.op fun n ↦ ih n (hk₂ n) (hu₁' n) (hu₂' n)

/-- Verification that `boundedSup t₁ t₂` is the least upper bound $t_1 \sqcup t_2$ of two
compatible partial terms $t_1, t_2 \sqsubseteq t$ (`main.tex:1390-1397`). -/
theorem isLUB_pair_boundedSup {t₁ t₂ t : PartialTerm E (Flat X)}
    (h₁ : t₁ ≤ t) (h₂ : t₂ ≤ t) :
    IsLUB ({t₁, t₂} : Set (PartialTerm E (Flat X))) (boundedSup t₁ t₂) := by
  refine ⟨?_, ?_⟩
  · rintro s (rfl | rfl)
    · exact le_boundedSupTerm_left h₁ h₂
    · exact le_boundedSupTerm_right h₁ h₂
  · intro u hu
    exact boundedSupTerm_le h₁ h₂ (hu (Or.inl rfl)) (hu (Or.inr rfl))

end PartialTerm

end Papers.arxiv_2211_01841
