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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.ScottContinuity
public import Mathlib.Order.WithBot

/-!
# Pointed DCPOs, Products, Lifting, and Flat Domains

Formalization of the core structures of Section 3.3 ("Complete partial orders") of Jérémie Koenig,
*Grounding Game Semantics in Categorical Algebra* (`arXiv:2211.01841`, EPTCS 372, 2022).

## Main definitions

- `Papers.arxiv_2211_01841.IsDCPO`: unpointed directed-complete partial orders (every nonempty
  directed subset admits a least upper bound), extending Mathlib's `CompletePartialOrder`
  (`main.tex:1096-1105`).
- `Papers.arxiv_2211_01841.StrictScottHom` and `Papers.arxiv_2211_01841.PointedDCPO`:
  strict Scott-continuous maps and the category $\mathbf{DCPO}_{\bot!}$ (`main.tex:1107-1116`).
- `Papers.arxiv_2211_01841.PiObj` and `Papers.arxiv_2211_01841.PointedDCPO.pi`: cartesian
  products in $\mathbf{DCPO}_{\bot!}$ (`main.tex:1120-1124`).
- `Papers.arxiv_2211_01841.Lifted`, `Papers.arxiv_2211_01841.DiscreteOrder`, and
  `Papers.arxiv_2211_01841.Flat`: lifting $(-)_\bot$ and flat domains (`main.tex:1132-1148`).

## Main results

- `Papers.arxiv_2211_01841.flatDomainAdj`: the flat-domain adjunction
  $(-)_\bot \dashv U : \mathbf{DCPO}_{\bot!} \to \mathbf{Set}$ (`main.tex:1144-1148`).
- `Papers.arxiv_2211_01841.PointedDCPO.iSup_comp_iSup`: composition in $\mathbf{DCPO}_{\bot!}$
  is jointly Scott-continuous on monotone chains.
-/

public section

universe u v

namespace Papers.arxiv_2211_01841

open CategoryTheory

/-! ### Unpointed DCPOs and Strict Scott-Continuous Maps -/

/-- A directed-complete partial order (not necessarily pointed): every nonempty directed subset
admits a least upper bound (`main.tex:1096-1105`). -/
class IsDCPO (α : Type*) [PartialOrder α] : Prop where
  /-- Every nonempty directed subset has a least upper bound. -/
  exists_lub_of_directed : ∀ d : Set α, d.Nonempty → DirectedOn (· ≤ ·) d → ∃ s, IsLUB d s

instance instIsDCPOOfCompletePartialOrder {α : Type*} [CompletePartialOrder α] : IsDCPO α where
  exists_lub_of_directed d _ hd := ⟨sSup d, hd.isLUB_sSup⟩

/-- A (not necessarily strict) Scott-continuous map between preorders (`main.tex:1136-1143`). -/
@[ext]
structure ScottHom (α : Type*) (β : Type*) [Preorder α] [Preorder β] where
  /-- Underlying function. -/
  toFun : α → β
  /-- Preservation of nonempty directed suprema. -/
  scottContinuous' : ScottContinuous toFun

instance {α β : Type*} [Preorder α] [Preorder β] : FunLike (ScottHom α β) α β where
  coe f := f.toFun
  coe_injective _ _ h := ScottHom.ext h

/-- The underlying function of a `ScottHom` is Scott-continuous. -/
theorem ScottHom.scottContinuous {α β : Type*} [Preorder α] [Preorder β] (f : ScottHom α β) :
    ScottContinuous f :=
  f.scottContinuous'

/-- The underlying function of a `ScottHom` is monotone. -/
theorem ScottHom.monotone {α β : Type*} [Preorder α] [Preorder β] (f : ScottHom α β) :
    Monotone f :=
  f.scottContinuous'.monotone

/-- A strict Scott-continuous map between pointed dcpos (`main.tex:1107-1115`). -/
@[ext]
structure StrictScottHom (α : Type*) (β : Type*)
    [CompletePartialOrder α] [CompletePartialOrder β] where
  /-- Underlying function. -/
  toFun : α → β
  /-- Preservation of the least element $\bot$. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of all nonempty directed suprema. -/
  scottContinuous' : ScottContinuous toFun

namespace StrictScottHom

/-- Identity strict Scott-continuous map. -/
@[expose]
def id (α : Type*) [CompletePartialOrder α] : StrictScottHom α α where
  toFun := _root_.id
  map_bot' := rfl
  scottContinuous' := ScottContinuous.id

/-- Constant-$\bot$ strict Scott-continuous map. -/
@[expose]
def botHom (α β : Type*) [CompletePartialOrder α] [CompletePartialOrder β] :
    StrictScottHom α β where
  toFun _ := ⊥
  map_bot' := rfl
  scottContinuous' := ScottContinuous.const ⊥

variable {α β γ : Type*} [CompletePartialOrder α] [CompletePartialOrder β]
  [CompletePartialOrder γ]

instance : FunLike (StrictScottHom α β) α β where
  coe f := f.toFun
  coe_injective _ _ h := StrictScottHom.ext h

@[simp]
lemma coe_mk (f : α → β) (hbot : f ⊥ = ⊥) (hsc : ScottContinuous f) :
    ((⟨f, hbot, hsc⟩ : StrictScottHom α β) : α → β) = f :=
  rfl

@[simp]
lemma map_bot (f : StrictScottHom α β) : f ⊥ = ⊥ :=
  f.map_bot'

/-- A `StrictScottHom` is Scott-continuous. -/
theorem scottContinuous (f : StrictScottHom α β) : ScottContinuous f :=
  f.scottContinuous'

/-- A `StrictScottHom` is monotone. -/
theorem monotone (f : StrictScottHom α β) : Monotone f :=
  f.scottContinuous'.monotone

/-- A `StrictScottHom` preserves suprema of nonempty directed sets. -/
theorem map_sSup (f : StrictScottHom α β) {d : Set α}
    (hne : d.Nonempty) (hd : DirectedOn (· ≤ ·) d) :
    f (sSup d) = sSup (f '' d) := by
  have h1 : IsLUB (f '' d) (f (sSup d)) :=
    (CompletePartialOrder.scottContinuous.mp f.scottContinuous') hne hd
  have h2 : IsLUB (f '' d) (sSup (f '' d)) :=
    (hd.mono_comp f.monotone).isLUB_sSup
  exact h1.unique h2

/-- A `StrictScottHom` preserves suprema of directed families on a nonempty index type. -/
theorem map_iSup (f : StrictScottHom α β) {ι : Sort*} [Nonempty ι] {g : ι → α}
    (hg : Directed (· ≤ ·) g) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  have h := f.map_sSup (Set.range_nonempty g) hg.directedOn_range
  change f (sSup (Set.range g)) = sSup (Set.range (f ∘ g))
  rw [Set.range_comp]
  exact h

@[simp]
lemma id_apply (a : α) : StrictScottHom.id α a = a :=
  rfl

/-- Composition of strict Scott-continuous maps. -/
@[expose]
def comp (g : StrictScottHom β γ) (f : StrictScottHom α β) : StrictScottHom α γ where
  toFun := g ∘ f
  map_bot' := by simp [Function.comp_apply]
  scottContinuous' := f.scottContinuous'.comp g.scottContinuous'

@[simp]
lemma comp_apply (g : StrictScottHom β γ) (f : StrictScottHom α β) (a : α) :
    (g.comp f) a = g (f a) :=
  rfl

instance : PartialOrder (StrictScottHom α β) :=
  PartialOrder.lift (fun f : StrictScottHom α β ↦ (f : α → β)) DFunLike.coe_injective

lemma le_def {f g : StrictScottHom α β} : f ≤ g ↔ ∀ a, f a ≤ g a :=
  Iff.rfl

instance : OrderBot (StrictScottHom α β) where
  bot := botHom α β
  bot_le _ _ := bot_le

@[simp]
lemma bot_apply (a : α) : (⊥ : StrictScottHom α β) a = ⊥ :=
  rfl

/-- Pointwise directed supremum of a nonempty directed family of strict Scott-continuous maps. -/
noncomputable def dirSup (D : Set (StrictScottHom α β))
    (hne : D.Nonempty) (hD : DirectedOn (· ≤ ·) D) : StrictScottHom α β where
  toFun a := sSup ((fun f : StrictScottHom α β ↦ f a) '' D)
  map_bot' := by
    have himg : (fun f : StrictScottHom α β ↦ f ⊥) '' D = {⊥} := by
      ext b
      constructor
      · rintro ⟨f, _, rfl⟩
        simp
      · rintro rfl
        obtain ⟨f, hf⟩ := hne
        exact ⟨f, hf, f.map_bot⟩
    rw [himg]
    have hdir : DirectedOn (· ≤ ·) ({⊥} : Set β) := fun x hx y hy ↦ by
      rw [Set.mem_singleton_iff] at hx hy
      exact ⟨⊥, Set.mem_singleton ⊥, hx.le, hy.le⟩
    exact hdir.isLUB_sSup.unique isLUB_singleton
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro E hEne hE
    have hDpt : ∀ a, DirectedOn (· ≤ ·) ((fun f : StrictScottHom α β ↦ f a) '' D) := fun a ↦
      hD.mono_comp (fun f g hfg ↦ hfg a)
    refine ⟨?_, ?_⟩
    · rintro b ⟨a, ha, rfl⟩
      apply (hDpt a).sSup_le
      rintro y ⟨f, hf, rfl⟩
      exact (f.monotone (hE.le_sSup ha)).trans ((hDpt (sSup E)).le_sSup ⟨f, hf, rfl⟩)
    · intro b hb
      apply (hDpt (sSup E)).sSup_le
      rintro y ⟨f, hf, rfl⟩
      have hfb : ∀ a ∈ E, f a ≤ b := fun a ha ↦
        ((hDpt a).le_sSup ⟨f, hf, rfl⟩).trans (hb ⟨a, ha, rfl⟩)
      have hflub : IsLUB (f '' E) (f (sSup E)) :=
        (CompletePartialOrder.scottContinuous.mp f.scottContinuous') hEne hE
      exact hflub.2 (by rintro _ ⟨a, ha, rfl⟩; exact hfb a ha)

noncomputable instance : SupSet (StrictScottHom α β) where
  sSup D := by
    classical
    exact if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then dirSup D h.1 h.2 else ⊥

/-- Pointwise evaluation of `sSup` on a directed set of strict Scott-continuous maps. -/
theorem sSup_apply {D : Set (StrictScottHom α β)} (hD : DirectedOn (· ≤ ·) D) (a : α) :
    (sSup D) a = sSup ((fun f : StrictScottHom α β ↦ f a) '' D) := by
  classical
  change (if h : D.Nonempty ∧ DirectedOn (· ≤ ·) D then dirSup D h.1 h.2 else ⊥) a = _
  split_ifs with h
  · rfl
  · have hne : ¬ D.Nonempty := fun hn ↦ h ⟨hn, hD⟩
    have hDe : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hDe
    simp only [Set.image_empty, bot_apply]
    have h0 : DirectedOn (· ≤ ·) (∅ : Set β) := fun _ hx ↦ hx.elim
    exact (h0.isLUB_sSup.unique (isLUB_empty_iff.mpr isBot_bot)).symm

noncomputable instance : CompletePartialOrder (StrictScottHom α β) where
  lubOfDirected D hD := by
    refine ⟨?_, ?_⟩
    · intro f hf a
      change f a ≤ (sSup D) a
      rw [sSup_apply hD a]
      exact (hD.mono_comp (fun g₁ g₂ h ↦ h a)).le_sSup ⟨f, hf, rfl⟩
    · intro g hg a
      change (sSup D) a ≤ g a
      rw [sSup_apply hD a]
      apply (hD.mono_comp (fun g₁ g₂ h ↦ h a)).sSup_le
      rintro y ⟨f, hf, rfl⟩
      exact hg hf a

/-- Pointwise evaluation of `iSup` on a directed family of strict Scott-continuous maps. -/
theorem iSup_apply {ι : Sort*} {f : ι → StrictScottHom α β} (hf : Directed (· ≤ ·) f) (a : α) :
    (⨆ i, f i) a = ⨆ i, f i a := by
  change (sSup (Set.range f)) a = sSup (Set.range fun i ↦ f i a)
  rw [sSup_apply hf.directedOn_range, ← Set.range_comp]
  rfl

/-- An order isomorphism between pointed dcpos is a strict Scott-continuous map. -/
@[expose]
def ofOrderIso (e : α ≃o β) : StrictScottHom α β where
  toFun := e
  map_bot' := e.map_bot
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro d _ hd
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact e.monotone (hd.le_sSup ha)
    · intro b hb
      rw [← e.apply_symm_apply b]
      apply e.monotone
      apply hd.sSup_le
      intro a ha
      have h1 : e a ≤ e (e.symm b) := by
        rw [e.apply_symm_apply]
        exact hb ⟨a, ha, rfl⟩
      exact e.le_iff_le.mp h1

end StrictScottHom

/-! ### The Category `PointedDCPO` ($\mathbf{DCPO}_{\bot!}$) -/

/-- The category $\mathbf{DCPO}_{\bot!}$ of pointed directed-complete partial orders and strict
Scott-continuous maps (`main.tex:1096-1116`). -/
structure PointedDCPO : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Pointed dcpo structure on the carrier. -/
  [str : CompletePartialOrder carrier]

namespace PointedDCPO

instance : CoeSort PointedDCPO.{u} (Type u) :=
  ⟨PointedDCPO.carrier⟩

instance (A : PointedDCPO.{u}) : CompletePartialOrder A.carrier :=
  A.str

/-- Bundle a `CompletePartialOrder` as an object of `PointedDCPO`. -/
abbrev of (α : Type u) [CompletePartialOrder α] : PointedDCPO.{u} :=
  ⟨α⟩

instance : Category.{u} PointedDCPO.{u} where
  Hom A B := StrictScottHom A B
  id A := StrictScottHom.id A
  comp f g := StrictScottHom.comp g f
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

/-- Coerce a morphism in `PointedDCPO` to a `StrictScottHom`. -/
abbrev toStrictScottHom {A B : PointedDCPO.{u}} (f : A ⟶ B) : StrictScottHom A B := f

instance {A B : PointedDCPO.{u}} : FunLike (A ⟶ B) A B :=
  (inferInstance : FunLike (StrictScottHom A B) A B)

instance {A B : PointedDCPO.{u}} : PartialOrder (A ⟶ B) :=
  (inferInstance : PartialOrder (StrictScottHom A B))

instance {A B : PointedDCPO.{u}} : OrderBot (A ⟶ B) :=
  (inferInstance : OrderBot (StrictScottHom A B))

noncomputable instance {A B : PointedDCPO.{u}} : SupSet (A ⟶ B) :=
  (inferInstance : SupSet (StrictScottHom A B))

noncomputable instance {A B : PointedDCPO.{u}} : CompletePartialOrder (A ⟶ B) :=
  (inferInstance : CompletePartialOrder (StrictScottHom A B))

@[ext]
lemma hom_ext {A B : PointedDCPO.{u}} {f g : A ⟶ B} (h : ∀ a, f a = g a) : f = g :=
  StrictScottHom.ext (funext h)

@[simp]
lemma hom_map_bot {A B : PointedDCPO.{u}} (f : A ⟶ B) : f ⊥ = ⊥ :=
  StrictScottHom.map_bot f

/-- Every morphism in `PointedDCPO` is Scott-continuous. -/
theorem hom_scottContinuous {A B : PointedDCPO.{u}} (f : A ⟶ B) : ScottContinuous f :=
  StrictScottHom.scottContinuous f

/-- Every morphism in `PointedDCPO` is monotone. -/
theorem hom_monotone {A B : PointedDCPO.{u}} (f : A ⟶ B) : Monotone f :=
  StrictScottHom.monotone f

/-- Every morphism in `PointedDCPO` preserves nonempty directed suprema. -/
theorem hom_map_sSup {A B : PointedDCPO.{u}} (f : A ⟶ B) {d : Set A}
    (hne : d.Nonempty) (hd : DirectedOn (· ≤ ·) d) :
    f (sSup d) = sSup (f '' d) :=
  StrictScottHom.map_sSup f hne hd

@[simp]
lemma id_apply {A : PointedDCPO.{u}} (a : A) : (𝟙 A : A ⟶ A) a = a :=
  rfl

@[simp]
lemma comp_apply {A B C : PointedDCPO.{u}} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) :=
  rfl

/-- Build an isomorphism in `PointedDCPO` from an `OrderIso` between carriers. -/
@[expose]
def isoOfOrderIso {A B : PointedDCPO.{u}} (e : A ≃o B) : A ≅ B where
  hom := StrictScottHom.ofOrderIso e
  inv := StrictScottHom.ofOrderIso e.symm
  hom_inv_id := by
    ext a
    exact e.symm_apply_apply a
  inv_hom_id := by
    ext b
    exact e.apply_symm_apply b

/-- Extract an `OrderIso` from an isomorphism in `PointedDCPO`. -/
@[expose]
def orderIsoOfIso {A B : PointedDCPO.{u}} (e : A ≅ B) : A ≃o B where
  toFun := e.hom
  invFun := e.inv
  left_inv a := DFunLike.congr_fun e.hom_inv_id a
  right_inv b := DFunLike.congr_fun e.inv_hom_id b
  map_rel_iff' {a b} := by
    constructor
    · intro h
      have h1 : e.inv (e.hom a) ≤ e.inv (e.hom b) := hom_monotone e.inv h
      have ha : e.inv (e.hom a) = a := DFunLike.congr_fun e.hom_inv_id a
      have hb : e.inv (e.hom b) = b := DFunLike.congr_fun e.hom_inv_id b
      rwa [ha, hb] at h1
    · intro h
      exact hom_monotone e.hom h

/-- Left composition in `PointedDCPO` is Scott-continuous in the second factor. -/
theorem scottContinuous_comp_left {A B C : PointedDCPO.{u}} (f : A ⟶ B) :
    ScottContinuous (fun g : B ⟶ C ↦ f ≫ g) := by
  rw [CompletePartialOrder.scottContinuous]
  intro D _ hD
  refine ⟨?_, ?_⟩
  · rintro _ ⟨g, hg, rfl⟩ a
    exact (hD.le_sSup hg) (f a)
  · intro h hh a
    change (sSup D) (f a) ≤ h a
    rw [StrictScottHom.sSup_apply hD (f a)]
    apply (hD.mono_comp (fun g₁ g₂ hle ↦ hle (f a))).sSup_le
    rintro _ ⟨g, hg, rfl⟩
    exact hh ⟨g, hg, rfl⟩ a

/-- Right composition in `PointedDCPO` is Scott-continuous in the first factor. -/
theorem scottContinuous_comp_right {A B C : PointedDCPO.{u}} (g : B ⟶ C) :
    ScottContinuous (fun f : A ⟶ B ↦ f ≫ g) := by
  rw [CompletePartialOrder.scottContinuous]
  intro D hne hD
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ a
    exact hom_monotone g ((hD.le_sSup hf) a)
  · intro h hh a
    change g ((sSup D) a) ≤ h a
    have hSup : (sSup D) a = sSup ((fun f : A ⟶ B ↦ f a) '' D) :=
      StrictScottHom.sSup_apply hD a
    rw [hSup]
    have hDa : DirectedOn (· ≤ ·) ((fun f : A ⟶ B ↦ f a) '' D) :=
      hD.mono_comp (fun f₁ f₂ hle ↦ hle a)
    rw [hom_map_sSup g (hne.image _) hDa]
    apply (hDa.mono_comp (hom_monotone g)).sSup_le
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    exact hh ⟨f, hf, rfl⟩ a

/-- Composition of two directed suprema in `PointedDCPO` equals the diagonal supremum. -/
theorem iSup_comp_iSup {A B C : PointedDCPO.{u}}
    {f : ℕ → (A ⟶ B)} {g : ℕ → (B ⟶ C)} (hf : Monotone f) (hg : Monotone g) :
    (⨆ n, f n) ≫ (⨆ n, g n) = ⨆ n, (f n ≫ g n) := by
  have hdirf : Directed (· ≤ ·) f := hf.directed_le
  have hdirg : Directed (· ≤ ·) g := hg.directed_le
  have hfgMono : Monotone (fun n ↦ f n ≫ g n) := fun m n hmn a ↦
    (hom_monotone (g m) (hf hmn a)).trans (hg hmn _)
  have hdirfg : Directed (· ≤ ·) (fun n ↦ f n ≫ g n) := hfgMono.directed_le
  apply le_antisymm
  · have h1 : IsLUB ((fun k ↦ (⨆ n, f n) ≫ k) '' Set.range g) ((⨆ n, f n) ≫ ⨆ n, g n) :=
      (CompletePartialOrder.scottContinuous.mp (scottContinuous_comp_left (⨆ n, f n)))
        (Set.range_nonempty g) hdirg.directedOn_range
    apply h1.2
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    have h2 : IsLUB ((fun h ↦ h ≫ g m) '' Set.range f) ((⨆ n, f n) ≫ g m) :=
      (CompletePartialOrder.scottContinuous.mp (scottContinuous_comp_right (g m)))
        (Set.range_nonempty f) hdirf.directedOn_range
    apply h2.2
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have hle : f n ≫ g m ≤ f (max n m) ≫ g (max n m) := fun a ↦
      (hom_monotone (g m) (hf (le_max_left n m) a)).trans (hg (le_max_right n m) _)
    exact hle.trans (hdirfg.le_iSup (max n m))
  · apply hdirfg.iSup_le
    intro n a
    exact (hom_monotone (g n) (hdirf.le_iSup n a)).trans (hdirg.le_iSup n _)

/-- The trivial one-element pointed dcpo $0 = \{\bot\}$ (zero object in $\mathbf{DCPO}_{\bot!}$). -/
inductive ZeroObj : Type u
  | bot : ZeroObj

@[ext]
lemma ZeroObj.ext {a b : ZeroObj.{u}} : a = b := by
  cases a; cases b; rfl

instance : PartialOrder ZeroObj.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial
  le_antisymm _ _ _ _ := ZeroObj.ext

instance : OrderBot ZeroObj.{u} where
  bot := .bot
  bot_le _ := trivial

instance : SupSet ZeroObj.{u} where
  sSup _ := .bot

instance : CompletePartialOrder ZeroObj.{u} where
  lubOfDirected _ _ := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- The zero object $0 = \{\bot\}$ in `PointedDCPO`. -/
abbrev zero : PointedDCPO.{u} :=
  PointedDCPO.of ZeroObj.{u}

/-- Unique morphism from `zero` into any pointed dcpo. -/
@[expose]
def zeroTo (A : PointedDCPO.{u}) : zero.{u} ⟶ A :=
  ⊥

/-- Unique morphism from any pointed dcpo into `zero`. -/
@[expose]
def toZero (A : PointedDCPO.{u}) : A ⟶ zero.{u} :=
  ⊥

/-- Uniqueness of morphisms out of `zero`. -/
theorem zeroTo_unique {A : PointedDCPO.{u}} (f : zero.{u} ⟶ A) : f = zeroTo A := by
  ext x
  have hx : x = ⊥ := by cases x; rfl
  rw [hx, hom_map_bot, hom_map_bot]

/-- Uniqueness of morphisms into `zero`. -/
theorem toZero_unique {A : PointedDCPO.{u}} (f : A ⟶ zero.{u}) : f = toZero A := by
  ext a

end PointedDCPO

/-! ### Cartesian Products in $\mathbf{DCPO}_{\bot!}$ -/

/-- Wrapper for dependent products $\prod_{i \in I} A_i$ carrying the componentwise pointed dcpo
structure (`main.tex:1120-1124`). -/
@[ext]
structure PiObj {ι : Type u} (A : ι → Type u) : Type u where
  /-- Underlying family of components. -/
  apply : ∀ i, A i

namespace PiObj

variable {ι : Type u} {A : ι → Type u}

instance [∀ i, PartialOrder (A i)] : PartialOrder (PiObj A) :=
  PartialOrder.lift PiObj.apply fun _ _ h ↦ PiObj.ext h

lemma le_def [∀ i, PartialOrder (A i)] {x y : PiObj A} :
    x ≤ y ↔ ∀ i, x.apply i ≤ y.apply i :=
  Iff.rfl

instance [∀ i, PartialOrder (A i)] [∀ i, OrderBot (A i)] : OrderBot (PiObj A) where
  bot := ⟨fun _ ↦ ⊥⟩
  bot_le _ _ := bot_le

@[simp]
lemma bot_apply [∀ i, PartialOrder (A i)] [∀ i, OrderBot (A i)] (i : ι) :
    (⊥ : PiObj A).apply i = ⊥ :=
  rfl

instance [∀ i, SupSet (A i)] : SupSet (PiObj A) where
  sSup D := ⟨fun i ↦ sSup ((fun x : PiObj A ↦ x.apply i) '' D)⟩

@[simp]
lemma sSup_apply [∀ i, SupSet (A i)] (D : Set (PiObj A)) (i : ι) :
    (sSup D).apply i = sSup ((fun x : PiObj A ↦ x.apply i) '' D) :=
  rfl

instance [∀ i, CompletePartialOrder (A i)] : CompletePartialOrder (PiObj A) where
  lubOfDirected D hD := by
    refine ⟨?_, ?_⟩
    · intro x hx i
      exact (hD.mono_comp (fun a b h ↦ h i)).le_sSup ⟨x, hx, rfl⟩
    · intro y hy i
      apply (hD.mono_comp (fun a b h ↦ h i)).sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact hy hx i

end PiObj

/-- The cartesian product $\prod_{i \in I} A_i$ in `PointedDCPO` (`main.tex:1120-1124`). -/
abbrev PointedDCPO.pi {ι : Type u} (A : ι → PointedDCPO.{u}) : PointedDCPO.{u} :=
  PointedDCPO.of (PiObj fun i ↦ A i)

/-- Projection out of a cartesian product in `PointedDCPO`. -/
@[expose]
def PointedDCPO.piProj {ι : Type u} (A : ι → PointedDCPO.{u}) (i : ι) :
    PointedDCPO.pi A ⟶ A i where
  toFun x := x.apply i
  map_bot' := rfl
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    rw [PiObj.sSup_apply]
    exact (hD.mono_comp (fun a b h ↦ h i)).isLUB_sSup

/-- Universal pairing into a cartesian product in `PointedDCPO`. -/
@[expose]
def PointedDCPO.piLift {ι : Type u} {B : PointedDCPO.{u}} {A : ι → PointedDCPO.{u}}
    (f : ∀ i, B ⟶ A i) : B ⟶ PointedDCPO.pi A where
  toFun b := ⟨fun i ↦ f i b⟩
  map_bot' := by
    ext i
    exact PointedDCPO.hom_map_bot (f i)
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D hne hD
    refine ⟨?_, ?_⟩
    · rintro _ ⟨b, hb, rfl⟩ i
      exact PointedDCPO.hom_monotone (f i) (hD.le_sSup hb)
    · intro y hy i
      change f i (sSup D) ≤ y.apply i
      rw [PointedDCPO.hom_map_sSup (f i) hne hD]
      apply (hD.mono_comp (PointedDCPO.hom_monotone (f i))).sSup_le
      rintro _ ⟨b, hb, rfl⟩
      exact hy ⟨b, hb, rfl⟩ i

/-- Functorial action of `PointedDCPO.pi` on a family of morphisms. -/
@[expose]
def PointedDCPO.piMap {ι : Type u} {A B : ι → PointedDCPO.{u}} (f : ∀ i, A i ⟶ B i) :
    PointedDCPO.pi A ⟶ PointedDCPO.pi B :=
  PointedDCPO.piLift fun i ↦ PointedDCPO.piProj A i ≫ f i

@[simp]
lemma PointedDCPO.piMap_apply {ι : Type u} {A B : ι → PointedDCPO.{u}} (f : ∀ i, A i ⟶ B i)
    (x : PointedDCPO.pi A) (i : ι) :
    (PointedDCPO.piMap f x).apply i = f i (x.apply i) :=
  rfl

/-! ### Lifting $(-)_\bot$ and Flat Domains -/

/-- Lifting $A_\bot$ of a poset/dcpo $A$ by adjoining a fresh least element `Lifted.bot` strictly
below all lifted elements `Lifted.up a` (`main.tex:1132-1148`). -/
inductive Lifted (α : Type u) : Type u
  | bot : Lifted α
  | up (a : α) : Lifted α

namespace Lifted

/-- Order relation on `Lifted α`: `bot` is below everything and `up a ≤ up b ↔ a ≤ b`. -/
inductive Le {α : Type u} [LE α] : Lifted α → Lifted α → Prop
  | bot (y : Lifted α) : Le .bot y
  | up {a b : α} (h : a ≤ b) : Le (.up a) (.up b)

instance {α : Type u} [LE α] : LE (Lifted α) :=
  ⟨Le⟩

lemma le_iff {α : Type u} [LE α] {x y : Lifted α} :
    x ≤ y ↔ x = .bot ∨ ∃ a b, x = .up a ∧ y = .up b ∧ a ≤ b := by
  constructor
  · intro h
    cases h with
    | bot _ => exact Or.inl rfl
    | up hab => exact Or.inr ⟨_, _, rfl, rfl, hab⟩
  · rintro (rfl | ⟨a, b, rfl, rfl, hab⟩)
    · exact Le.bot _
    · exact Le.up hab

@[simp]
lemma up_le_up_iff {α : Type u} [LE α] {a b : α} : (Lifted.up a ≤ Lifted.up b) ↔ a ≤ b := by
  constructor
  · intro h; cases h; assumption
  · exact Le.up

instance {α : Type u} [PartialOrder α] : PartialOrder (Lifted α) where
  le_refl x := by
    cases x with
    | bot => exact Le.bot _
    | up a => exact Le.up le_rfl
  le_trans x y z hxy hyz := by
    cases hxy with
    | bot _ => exact Le.bot _
    | up hab =>
      cases hyz with
      | up hbc => exact Le.up (hab.trans hbc)
  le_antisymm x y hxy hyx := by
    cases hxy with
    | bot _ =>
      cases hyx
      rfl
    | up hab =>
      cases hyx with
      | up hba => exact congrArg Lifted.up (hab.antisymm hba)

instance {α : Type u} [PartialOrder α] : OrderBot (Lifted α) where
  bot := Lifted.bot
  bot_le := Le.bot

@[simp]
lemma bot_eq {α : Type u} [PartialOrder α] : (⊥ : Lifted α) = Lifted.bot :=
  rfl

lemma up_ne_bot {α : Type u} [PartialOrder α] (a : α) : Lifted.up a ≠ (⊥ : Lifted α) :=
  fun h ↦ by cases h

/-- Order isomorphism between `Lifted α` and Mathlib's `WithBot α`. -/
@[expose]
def equivWithBot (α : Type u) [PartialOrder α] : Lifted α ≃o WithBot α where
  toFun
    | .bot => ⊥
    | .up a => (a : WithBot α)
  invFun
    | none => .bot
    | some a => .up a
  left_inv
    | .bot => rfl
    | .up _ => rfl
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {x y} := by
    cases x with
    | bot =>
      cases y with
      | bot => simp
      | up _ => exact iff_of_true bot_le (Le.bot _)
    | up a =>
      cases y with
      | bot => exact iff_of_false (not_le_of_gt (WithBot.bot_lt_coe a)) (fun h ↦ by cases h)
      | up b => simp

/-- Underlying set of non-bottom elements of `D : Set (Lifted α)`. -/
@[expose]
def unliftSet {α : Type u} (D : Set (Lifted α)) : Set α :=
  { a | Lifted.up a ∈ D }

lemma directedOn_unliftSet {α : Type u} [PartialOrder α] {D : Set (Lifted α)}
    (hD : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (unliftSet D) := by
  intro a ha b hb
  obtain ⟨z, hz, haz, hbz⟩ := hD (.up a) ha (.up b) hb
  cases z with
  | bot => cases haz
  | up c => exact ⟨c, hz, up_le_up_iff.mp haz, up_le_up_iff.mp hbz⟩

noncomputable instance {α : Type u} [PartialOrder α] [IsDCPO α] : SupSet (Lifted α) where
  sSup D := by
    classical
    exact if h : (unliftSet D).Nonempty ∧ DirectedOn (· ≤ ·) (unliftSet D) then
      .up (Classical.choose (IsDCPO.exists_lub_of_directed (unliftSet D) h.1 h.2))
    else
      .bot

/-- Characterization of `sSup D` when `D` is directed and contains a lifted element. -/
theorem isLUB_unliftSet_of_sSup {α : Type u} [PartialOrder α] [IsDCPO α] {D : Set (Lifted α)}
    (hne : (unliftSet D).Nonempty) (hD : DirectedOn (· ≤ ·) D) :
    ∃ s : α, sSup D = Lifted.up s ∧ IsLUB (unliftSet D) s := by
  classical
  have hdir := directedOn_unliftSet hD
  refine ⟨Classical.choose (IsDCPO.exists_lub_of_directed (unliftSet D) hne hdir), ?_,
    Classical.choose_spec (IsDCPO.exists_lub_of_directed (unliftSet D) hne hdir)⟩
  change (if h : (unliftSet D).Nonempty ∧ DirectedOn (· ≤ ·) (unliftSet D) then
      Lifted.up (Classical.choose (IsDCPO.exists_lub_of_directed (unliftSet D) h.1 h.2))
    else Lifted.bot) = _
  split_ifs with h
  · rfl
  · exact (h ⟨hne, hdir⟩).elim

/-- `sSup` of a set containing no lifted elements is `⊥`. -/
theorem sSup_eq_bot {α : Type u} [PartialOrder α] [IsDCPO α] {D : Set (Lifted α)}
    (hempty : ¬ (unliftSet D).Nonempty) :
    sSup D = ⊥ := by
  classical
  change (if h : (unliftSet D).Nonempty ∧ DirectedOn (· ≤ ·) (unliftSet D) then
      Lifted.up (Classical.choose (IsDCPO.exists_lub_of_directed (unliftSet D) h.1 h.2))
    else Lifted.bot) = .bot
  split_ifs with h
  · exact (hempty h.1).elim
  · rfl

noncomputable instance {α : Type u} [PartialOrder α] [IsDCPO α] :
    CompletePartialOrder (Lifted α) where
  lubOfDirected D hD := by
    by_cases hne : (unliftSet D).Nonempty
    · obtain ⟨s, hsEq, hsLub⟩ := isLUB_unliftSet_of_sSup hne hD
      rw [hsEq]
      refine ⟨?_, ?_⟩
      · intro x hx
        cases x with
        | bot => exact Le.bot _
        | up a => exact Le.up (hsLub.1 hx)
      · intro y hy
        obtain ⟨a₀, ha₀⟩ := hne
        have hy₀ : Lifted.up a₀ ≤ y := hy ha₀
        cases y with
        | bot => cases hy₀
        | up b =>
          refine Le.up (hsLub.2 fun a ha ↦ ?_)
          exact up_le_up_iff.mp (hy ha)
    · rw [sSup_eq_bot hne]
      refine ⟨?_, fun _ _ ↦ bot_le⟩
      intro x hx
      cases x with
      | bot => exact bot_le
      | up a => exact (hne ⟨a, hx⟩).elim

/-- When `α` is already a `CompletePartialOrder`, `sSup D` for a directed `D : Set (Lifted α)`
with a lifted element equals `Lifted.up (sSup (unliftSet D))`. -/
theorem sSup_eq_up_sSup {α : Type u} [CompletePartialOrder α] {D : Set (Lifted α)}
    (hne : (unliftSet D).Nonempty) (hD : DirectedOn (· ≤ ·) D) :
    sSup D = Lifted.up (sSup (unliftSet D)) := by
  obtain ⟨s, hsEq, hsLub⟩ := isLUB_unliftSet_of_sSup hne hD
  have hdir := directedOn_unliftSet hD
  rw [hsEq, hsLub.unique hdir.isLUB_sSup]

/-- Lifting a Scott-continuous map $f : A \to B$ to a strict Scott-continuous map
$f_\bot : A_\bot \to B_\bot$ (`main.tex:1132-1143`). -/
@[expose]
def map {α β : Type u} [PartialOrder α] [IsDCPO α] [PartialOrder β] [IsDCPO β]
    (f : ScottHom α β) : StrictScottHom (Lifted α) (Lifted β) where
  toFun
    | .bot => .bot
    | .up a => .up (f a)
  map_bot' := rfl
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    by_cases hne : (unliftSet D).Nonempty
    · obtain ⟨s, hsEq, hsLub⟩ := isLUB_unliftSet_of_sSup hne hD
      rw [hsEq]
      have hdir := directedOn_unliftSet hD
      have hflub : IsLUB (f '' unliftSet D) (f s) := f.scottContinuous' hne hdir hsLub
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        cases x with
        | bot => exact Le.bot _
        | up a => exact Le.up (hflub.1 ⟨a, hx, rfl⟩)
      · intro y hy
        obtain ⟨a₀, ha₀⟩ := hne
        have hy₀ : Lifted.up (f a₀) ≤ y := hy ⟨.up a₀, ha₀, rfl⟩
        cases y with
        | bot => cases hy₀
        | up b =>
          refine Le.up (hflub.2 ?_)
          rintro _ ⟨a, ha, rfl⟩
          exact up_le_up_iff.mp (hy ⟨.up a, ha, rfl⟩)
    · rw [sSup_eq_bot hne]
      refine ⟨?_, fun _ _ ↦ bot_le⟩
      rintro _ ⟨x, hx, rfl⟩
      cases x with
      | bot => exact bot_le
      | up a => exact (hne ⟨a, hx⟩).elim

/-- Strict extension $A_\bot \to B$ of a Scott-continuous map $A \to B$ into a pointed dcpo
(`main.tex:1136-1143`). -/
@[expose]
def extend {α : Type u} [PartialOrder α] [IsDCPO α]
    {β : Type u} [CompletePartialOrder β] (f : ScottHom α β) :
    StrictScottHom (Lifted α) β where
  toFun
    | .bot => ⊥
    | .up a => f a
  map_bot' := rfl
  scottContinuous' := by
    rw [CompletePartialOrder.scottContinuous]
    intro D _ hD
    by_cases hne : (unliftSet D).Nonempty
    · obtain ⟨s, hsEq, hsLub⟩ := isLUB_unliftSet_of_sSup hne hD
      rw [hsEq]
      have hdir := directedOn_unliftSet hD
      have hflub : IsLUB (f '' unliftSet D) (f s) := f.scottContinuous' hne hdir hsLub
      refine ⟨?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        cases x with
        | bot => exact bot_le
        | up a => exact hflub.1 ⟨a, hx, rfl⟩
      · intro b hb
        refine hflub.2 ?_
        rintro _ ⟨a, ha, rfl⟩
        exact hb ⟨.up a, ha, rfl⟩
    · rw [sSup_eq_bot hne]
      refine ⟨?_, fun _ _ ↦ bot_le⟩
      rintro _ ⟨x, hx, rfl⟩
      cases x with
      | bot => exact bot_le
      | up a => exact (hne ⟨a, hx⟩).elim

end Lifted

/-- Lifting a pointed dcpo $A$ to $A_\bot$ in `PointedDCPO` (`main.tex:1132-1143`). -/
noncomputable abbrev PointedDCPO.lift (A : PointedDCPO.{u}) : PointedDCPO.{u} :=
  PointedDCPO.of (Lifted A)

/-- Action of lifting on a strict Scott-continuous morphism. -/
@[expose]
def PointedDCPO.liftMap {A B : PointedDCPO.{u}} (f : A ⟶ B) :
    PointedDCPO.lift A ⟶ PointedDCPO.lift B :=
  Lifted.map ⟨f, PointedDCPO.hom_scottContinuous f⟩

@[simp]
lemma PointedDCPO.liftMap_bot {A B : PointedDCPO.{u}} (f : A ⟶ B) :
    PointedDCPO.liftMap f Lifted.bot = Lifted.bot :=
  rfl

@[simp]
lemma PointedDCPO.liftMap_up {A B : PointedDCPO.{u}} (f : A ⟶ B) (a : A) :
    PointedDCPO.liftMap f (Lifted.up a) = Lifted.up (f a) :=
  rfl

/-- Wrapper equipping any type `X` with the discrete partial order (`a ≤ b ↔ a = b`). -/
@[ext]
structure DiscreteOrder (X : Type u) : Type u where
  /-- Underlying element of `X`. -/
  val : X

namespace DiscreteOrder

instance (X : Type u) : PartialOrder (DiscreteOrder X) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

lemma le_iff {X : Type u} {a b : DiscreteOrder X} : a ≤ b ↔ a = b :=
  Iff.rfl

instance (X : Type u) : IsDCPO (DiscreteOrder X) where
  exists_lub_of_directed d hne hd := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, ?_, fun y hy ↦ hy hx⟩
    intro y hy
    obtain ⟨z, _, hxz, hyz⟩ := hd x hx y hy
    have hx' : x = z := hxz
    have hy' : y = z := hyz
    exact hy'.trans hx'.symm

end DiscreteOrder

/-- The flat domain $X_\bot$ on a set $X$ (`main.tex:1144-1148`). -/
abbrev Flat (X : Type u) : Type u :=
  Lifted (DiscreteOrder X)

/-- Any function from a discrete partial order is Scott-continuous. -/
theorem scottContinuous_discrete {X : Type u} {β : Type*} [Preorder β]
    (f : DiscreteOrder X → β) : ScottContinuous f := by
  intro d hne hd a ha
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxa : x = a := ha.1 hx
    rw [hxa]
  · intro b hb
    obtain ⟨x, hx⟩ := hne
    have hxa : x = a := ha.1 hx
    rw [← hxa]
    exact hb ⟨x, hx, rfl⟩

/-- The flat-domain object $X_\bot$ in `PointedDCPO` (`main.tex:1144-1148`). -/
noncomputable abbrev PointedDCPO.flat (X : Type u) : PointedDCPO.{u} :=
  PointedDCPO.of (Flat X)

/-- The flat-domain functor $(-)_\bot : \mathbf{Set} \to \mathbf{DCPO}_{\bot!}$
(`main.tex:1144-1148`). -/
@[expose]
noncomputable def flatDomainFunctor : Type u ⥤ PointedDCPO.{u} where
  obj X := PointedDCPO.flat X
  map f := Lifted.map ⟨fun x ↦ ⟨f x.val⟩, scottContinuous_discrete _⟩
  map_id _ := StrictScottHom.ext (funext fun x ↦ by cases x <;> rfl)
  map_comp _ _ := StrictScottHom.ext (funext fun x ↦ by cases x <;> rfl)

/-- The forgetful functor $U : \mathbf{DCPO}_{\bot!} \to \mathbf{Set}$ (`main.tex:1147-1148`). -/
@[expose]
def forgetPointedDCPOToType : PointedDCPO.{u} ⥤ Type u where
  obj A := A.carrier
  map f := TypeCat.ofHom (fun a ↦ f a)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- Adjunction $(-)_\bot \dashv U : \mathbf{DCPO}_{\bot!} \to \mathbf{Set}$
(`main.tex:1144-1148`). -/
@[expose]
noncomputable def flatDomainAdj : flatDomainFunctor.{u} ⊣ forgetPointedDCPOToType.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A ↦
        { toFun := fun g ↦ TypeCat.ofHom fun x ↦ g (Lifted.up ⟨x⟩)
          invFun := fun f ↦ Lifted.extend ⟨fun x ↦ f x.val, scottContinuous_discrete _⟩
          left_inv := fun g ↦ StrictScottHom.ext (funext fun x ↦ by
            cases x with
            | bot => exact (PointedDCPO.hom_map_bot g).symm
            | up a => rfl)
          right_inv := fun _ ↦ by ext; rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦
        StrictScottHom.ext (funext fun x ↦ by cases x <;> rfl)
      homEquiv_naturality_right := fun _ _ ↦ by
        ext
        rfl }

end Papers.arxiv_2211_01841
