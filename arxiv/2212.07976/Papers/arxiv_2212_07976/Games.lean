module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Paquet, "Bi-invariance for Uniform
   Strategies on Event Structures", arXiv:2212.07976 (v4), https://arxiv.org/abs/2212.07976,
   DOI: https://doi.org/10.46298/entics.10498. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.PUnit
public import Papers.arxiv_2212_07976.DistributiveMonad
public import Papers.arxiv_2212_07976.EventStructure

/-!
# Games Equipped with Bi-Invariant Group Actions

This module formalizes games equipped with negative and positive symmetry group actions coupled
by a group distributive law, their canonical constructions (`trivial`, `empty`, `dual`, `par`,
`bang`), and global/local reindexing maps from Hugo Paquet, "Bi-invariance for Uniform Strategies
on Event Structures" (`arXiv:2212.07976v4`).

## Main declarations

- `Game`: An event structure equipped with negative and positive symmetry groups `Neg` and `Pos`,
  homomorphisms `negAct : Neg →* EventStructure.Aut es` and `posAct : Pos →* EventStructure.Aut es`
  inducing negative and positive actions, and a distributive law `distLaw : GroupDistLaw Neg Pos`
  permuting the two actions (`act_dist`).
- `Game.negActConfig`, `Game.posActConfig`: Explicit configuration-level actions avoiding
  `MulAction` typeclass diamonds when `A.Neg = A.Pos`, with full `@[simp]` API.
- `Game.zappaHom`: Canonical homomorphism `ZappaSzepProduct A.distLaw.toMatchedPair →* Aut A.es`.
- `Game.localNegEquiv`, `Game.localPosEquiv`: Local configuration restriction bijections.
- `Game.ofPermutingSubgroups`, `Game.distLaw_eq_of_faithful`: Factorization of permuting negative
  and positive subgroups of `EventStructure.Aut E` and uniqueness of `distLaw` for faithful actions.
- `Game.trivial`, `Game.empty`, `Game.dual`, `Game.dual_dual`, `Game.par`, `BangNeg`, `Game.bang`:
  Core game constructions and involutivity of duality.
- `Game.swapGame`, `twoNegGame`, `twoNegBangGame`, `erratum_bang_componentwise_not_mulAction`,
  `erratum_bang_componentwise_no_mulAction`: Benchmark games and explicit counterexamples showing
  componentwise multiplication on `\oc A` fails the group-action multiplication law.

## Source correspondence

References `fscd.tex` (`arXiv:2212.07976v4`):
- `§2.2` (games equipped with group actions): `Game`, `Game.zappaHom`,
  `Game.ofPermutingSubgroups`, `Game.distLaw_eq_of_faithful`, `Game.trivial`, `Game.empty`,
  `Game.dual`, `Game.dual_dual`, `Game.par`, `BangNeg`, `Game.bang`.
- `§2.3` (global and local reindexing maps): `Game.negActConfig`, `Game.posActConfig`,
  `Game.localNegEquiv`, `Game.localPosEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2212_07976

universe u

/-! ## Games equipped with group actions -/

/-- A game is an event structure `es` equipped with groups `Neg` and `Pos` acting negatively and
positively via automorphisms `negAct` and `posAct`, together with a group distributive law
`distLaw : GroupDistLaw Neg Pos` permuting the two actions. -/
structure Game : Type (u + 1) where
  /-- The underlying event structure with polarity. -/
  es : EventStructure.{u}
  /-- The group of negative symmetries. -/
  Neg : Type u
  /-- The group of positive symmetries. -/
  Pos : Type u
  /-- Group structure on `Neg`. -/
  [negGroup : Group Neg]
  /-- Group structure on `Pos`. -/
  [posGroup : Group Pos]
  /-- Global action of `Neg` by automorphisms of `es`. -/
  negAct : Neg →* EventStructure.Aut es
  /-- Global action of `Pos` by automorphisms of `es`. -/
  posAct : Pos →* EventStructure.Aut es
  /-- Every negative symmetry induces a negative automorphism of `es`. -/
  isNegAction : IsNegAction negAct
  /-- Every positive symmetry induces a positive automorphism of `es`. -/
  isPosAction : IsPosAction posAct
  /-- Distributive law combinator permuting `Neg` past `Pos`. -/
  distLaw : GroupDistLaw Neg Pos
  /-- Permutation compatibility between the negative and positive actions. -/
  act_dist : ∀ (α : Neg) (β : Pos) (a : es.Event),
    negAct α (posAct β a) = posAct (distLaw (α, β)).1 (negAct (distLaw (α, β)).2 a)

/-- Recover the bundled `Group A.Neg` instance on a `Game` object. -/
instance Game.instGroupNeg (A : Game.{u}) : Group A.Neg :=
  A.negGroup

/-- Recover the bundled `Group A.Pos` instance on a `Game` object. -/
instance Game.instGroupPos (A : Game.{u}) : Group A.Pos :=
  A.posGroup

namespace Game

section ActionAPI

theorem negAct_inv_apply (A : Game.{u}) (α : A.Neg) (a : A.es.Event) :
    A.negAct α⁻¹ (A.negAct α a) = a := by
  simp [map_inv]

theorem negAct_apply_inv (A : Game.{u}) (α : A.Neg) (a : A.es.Event) :
    A.negAct α (A.negAct α⁻¹ a) = a := by
  simp [map_inv]

theorem posAct_inv_apply (A : Game.{u}) (β : A.Pos) (a : A.es.Event) :
    A.posAct β⁻¹ (A.posAct β a) = a := by
  simp [map_inv]

theorem posAct_apply_inv (A : Game.{u}) (β : A.Pos) (a : A.es.Event) :
    A.posAct β (A.posAct β⁻¹ a) = a := by
  simp [map_inv]

/-- Action of a negative symmetry `α : A.Neg` on a configuration `x : Config A.es`. -/
def negActConfig (A : Game.{u}) (α : A.Neg) (x : Config A.es) : Config A.es :=
  A.negAct α • x

/-- Action of a positive symmetry `β : A.Pos` on a configuration `x : Config A.es`. -/
def posActConfig (A : Game.{u}) (β : A.Pos) (x : Config A.es) : Config A.es :=
  A.posAct β • x

theorem negActConfig_def (A : Game.{u}) (α : A.Neg) (x : Config A.es) :
    A.negActConfig α x = A.negAct α • x :=
  rfl

theorem posActConfig_def (A : Game.{u}) (β : A.Pos) (x : Config A.es) :
    A.posActConfig β x = A.posAct β • x :=
  rfl

@[simp]
theorem negActConfig_one (A : Game.{u}) (x : Config A.es) : A.negActConfig 1 x = x := by
  simp [negActConfig]

@[simp]
theorem negActConfig_mul (A : Game.{u}) (α₁ α₂ : A.Neg) (x : Config A.es) :
    A.negActConfig (α₁ * α₂) x = A.negActConfig α₁ (A.negActConfig α₂ x) := by
  simp [negActConfig, mul_smul]

@[simp]
theorem mem_negActConfig_iff (A : Game.{u}) (α : A.Neg) (x : Config A.es) (a : A.es.Event) :
    a ∈ (A.negActConfig α x).1 ↔ A.negAct α⁻¹ a ∈ x.1 := by
  rw [negActConfig, EventStructure.Aut.mem_smul_config_iff, map_inv]

@[simp]
theorem negActConfig_inv_cancel (A : Game.{u}) (α : A.Neg) (x : Config A.es) :
    A.negActConfig α⁻¹ (A.negActConfig α x) = x := by
  rw [← negActConfig_mul, inv_mul_cancel, negActConfig_one]

@[simp]
theorem negActConfig_cancel_inv (A : Game.{u}) (α : A.Neg) (x : Config A.es) :
    A.negActConfig α (A.negActConfig α⁻¹ x) = x := by
  rw [← negActConfig_mul, mul_inv_cancel, negActConfig_one]

@[simp]
theorem negActConfig_empty (A : Game.{u}) (α : A.Neg) :
    A.negActConfig α (Config.empty A.es) = Config.empty A.es := by
  ext a
  simp

theorem negActConfig_mono (A : Game.{u}) (α : A.Neg) {x y : Config A.es} (h : x ≤ y) :
    A.negActConfig α x ≤ A.negActConfig α y :=
  (A.negAct α).hom.mapConfig_mono h

theorem negActConfig_posExt (A : Game.{u}) (α : A.Neg) {x y : Config A.es} (h : x ⊆⁺ y) :
    A.negActConfig α x ⊆⁺ A.negActConfig α y :=
  (A.negAct α).map_posExt h

theorem negActConfig_negExt (A : Game.{u}) (α : A.Neg) {x y : Config A.es} (h : x ⊆⁻ y) :
    A.negActConfig α x ⊆⁻ A.negActConfig α y :=
  (A.negAct α).map_negExt h

@[simp]
theorem posActConfig_one (A : Game.{u}) (x : Config A.es) : A.posActConfig 1 x = x := by
  simp [posActConfig]

@[simp]
theorem posActConfig_mul (A : Game.{u}) (β₁ β₂ : A.Pos) (x : Config A.es) :
    A.posActConfig (β₁ * β₂) x = A.posActConfig β₁ (A.posActConfig β₂ x) := by
  simp [posActConfig, mul_smul]

@[simp]
theorem mem_posActConfig_iff (A : Game.{u}) (β : A.Pos) (x : Config A.es) (a : A.es.Event) :
    a ∈ (A.posActConfig β x).1 ↔ A.posAct β⁻¹ a ∈ x.1 := by
  rw [posActConfig, EventStructure.Aut.mem_smul_config_iff, map_inv]

@[simp]
theorem posActConfig_inv_cancel (A : Game.{u}) (β : A.Pos) (x : Config A.es) :
    A.posActConfig β⁻¹ (A.posActConfig β x) = x := by
  rw [← posActConfig_mul, inv_mul_cancel, posActConfig_one]

@[simp]
theorem posActConfig_cancel_inv (A : Game.{u}) (β : A.Pos) (x : Config A.es) :
    A.posActConfig β (A.posActConfig β⁻¹ x) = x := by
  rw [← posActConfig_mul, mul_inv_cancel, posActConfig_one]

@[simp]
theorem posActConfig_empty (A : Game.{u}) (β : A.Pos) :
    A.posActConfig β (Config.empty A.es) = Config.empty A.es := by
  ext a
  simp

theorem posActConfig_mono (A : Game.{u}) (β : A.Pos) {x y : Config A.es} (h : x ≤ y) :
    A.posActConfig β x ≤ A.posActConfig β y :=
  (A.posAct β).hom.mapConfig_mono h

theorem posActConfig_posExt (A : Game.{u}) (β : A.Pos) {x y : Config A.es} (h : x ⊆⁺ y) :
    A.posActConfig β x ⊆⁺ A.posActConfig β y :=
  (A.posAct β).map_posExt h

theorem posActConfig_negExt (A : Game.{u}) (β : A.Pos) {x y : Config A.es} (h : x ⊆⁻ y) :
    A.posActConfig β x ⊆⁻ A.posActConfig β y :=
  (A.posAct β).map_negExt h

/-- Automorphism-level permutation compatibility between `A.negAct` and `A.posAct`. -/
@[simp]
theorem act_dist_aut (A : Game.{u}) (α : A.Neg) (β : A.Pos) :
    A.negAct α * A.posAct β =
      A.posAct (A.distLaw (α, β)).1 * A.negAct (A.distLaw (α, β)).2 :=
  EventStructure.Aut.ext fun a ↦ A.act_dist α β a

/-- Configuration-level permutation compatibility between `A.negActConfig` and `A.posActConfig`. -/
theorem act_dist_config (A : Game.{u}) (α : A.Neg) (β : A.Pos) (x : Config A.es) :
    A.negActConfig α (A.posActConfig β x) =
      A.posActConfig (A.distLaw (α, β)).1 (A.negActConfig (A.distLaw (α, β)).2 x) := by
  simp only [negActConfig, posActConfig, ← mul_smul, act_dist_aut]

/-- Dual permutation law reordering a positive symmetry followed by a negative symmetry via
`A.distLaw.dual`. -/
@[simp]
theorem act_dist_dual (A : Game.{u}) (β : A.Pos) (α : A.Neg) (a : A.es.Event) :
    A.posAct β (A.negAct α a) =
      A.negAct (A.distLaw.dual (β, α)).1 (A.posAct (A.distLaw.dual (β, α)).2 a) := by
  have h := A.act_dist (A.distLaw.dual (β, α)).1 (A.distLaw.dual (β, α)).2 a
  have hpair : A.distLaw ((A.distLaw.dual (β, α)).1, (A.distLaw.dual (β, α)).2) = (β, α) :=
    A.distLaw.apply_dual_apply (β, α)
  rw [hpair] at h
  exact h.symm

/-- Automorphism-level dual permutation law reordering `A.posAct β * A.negAct α` via
`A.distLaw.dual`. -/
theorem act_dist_dual_aut (A : Game.{u}) (β : A.Pos) (α : A.Neg) :
    A.posAct β * A.negAct α =
      A.negAct (A.distLaw.dual (β, α)).1 * A.posAct (A.distLaw.dual (β, α)).2 :=
  EventStructure.Aut.ext fun a ↦ A.act_dist_dual β α a

/-- Configuration-level dual permutation law reordering `A.posActConfig β` and `A.negActConfig α`.
-/
theorem act_dist_dual_config (A : Game.{u}) (β : A.Pos) (α : A.Neg) (x : Config A.es) :
    A.posActConfig β (A.negActConfig α x) =
      A.negActConfig (A.distLaw.dual (β, α)).1
        (A.posActConfig (A.distLaw.dual (β, α)).2 x) := by
  simp only [negActConfig, posActConfig, ← mul_smul, act_dist_dual_aut]

/-- Canonical group homomorphism from the Zappa--Szép knit product
`ZappaSzepProduct A.distLaw.toMatchedPair` to `EventStructure.Aut A.es`, sending `⟨β, α⟩` to
`A.posAct β * A.negAct α`. -/
def zappaHom (A : Game.{u}) :
    ZappaSzepProduct A.distLaw.toMatchedPair →* EventStructure.Aut A.es :=
  ZappaSzepProduct.lift A.distLaw.toMatchedPair A.posAct A.negAct A.act_dist_aut

@[simp]
theorem zappaHom_apply (A : Game.{u}) (x : ZappaSzepProduct A.distLaw.toMatchedPair) :
    A.zappaHom x = A.posAct x.fst * A.negAct x.snd :=
  ZappaSzepProduct.lift_apply _ _ _ _ x

theorem zappaHom_inl (A : Game.{u}) (β : A.Pos) :
    A.zappaHom (ZappaSzepProduct.inl A.distLaw.toMatchedPair β) = A.posAct β := by
  simp

theorem zappaHom_inr (A : Game.{u}) (α : A.Neg) :
    A.zappaHom (ZappaSzepProduct.inr A.distLaw.toMatchedPair α) = A.negAct α := by
  simp

@[simp]
theorem zappaHom_comp_inl (A : Game.{u}) :
    A.zappaHom.comp (ZappaSzepProduct.inl A.distLaw.toMatchedPair) = A.posAct := by
  ext β a; simp

@[simp]
theorem zappaHom_comp_inr (A : Game.{u}) :
    A.zappaHom.comp (ZappaSzepProduct.inr A.distLaw.toMatchedPair) = A.negAct := by
  ext α a; simp

/-- When both `A.negAct` and `A.posAct` are faithful, `A.zappaHom` embeds the Zappa--Szép
product injectively into `EventStructure.Aut A.es`. -/
theorem zappaHom_injective_of_faithful (A : Game.{u})
    (hN : Function.Injective A.negAct) (hP : Function.Injective A.posAct) :
    Function.Injective A.zappaHom := by
  intro x y hxy
  have h1 : A.posAct x.fst * A.negAct x.snd = A.posAct y.fst * A.negAct y.snd := by
    simpa only [zappaHom_apply] using hxy
  have hcommon : A.posAct (y.fst⁻¹ * x.fst) = A.negAct (y.snd * x.snd⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv]
    calc
      (A.posAct y.fst)⁻¹ * A.posAct x.fst
          = (A.posAct y.fst)⁻¹ * (A.posAct x.fst * A.negAct x.snd) * (A.negAct x.snd)⁻¹ := by
            simp [mul_assoc]
      _ = (A.posAct y.fst)⁻¹ * (A.posAct y.fst * A.negAct y.snd) * (A.negAct x.snd)⁻¹ := by
            rw [h1]
      _ = A.negAct y.snd * (A.negAct x.snd)⁻¹ := by
            simp
  have hpos : IsPosAut (A.posAct (y.fst⁻¹ * x.fst)) := A.isPosAction _
  have hneg : IsNegAut (A.posAct (y.fst⁻¹ * x.fst)) := by
    rw [hcommon]; exact A.isNegAction _
  have hone : A.posAct (y.fst⁻¹ * x.fst) = 1 := eq_one_of_isNegAut_of_isPosAut hneg hpos
  have hfst : x.fst = y.fst := by
    have := hP (hone.trans (map_one A.posAct).symm)
    exact (inv_mul_eq_one.mp this).symm
  have hsnd : x.snd = y.snd := by
    have := hN ((hcommon.symm.trans hone).trans (map_one A.negAct).symm)
    exact (mul_inv_eq_one.mp this).symm
  exact ZappaSzepProduct.ext hfst hsnd

end ActionAPI

/-! ## Local reindexing equivalences -/

section LocalReindexing

/-- Local restriction of `A.negAct α` to a configuration `x : Config A.es` as a bijection onto
`A.negActConfig α x`. -/
def localNegEquiv (A : Game.{u}) (α : A.Neg) (x : Config A.es) :
    x.1 ≃ (A.negActConfig α x).1 where
  toFun a := ⟨A.negAct α a.1, (A.mem_negActConfig_iff α x (A.negAct α a.1)).mpr (by simp)⟩
  invFun b := ⟨A.negAct α⁻¹ b.1, (A.mem_negActConfig_iff α x b.1).mp b.2⟩
  left_inv a := Subtype.ext (by simp)
  right_inv b := Subtype.ext (by simp)

@[simp]
theorem localNegEquiv_apply (A : Game.{u}) (α : A.Neg) (x : Config A.es) (a : x.1) :
    (A.localNegEquiv α x a).1 = A.negAct α a.1 :=
  rfl

@[simp]
theorem localNegEquiv_symm_apply (A : Game.{u}) (α : A.Neg) (x : Config A.es)
    (b : (A.negActConfig α x).1) :
    ((A.localNegEquiv α x).symm b).1 = A.negAct α⁻¹ b.1 :=
  rfl

/-- Compatibility of `A.localNegEquiv` with `EventStructure.Hom.localEquiv`. -/
theorem localNegEquiv_eq_hom_localEquiv (A : Game.{u}) (α : A.Neg) (x : Config A.es)
    (a : x.1) :
    (A.localNegEquiv α x a).1 = ((A.negAct α).hom.localEquiv x a).1 :=
  rfl

/-- Local restriction of `A.posAct β` to a configuration `x : Config A.es` as a bijection onto
`A.posActConfig β x`. -/
def localPosEquiv (A : Game.{u}) (β : A.Pos) (x : Config A.es) :
    x.1 ≃ (A.posActConfig β x).1 where
  toFun b := ⟨A.posAct β b.1, (A.mem_posActConfig_iff β x (A.posAct β b.1)).mpr (by simp)⟩
  invFun c := ⟨A.posAct β⁻¹ c.1, (A.mem_posActConfig_iff β x c.1).mp c.2⟩
  left_inv b := Subtype.ext (by simp)
  right_inv c := Subtype.ext (by simp)

@[simp]
theorem localPosEquiv_apply (A : Game.{u}) (β : A.Pos) (x : Config A.es) (b : x.1) :
    (A.localPosEquiv β x b).1 = A.posAct β b.1 :=
  rfl

@[simp]
theorem localPosEquiv_symm_apply (A : Game.{u}) (β : A.Pos) (x : Config A.es)
    (c : (A.posActConfig β x).1) :
    ((A.localPosEquiv β x).symm c).1 = A.posAct β⁻¹ c.1 :=
  rfl

/-- Compatibility of `A.localPosEquiv` with `EventStructure.Hom.localEquiv`. -/
theorem localPosEquiv_eq_hom_localEquiv (A : Game.{u}) (β : A.Pos) (x : Config A.es)
    (b : x.1) :
    (A.localPosEquiv β x b).1 = ((A.posAct β).hom.localEquiv x b).1 :=
  rfl

end LocalReindexing

/-! ## Permuting subgroups and factorization -/

section PermutingSubgroups

/-- A subgroup of negative automorphisms and a subgroup of positive automorphisms of `E` have
trivial intersection. -/
theorem disjoint_of_neg_pos {E : EventStructure.{u}} (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β) : Disjoint N P :=
  disjoint_iff_inf_le.mpr fun γ ⟨hγN, hγP⟩ ↦
    Subgroup.mem_bot.mpr (eq_one_of_isNegAut_of_isPosAut (hN γ hγN) (hP γ hγP))

/-- Construct a game on `E` from permuting subgroups `N, P ≤ EventStructure.Aut E` consisting of
negative and positive automorphisms respectively. -/
noncomputable def ofPermutingSubgroups {E : EventStructure.{u}}
    (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') : Game.{u} :=
  let hdisj := disjoint_of_neg_pos N P hN hP
  { es := E
    Neg := N
    Pos := P
    negAct := N.subtype
    posAct := P.subtype
    isNegAction := fun α ↦ hN α.1 α.2
    isPosAction := fun β ↦ hP β.1 β.2
    distLaw := GroupDistLaw.ofPermutingSubgroups hdisj hperm
    act_dist := fun α β a ↦ by
      have h := GroupDistLaw.coe_ofPermutingSubgroups_fst_mul_snd hdisj hperm α β
      exact (congrArg (fun γ : EventStructure.Aut E ↦ γ a) h).symm }

@[simp]
theorem ofPermutingSubgroups_es {E : EventStructure.{u}}
    (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    (ofPermutingSubgroups N P hN hP hperm).es = E :=
  rfl

@[simp]
theorem ofPermutingSubgroups_Neg {E : EventStructure.{u}}
    (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    (ofPermutingSubgroups N P hN hP hperm).Neg = N :=
  rfl

@[simp]
theorem ofPermutingSubgroups_Pos {E : EventStructure.{u}}
    (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    (ofPermutingSubgroups N P hN hP hperm).Pos = P :=
  rfl

@[simp]
theorem ofPermutingSubgroups_negAct {E : EventStructure.{u}}
    (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    (ofPermutingSubgroups N P hN hP hperm).negAct = N.subtype :=
  rfl

@[simp]
theorem ofPermutingSubgroups_posAct {E : EventStructure.{u}}
    (N P : Subgroup (EventStructure.Aut E))
    (hN : ∀ α ∈ N, IsNegAut α) (hP : ∀ β ∈ P, IsPosAut β)
    (hperm : ∀ α ∈ N, ∀ β ∈ P, ∃ β' ∈ P, ∃ α' ∈ N, α * β = β' * α') :
    (ofPermutingSubgroups N P hN hP hperm).posAct = P.subtype :=
  rfl

/-- Uniqueness of the distributive law on a game with faithful negative and positive actions:
`A.distLaw (α, β)` is the unique pair `(β', α')` satisfying
`A.negAct α * A.posAct β = A.posAct β' * A.negAct α'`. -/
theorem distLaw_eq_of_faithful (A : Game.{u})
    (hN : Function.Injective A.negAct) (hP : Function.Injective A.posAct)
    (α : A.Neg) (β : A.Pos) (β' : A.Pos) (α' : A.Neg) :
    A.distLaw (α, β) = (β', α') ↔ A.negAct α * A.posAct β = A.posAct β' * A.negAct α' := by
  constructor
  · intro h
    rw [A.act_dist_aut α β, h]
  · intro h
    have hmul : A.zappaHom ⟨(A.distLaw (α, β)).1, (A.distLaw (α, β)).2⟩ =
        A.zappaHom ⟨β', α'⟩ := by
      simp only [zappaHom_apply]
      exact (A.act_dist_aut α β).symm.trans h
    have heq := A.zappaHom_injective_of_faithful hN hP hmul
    exact Prod.ext (congrArg ZappaSzepProduct.fst heq) (congrArg ZappaSzepProduct.snd heq)

/-- Existence and uniqueness of the factorization pair `(β', α')` in a game with faithful
actions. -/
theorem existsUnique_distLaw_of_faithful (A : Game.{u})
    (hN : Function.Injective A.negAct) (hP : Function.Injective A.posAct)
    (α : A.Neg) (β : A.Pos) :
    ∃! p : A.Pos × A.Neg, A.negAct α * A.posAct β = A.posAct p.1 * A.negAct p.2 :=
  ⟨A.distLaw (α, β), A.act_dist_aut α β,
    fun p hp ↦ ((A.distLaw_eq_of_faithful hN hP α β p.1 p.2).mpr hp).symm⟩

end PermutingSubgroups

/-! ## Constructions on games -/

section TrivialAndEmpty

/-- Any event structure viewed as a game with trivial symmetry groups `PUnit`. -/
def trivial (E : EventStructure.{u}) : Game.{u} where
  es := E
  Neg := PUnit.{u + 1}
  Pos := PUnit.{u + 1}
  negAct := 1
  posAct := 1
  isNegAction := fun _ ↦ isNegAut_one E
  isPosAction := fun _ ↦ isPosAut_one E
  distLaw := GroupDistLaw.trivial PUnit.{u + 1} PUnit.{u + 1}
  act_dist := fun _ _ _ ↦ rfl

theorem trivial_es (E : EventStructure.{u}) : (trivial E).es = E :=
  rfl

theorem trivial_Neg (E : EventStructure.{u}) : (trivial E).Neg = PUnit.{u + 1} :=
  rfl

theorem trivial_Pos (E : EventStructure.{u}) : (trivial E).Pos = PUnit.{u + 1} :=
  rfl

@[simp]
theorem trivial_negAct (E : EventStructure.{u}) (α : (trivial E).Neg) :
    (trivial E).negAct α = 1 :=
  rfl

@[simp]
theorem trivial_posAct (E : EventStructure.{u}) (β : (trivial E).Pos) :
    (trivial E).posAct β = 1 :=
  rfl

@[simp]
theorem trivial_distLaw (E : EventStructure.{u}) :
    (trivial E).distLaw = GroupDistLaw.trivial PUnit.{u + 1} PUnit.{u + 1} :=
  rfl

@[simp]
theorem trivial_negActConfig (E : EventStructure.{u}) (α : (trivial E).Neg) (x : Config E) :
    (trivial E).negActConfig α x = x := by
  change (1 : EventStructure.Aut E) • x = x
  exact one_smul _ x

@[simp]
theorem trivial_posActConfig (E : EventStructure.{u}) (β : (trivial E).Pos) (x : Config E) :
    (trivial E).posActConfig β x = x := by
  change (1 : EventStructure.Aut E) • x = x
  exact one_smul _ x

/-- The empty game on `EventStructure.empty` with trivial symmetry. -/
def empty : Game.{u} :=
  trivial EventStructure.empty.{u}

@[simp]
theorem empty_es : empty.{u}.es = EventStructure.empty.{u} :=
  rfl

@[simp]
theorem empty_Neg : empty.{u}.Neg = PUnit.{u + 1} :=
  rfl

@[simp]
theorem empty_Pos : empty.{u}.Pos = PUnit.{u + 1} :=
  rfl

end TrivialAndEmpty

section Dual

/-- The dual game `A⊥` obtained by reversing move polarities, swapping `Neg` and `Pos`, and
dualizing the group distributive law via `invSwap`. -/
def dual (A : Game.{u}) : Game.{u} where
  es := A.es.dual
  Neg := A.Pos
  Pos := A.Neg
  negGroup := A.posGroup
  posGroup := A.negGroup
  negAct := (EventStructure.Aut.dual A.es).toMonoidHom.comp A.posAct
  posAct := (EventStructure.Aut.dual A.es).toMonoidHom.comp A.negAct
  isNegAction := (isNegAction_dual_iff A.posAct).mpr A.isPosAction
  isPosAction := (isPosAction_dual_iff A.negAct).mpr A.isNegAction
  distLaw := A.distLaw.dual
  act_dist := fun β α a ↦ A.act_dist_dual β α a

@[simp]
theorem dual_es (A : Game.{u}) : A.dual.es = A.es.dual :=
  rfl

@[simp]
theorem dual_Neg (A : Game.{u}) : A.dual.Neg = A.Pos :=
  rfl

@[simp]
theorem dual_Pos (A : Game.{u}) : A.dual.Pos = A.Neg :=
  rfl

@[simp]
theorem dual_negAct (A : Game.{u}) :
    A.dual.negAct = (EventStructure.Aut.dual A.es).toMonoidHom.comp A.posAct :=
  rfl

@[simp]
theorem dual_posAct (A : Game.{u}) :
    A.dual.posAct = (EventStructure.Aut.dual A.es).toMonoidHom.comp A.negAct :=
  rfl

@[simp]
theorem dual_distLaw (A : Game.{u}) : A.dual.distLaw = A.distLaw.dual :=
  rfl

/-- Configuration-level negative action in `A.dual` corresponds via `Config.toDual` to positive
action in `A`. -/
@[simp]
theorem dual_negActConfig (A : Game.{u}) (β : A.Pos) (x : Config A.es) :
    A.dual.negActConfig β (Config.toDual A.es x) = Config.toDual A.es (A.posActConfig β x) :=
  rfl

/-- Configuration-level positive action in `A.dual` corresponds via `Config.toDual` to negative
action in `A`. -/
@[simp]
theorem dual_posActConfig (A : Game.{u}) (α : A.Neg) (x : Config A.es) :
    A.dual.posActConfig α (Config.toDual A.es x) = Config.toDual A.es (A.negActConfig α x) :=
  rfl

private lemma heq_aut_hom_of_pol_eq {Event : Type u} (po : PartialOrder Event)
    (fc : ∀ a : Event, {b : Event | @LE.le Event po.toPreorder.toLE b a}.Finite)
    (pol₁ pol₂ : Event → Polarity) (conf : Event → Event → Prop)
    (ci : ∀ a, ¬ conf a a) (cs : ∀ {a b}, conf a b → conf b a)
    (ch : ∀ {a a' b}, @LE.le Event po.toPreorder.toLE a a' → conf a b → conf a' b)
    (hpol : pol₁ = pol₂) {G : Type u} [Group G]
    (g₁ : G →* EventStructure.Aut ⟨Event, po, fc, pol₁, conf, ci, cs, ch⟩)
    (g₂ : G →* EventStructure.Aut ⟨Event, po, fc, pol₂, conf, ci, cs, ch⟩)
    (hg : ∀ α a, g₁ α a = g₂ α a) : HEq g₁ g₂ := by
  subst hpol
  exact heq_of_eq (MonoidHom.ext fun α ↦ EventStructure.Aut.ext fun a ↦ hg α a)

private lemma heq_dual_dual_hom {E : EventStructure.{u}} {G : Type u} [Group G]
    (f : G →* EventStructure.Aut E) :
    HEq ((EventStructure.Aut.dual E.dual).toMonoidHom.comp
      ((EventStructure.Aut.dual E).toMonoidHom.comp f)) f := by
  cases E with
  | mk Event po fc pol conf ci cs ch =>
    have hpol : (fun a ↦ (pol a).dual.dual) = pol :=
      funext fun a ↦ Polarity.dual_dual (pol a)
    exact heq_aut_hom_of_pol_eq po fc _ pol conf ci cs ch hpol _ f fun _ _ ↦ rfl

private lemma game_eq_of_eq {A B : Game.{u}}
    (hes : A.es = B.es) (hNeg : A.Neg = B.Neg) (hPos : A.Pos = B.Pos)
    (hng : HEq A.negGroup B.negGroup) (hpg : HEq A.posGroup B.posGroup)
    (hna : HEq A.negAct B.negAct) (hpa : HEq A.posAct B.posAct)
    (hdl : HEq A.distLaw B.distLaw) : A = B := by
  cases A; cases B
  dsimp only at hes hNeg hPos hng hpg hna hpa hdl
  subst hes hNeg hPos
  cases eq_of_heq hng; cases eq_of_heq hpg
  cases eq_of_heq hna; cases eq_of_heq hpa; cases eq_of_heq hdl
  rfl

/-- Double duality is strictly the identity on games. -/
@[simp]
theorem dual_dual (A : Game.{u}) : A.dual.dual = A :=
  game_eq_of_eq (EventStructure.dual_dual A.es) rfl rfl HEq.rfl HEq.rfl
    (heq_dual_dual_hom A.negAct) (heq_dual_dual_hom A.posAct)
    (heq_of_eq (GroupDistLaw.dual_dual A.distLaw))

end Dual

section Par

/-- Parallel composition `A ∥ B` of two games, with product symmetry groups `A.Neg × B.Neg` and
`A.Pos × B.Pos` and product distributive law `A.distLaw.prod B.distLaw`. -/
def par (A B : Game.{u}) : Game.{u} where
  es := A.es.par B.es
  Neg := A.Neg × B.Neg
  Pos := A.Pos × B.Pos
  negAct := (EventStructure.Aut.par A.es B.es).comp (MonoidHom.prodMap A.negAct B.negAct)
  posAct := (EventStructure.Aut.par A.es B.es).comp (MonoidHom.prodMap A.posAct B.posAct)
  isNegAction := fun ⟨α₁, α₂⟩ ↦ isNegAut_par_iff.mpr ⟨A.isNegAction α₁, B.isNegAction α₂⟩
  isPosAction := fun ⟨β₁, β₂⟩ ↦ isPosAut_par_iff.mpr ⟨A.isPosAction β₁, B.isPosAction β₂⟩
  distLaw := A.distLaw.prod B.distLaw
  act_dist := fun ⟨α₁, α₂⟩ ⟨β₁, β₂⟩ x ↦ by
    cases x with
    | inl a => exact congrArg Sum.inl (A.act_dist α₁ β₁ a)
    | inr b => exact congrArg Sum.inr (B.act_dist α₂ β₂ b)

theorem par_es (A B : Game.{u}) : (A.par B).es = A.es.par B.es :=
  rfl

theorem par_Neg (A B : Game.{u}) : (A.par B).Neg = (A.Neg × B.Neg) :=
  rfl

theorem par_Pos (A B : Game.{u}) : (A.par B).Pos = (A.Pos × B.Pos) :=
  rfl

@[simp]
theorem par_distLaw (A B : Game.{u}) : (A.par B).distLaw = A.distLaw.prod B.distLaw :=
  rfl

@[simp]
theorem par_negAct_inl (A B : Game.{u}) (α : (A.par B).Neg) (a : A.es.Event) :
    (A.par B).negAct α (Sum.inl a) = Sum.inl (A.negAct α.1 a) :=
  rfl

@[simp]
theorem par_negAct_inr (A B : Game.{u}) (α : (A.par B).Neg) (b : B.es.Event) :
    (A.par B).negAct α (Sum.inr b) = Sum.inr (B.negAct α.2 b) :=
  rfl

@[simp]
theorem par_posAct_inl (A B : Game.{u}) (β : (A.par B).Pos) (a : A.es.Event) :
    (A.par B).posAct β (Sum.inl a) = Sum.inl (A.posAct β.1 a) :=
  rfl

@[simp]
theorem par_posAct_inr (A B : Game.{u}) (β : (A.par B).Pos) (b : B.es.Event) :
    (A.par B).posAct β (Sum.inr b) = Sum.inr (B.posAct β.2 b) :=
  rfl

/-- `parConfigEquiv` is equivariant with respect to negative symmetries of `A.par B`. -/
@[simp]
theorem parConfigEquiv_negActConfig (A B : Game.{u}) (α : (A.par B).Neg)
    (z : Config (A.es.par B.es)) :
    parConfigEquiv A.es B.es ((A.par B).negActConfig α z) =
      (A.negActConfig α.1 (parConfigEquiv A.es B.es z).1,
        B.negActConfig α.2 (parConfigEquiv A.es B.es z).2) := by
  refine Prod.ext (Config.ext (Set.ext fun a ↦ ?_)) (Config.ext (Set.ext fun b ↦ ?_))
  · have h1 := (A.par B).mem_negActConfig_iff α z (Sum.inl a)
    have h2 := A.mem_negActConfig_iff α.1 (parConfigEquiv A.es B.es z).1 a
    exact h1.trans h2.symm
  · have h1 := (A.par B).mem_negActConfig_iff α z (Sum.inr b)
    have h2 := B.mem_negActConfig_iff α.2 (parConfigEquiv A.es B.es z).2 b
    exact h1.trans h2.symm

/-- `parConfigEquiv` is equivariant with respect to positive symmetries of `A.par B`. -/
@[simp]
theorem parConfigEquiv_posActConfig (A B : Game.{u}) (β : (A.par B).Pos)
    (z : Config (A.es.par B.es)) :
    parConfigEquiv A.es B.es ((A.par B).posActConfig β z) =
      (A.posActConfig β.1 (parConfigEquiv A.es B.es z).1,
        B.posActConfig β.2 (parConfigEquiv A.es B.es z).2) := by
  refine Prod.ext (Config.ext (Set.ext fun a ↦ ?_)) (Config.ext (Set.ext fun b ↦ ?_))
  · have h1 := (A.par B).mem_posActConfig_iff β z (Sum.inl a)
    have h2 := A.mem_posActConfig_iff β.1 (parConfigEquiv A.es B.es z).1 a
    exact h1.trans h2.symm
  · have h1 := (A.par B).mem_posActConfig_iff β z (Sum.inr b)
    have h2 := B.mem_posActConfig_iff β.2 (parConfigEquiv A.es B.es z).2 b
    exact h1.trans h2.symm

/-- Inverse `parConfigEquiv` equivariance for negative symmetries of `A.par B`. -/
@[simp]
theorem negActConfig_parConfigEquiv_symm (A B : Game.{u}) (α : (A.par B).Neg)
    (x : Config A.es) (y : Config B.es) :
    (A.par B).negActConfig α ((parConfigEquiv A.es B.es).symm (x, y)) =
      (parConfigEquiv A.es B.es).symm (A.negActConfig α.1 x, B.negActConfig α.2 y) := by
  apply (parConfigEquiv A.es B.es).injective
  simp

/-- Inverse `parConfigEquiv` equivariance for positive symmetries of `A.par B`. -/
@[simp]
theorem posActConfig_parConfigEquiv_symm (A B : Game.{u}) (β : (A.par B).Pos)
    (x : Config A.es) (y : Config B.es) :
    (A.par B).posActConfig β ((parConfigEquiv A.es B.es).symm (x, y)) =
      (parConfigEquiv A.es B.es).symm (A.posActConfig β.1 x, B.posActConfig β.2 y) := by
  apply (parConfigEquiv A.es B.es).injective
  simp

end Par

section Bang

/-- Negative symmetry group `Equiv.Perm ℕ ⋊ (ℕ → N)` of the resource modality `\oc A`, endowed
with wreath-product multiplication `(π₁, α₁) * (π₂, α₂) = (π₁ * π₂, i ↦ α₁ (π₂ i) * α₂ i)`. -/
@[ext]
structure BangNeg (N : Type u) : Type u where
  /-- Permutation of copy indices `ℕ`. -/
  perm : Equiv.Perm ℕ
  /-- Fiberwise negative symmetries indexed by copy `ℕ`. -/
  fib : ℕ → N

namespace BangNeg

section GroupInstance

variable {N : Type u} [Group N]

instance instOne : One (BangNeg N) where
  one := ⟨1, fun _ ↦ 1⟩

instance instMul : Mul (BangNeg N) where
  mul g₁ g₂ := ⟨g₁.perm * g₂.perm, fun i ↦ g₁.fib (g₂.perm i) * g₂.fib i⟩

instance instInv : Inv (BangNeg N) where
  inv g := ⟨g.perm⁻¹, fun i ↦ (g.fib (g.perm⁻¹ i))⁻¹⟩

instance instInhabited : Inhabited (BangNeg N) :=
  ⟨1⟩

@[simp]
theorem one_perm : (1 : BangNeg N).perm = 1 :=
  rfl

@[simp]
theorem one_fib (i : ℕ) : (1 : BangNeg N).fib i = 1 :=
  rfl

@[simp]
theorem mul_perm (g₁ g₂ : BangNeg N) : (g₁ * g₂).perm = g₁.perm * g₂.perm :=
  rfl

@[simp]
theorem mul_fib (g₁ g₂ : BangNeg N) (i : ℕ) :
    (g₁ * g₂).fib i = g₁.fib (g₂.perm i) * g₂.fib i :=
  rfl

@[simp]
theorem mk_mul_mk (π₁ π₂ : Equiv.Perm ℕ) (α₁ α₂ : ℕ → N) :
    (⟨π₁, α₁⟩ : BangNeg N) * ⟨π₂, α₂⟩ = ⟨π₁ * π₂, fun i ↦ α₁ (π₂ i) * α₂ i⟩ :=
  rfl

@[simp]
theorem inv_perm (g : BangNeg N) : g⁻¹.perm = g.perm⁻¹ :=
  rfl

@[simp]
theorem inv_fib (g : BangNeg N) (i : ℕ) : g⁻¹.fib i = (g.fib (g.perm⁻¹ i))⁻¹ :=
  rfl

@[simp]
theorem inv_mk (π : Equiv.Perm ℕ) (α : ℕ → N) :
    (⟨π, α⟩ : BangNeg N)⁻¹ = ⟨π⁻¹, fun i ↦ (α (π⁻¹ i))⁻¹⟩ :=
  rfl

/-- Wreath-product group structure on `BangNeg N`. -/
instance instGroup : Group (BangNeg N) where
  mul_assoc g₁ g₂ g₃ := by
    ext i <;> simp [mul_assoc]
  one_mul g := by
    ext i <;> simp
  mul_one g := by
    ext i <;> simp
  inv_mul_cancel g := by
    ext i <;> simp

end GroupInstance

end BangNeg

/-- Group distributive law between `BangNeg N` and `ℕ → P` induced by `lam : GroupDistLaw N P`. -/
def bangDistLaw {N P : Type u} [Group N] [Group P]
    (lam : GroupDistLaw N P) : GroupDistLaw (BangNeg N) (ℕ → P) where
  toFun p :=
    (fun i ↦ (lam (p.1.fib (p.1.perm⁻¹ i), p.2 (p.1.perm⁻¹ i))).1,
     ⟨p.1.perm, fun i ↦ (lam (p.1.fib i, p.2 i)).2⟩)
  unit_left β := by
    refine Prod.ext (funext fun i ↦ ?_) (BangNeg.ext (by simp) (funext fun i ↦ ?_))
    · simp
    · simp
  unit_right g := by
    refine Prod.ext (funext fun i ↦ ?_) (BangNeg.ext (by simp) (funext fun i ↦ ?_))
    · simp
    · simp
  mul_left g₁ g₂ β := by
    refine Prod.ext (funext fun k ↦ ?_) (BangNeg.ext rfl (funext fun i ↦ ?_))
    · dsimp only
      have hpi : g₂.perm (g₂.perm⁻¹ (g₁.perm⁻¹ k)) = g₁.perm⁻¹ k := by simp
      have h := lam.apply_mul_left (g₁.fib (g₁.perm⁻¹ k))
        (g₂.fib (g₂.perm⁻¹ (g₁.perm⁻¹ k))) (β (g₂.perm⁻¹ (g₁.perm⁻¹ k)))
      dsimp only at h
      simp only [BangNeg.mul_perm, BangNeg.mul_fib, mul_inv_rev, Equiv.Perm.coe_mul,
        Function.comp_apply, hpi]
      exact (Prod.ext_iff.mp h).1
    · dsimp only
      have hpi : g₂.perm⁻¹ (g₂.perm i) = i := by simp
      have h := lam.apply_mul_left (g₁.fib (g₂.perm i)) (g₂.fib i) (β i)
      dsimp only at h
      simp only [BangNeg.mul_fib, hpi]
      exact (Prod.ext_iff.mp h).2
  mul_right g β₁ β₂ := by
    refine Prod.ext (funext fun k ↦ ?_) (BangNeg.ext rfl (funext fun i ↦ ?_))
    · dsimp only
      simp only [Pi.mul_apply]
      have h := lam.apply_mul_right (g.fib (g.perm⁻¹ k)) (β₁ (g.perm⁻¹ k)) (β₂ (g.perm⁻¹ k))
      dsimp only at h
      exact (Prod.ext_iff.mp h).1
    · dsimp only
      simp only [Pi.mul_apply]
      have h := lam.apply_mul_right (g.fib i) (β₁ i) (β₂ i)
      dsimp only at h
      exact (Prod.ext_iff.mp h).2

/-- Resource modality `\oc A` for a game `A` whose underlying event structure is negative
(`IsNegativeES A.es`), with `Neg := BangNeg A.Neg`, `Pos := ℕ → A.Pos`, and wreath-product
negative action permuting copies of `A`. -/
def bang (A : Game.{u}) (hA : IsNegativeES A.es) : Game.{u} where
  es := A.es.bang
  Neg := BangNeg A.Neg
  Pos := ℕ → A.Pos
  negAct :=
    { toFun := fun g ↦ EventStructure.bangAut A.es g.perm (fun i ↦ A.negAct (g.fib i))
      map_one' := by
        simpa [map_one] using EventStructure.bangAut_one A.es
      map_mul' := fun g₁ g₂ ↦ by
        rw [EventStructure.bangAut_mul]
        congr 1
        ext i a
        simp }
  posAct :=
    { toFun := fun β ↦ EventStructure.bangAut A.es 1 (fun i ↦ A.posAct (β i))
      map_one' := by
        simpa [map_one] using EventStructure.bangAut_one A.es
      map_mul' := fun β₁ β₂ ↦ by
        rw [EventStructure.bangAut_mul]
        congr 1
        ext i a
        simp }
  isNegAction := fun g ↦ isNegAut_bangAut hA g.perm (fun i ↦ A.isNegAction (g.fib i))
  isPosAction := fun β ↦ isPosAut_bangAut (fun i ↦ A.isPosAction (β i))
  distLaw := bangDistLaw A.distLaw
  act_dist := fun g β ⟨i, a⟩ ↦ by
    change (g.perm i, A.negAct (g.fib i) (A.posAct (β i) a)) =
      (g.perm i, A.posAct (A.distLaw (g.fib (g.perm⁻¹ (g.perm i)),
        β (g.perm⁻¹ (g.perm i)))).1 (A.negAct (A.distLaw (g.fib i, β i)).2 a))
    have hpi : g.perm⁻¹ (g.perm i) = i := by simp
    rw [hpi, A.act_dist (g.fib i) (β i) a]

theorem bang_es (A : Game.{u}) (hA : IsNegativeES A.es) : (A.bang hA).es = A.es.bang :=
  rfl

theorem bang_Neg (A : Game.{u}) (hA : IsNegativeES A.es) : (A.bang hA).Neg = BangNeg A.Neg :=
  rfl

theorem bang_Pos (A : Game.{u}) (hA : IsNegativeES A.es) : (A.bang hA).Pos = (ℕ → A.Pos) :=
  rfl

@[simp]
theorem bang_negAct_apply (A : Game.{u}) (hA : IsNegativeES A.es) (g : BangNeg A.Neg)
    (p : A.es.bang.Event) :
    (A.bang hA).negAct g p = (g.perm p.1, A.negAct (g.fib p.1) p.2) :=
  rfl

@[simp]
theorem bang_posAct_apply (A : Game.{u}) (hA : IsNegativeES A.es) (β : ℕ → A.Pos)
    (p : A.es.bang.Event) :
    (A.bang hA).posAct β p = (p.1, A.posAct (β p.1) p.2) :=
  rfl

@[simp]
theorem bang_distLaw_apply (A : Game.{u}) (hA : IsNegativeES A.es) (g : BangNeg A.Neg)
    (β : ℕ → A.Pos) :
    (A.bang hA).distLaw (g, β) =
      (fun i ↦ (A.distLaw (g.fib (g.perm⁻¹ i), β (g.perm⁻¹ i))).1,
       ⟨g.perm, fun i ↦ (A.distLaw (g.fib i, β i)).2⟩) :=
  rfl

/-- Slicing `bangSlice` commutes with negative symmetries of `A.bang hA` via copy reindexing. -/
@[simp]
theorem bangSlice_negActConfig (A : Game.{u}) (hA : IsNegativeES A.es) (g : BangNeg A.Neg)
    (x : Config A.es.bang) (i : ℕ) :
    EventStructure.bangSlice ((A.bang hA).negActConfig g x) (g.perm i) =
      A.negActConfig (g.fib i) (EventStructure.bangSlice x i) := by
  ext a
  have h1 := (A.bang hA).mem_negActConfig_iff g x (g.perm i, a)
  have h2 := A.mem_negActConfig_iff (g.fib i) (EventStructure.bangSlice x i) a
  have hpi : g.perm⁻¹ (g.perm i) = i := by simp
  have h3 : (A.bang hA).negAct g⁻¹ (g.perm i, a) = (i, A.negAct (g.fib i)⁻¹ a) := by
    refine Prod.ext hpi ?_
    change A.negAct (g.fib (g.perm⁻¹ (g.perm i)))⁻¹ a = A.negAct (g.fib i)⁻¹ a
    rw [hpi]
  rw [h3] at h1
  exact h1.trans h2.symm

/-- Slicing `bangSlice` commutes fiberwise with positive symmetries of `A.bang hA`. -/
@[simp]
theorem bangSlice_posActConfig (A : Game.{u}) (hA : IsNegativeES A.es) (β : ℕ → A.Pos)
    (x : Config A.es.bang) (i : ℕ) :
    EventStructure.bangSlice ((A.bang hA).posActConfig β x) i =
      A.posActConfig (β i) (EventStructure.bangSlice x i) := by
  ext a
  have h1 := (A.bang hA).mem_posActConfig_iff β x (i, a)
  have h2 := A.mem_posActConfig_iff (β i) (EventStructure.bangSlice x i) a
  exact h1.trans h2.symm

end Bang

/-! ## Benchmarks and compiled source erratum -/

section Benchmarks

/-- Homomorphism embedding `Equiv.Perm Bool` into `EventStructure.Aut swapES` by swapping the
left and right copies. -/
def permBoolSwapHom : Equiv.Perm Bool →* EventStructure.Aut swapES where
  toFun σ := EventStructure.Aut.ofOrderConflictEquiv
    { toFun := fun e ↦ ⟨σ e.side, e.kind⟩
      invFun := fun e ↦ ⟨σ⁻¹ e.side, e.kind⟩
      left_inv := fun ⟨s, k⟩ ↦ congrArg (SwapEvent.mk · k) (σ.left_inv s)
      right_inv := fun ⟨s, k⟩ ↦ congrArg (SwapEvent.mk · k) (σ.right_inv s) }
    (fun _ ↦ rfl)
    (fun {e₁ e₂} ↦ by
      change (σ e₁.side = σ e₂.side ∧ (e₁.kind = e₂.kind ∨ e₁.kind = .neg)) ↔
        (e₁.side = e₂.side ∧ (e₁.kind = e₂.kind ∨ e₁.kind = .neg))
      simp only [σ.injective.eq_iff])
    (fun {_ _} ↦ Iff.rfl)
  map_one' := by ext ⟨s, k⟩; rfl
  map_mul' σ₁ σ₂ := by ext ⟨s, k⟩; rfl

private lemma permBoolSwapHom_eq_one_or_swapAut (σ : Equiv.Perm Bool) :
    permBoolSwapHom σ = 1 ∨ permBoolSwapHom σ = swapAut := by
  by_cases h : σ false = false
  · left
    have htrue : σ true = true := by
      rcases Bool.dichotomy (σ true) with ht | ht
      · exact False.elim (Bool.false_ne_true (σ.injective (h.trans ht.symm)))
      · exact ht
    ext ⟨s, k⟩
    change SwapEvent.mk (σ s) k = SwapEvent.mk s k
    refine congrArg (SwapEvent.mk · k) ?_
    cases s <;> [exact h; exact htrue]
  · right
    have hfalse : σ false = true := Bool.eq_true_of_not_eq_false h
    have htrue : σ true = false := by
      rcases Bool.dichotomy (σ true) with ht | ht
      · exact ht
      · exact False.elim (Bool.false_ne_true (σ.injective (hfalse.trans ht.symm)))
    ext ⟨s, k⟩
    change SwapEvent.mk (σ s) k = SwapEvent.mk (!s) k
    refine congrArg (SwapEvent.mk · k) ?_
    cases s <;> [exact hfalse; exact htrue]

/-- Game structure on `swapES` with `Neg = Equiv.Perm Bool` swapping the two copies and trivial
`Pos = PUnit`. -/
def swapGame : Game.{0} where
  es := swapES
  Neg := Equiv.Perm Bool
  Pos := PUnit.{1}
  negAct := permBoolSwapHom
  posAct := 1
  isNegAction := fun σ ↦ by
    rcases permBoolSwapHom_eq_one_or_swapAut σ with h | h
    · rw [h]; exact isNegAut_one swapES
    · rw [h]; exact isNegAut_swapAut
  isPosAction := fun _ ↦ isPosAut_one swapES
  distLaw := GroupDistLaw.trivial (Equiv.Perm Bool) PUnit.{1}
  act_dist := fun _ _ _ ↦ rfl

@[simp]
theorem swapGame_es : swapGame.es = swapES :=
  rfl

/-- The negative action of `swapGame` is faithful. -/
theorem swapGame_negAct_injective : Function.Injective swapGame.negAct := by
  intro σ₁ σ₂ h
  have h' : permBoolSwapHom σ₁ = permBoolSwapHom σ₂ := h
  exact Equiv.ext fun s ↦
    congrArg SwapEvent.side (congrArg (fun γ : EventStructure.Aut swapES ↦ γ ⟨s, .neg⟩) h')

end Benchmarks

end Game

/-- Minimal negative event structure with two discrete minimal negative events indexed by `Bool`.
-/
def twoNegES : EventStructure.{0} where
  Event := Bool
  partialOrder :=
    { le := (· = ·)
      lt := fun _ _ ↦ False
      le_refl := fun _ ↦ rfl
      le_trans := fun _ _ _ ↦ Eq.trans
      lt_iff_le_not_ge := fun a b ↦ by simp [eq_comm]
      le_antisymm := fun _ _ h _ ↦ h }
  finite_causes := fun _ ↦ Set.finite_univ.subset (Set.subset_univ _)
  pol := fun _ ↦ .neg
  conflict := fun _ _ ↦ False
  conflict_irrefl := fun _ h ↦ h
  conflict_symm := fun h ↦ h
  conflict_hereditary := fun _ h ↦ h

/-- `twoNegES` is a negative event structure. -/
theorem isNegativeES_twoNegES : IsNegativeES twoNegES :=
  fun _ _ ↦ rfl

/-- Concrete negative game on `twoNegES` with `Neg = Equiv.Perm Bool` faithfully swapping the two
minimal negative events, `Pos = PUnit.{1}`, and trivial distributive law. -/
def twoNegGame : Game.{0} where
  es := twoNegES
  Neg := Equiv.Perm Bool
  Pos := PUnit.{1}
  negAct :=
    { toFun := fun σ ↦ EventStructure.Aut.ofOrderConflictEquiv σ
        (fun _ ↦ rfl) (fun {a₁ a₂} ↦ σ.injective.eq_iff) (fun {_ _} ↦ Iff.rfl)
      map_one' := by ext a; rfl
      map_mul' := fun _ _ ↦ by ext a; rfl }
  posAct := 1
  isNegAction := fun σ x y hx hxy a ha ↦
    hx a (by by_contra hna; exact Polarity.noConfusion (hxy.2 a ha hna))
  isPosAction := fun _ ↦ isPosAut_one twoNegES
  distLaw := GroupDistLaw.trivial (Equiv.Perm Bool) PUnit.{1}
  act_dist := fun _ _ _ ↦ rfl

theorem twoNegGame_es : twoNegGame.es = twoNegES :=
  rfl

@[simp]
theorem twoNegGame_negAct_apply (σ : Equiv.Perm Bool) (a : Bool) :
    twoNegGame.negAct σ a = σ a :=
  rfl

/-- `twoNegGame` has a negative underlying event structure. -/
theorem isNegativeES_twoNegGame : IsNegativeES twoNegGame.es :=
  isNegativeES_twoNegES

/-- The negative action of `twoNegGame` is faithful. -/
theorem twoNegGame_negAct_injective : Function.Injective twoNegGame.negAct := by
  intro σ₁ σ₂ h
  have h' : twoNegGame.negAct σ₁ = twoNegGame.negAct σ₂ := h
  exact Equiv.ext fun a ↦ congrArg (fun γ : EventStructure.Aut twoNegES ↦ γ a) h'

/-- The replicated game `twoNegGame.bang` is a genuine `Game.{0}` with wreath-product negative
symmetry. -/
def twoNegBangGame : Game.{0} :=
  twoNegGame.bang isNegativeES_twoNegGame

/-- Verification that `twoNegBangGame.negAct` respects the wreath-product multiplication law. -/
theorem twoNegBangGame_negAct_mul (g₁ g₂ : twoNegBangGame.Neg) (p : twoNegBangGame.es.Event) :
    twoNegBangGame.negAct (g₁ * g₂) p = twoNegBangGame.negAct g₁ (twoNegBangGame.negAct g₂ p) := by
  rw [map_mul, EventStructure.Aut.mul_apply]

/-- Compiled source erratum for the resource modality: with componentwise multiplication on
`Equiv.Perm ℕ × (ℕ → twoNegGame.Neg)` (Mathlib's `Prod.instGroup`), the action formula
`(π, α) • (i, a) := (π i, twoNegGame.negAct (α i) a)` fails the group-action multiplication law
`(g₁ * g₂) • p = g₁ • (g₂ • p)`. -/
theorem erratum_bang_componentwise_not_mulAction :
    let act : (Equiv.Perm ℕ × (ℕ → twoNegGame.Neg)) →
        twoNegGame.es.bang.Event → twoNegGame.es.bang.Event :=
      fun g p ↦ (g.1 p.1, twoNegGame.negAct (g.2 p.1) p.2)
    ¬ ∀ (g₁ g₂ : Equiv.Perm ℕ × (ℕ → twoNegGame.Neg)) (p : twoNegGame.es.bang.Event),
      act (g₁ * g₂) p = act g₁ (act g₂ p) := by
  intro act hmul
  let σ : twoNegGame.Neg := (Equiv.swap false true : Equiv.Perm Bool)
  let g₁ : Equiv.Perm ℕ × (ℕ → twoNegGame.Neg) :=
    (1, fun i ↦ if i = 1 then σ else 1)
  let g₂ : Equiv.Perm ℕ × (ℕ → twoNegGame.Neg) :=
    (Equiv.swap 0 1, fun _ ↦ 1)
  have hcontra := hmul g₁ g₂ (0, false)
  have hlhs : act (g₁ * g₂) (0, false) = (1, false) := by
    dsimp only [act, g₁, g₂]
    rw [Prod.fst_mul, Prod.snd_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply,
      Equiv.swap_apply_left, Pi.mul_apply]
    have h0 : ((if (0 : ℕ) = 1 then σ else (1 : twoNegGame.Neg)) * 1) = 1 := by simp
    rw [h0]
    rfl
  have hrhs : act g₁ (act g₂ (0, false)) = (1, true) := by
    dsimp only [act, g₁, g₂]
    rw [Equiv.swap_apply_left, Equiv.Perm.one_apply]
    have h0 : twoNegGame.negAct (1 : twoNegGame.Neg) false = false := rfl
    rw [h0]
    simp only [↓reduceIte]
    rfl
  rw [hlhs, hrhs] at hcontra
  exact Bool.false_ne_true (Prod.ext_iff.mp hcontra).2

/-- No `MulAction` of `Equiv.Perm ℕ × (ℕ → twoNegGame.Neg)` on `twoNegGame.es.bang.Event` can
satisfy `g • (i, a) = (g.1 i, twoNegGame.negAct (g.2 i) a)`. -/
theorem erratum_bang_componentwise_no_mulAction :
    ¬ ∃ m : MulAction (Equiv.Perm ℕ × (ℕ → twoNegGame.Neg)) twoNegGame.es.bang.Event,
      ∀ g p, @HSMul.hSMul _ _ _ (@instHSMul _ _ m.toSMul) g p =
        (g.1 p.1, twoNegGame.negAct (g.2 p.1) p.2) := by
  rintro ⟨m, hm⟩
  refine erratum_bang_componentwise_not_mulAction fun g₁ g₂ p ↦ ?_
  dsimp only
  have h1 := hm (g₁ * g₂) p
  have h2 := hm g₂ p
  have h3 := hm g₁ (g₂ • p)
  exact h1.symm.trans ((m.mul_smul g₁ g₂ p).trans (by rw [h3, h2]))

end Papers.arxiv_2212_07976
