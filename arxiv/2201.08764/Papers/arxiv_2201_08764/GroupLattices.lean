module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Alanka Thomas, "Group lattices
   over division rings A tribute to the renowned Indian Mathematician K.S.S.Nambooripad",
   arXiv:2201.08764 (v1), https://arxiv.org/abs/2201.08764. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.Sublattice

/-!
# Group Lattices, Semilinear Automorphisms, and Projective Semilinear Representations

This module formalizes Section 1 ("Group lattices") of P. G. Romeo and Alanka Thomas,
*Group lattices over division rings* (`arXiv:2201.08764v1`), under standard Lean axioms.

## Main declarations

- `IsGroupLattice`, `GroupLatticeAction`, `GroupSublattice`, `GroupLatticeEquiv`: $G$-lattices,
  $G$-sublattices, $G$-lattice equivalences, and order-isomorphism transport.
- `conjSubgroupLatticeAction`, `normalSubgroupSublattice`, `powerSetGroupLatticeAction`:
  conjugation $G$-lattice on `Subgroup G`, normal-subgroup $G$-sublattice, and power-set
  $G$-lattice on `Set X`.
- `LatticeEquiv`, `latticeAutMulEquivOrderIso`, `GroupLatticeAction.ofAutHom`,
  `GroupLatticeAction.toAutHom`, `groupLatticeActionEquivAutHom`: lattice automorphisms and the
  bijection between $G$-lattices and representations `G →* (L ≃o L)`.
- `SemilinearTrans`, `SemilinearAut`, `linearAutSubgroup`, `linearEquivMulEquivLinearAut`,
  `SemilinearAut.mapSubmodule`: semilinear maps, $\mathrm{SGL}(V)$, $\mathrm{GL}(V)$, companion
  ring automorphisms over a division ring $K$, and induced submodule lattice automorphisms.
- `SemilinearProjectiveRep`, `SemilinearProjectiveRep.Equiv`, `SemilinearProjectiveRep.normalize`,
  `SemilinearProjectiveRep.submoduleLatticeAction`, `IsSemilinearProjectiveGLattice`,
  `IsProjectiveLinearGLattice`, `IsSemilinearGLattice`, `IsLinearGLattice`: semilinear projective
  representations, scalar equivalence, normalization, and submodule $G$-lattice taxonomy.

## Source correspondence

- Definition 1 (lines 56–66): `IsGroupLattice`, `GroupLatticeAction`,
  `GroupSublattice`, `GroupLatticeEquiv`.
- Example 1 & `LN(G)` (lines 68–71): `conjSubgroupLatticeAction`, `normalSubgroupSublattice`,
  `conjSubgroupLatticeAction_smul_eq_self`.
- Example 2 (lines 72–74): `powerSetGroupLatticeAction`.
- Definition 2 & $\mathrm{SGL}(V)$, $\mathrm{GL}(V)$ (lines 76–88): `SemilinearTrans`,
  `SemilinearAut`, `linearAutSubgroup`, `linearEquivMulEquivLinearAut`.
- Definition 3, Definition 4 & equivalence (lines 89–98): `SemilinearProjectiveRep`,
  `SemilinearProjectiveRep.IsSemilinearRep`, `SemilinearProjectiveRep.IsProjectiveLinear`,
  `SemilinearProjectiveRep.IsLinearRep`, `SemilinearProjectiveRep.Equiv`.
- Example 3 (lines 100–104): `SemilinearProjectiveRep.submoduleLatticeAction`,
  `IsSemilinearProjectiveGLattice`, `IsProjectiveLinearGLattice`, `IsSemilinearGLattice`,
  `IsLinearGLattice`.
- Theorem 1 (lines 105–110): `latticeAutMulEquivOrderIso`,
  `GroupLatticeAction.ofAutHom`, `GroupLatticeAction.toAutHom`, `groupLatticeActionEquivAutHom`.

## Formalization Notes

None in Section 1. Note that Definition 3 does not require $\rho(1) = 1$; `exists_oneFactor`
shows $\rho(1)$ is always a $K^\times$-multiple of $1$, so `ρ.submoduleLatticeAction` satisfies
`1 • W = W` unconditionally and $\rho$ is equivalent to `ρ.normalize` with `ρ.normalize 1 = 1`.
-/

public section

namespace Papers.arxiv_2201_08764

/-! ### Group lattices, $G$-sublattices, and $G$-lattice equivalences -/

/-- Typeclass asserting that a group action of `G` on a lattice `L` preserves and reflects `≤` and
distributes over `⊓` and `⊔`. -/
class IsGroupLattice (G L : Type*) [Group G] [Lattice L] [MulAction G L] : Prop where
  /-- Scalar multiplication preserves and reflects `≤`. -/
  le_iff_smul_le : ∀ (g : G) (m n : L), m ≤ n ↔ g • m ≤ g • n
  /-- Scalar multiplication distributes over `⊓`. -/
  smul_inf : ∀ (g : G) (m n : L), g • (m ⊓ n) = g • m ⊓ g • n
  /-- Scalar multiplication distributes over `⊔`. -/
  smul_sup : ∀ (g : G) (m n : L), g • (m ⊔ n) = g • m ⊔ g • n

/-- Bundled group-lattice action of a group `G` on a lattice `L`. -/
structure GroupLatticeAction (G L : Type*) [Group G] [Lattice L] where
  /-- Action map of `G` on `L`. -/
  smul : G → L → L
  /-- Associativity `g(hm) = (gh)m`. -/
  mul_smul : ∀ (g h : G) (m : L), smul g (smul h m) = smul (g * h) m
  /-- Identity law `1m = m`. -/
  one_smul : ∀ (m : L), smul 1 m = m
  /-- Order preservation and reflection `m ≤ n ↔ gm ≤ gn`. -/
  le_iff_smul_le : ∀ (g : G) (m n : L), m ≤ n ↔ smul g m ≤ smul g n
  /-- Preservation of `⊓`. -/
  smul_inf : ∀ (g : G) (m n : L), smul g (m ⊓ n) = smul g m ⊓ smul g n
  /-- Preservation of `⊔`. -/
  smul_sup : ∀ (g : G) (m n : L), smul g (m ⊔ n) = smul g m ⊔ smul g n

namespace GroupLatticeAction

section Lattice

variable {G L : Type*} [Group G] [Lattice L]

@[ext] theorem ext {A₁ A₂ : GroupLatticeAction G L}
    (h : ∀ (g : G) (m : L), A₁.smul g m = A₂.smul g m) : A₁ = A₂ := by
  cases A₁; cases A₂; congr; funext g m; exact h g m

attribute [simp, grind =] mul_smul one_smul smul_inf smul_sup

/-- Acting by `g` and then `g⁻¹` on a group lattice is the identity. -/
@[grind =] theorem inv_smul_smul (A : GroupLatticeAction G L) (g : G) (m : L) :
    A.smul g⁻¹ (A.smul g m) = m := by rw [A.mul_smul, inv_mul_cancel, A.one_smul]

/-- Acting by `g⁻¹` and then `g` on a group lattice is the identity. -/
@[grind =] theorem smul_inv_smul (A : GroupLatticeAction G L) (g : G) (m : L) :
    A.smul g (A.smul g⁻¹ m) = m := by rw [A.mul_smul, mul_inv_cancel, A.one_smul]

@[simp, grind =] theorem smul_le_smul_iff (A : GroupLatticeAction G L) (g : G) {m n : L} :
    A.smul g m ≤ A.smul g n ↔ m ≤ n := (A.le_iff_smul_le g m n).symm

/-- Each group element acts injectively on a group lattice. -/
theorem smul_injective (A : GroupLatticeAction G L) (g : G) : Function.Injective (A.smul g) :=
  Function.LeftInverse.injective (A.inv_smul_smul g)

/-- Each group element acts surjectively on a group lattice. -/
theorem smul_surjective (A : GroupLatticeAction G L) (g : G) : Function.Surjective (A.smul g) :=
  Function.RightInverse.surjective (A.smul_inv_smul g)

/-- Each group element acts bijectively on a group lattice. -/
theorem smul_bijective (A : GroupLatticeAction G L) (g : G) : Function.Bijective (A.smul g) :=
  ⟨A.smul_injective g, A.smul_surjective g⟩

@[simp, grind =] theorem smul_eq_iff (A : GroupLatticeAction G L) (g : G) {m n : L} :
    A.smul g m = A.smul g n ↔ m = n := (A.smul_injective g).eq_iff

/-- Smart constructor building a `GroupLatticeAction` from an order-preserving/reflecting group
action; `smul_inf` and `smul_sup` follow automatically. -/
def ofOrderAction (smul : G → L → L)
    (mul_smul : ∀ (g h : G) (m : L), smul g (smul h m) = smul (g * h) m)
    (one_smul : ∀ m : L, smul 1 m = m)
    (le_iff_smul_le : ∀ (g : G) (m n : L), m ≤ n ↔ smul g m ≤ smul g n) :
    GroupLatticeAction G L :=
  let e (g : G) : L ≃o L :=
    { toFun := smul g, invFun := smul g⁻¹
      left_inv := fun x ↦ by rw [mul_smul, inv_mul_cancel, one_smul]
      right_inv := fun x ↦ by rw [mul_smul, mul_inv_cancel, one_smul]
      map_rel_iff' := (le_iff_smul_le g _ _).symm }
  ⟨smul, mul_smul, one_smul, le_iff_smul_le, fun g ↦ map_inf (e g), fun g ↦ map_sup (e g)⟩

@[simp, grind =] theorem ofOrderAction_smul (smul : G → L → L) (mul_smul) (one_smul)
    (le_iff_smul_le) (g : G) (m : L) :
    (ofOrderAction smul mul_smul one_smul le_iff_smul_le).smul g m = smul g m := by rfl

/-- Smart constructor building a `GroupLatticeAction` from an `⊓`/`⊔`-preserving group action. -/
def ofLatticeAction (smul : G → L → L)
    (mul_smul : ∀ (g h : G) (m : L), smul g (smul h m) = smul (g * h) m)
    (one_smul : ∀ m : L, smul 1 m = m)
    (smul_inf : ∀ (g : G) (m n : L), smul g (m ⊓ n) = smul g m ⊓ smul g n)
    (smul_sup : ∀ (g : G) (m n : L), smul g (m ⊔ n) = smul g m ⊔ smul g n) :
    GroupLatticeAction G L where
  smul := smul
  mul_smul := mul_smul
  one_smul := one_smul
  le_iff_smul_le g m n := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← inf_eq_left] at h ⊢; rw [← smul_inf, h]
    · have h' : smul g⁻¹ (smul g m) ≤ smul g⁻¹ (smul g n) := by
        rw [← inf_eq_left] at h ⊢; rw [← smul_inf, h]
      simpa [mul_smul, one_smul] using h'
  smul_inf := smul_inf
  smul_sup := smul_sup

@[simp, grind =] theorem ofLatticeAction_smul (smul : G → L → L) (mul_smul) (one_smul) (smul_inf)
    (smul_sup) (g : G) (m : L) :
    (ofLatticeAction smul mul_smul one_smul smul_inf smul_sup).smul g m = smul g m := by rfl

variable (G L) in
/-- Bundles `[MulAction G L] [IsGroupLattice G L]` as a `GroupLatticeAction G L`. -/
def ofIsGroupLattice [MulAction G L] [IsGroupLattice G L] : GroupLatticeAction G L :=
  ⟨(· • ·), fun g h m ↦ (SemigroupAction.mul_smul g h m).symm, MulAction.one_smul,
    IsGroupLattice.le_iff_smul_le, IsGroupLattice.smul_inf, IsGroupLattice.smul_sup⟩

@[simp, grind =] theorem ofIsGroupLattice_smul [MulAction G L] [IsGroupLattice G L]
    (g : G) (m : L) : (ofIsGroupLattice G L).smul g m = g • m := by rfl

/-- Underlying `MulAction G L` of `A : GroupLatticeAction G L`. -/
@[instance_reducible] def toMulAction (A : GroupLatticeAction G L) : MulAction G L :=
  { smul := A.smul, one_smul := A.one_smul, mul_smul := fun g h m ↦ (A.mul_smul g h m).symm }

/-- Every `GroupLatticeAction G L` satisfies `IsGroupLattice` for `A.toMulAction`. -/
theorem isGroupLattice (A : GroupLatticeAction G L) : @IsGroupLattice G L _ _ A.toMulAction :=
  let _ : MulAction G L := A.toMulAction
  { le_iff_smul_le := A.le_iff_smul_le, smul_inf := A.smul_inf, smul_sup := A.smul_sup }

@[simp, grind =] theorem smul_bot [OrderBot L] (A : GroupLatticeAction G L) (g : G) :
    A.smul g ⊥ = ⊥ :=
  le_bot_iff.mp ((A.smul_le_smul_iff g⁻¹).mp (by rw [A.inv_smul_smul]; exact bot_le))

@[simp, grind =] theorem smul_top [OrderTop L] (A : GroupLatticeAction G L) (g : G) :
    A.smul g ⊤ = ⊤ :=
  top_le_iff.mp ((A.smul_le_smul_iff g⁻¹).mp (by rw [A.inv_smul_smul]; exact le_top))

end Lattice

end GroupLatticeAction

/-- A $G$-sublattice of a $G$-lattice `(L, A)` is a sublattice closed under the `G`-action. -/
structure GroupSublattice {G L : Type*} [Group G] [Lattice L] (A : GroupLatticeAction G L)
    extends Sublattice L where
  /-- Closure under the `G`-action. -/
  smul_mem' : ∀ (g : G) {m : L}, m ∈ toSublattice → A.smul g m ∈ toSublattice

namespace GroupSublattice

variable {G L : Type*} [Group G] [Lattice L] {A : GroupLatticeAction G L}

/-- `SetLike` instance on `GroupSublattice A`. -/
instance instSetLike : SetLike (GroupSublattice A) L where
  coe S := S.carrier
  coe_injective S₁ S₂ h := by cases S₁; cases S₂; congr; exact SetLike.coe_injective h

@[ext] theorem ext {S₁ S₂ : GroupSublattice A} (h : ∀ m : L, m ∈ S₁ ↔ m ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

@[simp, grind =] theorem mem_toSublattice (S : GroupSublattice A) {m : L} :
    m ∈ S.toSublattice ↔ m ∈ S := (Iff.rfl)

@[simp, grind =] theorem mem_mk (s : Sublattice L) (h) {m : L} :
    m ∈ (mk s h : GroupSublattice A) ↔ m ∈ s := (Iff.rfl)

/-- Membership in a $G$-sublattice is preserved under `A.smul g`. -/
@[simp] theorem smul_mem (S : GroupSublattice A) (g : G) {m : L} (hm : m ∈ S) : A.smul g m ∈ S :=
  S.smul_mem' g hm

/-- `A.smul g m ∈ S` holds if and only if `m ∈ S`. -/
theorem smul_mem_iff (S : GroupSublattice A) (g : G) {m : L} : A.smul g m ∈ S ↔ m ∈ S :=
  ⟨fun h ↦ by simpa using S.smul_mem g⁻¹ h, S.smul_mem g⟩

/-- Suprema preserve membership in a $G$-sublattice. -/
theorem sup_mem (S : GroupSublattice A) {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  S.toSublattice.sup_mem ha hb

/-- Infima preserve membership in a $G$-sublattice. -/
theorem inf_mem (S : GroupSublattice A) {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S :=
  S.toSublattice.inf_mem ha hb

/-- Inherited `Max` on `S`. -/
instance instMaxCoe (S : GroupSublattice A) : Max S where max a b := ⟨a.1 ⊔ b.1, S.sup_mem a.2 b.2⟩

/-- Inherited `Min` on `S`. -/
instance instMinCoe (S : GroupSublattice A) : Min S where min a b := ⟨a.1 ⊓ b.1, S.inf_mem a.2 b.2⟩

@[simp, norm_cast, grind =] theorem coe_sup (S : GroupSublattice A) (a b : S) :
    ((a ⊔ b : S) : L) = (a : L) ⊔ (b : L) := by rfl

@[simp, norm_cast, grind =] theorem coe_inf (S : GroupSublattice A) (a b : S) :
    ((a ⊓ b : S) : L) = (a : L) ⊓ (b : L) := by rfl

/-- Inherited `Lattice` on `S`. -/
instance instLatticeCoe (S : GroupSublattice A) : Lattice S :=
  Subtype.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Inherited `GroupLatticeAction G S` on a $G$-sublattice `S`. -/
def toGroupLatticeAction (S : GroupSublattice A) : GroupLatticeAction G S where
  smul g m := ⟨A.smul g m.1, S.smul_mem g m.2⟩
  mul_smul g h m := Subtype.ext (A.mul_smul g h m.1)
  one_smul m := Subtype.ext (A.one_smul m.1)
  le_iff_smul_le g m n := A.le_iff_smul_le g m.1 n.1
  smul_inf g m n := Subtype.ext (A.smul_inf g m.1 n.1)
  smul_sup g m n := Subtype.ext (A.smul_sup g m.1 n.1)

@[simp, norm_cast, grind =] theorem coe_toGroupLatticeAction_smul (S : GroupSublattice A)
    (g : G) (m : S) : ((S.toGroupLatticeAction.smul g m : S) : L) = A.smul g m := by rfl

end GroupSublattice

/-- Equivariant order isomorphism ($G$-lattice equivalence) between two $G$-lattices. -/
structure GroupLatticeEquiv {G L₁ L₂ : Type*} [Group G] [Lattice L₁] [Lattice L₂]
    (A₁ : GroupLatticeAction G L₁) (A₂ : GroupLatticeAction G L₂) where
  /-- Underlying order isomorphism `L₁ ≃o L₂`. -/
  toOrderIso : L₁ ≃o L₂
  /-- Equivariance with respect to `A₁` and `A₂`. -/
  map_smul' : ∀ (g : G) (m : L₁), toOrderIso (A₁.smul g m) = A₂.smul g (toOrderIso m)

namespace GroupLatticeEquiv

variable {G L₁ L₂ L₃ : Type*} [Group G] [Lattice L₁] [Lattice L₂] [Lattice L₃]
  {A₁ : GroupLatticeAction G L₁} {A₂ : GroupLatticeAction G L₂} {A₃ : GroupLatticeAction G L₃}

/-- `EquivLike` instance on `GroupLatticeEquiv`. -/
instance instEquivLike : EquivLike (GroupLatticeEquiv A₁ A₂) L₁ L₂ where
  coe e := e.toOrderIso
  inv e := e.toOrderIso.symm
  left_inv e := e.toOrderIso.left_inv
  right_inv e := e.toOrderIso.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `OrderIsoClass` instance on `GroupLatticeEquiv`. -/
instance instOrderIsoClass : OrderIsoClass (GroupLatticeEquiv A₁ A₂) L₁ L₂ where
  map_le_map_iff e := e.toOrderIso.map_rel_iff

@[ext] theorem ext {e₁ e₂ : GroupLatticeEquiv A₁ A₂} (h : ∀ m : L₁, e₁ m = e₂ m) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem coe_toOrderIso (e : GroupLatticeEquiv A₁ A₂) : ⇑e.toOrderIso = ⇑e := by rfl

@[simp, grind =] theorem map_smul (e : GroupLatticeEquiv A₁ A₂) (g : G) (m : L₁) :
    e (A₁.smul g m) = A₂.smul g (e m) := e.map_smul' g m

/-- A $G$-lattice equivalence preserves `⊓`. -/
@[grind =] theorem map_inf (e : GroupLatticeEquiv A₁ A₂) (m n : L₁) : e (m ⊓ n) = e m ⊓ e n :=
  InfHomClass.map_inf e m n

/-- A $G$-lattice equivalence preserves `⊔`. -/
@[grind =] theorem map_sup (e : GroupLatticeEquiv A₁ A₂) (m n : L₁) : e (m ⊔ n) = e m ⊔ e n :=
  SupHomClass.map_sup e m n

/-- Identity $G$-lattice equivalence. -/
def refl (A : GroupLatticeAction G L₁) : GroupLatticeEquiv A A := ⟨OrderIso.refl L₁, fun _ _ ↦ rfl⟩

@[simp, grind =] theorem refl_apply (A : GroupLatticeAction G L₁) (m : L₁) : refl A m = m := by rfl

/-- Inverse $G$-lattice equivalence. -/
def symm (e : GroupLatticeEquiv A₁ A₂) : GroupLatticeEquiv A₂ A₁ where
  toOrderIso := e.toOrderIso.symm
  map_smul' g m := e.toOrderIso.injective <| by
    rw [e.toOrderIso.apply_symm_apply, e.map_smul', e.toOrderIso.apply_symm_apply]

@[simp, grind =] theorem symm_toOrderIso (e : GroupLatticeEquiv A₁ A₂) :
    e.symm.toOrderIso = e.toOrderIso.symm := by rfl

@[simp, grind =] theorem apply_symm_apply (e : GroupLatticeEquiv A₁ A₂) (m : L₂) :
    e (e.symm m) = m := e.toOrderIso.apply_symm_apply m

@[simp, grind =] theorem symm_apply_apply (e : GroupLatticeEquiv A₁ A₂) (m : L₁) :
    e.symm (e m) = m := e.toOrderIso.symm_apply_apply m

@[simp] theorem symm_symm (e : GroupLatticeEquiv A₁ A₂) : e.symm.symm = e := by rfl

/-- Composition of $G$-lattice equivalences. -/
def trans (e₁ : GroupLatticeEquiv A₁ A₂) (e₂ : GroupLatticeEquiv A₂ A₃) :
    GroupLatticeEquiv A₁ A₃ where
  toOrderIso := e₁.toOrderIso.trans e₂.toOrderIso
  map_smul' g m := by
    change e₂ (e₁ (A₁.smul g m)) = A₃.smul g (e₂ (e₁ m))
    rw [e₁.map_smul, e₂.map_smul]

@[simp, grind =] theorem trans_apply (e₁ : GroupLatticeEquiv A₁ A₂)
    (e₂ : GroupLatticeEquiv A₂ A₃) (m : L₁) : e₁.trans e₂ m = e₂ (e₁ m) := by rfl

end GroupLatticeEquiv

namespace GroupLatticeAction

variable {G L₁ L₂ : Type*} [Group G] [Lattice L₁] [Lattice L₂]

/-- Transports `A : GroupLatticeAction G L₁` across an order isomorphism `e : L₁ ≃o L₂`. -/
def transfer (A : GroupLatticeAction G L₁) (e : L₁ ≃o L₂) : GroupLatticeAction G L₂ where
  smul g x := e (A.smul g (e.symm x))
  mul_smul g h x := by simp [A.mul_smul]
  one_smul x := by simp
  le_iff_smul_le g x y := by simp
  smul_inf g x y := by simp
  smul_sup g x y := by simp

@[simp, grind =] theorem transfer_smul (A : GroupLatticeAction G L₁) (e : L₁ ≃o L₂) (g : G)
    (x : L₂) : (A.transfer e).smul g x = e (A.smul g (e.symm x)) := by rfl

/-- Canonical $G$-lattice equivalence between `A` and `A.transfer e`. -/
def transferEquiv (A : GroupLatticeAction G L₁) (e : L₁ ≃o L₂) :
    GroupLatticeEquiv A (A.transfer e) :=
  ⟨e, fun _ _ ↦ by simp⟩

@[simp, grind =] theorem transferEquiv_apply (A : GroupLatticeAction G L₁) (e : L₁ ≃o L₂)
    (m : L₁) : A.transferEquiv e m = e m := by rfl

@[simp, grind =] theorem transferEquiv_symm_apply (A : GroupLatticeAction G L₁) (e : L₁ ≃o L₂)
    (x : L₂) : (A.transferEquiv e).symm x = e.symm x := by rfl

end GroupLatticeAction

/-- Any `e : GroupLatticeEquiv A₁ A₂` identifies `A₂` with `A₁.transfer e.toOrderIso`. -/
theorem GroupLatticeEquiv.eq_transfer {G L₁ L₂ : Type*} [Group G] [Lattice L₁] [Lattice L₂]
    {A₁ : GroupLatticeAction G L₁} {A₂ : GroupLatticeAction G L₂} (e : GroupLatticeEquiv A₁ A₂) :
    A₂ = A₁.transfer e.toOrderIso := by
  ext g x; change A₂.smul g x = e (A₁.smul g (e.symm x)); rw [e.map_smul, e.apply_symm_apply]

/-! ### Examples 1 and 2, and representation by lattice automorphisms -/

section ExamplesOneAndTwo

/-- Conjugation $G$-lattice action on `Subgroup G` sending `(g, H)` to `g H g⁻¹`. -/
def conjSubgroupLatticeAction (G : Type*) [Group G] : GroupLatticeAction G (Subgroup G) :=
  GroupLatticeAction.ofOrderAction
    (fun g H ↦ Subgroup.map (MulAut.conj g).toMonoidHom H)
    (fun g h H ↦ by rw [Subgroup.map_map]; congr 1; ext x; simp [MulAut.conj_apply, mul_assoc])
    (fun H ↦ by rw [map_one]; exact Subgroup.map_id H)
    (fun g H₁ H₂ ↦ ⟨Subgroup.map_mono, fun h x hx ↦ by
      rcases Subgroup.mem_map.mp (h (Subgroup.mem_map_of_mem _ hx)) with ⟨y, hy, hyx⟩
      rwa [(MulAut.conj g).injective hyx] at hy⟩)

/-- Explicit formula for `conjSubgroupLatticeAction`. -/
theorem conjSubgroupLatticeAction_smul_def (G : Type*) [Group G] (g : G) (H : Subgroup G) :
    (conjSubgroupLatticeAction G).smul g H = Subgroup.map (MulAut.conj g).toMonoidHom H := by rfl

@[simp, grind =] theorem mem_conjSubgroupLatticeAction_smul {G : Type*} [Group G]
    {g x : G} {H : Subgroup G} :
    x ∈ (conjSubgroupLatticeAction G).smul g H ↔ ∃ h ∈ H, g * h * g⁻¹ = x := by
  simp [conjSubgroupLatticeAction_smul_def, MulAut.conj_apply]

/-- `H : Subgroup G` is normal iff it is fixed by every `g : G` under conjugation. -/
theorem normal_iff_forall_conjSubgroupLatticeAction_smul_eq {G : Type*} [Group G]
    (H : Subgroup G) : H.Normal ↔ ∀ g : G, (conjSubgroupLatticeAction G).smul g H = H :=
  Subgroup.normal_iff_map_conj_eq

@[simp, grind =] theorem conjSubgroupLatticeAction_smul_eq_self {G : Type*} [Group G] (g : G)
    (H : Subgroup G) [H.Normal] : (conjSubgroupLatticeAction G).smul g H = H :=
  Subgroup.Normal.map_conj_eq H g

/-- The $G$-sublattice `LN(G)` of normal subgroups of `G`. -/
def normalSubgroupSublattice (G : Type*) [Group G] :
    GroupSublattice (conjSubgroupLatticeAction G) where
  carrier := {H : Subgroup G | H.Normal}
  supClosed' H₁ h₁ H₂ h₂ :=
    (normal_iff_forall_conjSubgroupLatticeAction_smul_eq (H₁ ⊔ H₂)).mpr fun g ↦ by
      rw [(conjSubgroupLatticeAction G).smul_sup,
        (normal_iff_forall_conjSubgroupLatticeAction_smul_eq H₁).mp h₁ g,
        (normal_iff_forall_conjSubgroupLatticeAction_smul_eq H₂).mp h₂ g]
  infClosed' H₁ h₁ H₂ h₂ :=
    (normal_iff_forall_conjSubgroupLatticeAction_smul_eq (H₁ ⊓ H₂)).mpr fun g ↦ by
      rw [(conjSubgroupLatticeAction G).smul_inf,
        (normal_iff_forall_conjSubgroupLatticeAction_smul_eq H₁).mp h₁ g,
        (normal_iff_forall_conjSubgroupLatticeAction_smul_eq H₂).mp h₂ g]
  smul_mem' g {H} hH := by
    have _ : H.Normal := hH
    change ((conjSubgroupLatticeAction G).smul g H).Normal
    rwa [conjSubgroupLatticeAction_smul_eq_self]

@[simp, grind =] theorem mem_normalSubgroupSublattice {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ normalSubgroupSublattice G ↔ H.Normal := (Iff.rfl)

/-- Power-set $G$-lattice action on `Set X` for a $G$-set `X`, sending `(g, s)` to
`(g • ·) '' s`. -/
def powerSetGroupLatticeAction (G X : Type*) [Group G] [MulAction G X] :
    GroupLatticeAction G (Set X) :=
  GroupLatticeAction.ofOrderAction (fun g s ↦ (g • ·) '' s)
    (fun g h s ↦ by rw [Set.image_image]; simp [mul_smul]) (fun s ↦ by simp)
    (fun g s t ↦ ⟨Set.image_mono, fun h x hx ↦ by
      rcases h ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
      exact MulAction.injective g hyx ▸ hy⟩)

@[simp, grind =] theorem powerSetGroupLatticeAction_smul (G X : Type*) [Group G] [MulAction G X]
    (g : G) (s : Set X) : (powerSetGroupLatticeAction G X).smul g s = (g • ·) '' s := by rfl

/-- Membership characterization for `powerSetGroupLatticeAction`. -/
@[grind =] theorem mem_powerSetGroupLatticeAction_smul {G X : Type*} [Group G] [MulAction G X]
    {g : G} {s : Set X} {x : X} :
    x ∈ (powerSetGroupLatticeAction G X).smul g s ↔ ∃ a ∈ s, g • a = x := Set.mem_image _ _ _

end ExamplesOneAndTwo

section LatticeAutAndTheoremOne

/-- Algebraic lattice isomorphism between `L₁` and `L₂`: a bijection preserving `⊓` and `⊔`. -/
structure LatticeEquiv (L₁ L₂ : Type*) [Lattice L₁] [Lattice L₂] extends L₁ ≃ L₂ where
  /-- Preservation of `⊓`. -/
  map_inf' : ∀ a b : L₁, toEquiv (a ⊓ b) = toEquiv a ⊓ toEquiv b
  /-- Preservation of `⊔`. -/
  map_sup' : ∀ a b : L₁, toEquiv (a ⊔ b) = toEquiv a ⊔ toEquiv b

namespace LatticeEquiv

variable {L L₁ L₂ : Type*} [Lattice L] [Lattice L₁] [Lattice L₂]

/-- `EquivLike` instance on `LatticeEquiv`. -/
instance instEquivLike : EquivLike (LatticeEquiv L₁ L₂) L₁ L₂ where
  coe f := f.toEquiv
  inv f := f.toEquiv.symm
  left_inv f := f.toEquiv.left_inv
  right_inv f := f.toEquiv.right_inv
  coe_injective' f₁ f₂ h _ := by cases f₁; cases f₂; congr; exact Equiv.coe_fn_injective h

/-- `LatticeHomClass` instance on `LatticeEquiv`. -/
instance instLatticeHomClass : LatticeHomClass (LatticeEquiv L₁ L₂) L₁ L₂ where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'

@[ext] theorem ext {f₁ f₂ : LatticeEquiv L₁ L₂} (h : ∀ x : L₁, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

/-- Converts `LatticeEquiv L₁ L₂` into `L₁ ≃o L₂`. -/
@[expose] def toOrderIso' (f : LatticeEquiv L₁ L₂) : L₁ ≃o L₂ where
  toEquiv := f.toEquiv
  map_rel_iff' {a b} := by
    rw [← inf_eq_left, ← inf_eq_left (a := a), ← f.toEquiv.injective.eq_iff]
    exact (f.map_inf' a b).symm ▸ Iff.rfl

@[simp, grind =] theorem toOrderIso'_apply (f : LatticeEquiv L₁ L₂) (x : L₁) :
    f.toOrderIso' x = f x := by rfl

/-- Converts `L₁ ≃o L₂` into `LatticeEquiv L₁ L₂`. -/
@[expose] def ofOrderIso (e : L₁ ≃o L₂) : LatticeEquiv L₁ L₂ :=
  ⟨e.toEquiv, map_inf e, map_sup e⟩

@[simp, grind =] theorem ofOrderIso_apply (e : L₁ ≃o L₂) (x : L₁) : ofOrderIso e x = e x := by rfl

/-- Group structure on `LatticeEquiv L L` (`Aut L`) under composition. -/
instance instGroup : Group (LatticeEquiv L L) where
  mul f g := ⟨g.toEquiv.trans f.toEquiv, fun a b ↦ by simp [g.map_inf', f.map_inf'],
    fun a b ↦ by simp [g.map_sup', f.map_sup']⟩
  one := ⟨Equiv.refl L, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  inv f := ofOrderIso f.toOrderIso'.symm
  mul_assoc _ _ _ := by rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel f := ext f.toEquiv.left_inv

@[simp, grind =] theorem one_apply (x : L) : (1 : LatticeEquiv L L) x = x := by rfl
@[simp, grind =] theorem mul_apply (f g : LatticeEquiv L L) (x : L) : (f * g) x = f (g x) := by rfl

end LatticeEquiv

/-- Canonical bijection between `LatticeEquiv L₁ L₂` and `L₁ ≃o L₂`. -/
def latticeEquivOrderIso (L₁ L₂ : Type*) [Lattice L₁] [Lattice L₂] :
    LatticeEquiv L₁ L₂ ≃ (L₁ ≃o L₂) :=
  ⟨LatticeEquiv.toOrderIso', LatticeEquiv.ofOrderIso, fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

@[simp, grind =] theorem latticeEquivOrderIso_apply {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (f : LatticeEquiv L₁ L₂) : latticeEquivOrderIso L₁ L₂ f = f.toOrderIso' := by rfl

@[simp, grind =] theorem latticeEquivOrderIso_symm_apply {L₁ L₂ : Type*} [Lattice L₁] [Lattice L₂]
    (e : L₁ ≃o L₂) : (latticeEquivOrderIso L₁ L₂).symm e = LatticeEquiv.ofOrderIso e := by rfl

/-- Canonical group isomorphism `LatticeEquiv L L ≃* (L ≃o L)`. -/
def latticeAutMulEquivOrderIso (L : Type*) [Lattice L] : LatticeEquiv L L ≃* (L ≃o L) :=
  { latticeEquivOrderIso L L with map_mul' := fun _ _ ↦ by ext; rfl }

@[simp, grind =] theorem latticeAutMulEquivOrderIso_apply {L : Type*} [Lattice L]
    (f : LatticeEquiv L L) : latticeAutMulEquivOrderIso L f = f.toOrderIso' := by rfl

@[simp, grind =] theorem latticeAutMulEquivOrderIso_symm_apply {L : Type*} [Lattice L]
    (e : L ≃o L) : (latticeAutMulEquivOrderIso L).symm e = LatticeEquiv.ofOrderIso e := by rfl

namespace GroupLatticeAction

variable {G L : Type*} [Group G] [Lattice L]

/-- Constructs a `GroupLatticeAction G L` from a representation `ρ : G →* (L ≃o L)`. -/
def ofAutHom (ρ : G →* (L ≃o L)) : GroupLatticeAction G L where
  smul g m := ρ g m
  mul_smul g h m := by simp [map_mul, RelIso.mul_apply]
  one_smul m := by simp [map_one]
  le_iff_smul_le g m n := (ρ g).le_iff_le.symm
  smul_inf g m n := map_inf (ρ g) m n
  smul_sup g m n := map_sup (ρ g) m n

@[simp, grind =] theorem ofAutHom_smul (ρ : G →* (L ≃o L)) (g : G) (m : L) :
    (ofAutHom ρ).smul g m = ρ g m := by rfl

/-- Constructs the representation `G →* (L ≃o L)` induced by `A : GroupLatticeAction G L`. -/
def toAutHom (A : GroupLatticeAction G L) : G →* (L ≃o L) where
  toFun g :=
    { toFun := A.smul g, invFun := A.smul g⁻¹
      left_inv := A.inv_smul_smul g, right_inv := A.smul_inv_smul g
      map_rel_iff' := A.smul_le_smul_iff g }
  map_one' := by ext m; exact A.one_smul m
  map_mul' g h := by ext m; exact (A.mul_smul g h m).symm

@[simp, grind =] theorem toAutHom_apply_apply (A : GroupLatticeAction G L) (g : G) (m : L) :
    A.toAutHom g m = A.smul g m := by rfl

@[simp, grind =] theorem toAutHom_symm_apply (A : GroupLatticeAction G L) (g : G) (m : L) :
    (A.toAutHom g).symm m = A.smul g⁻¹ m := by rfl

@[simp, grind =] theorem toAutHom_ofAutHom (ρ : G →* (L ≃o L)) : (ofAutHom ρ).toAutHom = ρ := by
  ext g m; rfl

@[simp, grind =] theorem ofAutHom_toAutHom (A : GroupLatticeAction G L) :
    ofAutHom A.toAutHom = A := by ext g m; rfl

end GroupLatticeAction

/-- Bijection between $G$-lattice actions on `L` and group representations `G →* (L ≃o L)`. -/
def groupLatticeActionEquivAutHom (G L : Type*) [Group G] [Lattice L] :
    GroupLatticeAction G L ≃ (G →* (L ≃o L)) :=
  ⟨GroupLatticeAction.toAutHom, GroupLatticeAction.ofAutHom,
    GroupLatticeAction.ofAutHom_toAutHom, GroupLatticeAction.toAutHom_ofAutHom⟩

@[simp, grind =] theorem groupLatticeActionEquivAutHom_apply {G L : Type*} [Group G] [Lattice L]
    (A : GroupLatticeAction G L) : groupLatticeActionEquivAutHom G L A = A.toAutHom := by rfl

@[simp, grind =] theorem groupLatticeActionEquivAutHom_symm_apply {G L : Type*} [Group G]
    [Lattice L] (ρ : G →* (L ≃o L)) :
    (groupLatticeActionEquivAutHom G L).symm ρ = GroupLatticeAction.ofAutHom ρ := by rfl

end LatticeAutAndTheoremOne

/-! ### Semilinear transformations, $\mathrm{SGL}(V)$, and $\mathrm{GL}(V)$ -/

/-- Inner ring automorphism `a ↦ c * a * c⁻¹` associated with `c : Kˣ` in a division ring `K`. -/
def unitsConjRingEquiv {K : Type*} [DivisionRing K] (c : Kˣ) : K ≃+* K where
  toFun a := (c : K) * a * (↑c⁻¹ : K)
  invFun a := (↑c⁻¹ : K) * a * (c : K)
  left_inv a := by
    simp only [← mul_assoc, Units.inv_mul, one_mul]; rw [mul_assoc, Units.inv_mul, mul_one]
  right_inv a := by
    simp only [← mul_assoc, Units.mul_inv, one_mul]; rw [mul_assoc, Units.mul_inv, mul_one]
  map_mul' a b := by
    calc (c : K) * (a * b) * (↑c⁻¹ : K)
        = (c : K) * a * ((↑c⁻¹ : K) * (c : K) * b) * (↑c⁻¹ : K) := by simp [mul_assoc]
      _ = ((c : K) * a * (↑c⁻¹ : K)) * ((c : K) * b * (↑c⁻¹ : K)) := by simp only [mul_assoc]
  map_add' a b := by rw [mul_add, add_mul]

@[simp, grind =] theorem unitsConjRingEquiv_apply {K : Type*} [DivisionRing K] (c : Kˣ) (a : K) :
    unitsConjRingEquiv c a = (c : K) * a * (↑c⁻¹ : K) := by rfl

@[simp, grind =] theorem unitsConjRingEquiv_symm {K : Type*} [DivisionRing K] (c : Kˣ) :
    (unitsConjRingEquiv c).symm = unitsConjRingEquiv c⁻¹ := by ext a; rfl

@[simp, grind =] theorem unitsConjRingEquiv_one {K : Type*} [DivisionRing K] :
    unitsConjRingEquiv (1 : Kˣ) = RingEquiv.refl K := by ext a; simp

/-- Semilinear transformation on a left module `V` over a division ring `K`. -/
structure SemilinearTrans (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    extends V →+ V where
  /-- Existence of a companion ring automorphism of `K`. -/
  exists_ringAut : ∃ θ : K ≃+* K, ∀ (a : K) (v : V), toAddMonoidHom (a • v) = θ a • toAddMonoidHom v

namespace SemilinearTrans

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- `FunLike` coercion on `SemilinearTrans K V`. -/
instance instFunLike : FunLike (SemilinearTrans K V) V V where
  coe f := f.toAddMonoidHom
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance on `SemilinearTrans K V`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (SemilinearTrans K V) V V where
  map_add f := f.toAddMonoidHom.map_add'
  map_zero f := f.toAddMonoidHom.map_zero'

@[ext] theorem ext {f₁ f₂ : SemilinearTrans K V} (h : ∀ v : V, f₁ v = f₂ v) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =] theorem coe_toAddMonoidHom (f : SemilinearTrans K V) :
    ⇑f.toAddMonoidHom = ⇑f := by rfl

/-- Constructs `SemilinearTrans K V` from `f : V →+ V` and `θ : K ≃+* K`. -/
def mk' (f : V →+ V) (θ : K ≃+* K) (h : ∀ (a : K) (v : V), f (a • v) = θ a • f v) :
    SemilinearTrans K V := ⟨f, ⟨θ, h⟩⟩

@[simp, grind =] theorem mk'_apply (f : V →+ V) (θ : K ≃+* K) (h) (v : V) :
    mk' f θ h v = f v := by rfl

/-- Embeds `V →ₗ[K] V` into `SemilinearTrans K V`. -/
def ofLinearMap (f : V →ₗ[K] V) : SemilinearTrans K V :=
  mk' f.toAddMonoidHom (RingEquiv.refl K) f.map_smul

@[simp, grind =] theorem ofLinearMap_apply (f : V →ₗ[K] V) (v : V) : ofLinearMap f v = f v := by rfl

/-- Identity semilinear transformation on `V`. -/
def id : SemilinearTrans K V := ofLinearMap LinearMap.id

@[simp, grind =] theorem id_apply (v : V) : (id : SemilinearTrans K V) v = v := by rfl

/-- Composition of semilinear transformations on `V`. -/
def comp (f g : SemilinearTrans K V) : SemilinearTrans K V where
  toAddMonoidHom := f.toAddMonoidHom.comp g.toAddMonoidHom
  exists_ringAut := by
    rcases f.exists_ringAut with ⟨θ₁, h₁⟩; rcases g.exists_ringAut with ⟨θ₂, h₂⟩
    refine ⟨θ₁ * θ₂, fun a v ↦ ?_⟩
    change f.toAddMonoidHom (g.toAddMonoidHom (a • v)) =
      θ₁ (θ₂ a) • f.toAddMonoidHom (g.toAddMonoidHom v)
    rw [h₂, h₁]

@[simp, grind =] theorem comp_apply (f g : SemilinearTrans K V) (v : V) : f.comp g v = f (g v) :=
  by rfl

end SemilinearTrans

/-- Semilinear automorphism of a left module `V` over a division ring `K` ($\mathrm{SGL}(V)$). -/
structure SemilinearAut (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V]
    extends V ≃+ V where
  /-- Existence of a companion ring automorphism of `K`. -/
  exists_ringAut : ∃ θ : K ≃+* K, ∀ (a : K) (v : V), toAddEquiv (a • v) = θ a • toAddEquiv v

namespace SemilinearAut

section General

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- `EquivLike` coercion on `SemilinearAut K V`. -/
instance instEquivLike : EquivLike (SemilinearAut K V) V V where
  coe f := f.toAddEquiv
  inv f := f.toAddEquiv.symm
  left_inv f := f.toAddEquiv.left_inv
  right_inv f := f.toAddEquiv.right_inv
  coe_injective' f₁ f₂ h _ := by cases f₁; cases f₂; congr; exact DFunLike.coe_injective h

/-- `AddEquivClass` instance on `SemilinearAut K V`. -/
instance instAddEquivClass : AddEquivClass (SemilinearAut K V) V V where
  map_add f := f.toAddEquiv.map_add'

@[ext] theorem ext {f₁ f₂ : SemilinearAut K V} (h : ∀ v : V, f₁ v = f₂ v) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp, grind =] theorem coe_toAddEquiv (f : SemilinearAut K V) : ⇑f.toAddEquiv = ⇑f := by rfl

/-- Constructs `SemilinearAut K V` from `e : V ≃+ V` and `θ : K ≃+* K`. -/
@[expose] def mk' (e : V ≃+ V) (θ : K ≃+* K) (h : ∀ (a : K) (v : V), e (a • v) = θ a • e v) :
    SemilinearAut K V := ⟨e, ⟨θ, h⟩⟩

@[simp, grind =] theorem mk'_apply (e : V ≃+ V) (θ : K ≃+* K) (h) (v : V) :
    mk' e θ h v = e v := by rfl

/-- Inverse of a semilinear automorphism. -/
@[expose] def symm (f : SemilinearAut K V) : SemilinearAut K V where
  toAddEquiv := f.toAddEquiv.symm
  exists_ringAut := by
    rcases f.exists_ringAut with ⟨θ, hθ⟩
    refine ⟨θ.symm, fun a v ↦ f.toAddEquiv.injective ?_⟩
    rw [f.toAddEquiv.apply_symm_apply, hθ, RingEquiv.apply_symm_apply,
      f.toAddEquiv.apply_symm_apply]

@[simp, grind =] theorem mk'_symm_apply (e : V ≃+ V) (θ : K ≃+* K) (h) (v : V) :
    (mk' e θ h).symm v = e.symm v := by rfl

/-- Embeds `V ≃ₗ[K] V` into `SemilinearAut K V`. -/
@[expose] def ofLinearEquiv (e : V ≃ₗ[K] V) : SemilinearAut K V :=
  mk' e.toAddEquiv (RingEquiv.refl K) e.map_smul

@[simp, grind =] theorem ofLinearEquiv_apply (e : V ≃ₗ[K] V) (v : V) : ofLinearEquiv e v = e v :=
  by rfl

@[simp, grind =] theorem ofLinearEquiv_symm_apply (e : V ≃ₗ[K] V) (v : V) :
    (ofLinearEquiv e).symm v = e.symm v := by rfl

/-- Underlying `SemilinearTrans K V` of `f : SemilinearAut K V`. -/
def toSemilinearTrans (f : SemilinearAut K V) : SemilinearTrans K V :=
  ⟨f.toAddEquiv.toAddMonoidHom, f.exists_ringAut⟩

@[simp, grind =] theorem toSemilinearTrans_apply (f : SemilinearAut K V) (v : V) :
    f.toSemilinearTrans v = f v := by rfl

/-- Upgrades a bijective `SemilinearTrans K V` to `SemilinearAut K V`. -/
noncomputable def ofBijective (f : SemilinearTrans K V) (hf : Function.Bijective f) :
    SemilinearAut K V := ⟨AddEquiv.ofBijective f.toAddMonoidHom hf, f.exists_ringAut⟩

@[simp, grind =] theorem ofBijective_apply (f : SemilinearTrans K V) (hf : Function.Bijective f)
    (v : V) : ofBijective f hf v = f v := by rfl

/-- Group structure on `SemilinearAut K V` ($\mathrm{SGL}(V)$) under composition. -/
instance instGroup : Group (SemilinearAut K V) where
  mul f g :=
    { toAddEquiv := g.toAddEquiv.trans f.toAddEquiv
      exists_ringAut := by
        rcases f.exists_ringAut with ⟨θ₁, h₁⟩; rcases g.exists_ringAut with ⟨θ₂, h₂⟩
        refine ⟨θ₁ * θ₂, fun a v ↦ ?_⟩
        change f.toAddEquiv (g.toAddEquiv (a • v)) = θ₁ (θ₂ a) • f.toAddEquiv (g.toAddEquiv v)
        rw [h₂, h₁] }
  one := mk' (AddEquiv.refl V) (RingEquiv.refl K) (fun _ _ ↦ rfl)
  inv := SemilinearAut.symm
  mul_assoc _ _ _ := by rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel f := ext f.toAddEquiv.left_inv

@[simp, grind =] theorem one_apply (v : V) : (1 : SemilinearAut K V) v = v := by rfl
@[simp, grind =] theorem mul_apply (f g : SemilinearAut K V) (v : V) : (f * g) v = f (g v) := by rfl
theorem inv_eq_symm (f : SemilinearAut K V) : f⁻¹ = f.symm := by rfl
@[simp, grind =] theorem symm_apply_self (f : SemilinearAut K V) (v : V) : f.symm (f v) = v :=
  f.toAddEquiv.symm_apply_apply v
@[simp, grind =] theorem apply_symm_self (f : SemilinearAut K V) (v : V) : f (f.symm v) = v :=
  f.toAddEquiv.apply_symm_apply v
@[simp, grind =] theorem inv_apply_self (f : SemilinearAut K V) (v : V) : f⁻¹ (f v) = v :=
  f.symm_apply_self v
@[simp, grind =] theorem apply_inv_self (f : SemilinearAut K V) (v : V) : f (f⁻¹ v) = v :=
  f.apply_symm_self v

/-- `f 0 = 0` for `f : SemilinearAut K V`. -/
@[simp, grind =] theorem map_zero (f : SemilinearAut K V) : f 0 = 0 := _root_.map_zero f

/-- `f (u + v) = f u + f v` for `f : SemilinearAut K V`. -/
@[simp, grind =] theorem map_add (f : SemilinearAut K V) (u v : V) : f (u + v) = f u + f v :=
  _root_.map_add f u v

/-- `f (-v) = -f v` for `f : SemilinearAut K V`. -/
@[simp, grind =] theorem map_neg (f : SemilinearAut K V) (v : V) : f (-v) = -f v :=
  _root_.map_neg f v

/-- `f (u - v) = f u - f v` for `f : SemilinearAut K V`. -/
@[simp, grind =] theorem map_sub (f : SemilinearAut K V) (u v : V) : f (u - v) = f u - f v :=
  _root_.map_sub f u v

/-- `f v = 0 ↔ v = 0` for `f : SemilinearAut K V`. -/
@[grind =] theorem eq_zero_iff (f : SemilinearAut K V) {v : V} : f v = 0 ↔ v = 0 :=
  map_eq_zero_iff f f.toAddEquiv.injective

/-- Multiplicative action of `Kˣ` on `SemilinearAut K V` via `(c • f) v = (c : K) • f v`. -/
instance instUnitsMulAction : MulAction Kˣ (SemilinearAut K V) where
  smul c f :=
    { toAddEquiv :=
        { toFun := fun v ↦ (c : K) • f v
          invFun := fun v ↦ f.symm ((↑c⁻¹ : K) • v)
          left_inv := fun v ↦ by simp [← mul_smul]
          right_inv := fun v ↦ by simp [← mul_smul]
          map_add' := fun u v ↦ by rw [f.map_add, smul_add] }
      exists_ringAut := by
        rcases f.exists_ringAut with ⟨θ, hθ⟩
        refine ⟨unitsConjRingEquiv c * θ, fun a v ↦ ?_⟩
        change (c : K) • f.toAddEquiv (a • v) =
          ((c : K) * θ a * (↑c⁻¹ : K)) • ((c : K) • f.toAddEquiv v)
        rw [hθ, smul_smul, smul_smul, mul_assoc, mul_assoc, Units.inv_mul, mul_one] }
  one_smul f := ext fun v ↦ one_smul K (f v)
  mul_smul c₁ c₂ f := ext fun v ↦ mul_smul (c₁ : K) (c₂ : K) (f v)

@[simp, grind =] theorem units_smul_apply (c : Kˣ) (f : SemilinearAut K V) (v : V) :
    (c • f) v = (c : K) • f v := by rfl

@[simp, grind =] theorem smul_mul_assoc (c : Kˣ) (f g : SemilinearAut K V) :
    (c • f) * g = c • (f * g) := ext fun _ ↦ rfl

end General

section Nontrivial

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Companion ring automorphism `θ_f : K ≃+* K` of `f : SemilinearAut K V`. -/
noncomputable def ringAut (f : SemilinearAut K V) : K ≃+* K := f.exists_ringAut.choose

@[simp, grind =] theorem map_smul_ringAut (f : SemilinearAut K V) (a : K) (v : V) :
    f (a • v) = f.ringAut a • f v := f.exists_ringAut.choose_spec a v

variable [Nontrivial V]

/-- On a nontrivial module `V`, the companion ring automorphism of `f : SemilinearAut K V` is
unique. -/
theorem existsUnique_ringAut (f : SemilinearAut K V) :
    ∃! θ : K ≃+* K, ∀ (a : K) (v : V), f (a • v) = θ a • f v := by
  refine ⟨f.ringAut, f.map_smul_ringAut, fun θ' hθ' ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  ext a
  have h : θ' a • f v₀ = f.ringAut a • f v₀ := (hθ' a v₀).symm.trans (f.map_smul_ringAut a v₀)
  exact smul_left_injective K (f.eq_zero_iff.not.mpr hv₀) h

/-- Uniqueness characterization of `f.ringAut`. -/
theorem ringAut_eq_of_map_smul (f : SemilinearAut K V) {θ : K ≃+* K}
    (h : ∀ (a : K) (v : V), f (a • v) = θ a • f v) : f.ringAut = θ :=
  f.existsUnique_ringAut.unique f.map_smul_ringAut h

@[simp, grind =] theorem ringAut_mk' (e : V ≃+ V) (θ : K ≃+* K)
    (h : ∀ (a : K) (v : V), e (a • v) = θ a • e v) : (mk' e θ h).ringAut = θ :=
  ringAut_eq_of_map_smul _ h

@[simp, grind =] theorem ringAut_ofLinearEquiv (e : V ≃ₗ[K] V) :
    (ofLinearEquiv e).ringAut = RingEquiv.refl K := ringAut_mk' _ _ _

@[simp, grind =] theorem ringAut_one : (1 : SemilinearAut K V).ringAut = RingEquiv.refl K :=
  ringAut_eq_of_map_smul 1 fun _ _ ↦ by rw [one_apply, one_apply]; rfl

/-- Companion ring automorphism of `f * g`. -/
theorem ringAut_mul (f g : SemilinearAut K V) : (f * g).ringAut = f.ringAut * g.ringAut :=
  ringAut_eq_of_map_smul (f * g) fun a v ↦ by
    rw [mul_apply, map_smul_ringAut, map_smul_ringAut, RingAut.mul_apply, mul_apply]

@[simp, grind =] theorem ringAut_mul_apply (f g : SemilinearAut K V) (a : K) :
    (f * g).ringAut a = f.ringAut (g.ringAut a) := by rw [ringAut_mul, RingAut.mul_apply]

/-- Companion ring automorphism of `f⁻¹`. -/
theorem ringAut_inv (f : SemilinearAut K V) : f⁻¹.ringAut = f.ringAut.symm :=
  ringAut_eq_of_map_smul _ fun a v ↦ f.toAddEquiv.injective <| by
    change f (f⁻¹ (a • v)) = f (f.ringAut.symm a • f⁻¹ v)
    rw [apply_inv_self, map_smul_ringAut, RingEquiv.apply_symm_apply, apply_inv_self]

@[simp, grind =] theorem ringAut_inv_apply (f : SemilinearAut K V) (a : K) :
    f⁻¹.ringAut (f.ringAut a) = a := by rw [ringAut_inv, RingEquiv.symm_apply_apply]

@[simp, grind =] theorem apply_ringAut_inv (f : SemilinearAut K V) (a : K) :
    f.ringAut (f⁻¹.ringAut a) = a := by rw [ringAut_inv, RingEquiv.apply_symm_apply]

/-- Left scalar multiplication by `c : Kˣ` conjugates `f.ringAut` by `c`. -/
theorem ringAut_units_smul (c : Kˣ) (f : SemilinearAut K V) :
    (c • f).ringAut = unitsConjRingEquiv c * f.ringAut :=
  ringAut_eq_of_map_smul _ fun a v ↦ by
    rw [units_smul_apply, map_smul_ringAut, RingAut.mul_apply, unitsConjRingEquiv_apply,
      units_smul_apply, smul_smul, smul_smul, mul_assoc, mul_assoc, Units.inv_mul, mul_one]

@[simp, grind =] theorem ringAut_units_smul_apply (c : Kˣ) (f : SemilinearAut K V) (a : K) :
    (c • f).ringAut a = (c : K) * f.ringAut a * (↑c⁻¹ : K) := by
  rw [ringAut_units_smul, RingAut.mul_apply, unitsConjRingEquiv_apply]

omit [Nontrivial V] in
/-- Semilinear commutation rule `f * (c • g) = f.ringAut(c) • (f * g)`. -/
theorem mul_units_smul (f g : SemilinearAut K V) (c : Kˣ) :
    f * (c • g) = Units.map f.ringAut.toMonoidHom c • (f * g) := by ext v; simp

/-- Freeness of the `Kˣ`-action on `SemilinearAut K V` when `V` is nontrivial. -/
theorem units_smul_injective (f : SemilinearAut K V) :
    Function.Injective (· • f : Kˣ → SemilinearAut K V) := by
  intro c₁ c₂ h
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hv : (c₁ : K) • f v₀ = (c₂ : K) • f v₀ := DFunLike.congr_fun h v₀
  exact Units.ext (smul_left_injective K (f.eq_zero_iff.not.mpr hv₀) hv)

@[simp, grind =] theorem units_smul_eq_iff (f : SemilinearAut K V) {c₁ c₂ : Kˣ} :
    c₁ • f = c₂ • f ↔ c₁ = c₂ := (units_smul_injective f).eq_iff

@[simp] theorem units_smul_eq_self_iff (f : SemilinearAut K V) {c : Kˣ} :
    c • f = f ↔ c = 1 := by
  rw [← units_smul_eq_iff f (c₁ := c) (c₂ := 1), one_smul]

end Nontrivial

section LinearAndSubmodules

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Predicate asserting that `f : SemilinearAut K V` is $K$-linear. -/
@[expose] def IsLinear (f : SemilinearAut K V) : Prop :=
  ∀ (a : K) (v : V), f (a • v) = a • f v

/-- Definitional unfolding of `IsLinear`. -/
theorem isLinear_def (f : SemilinearAut K V) :
    f.IsLinear = ∀ (a : K) (v : V), f (a • v) = a • f v := by rfl

@[simp, grind =] theorem isLinear_iff {f : SemilinearAut K V} :
    f.IsLinear ↔ ∀ (a : K) (v : V), f (a • v) = a • f v := (Iff.rfl)

/-- Every `SemilinearAut.ofLinearEquiv e` is $K$-linear. -/
@[grind =] theorem isLinear_ofLinearEquiv (e : V ≃ₗ[K] V) : (ofLinearEquiv e).IsLinear :=
  e.map_smul

variable [Nontrivial V] in
/-- On a nontrivial module `V`, `f.IsLinear` holds iff `f.ringAut = RingEquiv.refl K`. -/
theorem isLinear_iff_ringAut_eq_refl {f : SemilinearAut K V} :
    f.IsLinear ↔ f.ringAut = RingEquiv.refl K :=
  ⟨fun hf ↦ f.ringAut_eq_of_map_smul hf, fun h a v ↦ by rw [f.map_smul_ringAut, h]; rfl⟩

/-- Image submodule `{y | ∃ w ∈ W, f w = y}` of `W` under `f : SemilinearAut K V`. -/
@[expose] def imageSubmodule (f : SemilinearAut K V) (W : Submodule K V) : Submodule K V where
  carrier := {y : V | ∃ w ∈ W, f w = y}
  zero_mem' := ⟨0, W.zero_mem, f.map_zero⟩
  add_mem' := by
    rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩; exact ⟨w₁ + w₂, W.add_mem hw₁ hw₂, f.map_add w₁ w₂⟩
  smul_mem' c := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨f.ringAut.symm c • w, W.smul_mem _ hw, by
      rw [f.map_smul_ringAut, RingEquiv.apply_symm_apply]⟩

/-- Lattice automorphism of `Submodule K V` induced by `f : SemilinearAut K V`, sending `W` to
`{y | ∃ w ∈ W, f w = y}`. -/
@[expose] def mapSubmodule (f : SemilinearAut K V) : Submodule K V ≃o Submodule K V where
  toFun := imageSubmodule f
  invFun := imageSubmodule f⁻¹
  left_inv W := by
    ext x; change (∃ y, (∃ w ∈ W, f w = y) ∧ f⁻¹ y = x) ↔ x ∈ W
    refine ⟨?_, fun hx ↦ ⟨f x, ⟨x, hx, rfl⟩, f.inv_apply_self x⟩⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [f.inv_apply_self]; exact hw
  right_inv W := by
    ext y; change (∃ x, (∃ w ∈ W, f⁻¹ w = x) ∧ f x = y) ↔ y ∈ W
    refine ⟨?_, fun hy ↦ ⟨f⁻¹ y, ⟨y, hy, rfl⟩, f.apply_inv_self y⟩⟩
    rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rw [f.apply_inv_self]; exact hw
  map_rel_iff' {W₁ W₂} :=
    ⟨fun h x hx ↦ by
      rcases h ⟨x, hx, rfl⟩ with ⟨w, hw, hfw⟩; rwa [f.toAddEquiv.injective hfw] at hw,
     fun h _ ⟨w, hw, hw'⟩ ↦ ⟨w, h hw, hw'⟩⟩

@[simp, grind =] theorem mem_mapSubmodule_iff (f : SemilinearAut K V) (W : Submodule K V) (y : V) :
    y ∈ f.mapSubmodule W ↔ ∃ w ∈ W, f w = y := (Iff.rfl)

/-- `f x` belongs to `f.mapSubmodule W` if and only if `x ∈ W`. -/
@[grind =] theorem apply_mem_mapSubmodule_iff (f : SemilinearAut K V) (W : Submodule K V)
    (x : V) : f x ∈ f.mapSubmodule W ↔ x ∈ W := by
  rw [mem_mapSubmodule_iff]
  exact ⟨fun ⟨_, hw, h⟩ ↦ f.toAddEquiv.injective h ▸ hw, fun hx ↦ ⟨x, hx, rfl⟩⟩

@[simp, grind =] theorem symm_mapSubmodule (f : SemilinearAut K V) :
    f.mapSubmodule.symm = f⁻¹.mapSubmodule := by rfl

@[simp, grind =] theorem mapSubmodule_span_singleton (f : SemilinearAut K V) (v : V) :
    f.mapSubmodule (K ∙ v) = K ∙ f v := by
  ext y; simp only [mem_mapSubmodule_iff, Submodule.mem_span_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨f.ringAut a, (f.map_smul_ringAut a v).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨f.ringAut.symm b • v, ⟨f.ringAut.symm b, rfl⟩, by
      rw [f.map_smul_ringAut, RingEquiv.apply_symm_apply]⟩

@[simp, grind =] theorem mapSubmodule_one :
    (1 : SemilinearAut K V).mapSubmodule = OrderIso.refl (Submodule K V) := by ext W y; simp

@[simp, grind =] theorem mapSubmodule_mul (f g : SemilinearAut K V) :
    (f * g).mapSubmodule = f.mapSubmodule * g.mapSubmodule := by
  ext W y; simp only [mem_mapSubmodule_iff, mul_apply, RelIso.mul_apply]
  exact ⟨fun ⟨w, hw, h⟩ ↦ ⟨g w, ⟨w, hw, rfl⟩, h⟩, fun ⟨_, ⟨w, hw, rfl⟩, h⟩ ↦ ⟨w, hw, h⟩⟩

@[simp, grind =] theorem mapSubmodule_units_smul (c : Kˣ) (f : SemilinearAut K V) :
    (c • f).mapSubmodule = f.mapSubmodule := by
  ext W y; simp only [mem_mapSubmodule_iff, units_smul_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f.ringAut.symm (c : K) • w, W.smul_mem _ hw, by
      rw [f.map_smul_ringAut, RingEquiv.apply_symm_apply]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨f.ringAut.symm (↑c⁻¹ : K) • w, W.smul_mem _ hw, by
      rw [f.map_smul_ringAut, RingEquiv.apply_symm_apply, smul_smul, Units.mul_inv, one_smul]⟩

variable (K V) in
/-- Homomorphism `SemilinearAut K V →* (Submodule K V ≃o Submodule K V)`. -/
def mapSubmoduleHom : SemilinearAut K V →* (Submodule K V ≃o Submodule K V) :=
  ⟨⟨mapSubmodule, mapSubmodule_one⟩, mapSubmodule_mul⟩

@[simp, grind =] theorem mapSubmoduleHom_apply (f : SemilinearAut K V) :
    mapSubmoduleHom K V f = f.mapSubmodule := by rfl

end LinearAndSubmodules

end SemilinearAut

/-- Subgroup $\mathrm{GL}(V) \le \mathrm{SGL}(V)$ of $K$-linear automorphisms. -/
@[expose] def linearAutSubgroup (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    Subgroup (SemilinearAut K V) where
  carrier := {f : SemilinearAut K V | f.IsLinear}
  one_mem' _ _ := by rfl
  mul_mem' {f g} hf hg a v := by
    rw [SemilinearAut.mul_apply, hg a v, hf a (g v), SemilinearAut.mul_apply]
  inv_mem' {f} hf a v := f.toAddEquiv.injective <| by
    change f (f⁻¹ (a • v)) = f (a • f⁻¹ v); rw [f.apply_inv_self, hf a (f⁻¹ v), f.apply_inv_self]

@[simp, grind =] theorem mem_linearAutSubgroup {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {f : SemilinearAut K V} : f ∈ linearAutSubgroup K V ↔ f.IsLinear := (Iff.rfl)

/-- Canonical group isomorphism `(V ≃ₗ[K] V) ≃* linearAutSubgroup K V`. -/
def linearEquivMulEquivLinearAut (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    (V ≃ₗ[K] V) ≃* linearAutSubgroup K V where
  toFun e := ⟨SemilinearAut.ofLinearEquiv e, SemilinearAut.isLinear_ofLinearEquiv e⟩
  invFun f := { f.1.toAddEquiv with map_smul' := f.2 }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp, grind =] theorem linearEquivMulEquivLinearAut_apply {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (e : V ≃ₗ[K] V) :
    (linearEquivMulEquivLinearAut K V e : SemilinearAut K V) =
      SemilinearAut.ofLinearEquiv e := by rfl

@[simp, grind =] theorem linearEquivMulEquivLinearAut_symm_apply {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (f : linearAutSubgroup K V) (v : V) :
    (linearEquivMulEquivLinearAut K V).symm f v = (f : SemilinearAut K V) v := by rfl

/-! ### Semilinear projective representations, equivalence, and submodule $G$-lattices -/

/-- Semilinear projective representation `ρ : G → SemilinearAut K V` satisfying
`∀ g h, ∃ α : Kˣ, ρ g * ρ h = α • ρ (g * h)`. -/
structure SemilinearProjectiveRep (G K V : Type*) [Group G] [DivisionRing K] [AddCommGroup V]
    [Module K V] where
  /-- Underlying map `G → SemilinearAut K V`. -/
  toFun : G → SemilinearAut K V
  /-- Projective multiplicativity up to `Kˣ`. -/
  exists_factor : ∀ g h : G, ∃ α : Kˣ, toFun g * toFun h = α • toFun (g * h)

namespace SemilinearProjectiveRep

section Basic

variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- `FunLike` coercion on `SemilinearProjectiveRep G K V`. -/
instance instFunLike : FunLike (SemilinearProjectiveRep G K V) G (SemilinearAut K V) where
  coe := toFun
  coe_injective ρ₁ ρ₂ h := by cases ρ₁; cases ρ₂; congr

@[ext] theorem ext {ρ₁ ρ₂ : SemilinearProjectiveRep G K V} (h : ∀ g : G, ρ₁ g = ρ₂ g) : ρ₁ = ρ₂ :=
  DFunLike.ext ρ₁ ρ₂ h

@[simp, grind =] theorem toFun_eq_coe (ρ : SemilinearProjectiveRep G K V) : ρ.toFun = ⇑ρ := by rfl

/-- Predicate asserting `ρ 1 = 1`. -/
@[expose] def IsNormalized (ρ : SemilinearProjectiveRep G K V) : Prop := ρ 1 = 1

/-- Definitional unfolding of `IsNormalized`. -/
theorem isNormalized_def (ρ : SemilinearProjectiveRep G K V) : ρ.IsNormalized = (ρ 1 = 1) := by rfl

@[simp, grind =] theorem isNormalized_iff {ρ : SemilinearProjectiveRep G K V} :
    ρ.IsNormalized ↔ ρ 1 = 1 := (Iff.rfl)

/-- Predicate asserting that `ρ` is a genuine (factor-$1$) semilinear representation. -/
@[expose] def IsSemilinearRep (ρ : SemilinearProjectiveRep G K V) : Prop :=
  ∀ g h : G, ρ g * ρ h = ρ (g * h)

/-- Definitional unfolding of `IsSemilinearRep`. -/
theorem isSemilinearRep_def (ρ : SemilinearProjectiveRep G K V) :
    ρ.IsSemilinearRep = ∀ g h : G, ρ g * ρ h = ρ (g * h) := by rfl

@[simp, grind =] theorem isSemilinearRep_iff {ρ : SemilinearProjectiveRep G K V} :
    ρ.IsSemilinearRep ↔ ∀ g h : G, ρ g * ρ h = ρ (g * h) := (Iff.rfl)

/-- Every genuine semilinear representation satisfies `ρ 1 = 1`. -/
theorem IsSemilinearRep.isNormalized {ρ : SemilinearProjectiveRep G K V}
    (h : ρ.IsSemilinearRep) : ρ.IsNormalized :=
  mul_left_cancel ((by simpa using h 1 1 : ρ 1 * ρ 1 = ρ 1).trans (mul_one (ρ 1)).symm)

/-- Bundles `φ : G →* SemilinearAut K V` as a `SemilinearProjectiveRep G K V`. -/
@[expose] def ofMonoidHom (φ : G →* SemilinearAut K V) : SemilinearProjectiveRep G K V :=
  ⟨φ, fun g h ↦ ⟨1, by rw [one_smul, φ.map_mul]⟩⟩

@[simp, grind =] theorem ofMonoidHom_apply (φ : G →* SemilinearAut K V) (g : G) :
    ofMonoidHom φ g = φ g := by rfl

/-- Every `ofMonoidHom φ` is a genuine semilinear representation. -/
@[grind =] theorem ofMonoidHom_isSemilinearRep (φ : G →* SemilinearAut K V) :
    (ofMonoidHom φ).IsSemilinearRep := fun g h ↦ (φ.map_mul g h).symm

/-- Extracts `G →* SemilinearAut K V` from `h : ρ.IsSemilinearRep`. -/
def IsSemilinearRep.toMonoidHom {ρ : SemilinearProjectiveRep G K V} (h : ρ.IsSemilinearRep) :
    G →* SemilinearAut K V := ⟨⟨ρ, h.isNormalized⟩, fun g k ↦ (h g k).symm⟩

@[simp, grind =] theorem IsSemilinearRep.toMonoidHom_apply {ρ : SemilinearProjectiveRep G K V}
    (h : ρ.IsSemilinearRep) (g : G) : h.toMonoidHom g = ρ g := by rfl

variable (G K V) in
/-- Bijection between genuine semilinear representations and `G →* SemilinearAut K V`. -/
def semilinearRepEquivMonoidHom :
    {ρ : SemilinearProjectiveRep G K V // ρ.IsSemilinearRep} ≃ (G →* SemilinearAut K V) :=
  ⟨fun ρ ↦ ρ.2.toMonoidHom, fun φ ↦ ⟨ofMonoidHom φ, ofMonoidHom_isSemilinearRep φ⟩,
    fun _ ↦ by ext; rfl, fun _ ↦ by ext; rfl⟩

@[simp, grind =] theorem semilinearRepEquivMonoidHom_apply
    (ρ : {ρ : SemilinearProjectiveRep G K V // ρ.IsSemilinearRep}) (g : G) :
    semilinearRepEquivMonoidHom G K V ρ g = ρ.1 g := by rfl

@[simp, grind =] theorem semilinearRepEquivMonoidHom_symm_apply (φ : G →* SemilinearAut K V) :
    (semilinearRepEquivMonoidHom G K V).symm φ = ⟨ofMonoidHom φ, ofMonoidHom_isSemilinearRep φ⟩ :=
  by rfl

/-- Predicate asserting that every `ρ g` lies in `linearAutSubgroup K V`. -/
@[expose] def IsProjectiveLinear (ρ : SemilinearProjectiveRep G K V) : Prop :=
  ∀ g : G, ρ g ∈ linearAutSubgroup K V

/-- Definitional unfolding of `IsProjectiveLinear`. -/
theorem isProjectiveLinear_def (ρ : SemilinearProjectiveRep G K V) :
    ρ.IsProjectiveLinear = ∀ g : G, ρ g ∈ linearAutSubgroup K V := by rfl

@[simp, grind =] theorem isProjectiveLinear_iff {ρ : SemilinearProjectiveRep G K V} :
    ρ.IsProjectiveLinear ↔ ∀ g : G, (ρ g).IsLinear := (Iff.rfl)

/-- Predicate asserting that `ρ` is a linear representation (`G →* GL(V)`). -/
@[expose] def IsLinearRep (ρ : SemilinearProjectiveRep G K V) : Prop :=
  ρ.IsProjectiveLinear ∧ ρ.IsSemilinearRep

/-- Definitional unfolding of `IsLinearRep`. -/
theorem isLinearRep_def (ρ : SemilinearProjectiveRep G K V) :
    ρ.IsLinearRep = (ρ.IsProjectiveLinear ∧ ρ.IsSemilinearRep) := by rfl

@[simp, grind =] theorem isLinearRep_iff {ρ : SemilinearProjectiveRep G K V} :
    ρ.IsLinearRep ↔ ρ.IsProjectiveLinear ∧ ρ.IsSemilinearRep := (Iff.rfl)

/-- Bundles `φ : G →* (V ≃ₗ[K] V)` as a `SemilinearProjectiveRep G K V`. -/
@[expose] def ofLinearRepHom (φ : G →* (V ≃ₗ[K] V)) : SemilinearProjectiveRep G K V :=
  ⟨fun g ↦ SemilinearAut.ofLinearEquiv (φ g),
    fun g h ↦ ⟨1, by rw [one_smul, φ.map_mul]; ext v; simp⟩⟩

@[simp, grind =] theorem ofLinearRepHom_apply (φ : G →* (V ≃ₗ[K] V)) (g : G) :
    ofLinearRepHom φ g = SemilinearAut.ofLinearEquiv (φ g) := by rfl

/-- Every `ofLinearRepHom φ` is a $K$-linear representation. -/
theorem ofLinearRepHom_isLinearRep (φ : G →* (V ≃ₗ[K] V)) :
    (ofLinearRepHom φ).IsLinearRep :=
  ⟨fun g ↦ SemilinearAut.isLinear_ofLinearEquiv (φ g), fun g h ↦ by
    rw [ofLinearRepHom_apply, ofLinearRepHom_apply, ofLinearRepHom_apply, φ.map_mul]
    ext v; simp⟩

variable (G K V) in
/-- Bijection between linear representations and `G →* (V ≃ₗ[K] V)`. -/
def linearRepEquivMonoidHom :
    {ρ : SemilinearProjectiveRep G K V // ρ.IsLinearRep} ≃ (G →* (V ≃ₗ[K] V)) where
  toFun ρ :=
    { toFun := fun g ↦ (linearEquivMulEquivLinearAut K V).symm ⟨ρ.1 g, ρ.2.1 g⟩
      map_one' := by
        ext v; simp only [linearEquivMulEquivLinearAut_symm_apply]
        change ρ.1 1 v = v; rw [ρ.2.2.isNormalized, SemilinearAut.one_apply]
      map_mul' := fun g h ↦ by
        ext v; simp only [mul_apply_eq_comp, linearEquivMulEquivLinearAut_symm_apply]
        rw [← ρ.2.2 g h, SemilinearAut.mul_apply] }
  invFun φ := ⟨ofLinearRepHom φ, ofLinearRepHom_isLinearRep φ⟩
  left_inv _ := by ext g v; rfl
  right_inv _ := by ext g v; rfl

@[simp, grind =] theorem linearRepEquivMonoidHom_apply
    (ρ : {ρ : SemilinearProjectiveRep G K V // ρ.IsLinearRep}) (g : G) (v : V) :
    linearRepEquivMonoidHom G K V ρ g v = ρ.1 g v := by rfl

@[simp, grind =] theorem linearRepEquivMonoidHom_symm_apply (φ : G →* (V ≃ₗ[K] V)) :
    (linearRepEquivMonoidHom G K V).symm φ = ⟨ofLinearRepHom φ, ofLinearRepHom_isLinearRep φ⟩ :=
  by rfl

/-- Scalar equivalence of representations: `∃ η : G → Kˣ, ∀ g, ρ' g = η g • ρ g`. -/
def Equiv (ρ ρ' : SemilinearProjectiveRep G K V) : Prop := ∃ η : G → Kˣ, ∀ g : G, ρ' g = η g • ρ g

/-- Definitional unfolding of `SemilinearProjectiveRep.Equiv`. -/
theorem equiv_def (ρ ρ' : SemilinearProjectiveRep G K V) :
    ρ.Equiv ρ' = ∃ η : G → Kˣ, ∀ g : G, ρ' g = η g • ρ g := by rfl

@[simp, grind =] theorem equiv_iff {ρ ρ' : SemilinearProjectiveRep G K V} :
    ρ.Equiv ρ' ↔ ∃ η : G → Kˣ, ∀ g : G, ρ' g = η g • ρ g := (Iff.rfl)

/-- Scalar equivalence is reflexive. -/
@[refl] theorem Equiv.refl (ρ : SemilinearProjectiveRep G K V) : ρ.Equiv ρ :=
  ⟨fun _ ↦ 1, fun g ↦ (one_smul Kˣ (ρ g)).symm⟩

/-- Scalar equivalence is symmetric. -/
@[symm] theorem Equiv.symm {ρ ρ' : SemilinearProjectiveRep G K V} (h : ρ.Equiv ρ') : ρ'.Equiv ρ :=
  let ⟨η, hη⟩ := h; ⟨fun g ↦ (η g)⁻¹, fun g ↦ by rw [hη g, inv_smul_smul]⟩

/-- Scalar equivalence is transitive. -/
@[trans] theorem Equiv.trans {ρ₁ ρ₂ ρ₃ : SemilinearProjectiveRep G K V}
    (h₁₂ : ρ₁.Equiv ρ₂) (h₂₃ : ρ₂.Equiv ρ₃) : ρ₁.Equiv ρ₃ :=
  let ⟨η₁, h₁⟩ := h₁₂; let ⟨η₂, h₂⟩ := h₂₃
  ⟨fun g ↦ η₂ g * η₁ g, fun g ↦ by rw [h₂ g, h₁ g, mul_smul]⟩

/-- Scalar twist of `ρ` by `η : G → Kˣ`. -/
def twist (ρ : SemilinearProjectiveRep G K V) (η : G → Kˣ) : SemilinearProjectiveRep G K V where
  toFun g := η g • ρ g
  exists_factor g h := by
    rcases ρ.exists_factor g h with ⟨α, hα⟩
    rw [toFun_eq_coe] at hα
    refine ⟨η g * Units.map (ρ g).ringAut.toMonoidHom (η h) * α * (η (g * h))⁻¹, ?_⟩
    rw [SemilinearAut.smul_mul_assoc, SemilinearAut.mul_units_smul, hα, smul_smul, smul_smul,
      smul_smul, mul_assoc, mul_assoc, inv_mul_cancel, mul_one]

@[simp, grind =] theorem twist_apply (ρ : SemilinearProjectiveRep G K V) (η : G → Kˣ) (g : G) :
    ρ.twist η g = η g • ρ g := by rfl

/-- `ρ` is equivalent to `ρ.twist η`. -/
theorem equiv_twist (ρ : SemilinearProjectiveRep G K V) (η : G → Kˣ) : ρ.Equiv (ρ.twist η) :=
  ⟨η, fun _ ↦ rfl⟩

/-- For every `ρ`, `ρ 1` is a `Kˣ`-multiple of `1`. -/
theorem exists_oneFactor (ρ : SemilinearProjectiveRep G K V) : ∃ α : Kˣ, ρ 1 = α • 1 := by
  rcases ρ.exists_factor 1 1 with ⟨α, hα⟩
  rw [toFun_eq_coe, one_mul] at hα
  refine ⟨α, ?_⟩
  have h := congrArg (· * (ρ 1)⁻¹) hα
  rwa [mul_assoc, mul_inv_cancel, mul_one, SemilinearAut.smul_mul_assoc, mul_inv_cancel] at h

/-- Chosen unit `α : Kˣ` with `ρ 1 = α • 1`. -/
noncomputable def oneFactor (ρ : SemilinearProjectiveRep G K V) : Kˣ := ρ.exists_oneFactor.choose

@[simp, grind =] theorem apply_one_eq_oneFactor_smul (ρ : SemilinearProjectiveRep G K V) :
    ρ 1 = ρ.oneFactor • 1 := ρ.exists_oneFactor.choose_spec

/-- Canonical normalized representation `(ρ.oneFactor)⁻¹ • ρ`. -/
noncomputable def normalize (ρ : SemilinearProjectiveRep G K V) :
    SemilinearProjectiveRep G K V := ρ.twist (fun _ ↦ (ρ.oneFactor)⁻¹)

@[simp, grind =] theorem normalize_apply (ρ : SemilinearProjectiveRep G K V) (g : G) :
    ρ.normalize g = (ρ.oneFactor)⁻¹ • ρ g := by rfl

/-- `ρ.normalize` satisfies `ρ.normalize 1 = 1`. -/
theorem normalize_isNormalized (ρ : SemilinearProjectiveRep G K V) : ρ.normalize.IsNormalized := by
  rw [isNormalized_iff, normalize_apply, apply_one_eq_oneFactor_smul, inv_smul_smul]

/-- `ρ` is equivalent to `ρ.normalize`. -/
theorem equiv_normalize (ρ : SemilinearProjectiveRep G K V) : ρ.Equiv ρ.normalize :=
  ρ.equiv_twist _

/-- Normalization preserves projective linearity over any division ring `K`. -/
theorem IsProjectiveLinear.normalize {ρ : SemilinearProjectiveRep G K V}
    (h : ρ.IsProjectiveLinear) : ρ.normalize.IsProjectiveLinear := by
  rw [isProjectiveLinear_iff] at h ⊢
  rcases subsingleton_or_nontrivial V with _ | _
  · exact fun _ _ _ ↦ Subsingleton.elim _ _
  · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    have hcenter : ∀ a : K, ((ρ.oneFactor)⁻¹ : Kˣ) * a = a * ((ρ.oneFactor)⁻¹ : Kˣ) := fun a ↦ by
      have h1 := h 1 a v₀
      rw [ρ.apply_one_eq_oneFactor_smul] at h1
      simp only [SemilinearAut.units_smul_apply, SemilinearAut.one_apply, smul_smul] at h1
      have hcomm := smul_left_injective K hv₀ h1
      calc ((ρ.oneFactor)⁻¹ : Kˣ) * a
          = ((ρ.oneFactor)⁻¹ : Kˣ) * (a * (ρ.oneFactor : K)) * ((ρ.oneFactor)⁻¹ : Kˣ) := by
            simp [mul_assoc]
        _ = ((ρ.oneFactor)⁻¹ : Kˣ) * ((ρ.oneFactor : K) * a) * ((ρ.oneFactor)⁻¹ : Kˣ) := by
            rw [hcomm]
        _ = a * ((ρ.oneFactor)⁻¹ : Kˣ) := by rw [Units.inv_mul_cancel_left]
    intro g a v
    simp only [normalize_apply, SemilinearAut.units_smul_apply, h g a v, smul_smul, hcenter a]

end Basic

section NontrivialFactor

variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Projective factor `[g, h] : Kˣ` of `ρ`. -/
noncomputable def factor (ρ : SemilinearProjectiveRep G K V) (g h : G) : Kˣ :=
  (ρ.exists_factor g h).choose

@[simp, grind =] theorem mul_eq_factor_smul (ρ : SemilinearProjectiveRep G K V) (g h : G) :
    ρ g * ρ h = ρ.factor g h • ρ (g * h) := (ρ.exists_factor g h).choose_spec

variable [Nontrivial V]

/-- On a nontrivial module `V`, the projective factor `α : Kˣ` is unique. -/
theorem existsUnique_factor (ρ : SemilinearProjectiveRep G K V) (g h : G) :
    ∃! α : Kˣ, ρ g * ρ h = α • ρ (g * h) :=
  ⟨ρ.factor g h, ρ.mul_eq_factor_smul g h,
    fun _ hβ ↦ SemilinearAut.units_smul_injective (ρ (g * h))
      (hβ.symm.trans (ρ.mul_eq_factor_smul g h))⟩

/-- Uniqueness characterization of `ρ.factor g h`. -/
theorem factor_eq_iff (ρ : SemilinearProjectiveRep G K V) (g h : G) (α : Kˣ) :
    ρ.factor g h = α ↔ ρ g * ρ h = α • ρ (g * h) :=
  ⟨fun hα ↦ hα ▸ ρ.mul_eq_factor_smul g h,
    fun hα ↦ (ρ.existsUnique_factor g h).unique (ρ.mul_eq_factor_smul g h) hα⟩

/-- `ρ.factor 1 1 = ρ.oneFactor`. -/
theorem factor_one_one_eq_oneFactor (ρ : SemilinearProjectiveRep G K V) :
    ρ.factor 1 1 = ρ.oneFactor := by
  rw [factor_eq_iff, one_mul, ρ.apply_one_eq_oneFactor_smul, SemilinearAut.smul_mul_assoc, one_mul]

/-- `ρ.factor 1 1 = 1 ↔ ρ.IsNormalized` on a nontrivial module `V`. -/
theorem factor_one_one_eq_one_iff (ρ : SemilinearProjectiveRep G K V) :
    ρ.factor 1 1 = 1 ↔ ρ.IsNormalized := by
  rw [factor_eq_iff, one_mul, one_smul, isNormalized_iff]
  exact ⟨fun h ↦ mul_left_cancel (h.trans (mul_one (ρ 1)).symm), fun h ↦ by rw [h, one_mul]⟩

end NontrivialFactor

section SubmoduleLattice

variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Submodule $G$-lattice action on `Submodule K V` induced by `ρ`. -/
def submoduleLatticeAction (ρ : SemilinearProjectiveRep G K V) :
    GroupLatticeAction G (Submodule K V) where
  smul g W := (ρ g).mapSubmodule W
  mul_smul g h W := by
    rcases ρ.exists_factor g h with ⟨α, hα⟩
    rw [toFun_eq_coe] at hα
    have hmap := congrArg SemilinearAut.mapSubmodule hα
    rw [SemilinearAut.mapSubmodule_mul, SemilinearAut.mapSubmodule_units_smul] at hmap
    exact (RelIso.mul_apply _ _ W).symm.trans (DFunLike.congr_fun hmap W)
  one_smul W := by
    rcases ρ.exists_oneFactor with ⟨α, hα⟩
    have hmap := congrArg SemilinearAut.mapSubmodule hα
    rw [SemilinearAut.mapSubmodule_units_smul, SemilinearAut.mapSubmodule_one] at hmap
    exact DFunLike.congr_fun hmap W
  le_iff_smul_le g W₁ W₂ := ((ρ g).mapSubmodule).le_iff_le.symm
  smul_inf g W₁ W₂ := map_inf (ρ g).mapSubmodule W₁ W₂
  smul_sup g W₁ W₂ := map_sup (ρ g).mapSubmodule W₁ W₂

@[simp, grind =] theorem submoduleLatticeAction_smul (ρ : SemilinearProjectiveRep G K V) (g : G)
    (W : Submodule K V) : ρ.submoduleLatticeAction.smul g W = (ρ g).mapSubmodule W := by rfl

@[simp, grind =] theorem submoduleLatticeAction_toAutHom_apply (ρ : SemilinearProjectiveRep G K V)
    (g : G) : ρ.submoduleLatticeAction.toAutHom g = (ρ g).mapSubmodule := by ext W y; rfl

/-- Equivalent representations induce the same `GroupLatticeAction` on `Submodule K V`. -/
theorem submoduleLatticeAction_eq_of_equiv {ρ ρ' : SemilinearProjectiveRep G K V}
    (h : ρ.Equiv ρ') : ρ.submoduleLatticeAction = ρ'.submoduleLatticeAction := by
  rcases h with ⟨η, hη⟩; ext g W; simp [hη g]

@[simp, grind =] theorem submoduleLatticeAction_twist (ρ : SemilinearProjectiveRep G K V)
    (η : G → Kˣ) : (ρ.twist η).submoduleLatticeAction = ρ.submoduleLatticeAction :=
  (submoduleLatticeAction_eq_of_equiv (ρ.equiv_twist η)).symm

@[simp, grind =] theorem submoduleLatticeAction_normalize (ρ : SemilinearProjectiveRep G K V) :
    ρ.normalize.submoduleLatticeAction = ρ.submoduleLatticeAction :=
  submoduleLatticeAction_twist ρ _

end SubmoduleLattice

end SemilinearProjectiveRep

section SubmoduleGLatticeTaxonomy

variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- `A` is induced by some `SemilinearProjectiveRep G K V`. -/
def IsSemilinearProjectiveGLattice (A : GroupLatticeAction G (Submodule K V)) : Prop :=
  ∃ ρ : SemilinearProjectiveRep G K V, ρ.submoduleLatticeAction = A

/-- Definitional unfolding of `IsSemilinearProjectiveGLattice`. -/
theorem isSemilinearProjectiveGLattice_def (A : GroupLatticeAction G (Submodule K V)) :
    IsSemilinearProjectiveGLattice A =
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.submoduleLatticeAction = A := by rfl

@[simp, grind =] theorem isSemilinearProjectiveGLattice_iff
    {A : GroupLatticeAction G (Submodule K V)} :
    IsSemilinearProjectiveGLattice A ↔
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.submoduleLatticeAction = A := (Iff.rfl)

/-- `A` is induced by a projective linear representation of `G`. -/
def IsProjectiveLinearGLattice (A : GroupLatticeAction G (Submodule K V)) : Prop :=
  ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsProjectiveLinear ∧ ρ.submoduleLatticeAction = A

/-- Definitional unfolding of `IsProjectiveLinearGLattice`. -/
theorem isProjectiveLinearGLattice_def (A : GroupLatticeAction G (Submodule K V)) :
    IsProjectiveLinearGLattice A =
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsProjectiveLinear ∧ ρ.submoduleLatticeAction = A :=
  by rfl

@[simp, grind =] theorem isProjectiveLinearGLattice_iff
    {A : GroupLatticeAction G (Submodule K V)} :
    IsProjectiveLinearGLattice A ↔
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsProjectiveLinear ∧ ρ.submoduleLatticeAction = A :=
  (Iff.rfl)

/-- `A` is induced by a genuine semilinear representation of `G`. -/
def IsSemilinearGLattice (A : GroupLatticeAction G (Submodule K V)) : Prop :=
  ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsSemilinearRep ∧ ρ.submoduleLatticeAction = A

/-- Definitional unfolding of `IsSemilinearGLattice`. -/
theorem isSemilinearGLattice_def (A : GroupLatticeAction G (Submodule K V)) :
    IsSemilinearGLattice A =
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsSemilinearRep ∧ ρ.submoduleLatticeAction = A :=
  by rfl

@[simp, grind =] theorem isSemilinearGLattice_iff {A : GroupLatticeAction G (Submodule K V)} :
    IsSemilinearGLattice A ↔
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsSemilinearRep ∧ ρ.submoduleLatticeAction = A :=
  (Iff.rfl)

/-- `A` is induced by a linear representation of `G`. -/
def IsLinearGLattice (A : GroupLatticeAction G (Submodule K V)) : Prop :=
  ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsLinearRep ∧ ρ.submoduleLatticeAction = A

/-- Definitional unfolding of `IsLinearGLattice`. -/
theorem isLinearGLattice_def (A : GroupLatticeAction G (Submodule K V)) :
    IsLinearGLattice A =
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsLinearRep ∧ ρ.submoduleLatticeAction = A := by rfl

@[simp, grind =] theorem isLinearGLattice_iff {A : GroupLatticeAction G (Submodule K V)} :
    IsLinearGLattice A ↔
      ∃ ρ : SemilinearProjectiveRep G K V, ρ.IsLinearRep ∧ ρ.submoduleLatticeAction = A := (Iff.rfl)

/-- Every `ρ.submoduleLatticeAction` satisfies `IsSemilinearProjectiveGLattice`. -/
theorem SemilinearProjectiveRep.isSemilinearProjectiveGLattice_submoduleLatticeAction
    (ρ : SemilinearProjectiveRep G K V) :
    IsSemilinearProjectiveGLattice ρ.submoduleLatticeAction := ⟨ρ, rfl⟩

/-- Every linear $G$-lattice action is projective linear. -/
theorem IsLinearGLattice.isProjectiveLinearGLattice {A : GroupLatticeAction G (Submodule K V)}
    (h : IsLinearGLattice A) : IsProjectiveLinearGLattice A :=
  let ⟨ρ, hlin, hA⟩ := h; ⟨ρ, hlin.1, hA⟩

/-- Every linear $G$-lattice action is semilinear. -/
theorem IsLinearGLattice.isSemilinearGLattice {A : GroupLatticeAction G (Submodule K V)}
    (h : IsLinearGLattice A) : IsSemilinearGLattice A :=
  let ⟨ρ, hlin, hA⟩ := h; ⟨ρ, hlin.2, hA⟩

/-- Every projective linear $G$-lattice action is semilinear projective. -/
theorem IsProjectiveLinearGLattice.isSemilinearProjectiveGLattice
    {A : GroupLatticeAction G (Submodule K V)} (h : IsProjectiveLinearGLattice A) :
    IsSemilinearProjectiveGLattice A := let ⟨ρ, _, hA⟩ := h; ⟨ρ, hA⟩

/-- Every semilinear $G$-lattice action is semilinear projective. -/
theorem IsSemilinearGLattice.isSemilinearProjectiveGLattice
    {A : GroupLatticeAction G (Submodule K V)} (h : IsSemilinearGLattice A) :
    IsSemilinearProjectiveGLattice A := let ⟨ρ, _, hA⟩ := h; ⟨ρ, hA⟩

end SubmoduleGLatticeTaxonomy

end Papers.arxiv_2201_08764
