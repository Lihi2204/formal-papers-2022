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

public import Mathlib.Algebra.Group.Center
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Papers.arxiv_2201_08764.GroupLattices
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.Group

/-!
# Schreier Extensions, Factor Systems, and Associated Representations

This module formalizes the first half of Section 3 ("Schreier extension and associated Group
lattices", up to Proposition 2) of P. G. Romeo and Alanka Thomas, *Group lattices over division
rings* (`arXiv:2201.08764v1`), under standard Lean axioms.

## Main declarations

- `SchreierFactorSet`, `SchreierExt`, `SchreierExt.inl`, `SchreierExt.proj`,
  `SchreierExt.toGroupExtension`, `SchreierExt.repSection`, `SchreierExt.normalSubgroup`,
  `SchreierFactorSet.ofSection`, `SchreierFactorSet.sectionToGroupExtensionEquiv`,
  `exists_normalized_transversal`, `SchreierFactorSet.ofTransversal`, `mulEquivOfTransversal`:
  Schreier factor systems `(E1)`–`(E3)`, extension groups $H(\chi, [-,-])$ packaged as
  `GroupExtension N (SchreierExt F) G`, and converse section/transversal extraction.
- `SchreierFactorSet.EquivWitness`, `SchreierFactorSet.Equiv`, `SchreierExtEquiv`,
  `SchreierFactorSet.equiv_iff_nonempty_extEquiv`, `SchreierFactorSet.IsCentralExt`,
  `SchreierFactorSet.IsProjectiveExt`, `SchreierFactorSet.IsSplitExt`,
  `SchreierFactorSet.IsDirectExt`, `directFactorSet`: `(E4)`–`(E6)` equivalence, isomorphic
  extensions via `GroupExtension.Equiv`, and central, projective, split, and direct extensions.
- `RingFactorSet`, `RingSchreierExt`, `RingSchreierExtEquiv`, `RingFactorSet.Equiv`,
  `RingFactorSet.IsProjectiveExt`, `RingFactorSet.IsSplitExt`, `RingFactorSet.IsDirectExt`,
  `RingFactorSet.IsProjectiveClass`, `RingFactorSet.IsSplitClass`, `RingFactorSet.IsDirectClass`,
  `directRingFactorSet`: division-ring factor systems for $(K, G)$ and extensions of $K^\times$.
- `SemilinearProjectiveRep.ringAut_comp_apply`, `SemilinearProjectiveRep.factor_assoc`,
  `SemilinearProjectiveRep.toRingFactorSet`, `SemilinearProjectiveRep.normalizedRingFactorSet`,
  `scaleTwoC3Rep`, `rank_fin_three_real`, `not_factor_one_one_eq_one_scaleTwoC3Rep`,
  `SemilinearProjectiveRep.IsAssociatedWith`, `ringFactorSet_equiv_iff_exists_associated_equiv`:
  induced factor systems, the rank-$3$ unnormalized counterexample, associated representations, and
  equivalence of representations versus factor systems.

## Source correspondence

- Schreier extensions, `(E1)`–`(E6)`, and special classes (lines 147–171): `SchreierFactorSet`,
  `SchreierExt`, `SchreierExt.toGroupExtension`, `SchreierFactorSet.ofSection`,
  `SchreierFactorSet.sectionToGroupExtensionEquiv`, `exists_normalized_transversal`,
  `SchreierFactorSet.ofTransversal`, `mulEquivOfTransversal`, `SchreierFactorSet.Equiv`,
  `SchreierExtEquiv`, `SchreierFactorSet.equiv_iff_nonempty_extEquiv`,
  `SchreierFactorSet.IsCentralExt`, `SchreierFactorSet.IsProjectiveExt`,
  `SchreierFactorSet.IsSplitExt`, `SchreierFactorSet.IsDirectExt`.
- Division-ring factor systems and Proposition 1 (lines 172–192): `RingFactorSet`,
  `RingSchreierExt`, `SemilinearProjectiveRep.ringAut_comp_apply`,
  `SemilinearProjectiveRep.factor_assoc`, `SemilinearProjectiveRep.toRingFactorSet`,
  `SemilinearProjectiveRep.normalizedRingFactorSet`.
- Associated representations and Proposition 2 (lines 193–220):
  `SemilinearProjectiveRep.IsAssociatedWith`,
  `SemilinearProjectiveRep.IsAssociatedWith.isProjectiveLinear_iff`,
  `SemilinearProjectiveRep.IsAssociatedWith.isSemilinearRep_iff`,
  `SemilinearProjectiveRep.IsAssociatedWith.isLinearRep_iff`,
  `ringFactorSet_equiv_iff_exists_associated_equiv`.

## Formalization Notes

- In Proposition 1 (lines 173–192), `(E1)` and `(E2)` hold unconditionally on any nontrivial
  module $V$, whereas `(E3)` ($[1, 1] = 1$) requires $\rho(1) = 1$ (`ρ.IsNormalized`), which is
  not assumed in Definition 3. On $\mathbb{R}^3$ (`rank_fin_three_real`), the projective linear
  representation `scaleTwoC3Rep` of $C_3$ sending every element to $2 \cdot \mathrm{id}$ satisfies
  all standing assumptions while having $[1, 1] = 2 \neq 1$
  (`not_factor_one_one_eq_one_scaleTwoC3Rep`). Every representation $\rho$ is scalar-equivalent to
  `ρ.normalize`, which induces `ρ.normalizedRingFactorSet`.
-/

public section

namespace Papers.arxiv_2201_08764

/-! ### General Schreier factor systems and `(E1)`–`(E3)` -/

/-- A Schreier factor system $(\chi, [-,-])$ for an extension of `N` by `G` (`(E1)`–`(E3)`). -/
structure SchreierFactorSet (N G : Type*) [Group N] [Group G] where
  /-- Outer action map $\chi : G \to \mathrm{Aut}(N)$. -/
  aut : G → MulAut N
  /-- $2$-cocycle $[-,-] : G \times G \to N$. -/
  cocycle : G → G → N
  /-- Twisted multiplicativity `(E1)`: $\chi(g)(\chi(h)(x)) = [g, h]\,\chi(gh)(x)\,[g, h]^{-1}$. -/
  aut_mul : ∀ (g h : G) (x : N), aut g (aut h x) = cocycle g h * aut (g * h) x * (cocycle g h)⁻¹
  /-- Nonabelian $2$-cocycle condition `(E2)`: $[g, h][gh, k] = \chi(g)([h, k])\,[g, hk]$. -/
  cocycle_assoc : ∀ g h k : G,
    cocycle g h * cocycle (g * h) k = aut g (cocycle h k) * cocycle g (h * k)
  /-- Normalization condition `(E3)`: $[1, 1] = 1$. -/
  cocycle_one_one : cocycle 1 1 = 1

namespace SchreierFactorSet
section Basic
variable {N G : Type*} [Group N] [Group G]

@[ext] theorem ext {F₁ F₂ : SchreierFactorSet N G} (haut : ∀ g : G, F₁.aut g = F₂.aut g)
    (hcocycle : ∀ g h : G, F₁.cocycle g h = F₂.cocycle g h) : F₁ = F₂ := by
  cases F₁; cases F₂; congr
  · funext g; exact haut g
  · funext g h; exact hcocycle g h

attribute [grind =] cocycle_one_one

/-- Unconditional identity action `F.aut 1 x = x` derived from `(E1)` and `(E3)`. -/
@[grind =] theorem aut_one_apply (F : SchreierFactorSet N G) (x : N) : F.aut 1 x = x :=
  (F.aut 1).injective (by simpa [F.cocycle_one_one] using F.aut_mul 1 1 x)

/-- Unconditional identity law `F.aut 1 = 1` derived from `(E1)` and `(E3)`. -/
@[simp, grind =] theorem aut_one (F : SchreierFactorSet N G) : F.aut 1 = 1 :=
  MulEquiv.ext F.aut_one_apply

/-- Unconditional left normalization `[1, g] = 1` derived from `(E1)`–`(E3)`. -/
@[simp, grind =] theorem cocycle_one_left (F : SchreierFactorSet N G) (g : G) :
    F.cocycle 1 g = 1 := by
  have h := F.cocycle_assoc 1 1 g
  simp only [cocycle_one_one, one_mul, aut_one, MulAut.one_apply] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- Unconditional right normalization `[g, 1] = 1` derived from `(E1)`–`(E3)`. -/
@[simp, grind =] theorem cocycle_one_right (F : SchreierFactorSet N G) (g : G) :
    F.cocycle g 1 = 1 := by
  have h := F.cocycle_assoc g 1 1
  simp only [mul_one, cocycle_one_one, map_one, one_mul] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

end Basic
end SchreierFactorSet

/-! ### Schreier extension group $H(\chi, [-,-])$ and exactness -/

/-- The Schreier extension group $H(\chi, [-,-])$ associated with `F : SchreierFactorSet N G`,
whose elements represent formal products $a \overline{g}$ with $a \in N$ and $g \in G$. -/
@[ext]
structure SchreierExt {N G : Type*} [Group N] [Group G] (F : SchreierFactorSet N G) where
  /-- Normal-subgroup factor $a \in N$ of $a \overline{g}$. -/
  coeff : N
  /-- Quotient-group representative index $g \in G$ of $a \overline{g}$. -/
  base : G

namespace SchreierExt
section GroupStructure
variable {N G : Type*} [Group N] [Group G] {F : SchreierFactorSet N G}

/-- Multiplication $(a\overline{g})(b\overline{h}) = a\,\chi(g)(b)\,[g, h]\,\overline{gh}$. -/
instance instMul : Mul (SchreierExt F) where
  mul x y := ⟨x.coeff * F.aut x.base y.coeff * F.cocycle x.base y.base, x.base * y.base⟩

/-- Identity element $1\overline{1}$ of `SchreierExt F`. -/
instance instOne : One (SchreierExt F) where one := ⟨1, 1⟩

/-- Group inverse $(a\overline{g})^{-1} = (\chi(g^{-1})(a)\,[g^{-1}, g])^{-1}\overline{g^{-1}}$. -/
instance instInv : Inv (SchreierExt F) where
  inv x := ⟨(F.aut x.base⁻¹ x.coeff * F.cocycle x.base⁻¹ x.base)⁻¹, x.base⁻¹⟩

@[simp, grind =] theorem mul_coeff (x y : SchreierExt F) :
    (x * y).coeff = x.coeff * F.aut x.base y.coeff * F.cocycle x.base y.base := by rfl
@[simp, grind =] theorem mul_base (x y : SchreierExt F) : (x * y).base = x.base * y.base := by rfl
@[simp, grind =] theorem one_coeff : (1 : SchreierExt F).coeff = 1 := by rfl
@[simp, grind =] theorem one_base : (1 : SchreierExt F).base = 1 := by rfl
@[simp, grind =] theorem inv_coeff (x : SchreierExt F) :
    x⁻¹.coeff = (F.aut x.base⁻¹ x.coeff * F.cocycle x.base⁻¹ x.base)⁻¹ := by rfl
@[simp, grind =] theorem inv_base (x : SchreierExt F) : x⁻¹.base = x.base⁻¹ := by rfl

/-- Group structure on `SchreierExt F` ($H(\chi, [-,-])$). -/
instance instGroup : Group (SchreierExt F) where
  mul_assoc x y z := by
    ext
    · simp only [mul_coeff, mul_base, map_mul, F.aut_mul]
      calc
        x.coeff * F.aut x.base y.coeff * F.cocycle x.base y.base *
            F.aut (x.base * y.base) z.coeff * F.cocycle (x.base * y.base) z.base
          = x.coeff * F.aut x.base y.coeff * (F.cocycle x.base y.base *
              F.aut (x.base * y.base) z.coeff * (F.cocycle x.base y.base)⁻¹) *
              (F.cocycle x.base y.base * F.cocycle (x.base * y.base) z.base) := by group
        _ = x.coeff * (F.aut x.base y.coeff * (F.cocycle x.base y.base *
              F.aut (x.base * y.base) z.coeff * (F.cocycle x.base y.base)⁻¹) *
              F.aut x.base (F.cocycle y.base z.base)) *
              F.cocycle x.base (y.base * z.base) := by rw [F.cocycle_assoc]; group
    · exact mul_assoc x.base y.base z.base
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  inv_mul_cancel x := by
    ext; · simp only [mul_coeff, inv_coeff, inv_base, one_coeff]; group
    · exact inv_mul_cancel x.base

variable (F)

/-- Canonical monomorphism $N \to H(\chi, [-,-])$ sending $a \mapsto a\overline{1}$. -/
def inl : N →* SchreierExt F := ⟨⟨fun a ↦ ⟨a, 1⟩, rfl⟩, fun _ _ ↦ by ext <;> simp⟩
theorem inl_def (a : N) : inl F a = ⟨a, 1⟩ := by rfl
@[simp, grind =] theorem inl_coeff (a : N) : (inl F a).coeff = a := by rfl
@[simp, grind =] theorem inl_base (a : N) : (inl F a).base = 1 := by rfl

/-- `SchreierExt.inl F` is injective. -/
theorem inl_injective : Function.Injective (inl F) := fun _ _ h ↦ congrArg coeff h

/-- Canonical epimorphism $H(\chi, [-,-]) \to G$ sending $a\overline{g} \mapsto g$. -/
def proj : SchreierExt F →* G := ⟨⟨base, rfl⟩, fun _ _ ↦ rfl⟩
@[simp, grind =] theorem proj_apply (x : SchreierExt F) : proj F x = x.base := by rfl
@[grind =] theorem proj_inl (a : N) : proj F (inl F a) = 1 := by rfl

/-- Canonical coset representative $\overline{g} = 1\overline{g}$ in `SchreierExt F`. -/
def rep (g : G) : SchreierExt F := ⟨1, g⟩
theorem rep_def (g : G) : rep F g = ⟨1, g⟩ := by rfl
@[simp, grind =] theorem rep_coeff (g : G) : (rep F g).coeff = 1 := by rfl
@[simp, grind =] theorem rep_base (g : G) : (rep F g).base = g := by rfl
@[simp, grind =] theorem rep_one : rep F 1 = 1 := by rfl
@[grind =] theorem proj_rep (g : G) : proj F (rep F g) = g := by rfl

/-- `SchreierExt.proj F` is surjective. -/
theorem proj_surjective : Function.Surjective (proj F) := fun g ↦ ⟨rep F g, rfl⟩

/-- Decomposition `(inl F a) * (rep F g) = ⟨a, g⟩`. -/
@[simp, grind =] theorem inl_mul_rep (a : N) (g : G) : inl F a * rep F g = ⟨a, g⟩ := by ext <;> simp
/-- Commutation relation $\overline{g}(b\overline{1}) = (\chi(g)(b)\overline{1})\overline{g}$. -/
theorem rep_mul_inl (g : G) (b : N) : rep F g * inl F b = inl F (F.aut g b) * rep F g := by
  ext <;> simp
/-- Conjugation relation $\overline{g}(b\overline{1})\overline{g}^{-1} = \chi(g)(b)\overline{1}$. -/
theorem rep_conj_inl (g : G) (b : N) : rep F g * inl F b * (rep F g)⁻¹ = inl F (F.aut g b) :=
  mul_inv_eq_iff_eq_mul.mpr (rep_mul_inl F g b)
/-- Representative product law $\overline{g}\,\overline{h} = [g, h]\overline{1}\,\overline{gh}$. -/
theorem rep_mul_rep (g h : G) : rep F g * rep F h = inl F (F.cocycle g h) * rep F (g * h) := by
  ext <;> simp

/-- Embedded copy $N\overline{1} \le H(\chi, [-,-])$ of `N` inside `SchreierExt F`. -/
def normalSubgroup : Subgroup (SchreierExt F) := (inl F).range
@[simp, grind =] theorem mem_normalSubgroup_iff {x : SchreierExt F} :
    x ∈ normalSubgroup F ↔ x.base = 1 :=
  ⟨fun ⟨_, ha⟩ ↦ ha ▸ rfl, fun hx ↦ ⟨x.coeff, SchreierExt.ext rfl hx.symm⟩⟩
/-- Exactness `normalSubgroup F = (proj F).ker` of $1 \to N \to H(\chi, [-,-]) \to G \to 1$. -/
theorem normalSubgroup_eq_ker_proj : normalSubgroup F = (proj F).ker := by
  ext x; exact mem_normalSubgroup_iff F
/-- `normalSubgroup F` is a normal subgroup of `SchreierExt F`. -/
instance instNormalNormalSubgroup : (normalSubgroup F).Normal := by
  rw [normalSubgroup_eq_ker_proj]; infer_instance

/-- Canonical group isomorphism $N \cong N\overline{1}$ onto `normalSubgroup F`. -/
def normalSubgroupMulEquiv : N ≃* normalSubgroup F where
  toFun a := ⟨inl F a, ⟨a, rfl⟩⟩
  invFun x := x.1.coeff
  left_inv _ := rfl
  right_inv x := Subtype.ext (SchreierExt.ext rfl ((mem_normalSubgroup_iff F).mp x.2).symm)
  map_mul' a b := Subtype.ext (map_mul (inl F) a b)
@[simp, grind =] theorem coe_normalSubgroupMulEquiv (a : N) :
    (normalSubgroupMulEquiv F a : SchreierExt F) = inl F a := by rfl

/-- Canonical `GroupExtension N (SchreierExt F) G` short exact sequence
$1 \to N \xrightarrow{\mathrm{inl}} H(\chi, [-,-]) \xrightarrow{\mathrm{proj}} G \to 1$. -/
def toGroupExtension : GroupExtension N (SchreierExt F) G where
  inl := inl F
  rightHom := proj F
  inl_injective := inl_injective F
  range_inl_eq_ker_rightHom := normalSubgroup_eq_ker_proj F
  rightHom_surjective := proj_surjective F

@[simp, grind =] theorem toGroupExtension_inl : (toGroupExtension F).inl = inl F := by rfl
@[simp, grind =] theorem toGroupExtension_rightHom : (toGroupExtension F).rightHom = proj F :=
  by rfl

/-- Canonical set-theoretic section $g \mapsto \overline{g}$ of `SchreierExt.toGroupExtension F`. -/
def repSection : (toGroupExtension F).Section where
  toFun := rep F
  rightInverse_rightHom := proj_rep F

@[simp, grind =] theorem repSection_apply (g : G) : repSection F g = rep F g := by rfl

/-- Canonical quotient isomorphism $H(\chi, [-,-]) / N\overline{1} \cong G$. -/
noncomputable def quotientNormalSubgroupMulEquiv : (SchreierExt F ⧸ normalSubgroup F) ≃* G :=
  (toGroupExtension F).quotientRangeInlEquivRight
@[simp, grind =] theorem quotientNormalSubgroupMulEquiv_mk (x : SchreierExt F) :
    quotientNormalSubgroupMulEquiv F (QuotientGroup.mk x) = x.base := by rfl
end GroupStructure
end SchreierExt

/-! ### Converse extraction of a factor system from a group extension -/

section ConverseExtraction

/-- Nonabelian Schreier factor system $(\chi, [-,-])$ extracted from a normalized section
`σ : S.Section` (`σ 1 = 1`) of any `S : GroupExtension N E G`, via `S.conjAct (σ g)` and
`TauCeti.GroupExtension.factorSetFun σ`. -/
noncomputable def SchreierFactorSet.ofSection {N E G : Type*} [Group N] [Group E] [Group G]
    {S : GroupExtension N E G} (σ : S.Section) (hσ : σ 1 = 1) : SchreierFactorSet N G where
  aut g := S.conjAct (σ g)
  cocycle g h := TauCeti.GroupExtension.factorSetFun σ (g, h)
  aut_mul g h x := by
    apply S.inl_injective
    simp only [GroupExtension.inl_conjAct_comm, map_mul, map_inv,
      TauCeti.GroupExtension.inl_factorSetFun]
    group
  cocycle_assoc g h k := GroupExtension.Section.factorSetFun_mul σ g h k
  cocycle_one_one := σ.factorSetFun_one_left hσ 1

@[simp, grind =] theorem SchreierFactorSet.ofSection_aut {N E G : Type*} [Group N] [Group E]
    [Group G] {S : GroupExtension N E G} (σ : S.Section) (hσ : σ 1 = 1) (g : G) :
    (SchreierFactorSet.ofSection σ hσ).aut g = S.conjAct (σ g) := by rfl
@[simp, grind =] theorem SchreierFactorSet.ofSection_cocycle {N E G : Type*} [Group N] [Group E]
    [Group G] {S : GroupExtension N E G} (σ : S.Section) (hσ : σ 1 = 1) (g h : G) :
    (SchreierFactorSet.ofSection σ hσ).cocycle g h =
      TauCeti.GroupExtension.factorSetFun σ (g, h) := by rfl

/-- Canonical `GroupExtension.Equiv` from `SchreierExt.toGroupExtension (ofSection σ hσ)` onto `S`
sending $a\overline{g} \mapsto \mathrm{inl}(a)\,\sigma(g)$. -/
noncomputable def SchreierFactorSet.sectionToGroupExtensionEquiv {N E G : Type*} [Group N]
    [Group E] [Group G] {S : GroupExtension N E G} (σ : S.Section) (hσ : σ 1 = 1) :
    (SchreierExt.toGroupExtension (SchreierFactorSet.ofSection σ hσ)).Equiv S :=
  GroupExtension.Equiv.ofMonoidHom
    { toFun := fun x ↦ S.inl x.coeff * σ x.base
      map_one' := by simp [hσ]
      map_mul' := fun x y ↦ by
        simp only [SchreierExt.mul_coeff, SchreierExt.mul_base, ofSection_aut, ofSection_cocycle,
          map_mul, GroupExtension.inl_conjAct_comm, TauCeti.GroupExtension.inl_factorSetFun]
        group }
    (by ext a; simp [hσ])
    (by ext x; simp)

@[simp, grind =] theorem SchreierFactorSet.sectionToGroupExtensionEquiv_apply {N E G : Type*}
    [Group N] [Group E] [Group G] {S : GroupExtension N E G} (σ : S.Section) (hσ : σ 1 = 1)
    (x : SchreierExt (SchreierFactorSet.ofSection σ hσ)) :
    SchreierFactorSet.sectionToGroupExtensionEquiv σ hσ x = S.inl x.coeff * σ x.base := by rfl

section NormalSubgroupTransversal
variable {H G : Type*} [Group H] [Group G] {N : Subgroup H} [N.Normal]

/-- `GroupExtension N H G` attached to a normal subgroup `N ◁ H` and quotient isomorphism
`q : (H ⧸ N) ≃* G`. -/
def normalSubgroupGroupExtension (q : (H ⧸ N) ≃* G) : GroupExtension N H G where
  inl := N.subtype
  rightHom := q.toMonoidHom.comp (QuotientGroup.mk' N)
  inl_injective := Subgroup.subtype_injective N
  range_inl_eq_ker_rightHom := by
    rw [Subgroup.range_subtype, MonoidHom.ker_comp_of_injective _ _ q.injective,
      QuotientGroup.ker_mk']
  rightHom_surjective := q.surjective.comp (QuotientGroup.mk'_surjective N)

/-- Every group extension $N \trianglelefteq H$ with $q : (H \mathbin{/\!/} N) \simeq_* G$ admits a
normalized coset transversal $\overline{(-)} : G \to H$ with $\overline{1} = 1$ and
$q(\overline{g}N) = g$. -/
theorem exists_normalized_transversal (q : (H ⧸ N) ≃* G) :
    ∃ bar : G → H, bar 1 = 1 ∧ ∀ g : G, q (QuotientGroup.mk (bar g)) = g := by
  let S := normalSubgroupGroupExtension q
  let σ := TauCeti.GroupExtension.normalizeSection S.surjInvRightHom
  exact ⟨σ, TauCeti.GroupExtension.normalizeSection_one _, fun g ↦ σ.rightHom_section g⟩

private lemma transversal_cocycle_mem (q : (H ⧸ N) ≃* G) (bar : G → H)
    (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g) (g h : G) :
    bar g * bar h * (bar (g * h))⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff]; apply q.injective; simp [map_mul, map_inv, hbar_proj]

private lemma transversal_div_mem (q : (H ⧸ N) ≃* G) (bar : G → H)
    (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g) (y : H) :
    y * (bar (q (QuotientGroup.mk y)))⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff]; apply q.injective; simp [map_mul, map_inv, hbar_proj]

/-- Factor system $(\chi, [-,-])$ on `(N, G)` extracted from a normalized coset transversal
`bar : G → H` via $\chi(g)(a) = \overline{g} a \overline{g}^{-1}$ and
$\overline{g}\overline{h} = [g, h]\overline{gh}$. -/
def SchreierFactorSet.ofTransversal (q : (H ⧸ N) ≃* G) (bar : G → H) (hbar_one : bar 1 = 1)
    (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g) : SchreierFactorSet N G where
  aut g :=
    { toFun := fun a ↦ ⟨bar g * (a : H) * (bar g)⁻¹, by
        exact (inferInstance : N.Normal).conj_mem a.1 a.2 (bar g)⟩
      invFun := fun a ↦ ⟨(bar g)⁻¹ * (a : H) * bar g, by
        exact (inferInstance : N.Normal).conj_mem' a.1 a.2 (bar g)⟩
      left_inv := fun a ↦ by ext; dsimp only; group
      right_inv := fun a ↦ by ext; dsimp only; group
      map_mul' := fun a b ↦ by ext; dsimp only [Subgroup.coe_mul]; group }
  cocycle g h := ⟨bar g * bar h * (bar (g * h))⁻¹, by
    exact transversal_cocycle_mem q bar hbar_proj g h⟩
  aut_mul g h x := by
    ext; dsimp only [Subgroup.coe_mul, Subgroup.coe_inv, MulEquiv.coe_mk, Equiv.coe_fn_mk]; group
  cocycle_assoc g h k := by
    ext; dsimp only [Subgroup.coe_mul, MulEquiv.coe_mk, Equiv.coe_fn_mk]
    rw [mul_assoc g h k]; group
  cocycle_one_one := by ext; simp [hbar_one]

@[simp, grind =] theorem SchreierFactorSet.coe_ofTransversal_aut_apply (q : (H ⧸ N) ≃* G)
    (bar : G → H) (hbar_one : bar 1 = 1) (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g)
    (g : G) (a : N) :
    ((SchreierFactorSet.ofTransversal q bar hbar_one hbar_proj).aut g a : H) =
      bar g * (a : H) * (bar g)⁻¹ := by rfl
@[simp, grind =] theorem SchreierFactorSet.coe_ofTransversal_cocycle (q : (H ⧸ N) ≃* G)
    (bar : G → H) (hbar_one : bar 1 = 1) (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g)
    (g h : G) :
    ((SchreierFactorSet.ofTransversal q bar hbar_one hbar_proj).cocycle g h : H) =
      bar g * bar h * (bar (g * h))⁻¹ := by rfl

/-- Group isomorphism $H(\chi, [-,-]) \simeq_* H$ sending
$a\overline{g} \mapsto a \cdot \mathrm{bar}(g)$ for any normalized transversal `bar : G → H`. -/
def mulEquivOfTransversal (q : (H ⧸ N) ≃* G) (bar : G → H) (hbar_one : bar 1 = 1)
    (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g) :
    SchreierExt (SchreierFactorSet.ofTransversal q bar hbar_one hbar_proj) ≃* H where
  toFun x := (x.coeff : H) * bar x.base
  invFun y :=
    ⟨⟨y * (bar (q (QuotientGroup.mk y)))⁻¹, by exact transversal_div_mem q bar hbar_proj y⟩,
      q (QuotientGroup.mk y)⟩
  left_inv x := by
    have hmk : QuotientGroup.mk ((x.coeff : H) * bar x.base) =
        (QuotientGroup.mk (bar x.base) : H ⧸ N) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (x.coeff : H)).mpr x.coeff.2, one_mul]
    refine SchreierExt.ext (Subtype.ext ?_) ?_
    · dsimp only; rw [hmk, hbar_proj]; group
    · dsimp only; rw [hmk, hbar_proj]
  right_inv y := by dsimp only; group
  map_mul' x y := by
    simp only [SchreierExt.mul_coeff, SchreierExt.mul_base, Subgroup.coe_mul,
      SchreierFactorSet.coe_ofTransversal_aut_apply, SchreierFactorSet.coe_ofTransversal_cocycle]
    group

@[simp, grind =] theorem mulEquivOfTransversal_apply (q : (H ⧸ N) ≃* G) (bar : G → H)
    (hbar_one : bar 1 = 1) (hbar_proj : ∀ g : G, q (QuotientGroup.mk (bar g)) = g)
    (x : SchreierExt (SchreierFactorSet.ofTransversal q bar hbar_one hbar_proj)) :
    mulEquivOfTransversal q bar hbar_one hbar_proj x = (x.coeff : H) * bar x.base := by rfl

end NormalSubgroupTransversal

end ConverseExtraction

/-! ### Equivalence `(E4)`–`(E6)` of Schreier factor systems and isomorphic extensions -/

namespace SchreierFactorSet
section Equivalence
variable {N G : Type*} [Group N] [Group G]

/-- Witness predicate `(E4)`–`(E6)` asserting `μ : G → N` realizes an equivalence from `F` to
`F'`. -/
def EquivWitness (F F' : SchreierFactorSet N G) (μ : G → N) : Prop :=
  (∀ (g : G) (x : N), F'.aut g x = (μ g)⁻¹ * F.aut g x * μ g) ∧
    (∀ g h : G, F.cocycle g h * μ (g * h) = μ g * F'.aut g (μ h) * F'.cocycle g h) ∧ μ 1 = 1
theorem equivWitness_def (F F' : SchreierFactorSet N G) (μ : G → N) :
    F.EquivWitness F' μ =
      ((∀ (g : G) (x : N), F'.aut g x = (μ g)⁻¹ * F.aut g x * μ g) ∧
        (∀ g h : G, F.cocycle g h * μ (g * h) = μ g * F'.aut g (μ h) * F'.cocycle g h) ∧
        μ 1 = 1) := by rfl
@[simp, grind =] theorem equivWitness_iff {F F' : SchreierFactorSet N G} {μ : G → N} :
    F.EquivWitness F' μ ↔
      (∀ (g : G) (x : N), F'.aut g x = (μ g)⁻¹ * F.aut g x * μ g) ∧
        (∀ g h : G, F.cocycle g h * μ (g * h) = μ g * F'.aut g (μ h) * F'.cocycle g h) ∧
        μ 1 = 1 := (Iff.rfl)

/-- Constant-$1$ witness for reflexivity of `SchreierFactorSet.EquivWitness`. -/
theorem EquivWitness.refl (F : SchreierFactorSet N G) : F.EquivWitness F (fun _ ↦ 1) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, rfl⟩

/-- Pointwise-inverse witness for symmetry of `SchreierFactorSet.EquivWitness`. -/
theorem EquivWitness.symm {F F' : SchreierFactorSet N G} {μ : G → N} (h : F.EquivWitness F' μ) :
    F'.EquivWitness F (fun g ↦ (μ g)⁻¹) := by
  rcases h with ⟨h4, h5, h6⟩
  refine ⟨fun g x ↦ by rw [h4 g x]; group, fun g k ↦ ?_, by simp [h6]⟩
  apply mul_right_cancel (b := μ (g * k))
  have hconj : (μ g)⁻¹ * F.aut g (μ k)⁻¹ * μ g = F'.aut g (μ k)⁻¹ := (h4 g (μ k)⁻¹).symm
  calc
    F'.cocycle g k * (μ (g * k))⁻¹ * μ (g * k)
      = F'.aut g (μ k)⁻¹ * F'.aut g (μ k) * F'.cocycle g k := by
        rw [← map_mul, inv_mul_cancel, map_one, one_mul]; group
    _ = (μ g)⁻¹ * F.aut g (μ k)⁻¹ * (μ g * F'.aut g (μ k) * F'.cocycle g k) := by
        rw [← hconj]; group
    _ = (μ g)⁻¹ * F.aut g (μ k)⁻¹ * F.cocycle g k * μ (g * k) := by rw [← h5 g k]; group

/-- Pointwise-product witness for transitivity of `SchreierFactorSet.EquivWitness`. -/
theorem EquivWitness.trans {F₁ F₂ F₃ : SchreierFactorSet N G} {μ₁ μ₂ : G → N}
    (h₁₂ : F₁.EquivWitness F₂ μ₁) (h₂₃ : F₂.EquivWitness F₃ μ₂) :
    F₁.EquivWitness F₃ (fun g ↦ μ₁ g * μ₂ g) := by
  rcases h₁₂ with ⟨h4₁, h5₁, h6₁⟩; rcases h₂₃ with ⟨h4₂, h5₂, h6₂⟩
  refine ⟨fun g x ↦ by rw [h4₂ g x, h4₁ g x]; group, fun g k ↦ ?_, by simp [h6₁, h6₂]⟩
  have hswap : F₂.aut g (μ₁ k) * μ₂ g = μ₂ g * F₃.aut g (μ₁ k) := by rw [h4₂ g (μ₁ k)]; group
  calc
    F₁.cocycle g k * (μ₁ (g * k) * μ₂ (g * k))
      = μ₁ g * F₂.aut g (μ₁ k) * (F₂.cocycle g k * μ₂ (g * k)) := by
        rw [← mul_assoc (F₁.cocycle g k), h5₁ g k]; group
    _ = μ₁ g * (F₂.aut g (μ₁ k) * μ₂ g) * F₃.aut g (μ₂ k) * F₃.cocycle g k := by
        rw [h5₂ g k]; group
    _ = (μ₁ g * μ₂ g) * F₃.aut g (μ₁ k * μ₂ k) * F₃.cocycle g k := by rw [hswap, map_mul]; group

/-- Equivalence of Schreier factor systems (`(E4)`–`(E6)`). -/
def Equiv (F F' : SchreierFactorSet N G) : Prop := ∃ μ : G → N, F.EquivWitness F' μ
theorem equiv_def (F F' : SchreierFactorSet N G) :
    F.Equiv F' = ∃ μ : G → N, F.EquivWitness F' μ := by rfl
@[simp, grind =] theorem equiv_iff {F F' : SchreierFactorSet N G} :
    F.Equiv F' ↔ ∃ μ : G → N, F.EquivWitness F' μ := (Iff.rfl)

/-- Equivalence of Schreier factor systems is reflexive. -/
@[refl] theorem Equiv.refl (F : SchreierFactorSet N G) : F.Equiv F := ⟨_, EquivWitness.refl F⟩

/-- Equivalence of Schreier factor systems is symmetric. -/
@[symm] theorem Equiv.symm {F F' : SchreierFactorSet N G} (h : F.Equiv F') : F'.Equiv F :=
  let ⟨_, hμ⟩ := h; ⟨_, hμ.symm⟩

/-- Equivalence of Schreier factor systems is transitive. -/
@[trans] theorem Equiv.trans {F₁ F₂ F₃ : SchreierFactorSet N G} (h₁₂ : F₁.Equiv F₂)
    (h₂₃ : F₂.Equiv F₃) : F₁.Equiv F₃ :=
  let ⟨_, h₁⟩ := h₁₂; let ⟨_, h₂⟩ := h₂₃; ⟨_, h₁.trans h₂⟩

variable (N G) in
/-- `Setoid` of Schreier factor systems up to `(E4)`–`(E6)` equivalence. -/
def equivSetoid : Setoid (SchreierFactorSet N G) := ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩

end Equivalence
end SchreierFactorSet

/-- Equivalence of Schreier extensions $H(\chi, [-,-]) \xrightarrow{\sim} H(\chi', [-,-]')$,
defined via Mathlib's `GroupExtension.Equiv` between `SchreierExt.toGroupExtension F` and
`SchreierExt.toGroupExtension F'`. -/
abbrev SchreierExtEquiv {N G : Type*} [Group N] [Group G]
    (F F' : SchreierFactorSet N G) : Type _ :=
  (SchreierExt.toGroupExtension F).Equiv (SchreierExt.toGroupExtension F')

namespace SchreierExt
section ExtEquivCoords
variable {N G : Type*} [Group N] [Group G] {F F' : SchreierFactorSet N G}

@[simp, grind =] theorem equiv_base_apply (e : SchreierExtEquiv F F') (x : SchreierExt F) :
    (e x).base = x.base := e.rightHom_map x

/-- Explicit formula `e ⟨a, g⟩ = ⟨a * (e (rep F g)).coeff, g⟩` for `e : SchreierExtEquiv F F'`. -/
theorem equiv_apply_eq (e : SchreierExtEquiv F F') (a : N) (g : G) :
    e ⟨a, g⟩ = ⟨a * (e (rep F g)).coeff, g⟩ := by
  have hinl : e (inl F a) = inl F' a := e.map_inl a
  have hrep : e (rep F g) = ⟨(e (rep F g)).coeff, g⟩ :=
    SchreierExt.ext rfl (equiv_base_apply e (rep F g))
  rw [← inl_mul_rep F a g, map_mul, hinl, hrep]; ext <;> simp

/-- Every `e : SchreierExtEquiv F F'` extracts a factor-system equivalence witness
`μ g = (e (rep F g)).coeff`. -/
theorem equivWitness_of_equiv (e : SchreierExtEquiv F F') :
    F.EquivWitness F' (fun g ↦ (e (rep F g)).coeff) := by
  have hinl : ∀ a : N, e (inl F a) = inl F' a := fun a ↦ e.map_inl a
  let μ : G → N := fun g ↦ (e (rep F g)).coeff
  have hrep : ∀ g : G, e (rep F g) = ⟨μ g, g⟩ := fun g ↦ by
    change e ⟨1, g⟩ = ⟨μ g, g⟩; rw [equiv_apply_eq e 1 g, one_mul]
  refine ⟨fun g x ↦ ?_, fun g k ↦ ?_, ?_⟩
  · have h := congrArg e (rep_mul_inl F g x)
    rw [map_mul, map_mul, hrep g, hinl, hinl] at h
    have hc : μ g * F'.aut g x = F.aut g x * μ g := by simpa using congrArg coeff h
    calc
      F'.aut g x = (μ g)⁻¹ * (μ g * F'.aut g x) := by group
      _ = (μ g)⁻¹ * F.aut g x * μ g := by rw [hc]; group
  · have h := congrArg e (rep_mul_rep F g k)
    rw [map_mul, map_mul, hrep g, hrep k, hinl, hrep (g * k)] at h
    simpa using (congrArg coeff h).symm
  · change (e (rep F 1)).coeff = 1
    rw [rep_one, map_one, one_coeff]

end ExtEquivCoords
end SchreierExt

namespace SchreierFactorSet
section ExtEquivBridge
variable {N G : Type*} [Group N] [Group G] {F F' : SchreierFactorSet N G}

/-- Extension isomorphism $H(\chi, [-,-]) \xrightarrow{\sim} H(\chi', [-,-]')$ sending
$a\overline{g} \mapsto a\mu(g)\tilde{g}$ induced by `h : F.EquivWitness F' μ`. -/
def EquivWitness.toExtEquiv {μ : G → N} (h : F.EquivWitness F' μ) : SchreierExtEquiv F F' where
  toFun x := ⟨x.coeff * μ x.base, x.base⟩
  invFun y := ⟨y.coeff * (μ y.base)⁻¹, y.base⟩
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    rcases h with ⟨h4, h5, _⟩
    refine SchreierExt.ext ?_ rfl
    simp only [SchreierExt.mul_coeff, SchreierExt.mul_base, map_mul]
    calc
      x.coeff * F.aut x.base y.coeff * F.cocycle x.base y.base * μ (x.base * y.base)
        = x.coeff * F.aut x.base y.coeff *
            (μ x.base * F'.aut x.base (μ y.base) * F'.cocycle x.base y.base) := by
          rw [mul_assoc (x.coeff * F.aut x.base y.coeff), h5 x.base y.base]
      _ = x.coeff * μ x.base * ((μ x.base)⁻¹ * F.aut x.base y.coeff * μ x.base) *
            F'.aut x.base (μ y.base) * F'.cocycle x.base y.base := by group
      _ = x.coeff * μ x.base * (F'.aut x.base y.coeff * F'.aut x.base (μ y.base)) *
            F'.cocycle x.base y.base := by rw [← h4 x.base y.coeff]; group
  inl_comm := funext fun a ↦ by
    change (⟨a * μ 1, (1 : G)⟩ : SchreierExt F') = ⟨a, 1⟩
    rw [h.2.2, mul_one]
  rightHom_comm := rfl

@[simp, grind =] theorem EquivWitness.toExtEquiv_coeff {μ : G → N} (h : F.EquivWitness F' μ)
    (x : SchreierExt F) : (h.toExtEquiv x).coeff = x.coeff * μ x.base := by rfl
@[grind =] theorem EquivWitness.toExtEquiv_base {μ : G → N} (h : F.EquivWitness F' μ)
    (x : SchreierExt F) : (h.toExtEquiv x).base = x.base := by rfl

/-- Two Schreier factor systems are equivalent iff their Schreier extensions are equivalent. -/
theorem equiv_iff_nonempty_extEquiv : F.Equiv F' ↔ Nonempty (SchreierExtEquiv F F') :=
  ⟨fun ⟨_, hμ⟩ ↦ ⟨hμ.toExtEquiv⟩, fun ⟨e⟩ ↦ ⟨_, SchreierExt.equivWitness_of_equiv e⟩⟩

end ExtEquivBridge

/-! ### Central, projective, split, and direct Schreier extensions -/

section SpecialClasses
variable {N G : Type*} [Group N] [Group G]

/-- `F` defines a central extension of `N` by `G` if every `[g, h]` lies in `Subgroup.center N`. -/
def IsCentralExt (F : SchreierFactorSet N G) : Prop := ∀ g h : G, F.cocycle g h ∈ Subgroup.center N
theorem isCentralExt_def (F : SchreierFactorSet N G) :
    F.IsCentralExt = ∀ g h : G, F.cocycle g h ∈ Subgroup.center N := by rfl
@[simp, grind =] theorem isCentralExt_iff {F : SchreierFactorSet N G} :
    F.IsCentralExt ↔ ∀ g h : G, F.cocycle g h ∈ Subgroup.center N := (Iff.rfl)

/-- A Schreier extension is central iff $\chi : G \to \mathrm{Aut}(N)$ is a group homomorphism. -/
theorem isCentralExt_iff_aut_mul {F : SchreierFactorSet N G} :
    F.IsCentralExt ↔ ∀ g h : G, F.aut (g * h) = F.aut g * F.aut h := by
  refine ⟨fun h g k ↦ MulEquiv.ext fun x ↦ ?_, fun h g k ↦ Subgroup.mem_center_iff.mpr fun y ↦ ?_⟩
  · rw [MulAut.mul_apply, F.aut_mul]
    have hc := Subgroup.mem_center_iff.mp (h g k) (F.aut (g * k) x)
    calc
      F.aut (g * k) x = F.aut (g * k) x * F.cocycle g k * (F.cocycle g k)⁻¹ := by group
      _ = F.cocycle g k * F.aut (g * k) x * (F.cocycle g k)⁻¹ := by rw [hc]
  · have hm : F.aut g (F.aut k ((F.aut (g * k)).symm y)) = y := by
      rw [← MulAut.mul_apply, ← h g k, MulEquiv.apply_symm_apply]
    have he1 := F.aut_mul g k ((F.aut (g * k)).symm y)
    rw [hm, MulEquiv.apply_symm_apply] at he1
    calc
      y * F.cocycle g k = F.cocycle g k * y * (F.cocycle g k)⁻¹ * F.cocycle g k := by rw [← he1]
      _ = F.cocycle g k * y := by group

/-- Group homomorphism $\chi : G \to \mathrm{Aut}(N)$ induced by a central factor system. -/
def IsCentralExt.toAutHom {F : SchreierFactorSet N G} (h : F.IsCentralExt) : G →* MulAut N :=
  ⟨⟨F.aut, F.aut_one⟩, isCentralExt_iff_aut_mul.mp h⟩
@[simp, grind =] theorem IsCentralExt.toAutHom_apply {F : SchreierFactorSet N G}
    (h : F.IsCentralExt) (g : G) : h.toAutHom g = F.aut g := by rfl

/-- `F` defines a projective extension of `N` by `G` if $\chi(g) = \mathrm{id}_N$ for all `g`. -/
def IsProjectiveExt (F : SchreierFactorSet N G) : Prop := ∀ g : G, F.aut g = 1
theorem isProjectiveExt_def (F : SchreierFactorSet N G) :
    F.IsProjectiveExt = ∀ g : G, F.aut g = 1 := by rfl
@[simp, grind =] theorem isProjectiveExt_iff {F : SchreierFactorSet N G} :
    F.IsProjectiveExt ↔ ∀ g : G, F.aut g = 1 := (Iff.rfl)

/-- Every projective Schreier extension is a central extension. -/
theorem IsProjectiveExt.isCentralExt {F : SchreierFactorSet N G} (h : F.IsProjectiveExt) :
    F.IsCentralExt := isCentralExt_iff_aut_mul.mpr fun g k ↦ by rw [h, h, h, one_mul]

/-- Reduced multiplication $(a\overline{g})(b\overline{h}) = ab[g, h]\overline{gh}$ when
`F.IsProjectiveExt`. -/
theorem IsProjectiveExt.mul_def {F : SchreierFactorSet N G} (h : F.IsProjectiveExt)
    (x y : SchreierExt F) :
    x * y = ⟨x.coeff * y.coeff * F.cocycle x.base y.base, x.base * y.base⟩ :=
  SchreierExt.ext (by simp [h x.base]) rfl

/-- `F` defines a split extension (semidirect product) of `N` by `G` if `[g, h] = 1` everywhere. -/
def IsSplitExt (F : SchreierFactorSet N G) : Prop := ∀ g h : G, F.cocycle g h = 1
theorem isSplitExt_def (F : SchreierFactorSet N G) :
    F.IsSplitExt = ∀ g h : G, F.cocycle g h = 1 := by rfl
@[simp, grind =] theorem isSplitExt_iff {F : SchreierFactorSet N G} :
    F.IsSplitExt ↔ ∀ g h : G, F.cocycle g h = 1 := (Iff.rfl)

/-- Every split Schreier extension is a central extension. -/
theorem IsSplitExt.isCentralExt {F : SchreierFactorSet N G} (h : F.IsSplitExt) : F.IsCentralExt :=
  fun g k ↦ by rw [h g k]; exact Subgroup.one_mem (Subgroup.center N)

/-- Canonical group isomorphism $H(\chi, 1) \simeq_* N \rtimes_\chi G$ for a split extension. -/
def IsSplitExt.mulEquivSemidirectProduct {F : SchreierFactorSet N G} (h : F.IsSplitExt) :
    SchreierExt F ≃* N ⋊[h.isCentralExt.toAutHom] G :=
  ⟨⟨fun x ↦ ⟨x.coeff, x.base⟩, fun y ↦ ⟨y.left, y.right⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun x y ↦ SemidirectProduct.ext (by simp [h x.base y.base]) rfl⟩

@[simp, grind =] theorem IsSplitExt.mulEquivSemidirectProduct_left {F : SchreierFactorSet N G}
    (h : F.IsSplitExt) (x : SchreierExt F) :
    (h.mulEquivSemidirectProduct x).left = x.coeff := by rfl
@[simp, grind =] theorem IsSplitExt.mulEquivSemidirectProduct_right {F : SchreierFactorSet N G}
    (h : F.IsSplitExt) (x : SchreierExt F) :
    (h.mulEquivSemidirectProduct x).right = x.base := by rfl

/-- `F` defines a direct extension of `N` by `G` if it is both projective and split. -/
def IsDirectExt (F : SchreierFactorSet N G) : Prop := F.IsProjectiveExt ∧ F.IsSplitExt
theorem isDirectExt_def (F : SchreierFactorSet N G) :
    F.IsDirectExt = (F.IsProjectiveExt ∧ F.IsSplitExt) := by rfl
@[simp, grind =] theorem isDirectExt_iff {F : SchreierFactorSet N G} :
    F.IsDirectExt ↔ F.IsProjectiveExt ∧ F.IsSplitExt := (Iff.rfl)

/-- Canonical group isomorphism $H(1, 1) \simeq_* N \times G$ for a direct Schreier extension. -/
def IsDirectExt.mulEquivProd {F : SchreierFactorSet N G} (h : F.IsDirectExt) :
    SchreierExt F ≃* N × G :=
  ⟨⟨fun x ↦ (x.coeff, x.base), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    fun x y ↦ by ext <;> simp [h.1 x.base, h.2 x.base y.base]⟩

@[simp, grind =] theorem IsDirectExt.mulEquivProd_apply {F : SchreierFactorSet N G}
    (h : F.IsDirectExt) (x : SchreierExt F) : h.mulEquivProd x = (x.coeff, x.base) := by rfl

end SpecialClasses

/-- Over an abelian group `N`, every Schreier extension of `N` by `G` is central. -/
theorem isCentralExt_of_commGroup {N G : Type*} [CommGroup N] [Group G]
    (F : SchreierFactorSet N G) : F.IsCentralExt :=
  fun g h ↦ Subgroup.mem_center_iff.mpr fun y ↦ mul_comm y (F.cocycle g h)

end SchreierFactorSet

/-- Trivial Schreier factor system $(\mathrm{id}_N, 1)$ defining the direct product $N \times G$. -/
def directFactorSet (N G : Type*) [Group N] [Group G] : SchreierFactorSet N G :=
  ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, rfl⟩
@[simp, grind =] theorem directFactorSet_aut {N G : Type*} [Group N] [Group G] (g : G) :
    (directFactorSet N G).aut g = 1 := by rfl
@[simp, grind =] theorem directFactorSet_cocycle {N G : Type*} [Group N] [Group G] (g h : G) :
    (directFactorSet N G).cocycle g h = 1 := by rfl

/-- `directFactorSet N G` satisfies `IsDirectExt`. -/
theorem isDirectExt_directFactorSet (N G : Type*) [Group N] [Group G] :
    (directFactorSet N G).IsDirectExt := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `F.IsDirectExt` holds iff `F = directFactorSet N G`. -/
theorem SchreierFactorSet.isDirectExt_iff_eq_directFactorSet {N G : Type*} [Group N] [Group G]
    {F : SchreierFactorSet N G} : F.IsDirectExt ↔ F = directFactorSet N G :=
  ⟨fun ⟨h1, h2⟩ ↦ SchreierFactorSet.ext h1 h2, fun h ↦ h ▸ isDirectExt_directFactorSet N G⟩

/-! ### Division-ring factor systems `(K, G)` and extensions of $K^\times$ by $G$ -/

/-- Factor system $(\chi, [-,-])$ for $(K, G)$ over a division ring `K`, consisting of ring
automorphisms $\chi : G \to \mathrm{Aut}(K)$ and units $[-,-] : G \times G \to K^\times$ satisfying
`(E1)`–`(E3)`. -/
structure RingFactorSet (K G : Type*) [DivisionRing K] [Group G] where
  /-- Companion ring automorphisms $\chi : G \to \mathrm{Aut}(K)$. -/
  ringAut : G → (K ≃+* K)
  /-- Multiplicative $2$-cocycle $[-,-] : G \times G \to K^\times$. -/
  cocycle : G → G → Kˣ
  /-- Twisted multiplicativity `(E1)` on `K`. -/
  ringAut_mul : ∀ (g h : G) (a : K),
    ringAut g (ringAut h a) = (cocycle g h : K) * ringAut (g * h) a * (↑(cocycle g h)⁻¹ : K)
  /-- Nonabelian $2$-cocycle identity `(E2)` in `K^\times`. -/
  cocycle_assoc : ∀ g h k : G,
    cocycle g h * cocycle (g * h) k =
      Units.map (ringAut g).toMonoidHom (cocycle h k) * cocycle g (h * k)
  /-- Normalization `(E3)`: $[1, 1] = 1$. -/
  cocycle_one_one : cocycle 1 1 = 1

namespace RingFactorSet
section Basic
variable {K G : Type*} [DivisionRing K] [Group G]

@[ext] theorem ext {F₁ F₂ : RingFactorSet K G} (hringAut : ∀ g : G, F₁.ringAut g = F₂.ringAut g)
    (hcocycle : ∀ g h : G, F₁.cocycle g h = F₂.cocycle g h) : F₁ = F₂ := by
  cases F₁; cases F₂; congr
  · funext g; exact hringAut g
  · funext g h; exact hcocycle g h

attribute [grind =] cocycle_one_one

/-- Underlying `SchreierFactorSet Kˣ G` of `F : RingFactorSet K G`. -/
def toSchreierFactorSet (F : RingFactorSet K G) : SchreierFactorSet Kˣ G where
  aut g := Units.mapEquiv (F.ringAut g).toMulEquiv
  cocycle := F.cocycle
  aut_mul g h x := by exact Units.ext (F.ringAut_mul g h (x : K))
  cocycle_assoc := F.cocycle_assoc
  cocycle_one_one := F.cocycle_one_one

@[simp, grind =] theorem toSchreierFactorSet_cocycle (F : RingFactorSet K G) (g h : G) :
    F.toSchreierFactorSet.cocycle g h = F.cocycle g h := by rfl
@[simp, grind =] theorem toSchreierFactorSet_aut_apply (F : RingFactorSet K G) (g : G) (u : Kˣ) :
    F.toSchreierFactorSet.aut g u = Units.map (F.ringAut g).toMonoidHom u := by rfl
@[grind =] theorem coe_toSchreierFactorSet_aut_apply (F : RingFactorSet K G) (g : G) (u : Kˣ) :
    (F.toSchreierFactorSet.aut g u : K) = F.ringAut g (u : K) := by rfl

/-- `RingFactorSet.toSchreierFactorSet` is injective since ring automorphisms fix `0`. -/
theorem toSchreierFactorSet_injective : Function.Injective (@toSchreierFactorSet K G _ _) := by
  intro F₁ F₂ h
  refine ext (fun g ↦ RingEquiv.ext fun x ↦ ?_) (fun g k ↦ ?_)
  · by_cases hx : x = 0
    · subst hx; simp
    · have hu := MulEquiv.congr_fun (congrArg (fun S ↦ S.aut g) h) (Units.mk0 x hx)
      simpa using congrArg (fun u : Kˣ ↦ (u : K)) hu
  · exact congrFun (congrFun (congrArg SchreierFactorSet.cocycle h) g) k

/-- Unconditional identity law `F.ringAut 1 a = a` derived from `(E1)` and `(E3)`. -/
@[grind =] theorem ringAut_one_apply (F : RingFactorSet K G) (a : K) : F.ringAut 1 a = a :=
  (F.ringAut 1).injective (by simpa [F.cocycle_one_one] using F.ringAut_mul 1 1 a)
/-- Unconditional identity law `F.ringAut 1 = RingEquiv.refl K`. -/
@[simp, grind =] theorem ringAut_one (F : RingFactorSet K G) : F.ringAut 1 = RingEquiv.refl K :=
  RingEquiv.ext F.ringAut_one_apply
/-- Unconditional left normalization `[1, g] = 1` for `RingFactorSet`. -/
@[simp, grind =] theorem cocycle_one_left (F : RingFactorSet K G) (g : G) :
    F.cocycle 1 g = 1 := F.toSchreierFactorSet.cocycle_one_left g
/-- Unconditional right normalization `[g, 1] = 1` for `RingFactorSet`. -/
@[simp, grind =] theorem cocycle_one_right (F : RingFactorSet K G) (g : G) :
    F.cocycle g 1 = 1 := F.toSchreierFactorSet.cocycle_one_right g
end Basic
end RingFactorSet

/-- Schreier extension $H(\chi, [-,-])$ of $K^\times$ by $G$ for `F : RingFactorSet K G`. -/
abbrev RingSchreierExt {K G : Type*} [DivisionRing K] [Group G] (F : RingFactorSet K G) :
    Type _ := SchreierExt F.toSchreierFactorSet
/-- Equivalence of division-ring Schreier extensions of $K^\times$ by $G$. -/
abbrev RingSchreierExtEquiv {K G : Type*} [DivisionRing K] [Group G]
    (F F' : RingFactorSet K G) : Type _ :=
  SchreierExtEquiv F.toSchreierFactorSet F'.toSchreierFactorSet

namespace RingFactorSet
section EquivAndClasses
variable {K G : Type*} [DivisionRing K] [Group G]

/-- Witness predicate `(E4)`–`(E6)` for equivalence of division-ring factor systems. -/
def EquivWitness (F F' : RingFactorSet K G) (μ : G → Kˣ) : Prop :=
  (∀ (g : G) (a : K), F'.ringAut g a = (↑(μ g)⁻¹ : K) * F.ringAut g a * (μ g : K)) ∧
    (∀ g h : G, F.cocycle g h * μ (g * h) =
      μ g * Units.map (F'.ringAut g).toMonoidHom (μ h) * F'.cocycle g h) ∧ μ 1 = 1
theorem equivWitness_def (F F' : RingFactorSet K G) (μ : G → Kˣ) :
    F.EquivWitness F' μ =
      ((∀ (g : G) (a : K), F'.ringAut g a = (↑(μ g)⁻¹ : K) * F.ringAut g a * (μ g : K)) ∧
        (∀ g h : G, F.cocycle g h * μ (g * h) =
          μ g * Units.map (F'.ringAut g).toMonoidHom (μ h) * F'.cocycle g h) ∧ μ 1 = 1) := by rfl
@[simp, grind =] theorem equivWitness_iff {F F' : RingFactorSet K G} {μ : G → Kˣ} :
    F.EquivWitness F' μ ↔
      (∀ (g : G) (a : K), F'.ringAut g a = (↑(μ g)⁻¹ : K) * F.ringAut g a * (μ g : K)) ∧
        (∀ g h : G, F.cocycle g h * μ (g * h) =
          μ g * Units.map (F'.ringAut g).toMonoidHom (μ h) * F'.cocycle g h) ∧ μ 1 = 1 := (Iff.rfl)

/-- `F.EquivWitness F' μ` holds iff `μ` witnesses equivalence on `toSchreierFactorSet`. -/
theorem equivWitness_iff_toSchreierFactorSet {F F' : RingFactorSet K G} {μ : G → Kˣ} :
    F.EquivWitness F' μ ↔ F.toSchreierFactorSet.EquivWitness F'.toSchreierFactorSet μ := by
  refine ⟨fun ⟨h4, h5, h6⟩ ↦ ⟨fun g u ↦ Units.ext (h4 g (u : K)), h5, h6⟩,
    fun ⟨h4, h5, h6⟩ ↦ ⟨fun g a ↦ ?_, h5, h6⟩⟩
  by_cases ha : a = 0
  · subst ha; simp
  · simpa using congrArg (fun u : Kˣ ↦ (u : K)) (h4 g (Units.mk0 a ha))

/-- Equivalence of division-ring factor systems (`(E4)`–`(E6)`). -/
def Equiv (F F' : RingFactorSet K G) : Prop := ∃ μ : G → Kˣ, F.EquivWitness F' μ
theorem equiv_def (F F' : RingFactorSet K G) :
    F.Equiv F' = ∃ μ : G → Kˣ, F.EquivWitness F' μ := by rfl
@[simp, grind =] theorem equiv_iff {F F' : RingFactorSet K G} :
    F.Equiv F' ↔ ∃ μ : G → Kˣ, F.EquivWitness F' μ := (Iff.rfl)
/-- `F.Equiv F'` holds iff `F.toSchreierFactorSet.Equiv F'.toSchreierFactorSet`. -/
theorem equiv_iff_toSchreierFactorSet {F F' : RingFactorSet K G} :
    F.Equiv F' ↔ F.toSchreierFactorSet.Equiv F'.toSchreierFactorSet :=
  exists_congr fun _ ↦ equivWitness_iff_toSchreierFactorSet
/-- Equivalence of division-ring factor systems is reflexive. -/
@[refl] theorem Equiv.refl (F : RingFactorSet K G) : F.Equiv F :=
  ⟨fun _ ↦ 1, fun g a ↦ by let _ := F.ringAut g; simp,
    fun g h ↦ by let _ := F.cocycle g h; simp, rfl⟩
/-- Equivalence of division-ring factor systems is symmetric. -/
@[symm] theorem Equiv.symm {F F' : RingFactorSet K G} (h : F.Equiv F') : F'.Equiv F :=
  equiv_iff_toSchreierFactorSet.mpr (equiv_iff_toSchreierFactorSet.mp h).symm
/-- Equivalence of division-ring factor systems is transitive. -/
@[trans] theorem Equiv.trans {F₁ F₂ F₃ : RingFactorSet K G} (h₁₂ : F₁.Equiv F₂)
    (h₂₃ : F₂.Equiv F₃) : F₁.Equiv F₃ :=
  equiv_iff_toSchreierFactorSet.mpr <|
    (equiv_iff_toSchreierFactorSet.mp h₁₂).trans (equiv_iff_toSchreierFactorSet.mp h₂₃)
variable (K G) in
/-- `Setoid` of division-ring factor systems up to `(E4)`–`(E6)` equivalence. -/
@[expose] def equivSetoid : Setoid (RingFactorSet K G) :=
  ⟨Equiv, ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩⟩
/-- Two division-ring factor systems are equivalent iff their Schreier extensions of $K^\times$ by
$G$ are equivalent. -/
theorem equiv_iff_nonempty_ringSchreierExtEquiv {F F' : RingFactorSet K G} :
    F.Equiv F' ↔ Nonempty (RingSchreierExtEquiv F F') :=
  equiv_iff_toSchreierFactorSet.trans SchreierFactorSet.equiv_iff_nonempty_extEquiv

/-- `F` is a projective division-ring factor system if $\chi(g) = \mathrm{id}_K$ for all `g`. -/
def IsProjectiveExt (F : RingFactorSet K G) : Prop := ∀ g : G, F.ringAut g = RingEquiv.refl K
theorem isProjectiveExt_def (F : RingFactorSet K G) :
    F.IsProjectiveExt = ∀ g : G, F.ringAut g = RingEquiv.refl K := by rfl
@[simp, grind =] theorem isProjectiveExt_iff {F : RingFactorSet K G} :
    F.IsProjectiveExt ↔ ∀ g : G, F.ringAut g = RingEquiv.refl K := (Iff.rfl)
/-- Compatibility of `IsProjectiveExt` with `toSchreierFactorSet`. -/
theorem isProjectiveExt_iff_toSchreierFactorSet {F : RingFactorSet K G} :
    F.IsProjectiveExt ↔ F.toSchreierFactorSet.IsProjectiveExt := by
  refine ⟨fun h g ↦ MulEquiv.ext fun u ↦ Units.ext (by simp [h g]),
    fun h g ↦ RingEquiv.ext fun a ↦ ?_⟩
  by_cases ha : a = 0
  · subst ha; simp
  · have hu := MulEquiv.congr_fun (h g) (Units.mk0 a ha)
    simpa using congrArg (fun u : Kˣ ↦ (u : K)) hu

/-- `F` is a split division-ring factor system if `[g, h] = 1` for all `g, h : G`. -/
def IsSplitExt (F : RingFactorSet K G) : Prop := ∀ g h : G, F.cocycle g h = 1
theorem isSplitExt_def (F : RingFactorSet K G) :
    F.IsSplitExt = ∀ g h : G, F.cocycle g h = 1 := by rfl
@[simp, grind =] theorem isSplitExt_iff {F : RingFactorSet K G} :
    F.IsSplitExt ↔ ∀ g h : G, F.cocycle g h = 1 := (Iff.rfl)
/-- Compatibility of `IsSplitExt` with `toSchreierFactorSet`. -/
theorem isSplitExt_iff_toSchreierFactorSet {F : RingFactorSet K G} :
    F.IsSplitExt ↔ F.toSchreierFactorSet.IsSplitExt := (Iff.rfl)
/-- Canonical semidirect-product isomorphism for `h : F.IsSplitExt`. -/
def IsSplitExt.mulEquivSemidirectProduct {F : RingFactorSet K G} (h : F.IsSplitExt) :
    RingSchreierExt F ≃*
      Kˣ ⋊[(isSplitExt_iff_toSchreierFactorSet.mp h).isCentralExt.toAutHom] G :=
  (isSplitExt_iff_toSchreierFactorSet.mp h).mulEquivSemidirectProduct

/-- `F` is a direct division-ring factor system if it is both projective and split. -/
def IsDirectExt (F : RingFactorSet K G) : Prop := F.IsProjectiveExt ∧ F.IsSplitExt
theorem isDirectExt_def (F : RingFactorSet K G) :
    F.IsDirectExt = (F.IsProjectiveExt ∧ F.IsSplitExt) := by rfl
@[simp, grind =] theorem isDirectExt_iff {F : RingFactorSet K G} :
    F.IsDirectExt ↔ F.IsProjectiveExt ∧ F.IsSplitExt := (Iff.rfl)
/-- Compatibility of `IsDirectExt` with `toSchreierFactorSet`. -/
theorem isDirectExt_iff_toSchreierFactorSet {F : RingFactorSet K G} :
    F.IsDirectExt ↔ F.toSchreierFactorSet.IsDirectExt :=
  and_congr isProjectiveExt_iff_toSchreierFactorSet isSplitExt_iff_toSchreierFactorSet
/-- Canonical group isomorphism `RingSchreierExt F ≃* Kˣ × G` for `h : F.IsDirectExt`. -/
def IsDirectExt.mulEquivProd {F : RingFactorSet K G} (h : F.IsDirectExt) :
    RingSchreierExt F ≃* Kˣ × G := (isDirectExt_iff_toSchreierFactorSet.mp h).mulEquivProd
@[simp, grind =] theorem IsDirectExt.mulEquivProd_apply {F : RingFactorSet K G}
    (h : F.IsDirectExt) (x : RingSchreierExt F) : h.mulEquivProd x = (x.coeff, x.base) := by rfl

/-- `F` belongs to a projective equivalence class if equivalent to a projective factor system. -/
def IsProjectiveClass (F : RingFactorSet K G) : Prop :=
  ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsProjectiveExt
theorem isProjectiveClass_def (F : RingFactorSet K G) :
    F.IsProjectiveClass = ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsProjectiveExt := by rfl
@[simp, grind =] theorem isProjectiveClass_iff {F : RingFactorSet K G} :
    F.IsProjectiveClass ↔ ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsProjectiveExt := (Iff.rfl)
/-- Every projective factor system belongs to `IsProjectiveClass`. -/
theorem IsProjectiveExt.isProjectiveClass {F : RingFactorSet K G} (h : F.IsProjectiveExt) :
    F.IsProjectiveClass := ⟨F, .refl F, h⟩
/-- Invariance of `IsProjectiveClass` under `RingFactorSet.Equiv`. -/
theorem Equiv.isProjectiveClass_iff {F₁ F₂ : RingFactorSet K G} (h : F₁.Equiv F₂) :
    F₁.IsProjectiveClass ↔ F₂.IsProjectiveClass :=
  ⟨fun ⟨F', h₁, hp⟩ ↦ ⟨F', h.symm.trans h₁, hp⟩, fun ⟨F', h₂, hp⟩ ↦ ⟨F', h.trans h₂, hp⟩⟩

/-- `F` belongs to a split equivalence class if equivalent to a split factor system. -/
def IsSplitClass (F : RingFactorSet K G) : Prop :=
  ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsSplitExt
theorem isSplitClass_def (F : RingFactorSet K G) :
    F.IsSplitClass = ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsSplitExt := by rfl
@[simp, grind =] theorem isSplitClass_iff {F : RingFactorSet K G} :
    F.IsSplitClass ↔ ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsSplitExt := (Iff.rfl)
/-- Every split factor system belongs to `IsSplitClass`. -/
theorem IsSplitExt.isSplitClass {F : RingFactorSet K G} (h : F.IsSplitExt) : F.IsSplitClass :=
  ⟨F, .refl F, h⟩
/-- Invariance of `IsSplitClass` under `RingFactorSet.Equiv`. -/
theorem Equiv.isSplitClass_iff {F₁ F₂ : RingFactorSet K G} (h : F₁.Equiv F₂) :
    F₁.IsSplitClass ↔ F₂.IsSplitClass :=
  ⟨fun ⟨F', h₁, hs⟩ ↦ ⟨F', h.symm.trans h₁, hs⟩, fun ⟨F', h₂, hs⟩ ↦ ⟨F', h.trans h₂, hs⟩⟩

/-- `F` belongs to the direct equivalence class if equivalent to a direct factor system. -/
def IsDirectClass (F : RingFactorSet K G) : Prop :=
  ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsDirectExt
theorem isDirectClass_def (F : RingFactorSet K G) :
    F.IsDirectClass = ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsDirectExt := by rfl
@[simp, grind =] theorem isDirectClass_iff {F : RingFactorSet K G} :
    F.IsDirectClass ↔ ∃ F' : RingFactorSet K G, F.Equiv F' ∧ F'.IsDirectExt := (Iff.rfl)
/-- Every direct factor system belongs to `IsDirectClass`. -/
theorem IsDirectExt.isDirectClass {F : RingFactorSet K G} (h : F.IsDirectExt) : F.IsDirectClass :=
  ⟨F, .refl F, h⟩
/-- Invariance of `IsDirectClass` under `RingFactorSet.Equiv`. -/
theorem Equiv.isDirectClass_iff {F₁ F₂ : RingFactorSet K G} (h : F₁.Equiv F₂) :
    F₁.IsDirectClass ↔ F₂.IsDirectClass :=
  ⟨fun ⟨F', h₁, hd⟩ ↦ ⟨F', h.symm.trans h₁, hd⟩, fun ⟨F', h₂, hd⟩ ↦ ⟨F', h.trans h₂, hd⟩⟩
/-- Every factor system in `IsDirectClass` defines an extension isomorphic to `Kˣ × G`. -/
theorem IsDirectClass.nonempty_mulEquiv_prod {F : RingFactorSet K G} (h : F.IsDirectClass) :
    Nonempty (RingSchreierExt F ≃* Kˣ × G) := by
  rcases h with ⟨F', hF', hd⟩
  rcases equiv_iff_nonempty_ringSchreierExtEquiv.mp hF' with ⟨e⟩
  exact ⟨e.toMulEquiv.trans hd.mulEquivProd⟩
end EquivAndClasses
end RingFactorSet

/-- Trivial division-ring factor system $(\mathrm{id}_K, 1)$ defining $K^\times \times G$. -/
def directRingFactorSet (K G : Type*) [DivisionRing K] [Group G] : RingFactorSet K G :=
  ⟨fun _ ↦ RingEquiv.refl K, fun _ _ ↦ 1, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, rfl⟩
@[simp, grind =] theorem directRingFactorSet_ringAut {K G : Type*} [DivisionRing K] [Group G]
    (g : G) : (directRingFactorSet K G).ringAut g = RingEquiv.refl K := by rfl
@[simp, grind =] theorem directRingFactorSet_cocycle {K G : Type*} [DivisionRing K] [Group G]
    (g h : G) : (directRingFactorSet K G).cocycle g h = 1 := by rfl
@[simp, grind =] theorem directRingFactorSet_toSchreierFactorSet (K G : Type*) [DivisionRing K]
    [Group G] : (directRingFactorSet K G).toSchreierFactorSet = directFactorSet Kˣ G := by
  ext g x <;> rfl
/-- `directRingFactorSet K G` satisfies `IsDirectExt`. -/
theorem isDirectExt_directRingFactorSet (K G : Type*) [DivisionRing K] [Group G] :
    (directRingFactorSet K G).IsDirectExt := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- `F.IsDirectExt` holds iff `F = directRingFactorSet K G`. -/
theorem RingFactorSet.isDirectExt_iff_eq_directRingFactorSet {K G : Type*} [DivisionRing K]
    [Group G] {F : RingFactorSet K G} : F.IsDirectExt ↔ F = directRingFactorSet K G :=
  ⟨fun ⟨h1, h2⟩ ↦ RingFactorSet.ext h1 h2, fun h ↦ h ▸ isDirectExt_directRingFactorSet K G⟩
/-- `F.IsDirectClass` holds iff `F.Equiv (directRingFactorSet K G)`. -/
theorem RingFactorSet.isDirectClass_iff_equiv_directRingFactorSet {K G : Type*} [DivisionRing K]
    [Group G] {F : RingFactorSet K G} :
    F.IsDirectClass ↔ F.Equiv (directRingFactorSet K G) :=
  ⟨fun ⟨_, hF, hd⟩ ↦ (isDirectExt_iff_eq_directRingFactorSet.mp hd) ▸ hF,
    fun h ↦ ⟨directRingFactorSet K G, h, isDirectExt_directRingFactorSet K G⟩⟩

/-! ### Factor systems induced by representations and rank-3 counterexample -/

namespace SemilinearProjectiveRep
section InducedFactorSet
variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- Unconditional `(E1)` identity for `ρ : SemilinearProjectiveRep G K V` on `[Nontrivial V]`. -/
theorem ringAut_comp_apply (ρ : SemilinearProjectiveRep G K V) (g h : G) (a : K) :
    (ρ g).ringAut ((ρ h).ringAut a) =
      (ρ.factor g h : K) * (ρ (g * h)).ringAut a * (↑(ρ.factor g h)⁻¹ : K) := by
  rw [← SemilinearAut.ringAut_mul_apply, ρ.mul_eq_factor_smul,
    SemilinearAut.ringAut_units_smul_apply]

/-- Unconditional `(E2)` $2$-cocycle identity for `ρ` on `[Nontrivial V]`. -/
theorem factor_assoc (ρ : SemilinearProjectiveRep G K V) (g h k : G) :
    ρ.factor g h * ρ.factor (g * h) k =
      Units.map (ρ g).ringAut.toMonoidHom (ρ.factor h k) * ρ.factor g (h * k) := by
  apply SemilinearAut.units_smul_injective (ρ (g * h * k))
  calc
    (ρ.factor g h * ρ.factor (g * h) k) • ρ (g * h * k) = (ρ g * ρ h) * ρ k := by
      rw [ρ.mul_eq_factor_smul g h, SemilinearAut.smul_mul_assoc,
        ρ.mul_eq_factor_smul (g * h) k, mul_smul]
    _ = ρ g * (ρ h * ρ k) := mul_assoc _ _ _
    _ = (Units.map (ρ g).ringAut.toMonoidHom (ρ.factor h k) * ρ.factor g (h * k)) •
          ρ (g * h * k) := by
      rw [ρ.mul_eq_factor_smul h k, SemilinearAut.mul_units_smul,
        ρ.mul_eq_factor_smul g (h * k), mul_smul, mul_assoc]

/-- Division-ring factor system $(\theta_{\rho(-)}, [-,-])$ associated with a normalized
representation `ρ` (`ρ 1 = 1`) on `[Nontrivial V]`. -/
noncomputable def toRingFactorSet (ρ : SemilinearProjectiveRep G K V) (hnorm : ρ.IsNormalized) :
    RingFactorSet K G where
  ringAut g := (ρ g).ringAut
  cocycle := ρ.factor
  ringAut_mul := ρ.ringAut_comp_apply
  cocycle_assoc := ρ.factor_assoc
  cocycle_one_one := by exact ρ.factor_one_one_eq_one_iff.mpr hnorm

@[simp, grind =] theorem toRingFactorSet_ringAut (ρ : SemilinearProjectiveRep G K V)
    (hnorm : ρ.IsNormalized) (g : G) : (ρ.toRingFactorSet hnorm).ringAut g = (ρ g).ringAut := by rfl
@[simp, grind =] theorem toRingFactorSet_cocycle (ρ : SemilinearProjectiveRep G K V)
    (hnorm : ρ.IsNormalized) (g h : G) :
    (ρ.toRingFactorSet hnorm).cocycle g h = ρ.factor g h := by rfl

/-- Division-ring factor system induced by `ρ.normalize` on `[Nontrivial V]`. -/
noncomputable def normalizedRingFactorSet (ρ : SemilinearProjectiveRep G K V) :
    RingFactorSet K G := ρ.normalize.toRingFactorSet ρ.normalize_isNormalized
theorem normalizedRingFactorSet_def (ρ : SemilinearProjectiveRep G K V) :
    ρ.normalizedRingFactorSet = ρ.normalize.toRingFactorSet ρ.normalize_isNormalized := by rfl

/-- When `ρ` is already normalized, `ρ.normalizedRingFactorSet = ρ.toRingFactorSet hnorm`. -/
theorem normalizedRingFactorSet_eq_toRingFactorSet {ρ : SemilinearProjectiveRep G K V}
    (hnorm : ρ.IsNormalized) : ρ.normalizedRingFactorSet = ρ.toRingFactorSet hnorm := by
  have hone : ρ.oneFactor = 1 :=
    ρ.factor_one_one_eq_oneFactor.symm.trans (ρ.factor_one_one_eq_one_iff.mpr hnorm)
  have hnorm_eq : ρ.normalize = ρ := by ext g; simp [hone]
  ext g k <;> simp [normalizedRingFactorSet, hnorm_eq]

end InducedFactorSet
end SemilinearProjectiveRep

section CounterexamplePropOne
/-- The vector space `Fin 3 → ℝ` ($\mathbb{R}^3$) has rank `3` over `ℝ`. -/
theorem rank_fin_three_real : Module.rank ℝ (Fin 3 → ℝ) = 3 := by simp

/-- Unnormalized projective linear representation of $C_3$ (`Multiplicative (ZMod 3)`) on the
rank-$3$ vector space $\mathbb{R}^3$ (`Fin 3 → ℝ`) sending every group element to $2 \cdot 1$. -/
noncomputable def scaleTwoC3Rep :
    SemilinearProjectiveRep (Multiplicative (ZMod 3)) ℝ (Fin 3 → ℝ) where
  toFun _ := Units.mk0 (2 : ℝ) two_ne_zero • (1 : SemilinearAut ℝ (Fin 3 → ℝ))
  exists_factor _ _ := by exact ⟨Units.mk0 (2 : ℝ) two_ne_zero, by simp⟩
@[simp, grind =] theorem scaleTwoC3Rep_apply (g : Multiplicative (ZMod 3)) (v : Fin 3 → ℝ) :
    scaleTwoC3Rep g v = (2 : ℝ) • v := by rfl
/-- `scaleTwoC3Rep` is a projective linear representation over `ℝ`. -/
theorem scaleTwoC3Rep_isProjectiveLinear : scaleTwoC3Rep.IsProjectiveLinear := by
  rw [SemilinearProjectiveRep.isProjectiveLinear_iff]; intro g a v
  rw [scaleTwoC3Rep_apply, scaleTwoC3Rep_apply, smul_smul, smul_smul, mul_comm]
/-- Every factor value of `scaleTwoC3Rep` equals `2 : ℝˣ`. -/
theorem scaleTwoC3Rep_factor_eq (g h : Multiplicative (ZMod 3)) :
    scaleTwoC3Rep.factor g h = Units.mk0 (2 : ℝ) two_ne_zero := by
  rw [SemilinearProjectiveRep.factor_eq_iff]; ext v; rfl
/-- Counterexample to `(E3)` for unnormalized representations on a rank-$3$ module:
`scaleTwoC3Rep.factor 1 1 ≠ 1`. -/
theorem not_factor_one_one_eq_one_scaleTwoC3Rep : scaleTwoC3Rep.factor 1 1 ≠ 1 := by
  rw [scaleTwoC3Rep_factor_eq]; intro h
  have h2 : (2 : ℝ) = 1 := congrArg (fun u : ℝˣ ↦ (u : ℝ)) h
  norm_num at h2
/-- `scaleTwoC3Rep` is not normalized (`scaleTwoC3Rep 1 ≠ 1`). -/
theorem not_isNormalized_scaleTwoC3Rep : ¬ scaleTwoC3Rep.IsNormalized :=
  fun h ↦ not_factor_one_one_eq_one_scaleTwoC3Rep (scaleTwoC3Rep.factor_one_one_eq_one_iff.mpr h)
end CounterexamplePropOne

/-! ### Associated representations and factor-system equivalence -/

namespace SemilinearProjectiveRep
section AssociatedGeneral
variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]

/-- `ρ : SemilinearProjectiveRep G K V` is associated with `F : RingFactorSet K G` if `ρ g` is
`F.ringAut g`-semilinear and `ρ g * ρ h = F.cocycle g h • ρ (g * h)` for all `g, h`. -/
def IsAssociatedWith (ρ : SemilinearProjectiveRep G K V) (F : RingFactorSet K G) : Prop :=
  (∀ (g : G) (a : K) (v : V), ρ g (a • v) = F.ringAut g a • ρ g v) ∧
    (∀ g h : G, ρ g * ρ h = F.cocycle g h • ρ (g * h))
theorem isAssociatedWith_def (ρ : SemilinearProjectiveRep G K V) (F : RingFactorSet K G) :
    ρ.IsAssociatedWith F =
      ((∀ (g : G) (a : K) (v : V), ρ g (a • v) = F.ringAut g a • ρ g v) ∧
        (∀ g h : G, ρ g * ρ h = F.cocycle g h • ρ (g * h))) := by rfl
@[simp, grind =] theorem isAssociatedWith_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} :
    ρ.IsAssociatedWith F ↔
      (∀ (g : G) (a : K) (v : V), ρ g (a • v) = F.ringAut g a • ρ g v) ∧
        (∀ g h : G, ρ g * ρ h = F.cocycle g h • ρ (g * h)) := (Iff.rfl)

/-- Every representation associated with a `RingFactorSet` satisfies `ρ 1 = 1` unconditionally
from `F.cocycle_one_one`. -/
theorem IsAssociatedWith.isNormalized {ρ : SemilinearProjectiveRep G K V} {F : RingFactorSet K G}
    (h : ρ.IsAssociatedWith F) : ρ.IsNormalized := by
  have h1 := h.2 1 1
  simp only [RingFactorSet.cocycle_one_one, mul_one, one_smul] at h1
  exact mul_left_cancel (h1.trans (mul_one (ρ 1)).symm)

/-- Scalar twist construction for Proposition 2: if `ρ` is associated with `F` and
`F'.EquivWitness F μ`, then `ρ.twist μ` is associated with `F'`. -/
theorem IsAssociatedWith.twist_of_equivWitness {ρ : SemilinearProjectiveRep G K V}
    {F F' : RingFactorSet K G} {μ : G → Kˣ} (hρ : ρ.IsAssociatedWith F)
    (hμ : F'.EquivWitness F μ) : (ρ.twist μ).IsAssociatedWith F' := by
  rcases hμ with ⟨h4, h5, _⟩
  refine ⟨fun g a v ↦ ?_, fun g k ↦ ?_⟩
  · have hswap : (μ g : K) * F.ringAut g a = F'.ringAut g a * (μ g : K) := by
      rw [h4 g a, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    simp only [twist_apply, SemilinearAut.units_smul_apply, hρ.1 g a v, smul_smul, hswap]
  · ext v
    have hcoeff : ((F'.cocycle g k : K) * (μ (g * k) : K)) =
        (μ g : K) * F.ringAut g (μ k : K) * (F.cocycle g k : K) :=
      congrArg (fun u : Kˣ ↦ (u : K)) (h5 g k)
    calc
      (ρ.twist μ g * ρ.twist μ k) v
        = (μ g : K) • (F.ringAut g (μ k : K) • (ρ g * ρ k) v) := by
          rw [SemilinearAut.mul_apply, twist_apply, twist_apply, SemilinearAut.units_smul_apply,
            SemilinearAut.units_smul_apply, hρ.1 g (μ k : K) (ρ k v), SemilinearAut.mul_apply]
      _ = ((μ g : K) * F.ringAut g (μ k : K) * (F.cocycle g k : K)) • ρ (g * k) v := by
          rw [hρ.2 g k, SemilinearAut.units_smul_apply, smul_smul, smul_smul, mul_assoc]
      _ = (F'.cocycle g k • ρ.twist μ (g * k)) v := by rw [← hcoeff]; simp [smul_smul]
end AssociatedGeneral

section AssociatedNontrivial
variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- On `[Nontrivial V]`, `ρ.IsAssociatedWith F` gives `(ρ g).ringAut = F.ringAut g`. -/
theorem IsAssociatedWith.ringAut_eq {ρ : SemilinearProjectiveRep G K V} {F : RingFactorSet K G}
    (h : ρ.IsAssociatedWith F) (g : G) : (ρ g).ringAut = F.ringAut g :=
  SemilinearAut.ringAut_eq_of_map_smul (ρ g) (h.1 g)
/-- On `[Nontrivial V]`, `ρ.IsAssociatedWith F` gives `ρ.factor g k = F.cocycle g k`. -/
theorem IsAssociatedWith.factor_eq {ρ : SemilinearProjectiveRep G K V} {F : RingFactorSet K G}
    (h : ρ.IsAssociatedWith F) (g k : G) : ρ.factor g k = F.cocycle g k :=
  (ρ.factor_eq_iff g k (F.cocycle g k)).mpr (h.2 g k)
/-- Every normalized representation `ρ` is associated with `ρ.toRingFactorSet hnorm`. -/
theorem toRingFactorSet_isAssociatedWith (ρ : SemilinearProjectiveRep G K V)
    (hnorm : ρ.IsNormalized) : ρ.IsAssociatedWith (ρ.toRingFactorSet hnorm) :=
  ⟨fun g a v ↦ (ρ g).map_smul_ringAut a v, ρ.mul_eq_factor_smul⟩
/-- For any representation `ρ`, `ρ.normalize` is associated with `ρ.normalizedRingFactorSet`. -/
theorem normalize_isAssociatedWith_normalizedRingFactorSet (ρ : SemilinearProjectiveRep G K V) :
    ρ.normalize.IsAssociatedWith ρ.normalizedRingFactorSet :=
  ρ.normalize.toRingFactorSet_isAssociatedWith ρ.normalize_isNormalized
/-- On `[Nontrivial V]`, `ρ.IsAssociatedWith F` uniquely determines `F`. -/
theorem IsAssociatedWith.toRingFactorSet_eq {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (h : ρ.IsAssociatedWith F) :
    ρ.toRingFactorSet h.isNormalized = F := RingFactorSet.ext h.ringAut_eq h.factor_eq
/-- On `[Nontrivial V]`, a representation is associated with at most one `RingFactorSet`. -/
theorem IsAssociatedWith.unique {ρ : SemilinearProjectiveRep G K V}
    {F₁ F₂ : RingFactorSet K G} (h₁ : ρ.IsAssociatedWith F₁) (h₂ : ρ.IsAssociatedWith F₂) :
    F₁ = F₂ := h₁.toRingFactorSet_eq.symm.trans h₂.toRingFactorSet_eq
/-- Characterization of `ρ.IsAssociatedWith F` via `ρ.toRingFactorSet` on `[Nontrivial V]`. -/
theorem isAssociatedWith_iff_toRingFactorSet_eq {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} :
    ρ.IsAssociatedWith F ↔ ∃ hnorm : ρ.IsNormalized, ρ.toRingFactorSet hnorm = F :=
  ⟨fun h ↦ ⟨h.isNormalized, h.toRingFactorSet_eq⟩,
    fun ⟨hnorm, hF⟩ ↦ hF ▸ ρ.toRingFactorSet_isAssociatedWith hnorm⟩
/-- On `[Nontrivial V]`, `ρ.IsAssociatedWith F` implies `ρ.normalizedRingFactorSet = F`. -/
theorem IsAssociatedWith.normalizedRingFactorSet_eq {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (h : ρ.IsAssociatedWith F) : ρ.normalizedRingFactorSet = F :=
  (normalizedRingFactorSet_eq_toRingFactorSet h.isNormalized).trans h.toRingFactorSet_eq
/-- A representation associated with `F` is projective linear iff `F` is projective. -/
theorem IsAssociatedWith.isProjectiveLinear_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (h : ρ.IsAssociatedWith F) :
    ρ.IsProjectiveLinear ↔ F.IsProjectiveExt := by
  simp only [SemilinearProjectiveRep.isProjectiveLinear_iff,
    SemilinearAut.isLinear_iff_ringAut_eq_refl, h.ringAut_eq, RingFactorSet.isProjectiveExt_iff]
/-- A representation associated with `F` is a genuine semilinear representation iff `F` is split. -/
theorem IsAssociatedWith.isSemilinearRep_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (h : ρ.IsAssociatedWith F) :
    ρ.IsSemilinearRep ↔ F.IsSplitExt := by
  simp only [SemilinearProjectiveRep.isSemilinearRep_iff, RingFactorSet.isSplitExt_iff]
  exact forall₂_congr fun g k ↦ by rw [h.2 g k, SemilinearAut.units_smul_eq_self_iff]
/-- A representation associated with `F` is a linear representation iff `F` is direct. -/
theorem IsAssociatedWith.isLinearRep_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (h : ρ.IsAssociatedWith F) :
    ρ.IsLinearRep ↔ F.IsDirectExt :=
  and_congr h.isProjectiveLinear_iff h.isSemilinearRep_iff

/-- Scalar-equivalent representations associated with `F` and `F'` yield `F.Equiv F'`. -/
theorem equiv_of_isAssociatedWith_of_equiv {ρ ρ' : SemilinearProjectiveRep G K V}
    {F F' : RingFactorSet K G} (hρ : ρ.IsAssociatedWith F) (hρ' : ρ'.IsAssociatedWith F')
    (heq : ρ.Equiv ρ') : F.Equiv F' := by
  have heq' := heq.symm
  rw [SemilinearProjectiveRep.equiv_iff] at heq'
  rcases heq' with ⟨μ, hμ⟩
  refine ⟨μ, fun g a ↦ ?_, fun g k ↦ ?_, ?_⟩
  · have hring : F.ringAut g a = (μ g : K) * F'.ringAut g a * (↑(μ g)⁻¹ : K) := by
      rw [← hρ.ringAut_eq g, hμ g, SemilinearAut.ringAut_units_smul_apply, hρ'.ringAut_eq g]
    rw [hring]; symm
    calc
      (↑(μ g)⁻¹ : K) * ((μ g : K) * F'.ringAut g a * (↑(μ g)⁻¹ : K)) * (μ g : K)
        = ((↑(μ g)⁻¹ : K) * (μ g : K)) * F'.ringAut g a * ((↑(μ g)⁻¹ : K) * (μ g : K)) := by
          simp only [mul_assoc]
      _ = F'.ringAut g a := by simp
  · apply SemilinearAut.units_smul_injective (ρ' (g * k))
    calc
      (F.cocycle g k * μ (g * k)) • ρ' (g * k)
        = F.cocycle g k • ρ (g * k) := by rw [mul_smul, ← hμ (g * k)]
      _ = ρ g * ρ k := (hρ.2 g k).symm
      _ = (μ g • ρ' g) * (μ k • ρ' k) := by rw [hμ g, hμ k]
      _ = (μ g * Units.map (F'.ringAut g).toMonoidHom (μ k) * F'.cocycle g k) • ρ' (g * k) := by
        rw [SemilinearAut.smul_mul_assoc, SemilinearAut.mul_units_smul, hρ'.ringAut_eq g,
          hρ'.2 g k, mul_smul, mul_smul]
  · have h1 : (1 : SemilinearAut K V) = μ 1 • (1 : SemilinearAut K V) := by
      have h := hμ 1
      rwa [isNormalized_iff.mp hρ.isNormalized, isNormalized_iff.mp hρ'.isNormalized] at h
    exact (SemilinearAut.units_smul_eq_self_iff 1).mp h1.symm

/-- Scalar-equivalent representations induce equivalent normalized division-ring factor systems. -/
theorem normalizedRingFactorSet_equiv_of_equiv {ρ ρ' : SemilinearProjectiveRep G K V}
    (heq : ρ.Equiv ρ') : ρ.normalizedRingFactorSet.Equiv ρ'.normalizedRingFactorSet :=
  equiv_of_isAssociatedWith_of_equiv ρ.normalize_isAssociatedWith_normalizedRingFactorSet
    ρ'.normalize_isAssociatedWith_normalizedRingFactorSet
    ((ρ.equiv_normalize.symm.trans heq).trans ρ'.equiv_normalize)

end AssociatedNontrivial
end SemilinearProjectiveRep

/-- Given factor systems `F, F' : RingFactorSet K G` and a representation `ρ` on a nontrivial
module `V` associated with `F`, `F` is equivalent to `F'` if and only if there exists a
representation `ρ'` associated with `F'` that is scalar-equivalent to `ρ`. -/
theorem ringFactorSet_equiv_iff_exists_associated_equiv {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] [Nontrivial V]
    {F F' : RingFactorSet K G} {ρ : SemilinearProjectiveRep G K V}
    (hρ : ρ.IsAssociatedWith F) :
    F.Equiv F' ↔ ∃ ρ' : SemilinearProjectiveRep G K V, ρ'.IsAssociatedWith F' ∧ ρ.Equiv ρ' :=
  ⟨fun hF ↦ let ⟨μ, hμ⟩ := hF.symm; ⟨ρ.twist μ, hρ.twist_of_equivWitness hμ, ρ.equiv_twist μ⟩,
   fun ⟨_, hρ', heq⟩ ↦ SemilinearProjectiveRep.equiv_of_isAssociatedWith_of_equiv hρ hρ' heq⟩

namespace SemilinearProjectiveRep
section ClassTaxonomy
variable {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- For `ρ` associated with `F`, `F.IsProjectiveClass` holds iff `ρ` is scalar-equivalent to a
projective linear representation. -/
theorem IsAssociatedWith.isProjectiveClass_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (hρ : ρ.IsAssociatedWith F) :
    F.IsProjectiveClass ↔
      ∃ ρ' : SemilinearProjectiveRep G K V, ρ.Equiv ρ' ∧ ρ'.IsProjectiveLinear := by
  refine ⟨fun ⟨F', hF', hp⟩ ↦ ?_, fun ⟨ρ', heq, hp⟩ ↦ ?_⟩
  · rcases (ringFactorSet_equiv_iff_exists_associated_equiv hρ).mp hF' with ⟨ρ', hρ', heq⟩
    exact ⟨ρ', heq, hρ'.isProjectiveLinear_iff.mpr hp⟩
  · refine ⟨ρ'.normalizedRingFactorSet, ?_, ?_⟩
    · rw [← hρ.normalizedRingFactorSet_eq]; exact normalizedRingFactorSet_equiv_of_equiv heq
    · exact ρ'.normalize_isAssociatedWith_normalizedRingFactorSet.isProjectiveLinear_iff.mp
        hp.normalize

/-- For `ρ` associated with `F`, `F.IsSplitClass` holds iff `ρ` is scalar-equivalent to a genuine
semilinear representation. -/
theorem IsAssociatedWith.isSplitClass_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (hρ : ρ.IsAssociatedWith F) :
    F.IsSplitClass ↔
      ∃ ρ' : SemilinearProjectiveRep G K V, ρ.Equiv ρ' ∧ ρ'.IsSemilinearRep := by
  refine ⟨fun ⟨F', hF', hs⟩ ↦ ?_, fun ⟨ρ', heq, hs⟩ ↦ ?_⟩
  · rcases (ringFactorSet_equiv_iff_exists_associated_equiv hρ).mp hF' with ⟨ρ', hρ', heq⟩
    exact ⟨ρ', heq, hρ'.isSemilinearRep_iff.mpr hs⟩
  · have hρ' := ρ'.toRingFactorSet_isAssociatedWith hs.isNormalized
    exact ⟨ρ'.toRingFactorSet hs.isNormalized,
      equiv_of_isAssociatedWith_of_equiv hρ hρ' heq, hρ'.isSemilinearRep_iff.mp hs⟩

/-- For `ρ` associated with `F`, `F.IsDirectClass` holds iff `ρ` is scalar-equivalent to a linear
representation. -/
theorem IsAssociatedWith.isDirectClass_iff {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (hρ : ρ.IsAssociatedWith F) :
    F.IsDirectClass ↔
      ∃ ρ' : SemilinearProjectiveRep G K V, ρ.Equiv ρ' ∧ ρ'.IsLinearRep := by
  refine ⟨fun ⟨F', hF', hd⟩ ↦ ?_, fun ⟨ρ', heq, hl⟩ ↦ ?_⟩
  · rcases (ringFactorSet_equiv_iff_exists_associated_equiv hρ).mp hF' with ⟨ρ', hρ', heq⟩
    exact ⟨ρ', heq, hρ'.isLinearRep_iff.mpr hd⟩
  · have hρ' := ρ'.toRingFactorSet_isAssociatedWith hl.2.isNormalized
    exact ⟨ρ'.toRingFactorSet hl.2.isNormalized,
      equiv_of_isAssociatedWith_of_equiv hρ hρ' heq, hρ'.isLinearRep_iff.mp hl⟩

end ClassTaxonomy
end SemilinearProjectiveRep

end Papers.arxiv_2201_08764
