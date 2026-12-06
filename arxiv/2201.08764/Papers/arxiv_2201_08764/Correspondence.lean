module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Alanka Thomas, "Group lattices
   over division rings: A tribute to the renowned Indian Mathematician K.S.S. Nambooripad",
   arXiv:2201.08764 (v1), https://arxiv.org/abs/2201.08764. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2201_08764.TwistedGroupRings
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Extension–Group-Lattice Correspondence, Examples, Algebra Criterion, and Sharpness

This module formalizes the second half of Section 3 (lines 231–298) of P. G. Romeo and Alanka
Thomas, *Group lattices over division rings* (`arXiv:2201.08764v1`), under standard Lean axioms,
together with intended-domain joint non-vacuity and hypothesis-sharpness witnesses.

## Main declarations

- `DeterminesExt`, `DeterminesExtCoord`, `exists_determinesExt_of_rank_ge_three`,
  `determinesExt_equiv_of_rank_ge_three`, `determinesExt_iff_equiv_of_rank_ge_three`,
  `determinedExtClass`, `existsUnique_determinedExtClass`, `determinesExt_leftRegRep`,
  `determinesExt_diagLeftRegRep`, `exists_gLattice_determining_ext`: bidirectional correspondence
  between $G$-lattices over a division ring $K$ and Schreier extensions of $K^\times$ by $G$.
- `C3`, `genC3`, `R3`, `c3ShiftLinearHom`, `c3ShiftRep`, `c3ShiftGLattice`, `exam4Hyperplane`,
  `exam4HyperplaneShiftOne`, `exam4HyperplaneShiftTwo`, `c3ShiftGLattice_smul_genC3_hyperplane`,
  `c3ShiftGLattice_smul_genC3_sq_hyperplane`, `c3ShiftGLattice_smul_genC3_ne_shiftTwo`,
  `c3ShiftGLattice_smul_genC3_sq_ne_shiftOne`, `c3DirectExtMulEquiv`, `exam4TwistedLinearEquiv`,
  `exam4GroupLatticeEquiv`: cyclic-shift $C_3$-lattice on $\mathbb{R}^3$, shifted-hyperplane
  identities and discrepancy counterexamples, direct-extension isomorphism, and equivariant
  isomorphism with $\mathbb{R}(C_3; \mathbb{R}^\times \times C_3)$.
- `S3`, `s3PermLinearHom`, `s3PermRep`, `s3PermGLattice`,
  `nonempty_twistedGroupRing_s3_linearEquiv_fin6`,
  `isEmpty_r3_linearEquiv_twistedGroupRing_s3`: symmetric-group $S_3$-lattice on $\mathbb{R}^3$
  whose twisted group ring is isomorphic to $\mathbb{R}^6$ and not to $\mathbb{R}^3$.
- `determinesExt_isProjectiveClass_iff`, `determinesExt_isSplitClass_iff`,
  `determinesExt_isLinearGLattice_iff`, `isLinearGLattice_nonempty_mulEquiv_prod`,
  `extension_taxonomy_of_determinesExt`: taxonomy matching projective, split, and direct extensions
  with projective linear, semilinear, and linear $G$-lattices.
- `RingFactorSet.isProjectiveClass_iff_isProjectiveExt_of_comm`,
  `twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt`,
  `twistedGroupRing_isCentralKAlgebra_iff_over_field`: necessary and sufficient criterion for
  $K(G; H)$ to be a central $K$-algebra.
- `determinesExt_repOfModule`, `exists_ext_and_twistedModule_of_gLattice`,
  `determinesExt_equiv_twistedGroupRing_compatibility`: mutual summary correspondence between
  $G$-lattices over $K$ and left $K(G; H)$-modules.
- `exists_mul_ne_comm_quaternion`, `quatC3ShiftRep`, `quatC3ShiftGLattice`,
  `not_isCentralKAlgebra_quatC3`, `conjC2Rep`, `conjC2GLattice`,
  `not_isProjectiveLinearGLattice_conjC2GLattice`, `not_isCentralKAlgebra_conjC2FactorSet`:
  intended-domain non-vacuity and sharpness witnesses over $\mathbb{H}^3$ and $\mathbb{C}^3$.

## Source correspondence

- Theorem 4 (lines 231–238): `DeterminesExt`, `DeterminesExtCoord`,
  `exists_determinesExt_of_rank_ge_three`, `determinesExt_equiv_of_rank_ge_three`,
  `determinedExtClass`, `existsUnique_determinedExtClass`, `existsUnique_determinedExtClassCoord`,
  `determinesExt_leftRegRep`, `determinedExtClass_leftRegRep`, `determinesExt_diagLeftRegRep`,
  `determinedExtClass_diagLeftRegRep`, `exists_gLattice_determining_ext`.
- Example 4 (lines 240–257): `c3ShiftLinearHom`, `c3ShiftRep`, `c3ShiftGLattice`,
  `exam4Hyperplane`, `c3ShiftGLattice_smul_genC3_hyperplane`,
  `c3ShiftGLattice_smul_genC3_sq_hyperplane`, `c3ShiftGLattice_smul_genC3_ne_shiftTwo`,
  `c3ShiftGLattice_smul_genC3_sq_ne_shiftOne`, `c3DirectExtMulEquiv`, `exam4TwistedLinearEquiv`,
  `exam4_basis_genC3_mul`, `exam4_basis_genC3_sq_mul`, `exam4GroupLatticeEquiv`.
- Remark 1 (lines 258–260): `s3PermLinearHom`, `s3PermRep`, `s3PermGLattice`,
  `determinesExt_s3PermGLattice`, `nonempty_twistedGroupRing_s3_linearEquiv_fin6`,
  `isEmpty_r3_linearEquiv_twistedGroupRing_s3`.
- Theorem 5 (lines 261–271): `determinesExt_isProjectiveClass_iff`,
  `determinesExt_isSplitClass_iff`, `determinesExt_isLinearGLattice_iff`,
  `isLinearGLattice_nonempty_mulEquiv_prod`, `extension_taxonomy_of_determinesExt`.
- Theorem 6 (lines 273–279):
  `RingFactorSet.isProjectiveClass_iff_isProjectiveExt_of_comm`,
  `twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt`,
  `twistedGroupRing_isCentralKAlgebra_iff_over_field`.
- Concluding summary (line 298): `determinesExt_repOfModule`,
  `exists_ext_and_twistedModule_of_gLattice`, `determinesExt_equiv_twistedGroupRing_compatibility`.

## Formalization notes

- In Proposition 1 (`main.tex` lines 173–192), `(E3)` ($[1, 1] = 1$) requires $\rho(1) = 1$, which
  is not part of Definition 3 (`scaleTwoC3Rep` in `SchreierExtensions`); `normalizedRingFactorSet`
  provides a canonical factor system for any unnormalized representation $\rho$ via `ρ.normalize`
  (`SemilinearProjectiveRep.determinesExt_normalizedRingFactorSet`).
- In Example 4 (lines 245–246 of `arXiv:2201.08764v1`), for the hyperplane
  $W = \{(x, y, z) \in \mathbb{R}^3 \mid x + y = z\}$ under the right-cyclic coordinate shift
  $\rho(a)(x, y, z) = (z, x, y)$ and $\rho(a^2)(x, y, z) = (y, z, x)$ (line 248, which also has a
  typographical slip $\rho(1)(x, y, z) = (x, y, x)$ for $(x, y, z)$, refuted by
  `not_injective_exam4_printed_one`), a vector $(u, v, w) = (z, x, y)$ lies in $aW$ iff
  $v + w = u$ (i.e., $y + z = x$), and $(u, v, w) = (y, z, x)$ lies in $a^2 W$ iff $u + w = v$
  (i.e., $x + z = y$). Lines 245–246 transpose these two equations, writing $x + z = y$ for $aW$
  and $y + z = x$ for $a^2 W$. We prove the exact shifted hyperplane formulas
  (`c3ShiftGLattice_smul_genC3_hyperplane`, `c3ShiftGLattice_smul_genC3_sq_hyperplane`) and refute
  the transposed equations via `c3ShiftGLattice_smul_genC3_ne_shiftTwo` and
  `c3ShiftGLattice_smul_genC3_sq_ne_shiftOne`.
- In the converse of Theorem 4 (`main.tex` lines 235–237), $K(G; H)$ has left $K$-rank $|G|$; when
  $|G| < 3$, $L(K(G; H))$ fails the Section 2 rank requirement $\mathrm{rank}_K(V) \ge 3$
  (`not_isArguesianGeomodularLattice_twistedGroupRing_of_card_lt_three`, witnessed concretely for
  $C_2$ by `rank_twistedGroupRing_c2_eq_two`). When $|G| \ge 3$, `leftRegRep` directly yields a
  rank-$\ge 3$ $G$-lattice (`determinedExtClass_leftRegRep`), while for arbitrary groups $G$
  (including $|G| < 3$) the three-fold free sum $K(G; H)^3$ (`diagLeftRegRep`) realizes the
  unconditional converse of Theorem 4 (`exists_gLattice_determining_ext`).
-/

public section

namespace Papers.arxiv_2201_08764

/-! ### Extensions determined by $G$-lattices and bidirectional correspondence -/

section CorrespondenceTheoremFour
universe u v

/-- Predicate asserting that a submodule $G$-lattice action `A` on `Submodule K V` determines a
division-ring factor system `F : RingFactorSet K G`, meaning some semilinear projective
representation `ρ` inducing `A` is associated with `F`. -/
def DeterminesExt {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]
    (A : GroupLatticeAction G (Submodule K V)) (F : RingFactorSet K G) : Prop :=
  ∃ ρ : SemilinearProjectiveRep G K V, ρ.submoduleLatticeAction = A ∧ ρ.IsAssociatedWith F
/-- Definitional unfolding of `DeterminesExt`. -/
theorem determinesExt_def {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]
    (A : GroupLatticeAction G (Submodule K V)) (F : RingFactorSet K G) :
    DeterminesExt A F =
      ∃ ρ : SemilinearProjectiveRep G K V,
        ρ.submoduleLatticeAction = A ∧ ρ.IsAssociatedWith F := by rfl
@[simp, grind =] theorem determinesExt_iff {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] {A : GroupLatticeAction G (Submodule K V)}
    {F : RingFactorSet K G} :
    DeterminesExt A F ↔
      ∃ ρ : SemilinearProjectiveRep G K V,
        ρ.submoduleLatticeAction = A ∧ ρ.IsAssociatedWith F := (Iff.rfl)

/-- Coordinatized version of `DeterminesExt` for an abstract lattice `L` equipped with an order
isomorphism `e : L ≃o Submodule K V`. -/
def DeterminesExtCoord {G K V L : Type*} [Group G] [DivisionRing K] [AddCommGroup V] [Module K V]
    [Lattice L] (A : GroupLatticeAction G L) (e : L ≃o Submodule K V)
    (F : RingFactorSet K G) : Prop :=
  DeterminesExt (A.transfer e) F
/-- Definitional unfolding of `DeterminesExtCoord`. -/
theorem determinesExtCoord_def {G K V L : Type*} [Group G] [DivisionRing K] [AddCommGroup V]
    [Module K V] [Lattice L] (A : GroupLatticeAction G L) (e : L ≃o Submodule K V)
    (F : RingFactorSet K G) :
    DeterminesExtCoord A e F = DeterminesExt (A.transfer e) F := by rfl
@[simp, grind =] theorem determinesExtCoord_iff {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] {A : GroupLatticeAction G L}
    {e : L ≃o Submodule K V} {F : RingFactorSet K G} :
    DeterminesExtCoord A e F ↔ DeterminesExt (A.transfer e) F := (Iff.rfl)

/-- Every representation `ρ` associated with `F` witnesses
`DeterminesExt ρ.submoduleLatticeAction F`. -/
theorem SemilinearProjectiveRep.IsAssociatedWith.determinesExt {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] {ρ : SemilinearProjectiveRep G K V}
    {F : RingFactorSet K G} (hρ : ρ.IsAssociatedWith F) :
    DeterminesExt ρ.submoduleLatticeAction F := ⟨ρ, rfl, hρ⟩

/-- Every (possibly unnormalized) representation `ρ` on `[Nontrivial V]` determines its
canonical normalized factor system `ρ.normalizedRingFactorSet`. -/
theorem SemilinearProjectiveRep.determinesExt_normalizedRingFactorSet {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (ρ : SemilinearProjectiveRep G K V) :
    DeterminesExt ρ.submoduleLatticeAction ρ.normalizedRingFactorSet :=
  ⟨ρ.normalize, ρ.submoduleLatticeAction_normalize,
    ρ.normalize_isAssociatedWith_normalizedRingFactorSet⟩

/-- Every `SemilinearProjectiveRep.ofLinearRepHom φ` is associated with `directRingFactorSet K G`.
-/
theorem SemilinearProjectiveRep.ofLinearRepHom_isAssociatedWith {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (φ : G →* (V ≃ₗ[K] V)) :
    (SemilinearProjectiveRep.ofLinearRepHom φ).IsAssociatedWith (directRingFactorSet K G) := by
  rw [SemilinearProjectiveRep.isAssociatedWith_iff]
  exact ⟨fun g a v ↦ by
      simp only [directRingFactorSet_ringAut, RingEquiv.refl_apply, ofLinearRepHom_apply,
        SemilinearAut.ofLinearEquiv_apply, (φ g).map_smul],
    fun g h ↦ by
      rw [directRingFactorSet_cocycle, one_smul, ofLinearRepHom_apply, ofLinearRepHom_apply,
        ofLinearRepHom_apply, φ.map_mul]; ext v; rfl⟩

/-- Every linear representation `φ : G →* (V ≃ₗ[K] V)` determines `directRingFactorSet K G` on
`Submodule K V`. -/
theorem SemilinearProjectiveRep.ofLinearRepHom_determinesExt {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (φ : G →* (V ≃ₗ[K] V)) :
    DeterminesExt (SemilinearProjectiveRep.ofLinearRepHom φ).submoduleLatticeAction
      (directRingFactorSet K G) :=
  (SemilinearProjectiveRep.ofLinearRepHom_isAssociatedWith φ).determinesExt

/-- `DeterminesExt A` is closed under equivalence of division-ring factor systems. -/
theorem DeterminesExt.of_equiv {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V]
    [Module K V] {A : GroupLatticeAction G (Submodule K V)} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExt A F₁) (hF : F₁.Equiv F₂) : DeterminesExt A F₂ := by
  rcases h₁ with ⟨ρ, rfl, hρ⟩
  have hF' := hF.symm
  rw [RingFactorSet.equiv_iff] at hF'
  rcases hF' with ⟨μ, hμ⟩
  exact ⟨ρ.twist μ, ρ.submoduleLatticeAction_twist μ, hρ.twist_of_equivWitness hμ⟩

/-- `DeterminesExtCoord A e` is closed under equivalence of division-ring factor systems. -/
theorem DeterminesExtCoord.of_equiv {G K V L : Type*} [Group G] [DivisionRing K] [AddCommGroup V]
    [Module K V] [Lattice L] {A : GroupLatticeAction G L} {e : L ≃o Submodule K V}
    {F₁ F₂ : RingFactorSet K G} (h₁ : DeterminesExtCoord A e F₁) (hF : F₁.Equiv F₂) :
    DeterminesExtCoord A e F₂ := DeterminesExt.of_equiv h₁ hF

/-- Forward existence: when `3 ≤ Module.rank K V`, every $G$-lattice action `A` on `Submodule K V`
determines a division-ring factor system `F : RingFactorSet K G`. -/
theorem exists_determinesExt_of_rank_ge_three {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G (Submodule K V)) :
    ∃ F : RingFactorSet K G, DeterminesExt A F := by
  have _ : Nontrivial V := nontrivial_of_rank_ge_three hV
  obtain ⟨ρ, hnorm, hA⟩ := exists_normalized_semilinearProjectiveRep_of_rank_ge_three hV A
  exact ⟨ρ.toRingFactorSet hnorm, ρ, hA, ρ.toRingFactorSet_isAssociatedWith hnorm⟩

/-- Scalar-rigidity uniqueness at rank at least `2`: if `2 ≤ Module.rank K V` and `A` determines
both `F₁` and `F₂`, then `F₁` and `F₂` are equivalent factor systems. -/
theorem determinesExt_equiv_of_rank_ge_two {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 2 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExt A F₁) (h₂ : DeterminesExt A F₂) : F₁.Equiv F₂ := by
  have _ : Nontrivial V := nontrivial_of_rank_ge_two hV
  rcases h₁ with ⟨ρ₁, rfl, hρ₁⟩; rcases h₂ with ⟨ρ₂, hA₂, hρ₂⟩
  exact SemilinearProjectiveRep.equiv_of_isAssociatedWith_of_equiv hρ₁ hρ₂
    ((SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv hV).mp hA₂.symm)

/-- Forward uniqueness up to equivalence: when `3 ≤ Module.rank K V`, any two division-ring factor
systems determined by the same $G$-lattice action `A` on `Submodule K V` are equivalent. -/
theorem determinesExt_equiv_of_rank_ge_three {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExt A F₁) (h₂ : DeterminesExt A F₂) : F₁.Equiv F₂ :=
  determinesExt_equiv_of_rank_ge_two (le_trans (by exact_mod_cast (by decide : 2 ≤ 3)) hV) h₁ h₂

/-- When `3 ≤ Module.rank K V`, any two factor systems `F₁` and `F₂` determined by `A` define
isomorphic Schreier extensions of $K^\times$ by $G$. -/
theorem determinesExt_nonempty_ringSchreierExtEquiv_of_rank_ge_three {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExt A F₁) (h₂ : DeterminesExt A F₂) :
    Nonempty (RingSchreierExtEquiv F₁ F₂) :=
  RingFactorSet.equiv_iff_nonempty_ringSchreierExtEquiv.mp
    (determinesExt_equiv_of_rank_ge_three hV h₁ h₂)

/-- When `3 ≤ Module.rank K V` and `A` determines `F₁`, `A` determines `F₂` if and only if
`F₁.Equiv F₂`. -/
theorem determinesExt_iff_equiv_of_rank_ge_three {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExt A F₁) : DeterminesExt A F₂ ↔ F₁.Equiv F₂ :=
  ⟨determinesExt_equiv_of_rank_ge_three hV h₁, h₁.of_equiv⟩

/-- Canonical Schreier extension equivalence class in `Quotient (RingFactorSet.equivSetoid K G)`
uniquely determined by `A : GroupLatticeAction G (Submodule K V)` when `3 ≤ Module.rank K V`. -/
noncomputable def determinedExtClass {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 3 ≤ Module.rank K V) (A : GroupLatticeAction G (Submodule K V)) :
    Quotient (RingFactorSet.equivSetoid K G) :=
  Quotient.mk (RingFactorSet.equivSetoid K G) (exists_determinesExt_of_rank_ge_three hV A).choose

/-- Any factor system `F` determined by `A` represents `determinedExtClass hV A`. -/
theorem DeterminesExt.determinedExtClass_eq {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    determinedExtClass hV A = Quotient.mk (RingFactorSet.equivSetoid K G) F :=
  Quotient.sound (determinesExt_equiv_of_rank_ge_three hV
    (exists_determinesExt_of_rank_ge_three hV A).choose_spec hAF)

/-- `determinedExtClass hV A` equals `⟦F⟧` if and only if `DeterminesExt A F`. -/
theorem determinedExtClass_eq_mk_iff {G K V : Type*} [Group G] [DivisionRing K] [AddCommGroup V]
    [Module K V] (hV : 3 ≤ Module.rank K V) {A : GroupLatticeAction G (Submodule K V)}
    {F : RingFactorSet K G} :
    determinedExtClass hV A = Quotient.mk (RingFactorSet.equivSetoid K G) F ↔ DeterminesExt A F :=
  ⟨fun hq ↦ (exists_determinesExt_of_rank_ge_three hV A).choose_spec.of_equiv (Quotient.exact hq),
    fun hAF ↦ hAF.determinedExtClass_eq hV⟩

/-- Every $G$-lattice action `A` on `Submodule K V` (`3 ≤ Module.rank K V`) determines a unique
equivalence class of Schreier extensions of $K^\times$ by $G$. -/
theorem existsUnique_determinedExtClass {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G (Submodule K V)) :
    ∃! c : Quotient (RingFactorSet.equivSetoid K G),
      ∃ F : RingFactorSet K G,
        Quotient.mk (RingFactorSet.equivSetoid K G) F = c ∧ DeterminesExt A F := by
  refine ⟨determinedExtClass hV A,
    ⟨(exists_determinesExt_of_rank_ge_three hV A).choose, rfl,
      (exists_determinesExt_of_rank_ge_three hV A).choose_spec⟩, ?_⟩
  rintro _ ⟨F, rfl, hAF⟩; exact (hAF.determinedExtClass_eq hV).symm

/-- Coordinatized forward existence (`3 ≤ Module.rank K V`). -/
theorem exists_determinesExtCoord_of_rank_ge_three {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G L) (e : L ≃o Submodule K V) :
    ∃ F : RingFactorSet K G, DeterminesExtCoord A e F :=
  exists_determinesExt_of_rank_ge_three hV (A.transfer e)

/-- Coordinatized uniqueness up to equivalence (`3 ≤ Module.rank K V`). -/
theorem determinesExtCoord_equiv_of_rank_ge_three {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G L} {e : L ≃o Submodule K V} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExtCoord A e F₁) (h₂ : DeterminesExtCoord A e F₂) : F₁.Equiv F₂ :=
  determinesExt_equiv_of_rank_ge_three hV h₁ h₂

/-- Coordinatized equivalence characterization (`3 ≤ Module.rank K V`). -/
theorem determinesExtCoord_iff_equiv_of_rank_ge_three {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G L} {e : L ≃o Submodule K V} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExtCoord A e F₁) : DeterminesExtCoord A e F₂ ↔ F₁.Equiv F₂ :=
  determinesExt_iff_equiv_of_rank_ge_three hV h₁

/-- Extension equivalence class determined by a coordinatized $G$-lattice `(A, e)`. -/
noncomputable def determinedExtClassCoord {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G L) (e : L ≃o Submodule K V) :
    Quotient (RingFactorSet.equivSetoid K G) :=
  determinedExtClass hV (A.transfer e)

/-- Unique-existence of the Schreier extension equivalence class determined by an abstract lattice
`L` coordinatized via `e : L ≃o Submodule K V` (`3 ≤ Module.rank K V`). -/
theorem existsUnique_determinedExtClassCoord {G K V L : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] [Lattice L] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G L) (e : L ≃o Submodule K V) :
    ∃! c : Quotient (RingFactorSet.equivSetoid K G),
      ∃ F : RingFactorSet K G,
        Quotient.mk (RingFactorSet.equivSetoid K G) F = c ∧ DeterminesExtCoord A e F :=
  existsUnique_determinedExtClass hV (A.transfer e)

/-- Converse on the twisted group ring itself: for every `F : RingFactorSet K G`, the left regular
representation on `TwistedGroupRing F` induces a submodule $G$-lattice determining `F`. -/
theorem determinesExt_leftRegRep {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) :
    DeterminesExt (TwistedGroupRing.leftRegRep F).submoduleLatticeAction F :=
  (TwistedGroupRing.leftRegRep_isAssociatedWith F).determinesExt

/-- Whenever `3 ≤ Cardinal.mk G`, the rank-$\ge 3$ $G$-lattice on `Submodule K (TwistedGroupRing F)`
has `determinedExtClass` equal to `⟦F⟧`. -/
theorem determinedExtClass_leftRegRep {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) (hG : 3 ≤ Cardinal.mk G) :
    determinedExtClass (three_le_rank_twistedGroupRing F hG)
      (TwistedGroupRing.leftRegRep F).submoduleLatticeAction =
      Quotient.mk (RingFactorSet.equivSetoid K G) F :=
  (determinesExt_leftRegRep F).determinedExtClass_eq (three_le_rank_twistedGroupRing F hG)

/-- When `|G| < 3`, `TwistedGroupRing F` has left `K`-rank `< 3`, so it fails the Section 2
standing rank condition `3 ≤ Module.rank K V`. -/
theorem not_three_le_rank_twistedGroupRing_of_card_lt_three {K : Type u} {G : Type v}
    [DivisionRing K] [Group G] (F : RingFactorSet K G) (hG : Cardinal.mk G < 3) :
    ¬ (3 ≤ Module.rank K (TwistedGroupRing F)) := by
  intro h3
  have hrank := (TwistedGroupRing.basis F).mk_eq_rank'
  have h3' := Cardinal.lift_le.{v, max u v}.mpr h3
  rw [← hrank] at h3'
  have hle : (3 : Cardinal.{v}) ≤ Cardinal.mk G :=
    Cardinal.lift_le.{max u v, v}.mp (by simpa using h3')
  exact not_lt_of_ge hle hG

/-- When `|G| < 3`, `Submodule K (TwistedGroupRing F)` is not an arguesian geomodular lattice
over `K` (`¬ IsArguesianGeomodularLattice`), explaining why `exists_gLattice_determining_ext`
uses `Fin 3 → TwistedGroupRing F` (`diagLeftRegRep`) rather than `TwistedGroupRing F` alone. -/
theorem not_isArguesianGeomodularLattice_twistedGroupRing_of_card_lt_three {K : Type u} {G : Type v}
    [DivisionRing K] [Group G] (F : RingFactorSet K G) (hG : Cardinal.mk G < 3) :
    ¬ IsArguesianGeomodularLattice K (TwistedGroupRing F) (Submodule K (TwistedGroupRing F)) := by
  rw [isArguesianGeomodularLattice_iff]
  exact fun hL ↦ not_three_le_rank_twistedGroupRing_of_card_lt_three F hG hL.1

/-- Unconditional concrete rank-$\ge 3$ converse: for every group `G` and `F : RingFactorSet K G`,
`TwistedGroupRing.diagLeftRegRep F` on `Fin 3 → TwistedGroupRing F` induces a $G$-lattice
determining `F`. -/
theorem determinesExt_diagLeftRegRep {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) :
    DeterminesExt (TwistedGroupRing.diagLeftRegRep F).submoduleLatticeAction F :=
  (TwistedGroupRing.diagLeftRegRep_isAssociatedWith F).determinesExt

/-- Unconditional concrete rank-$\ge 3$ class recovery: for every group `G` and
`F : RingFactorSet K G`, `determinedExtClass` of `(diagLeftRegRep F).submoduleLatticeAction`
recovers `⟦F⟧`. -/
theorem determinedExtClass_diagLeftRegRep {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) :
    determinedExtClass (three_le_rank_fin_three_twistedGroupRing F)
      (TwistedGroupRing.diagLeftRegRep F).submoduleLatticeAction =
      Quotient.mk (RingFactorSet.equivSetoid K G) F :=
  (determinesExt_diagLeftRegRep F).determinedExtClass_eq
    (three_le_rank_fin_three_twistedGroupRing F)

/-- Unconditional existential converse: for every division ring `K`, every group `G` (with no
cardinality restriction), and every factor system `F : RingFactorSet K G`, there exists a left
`K`-module `V` of rank at least `3` and a $G$-lattice action `A` on `Submodule K V` determining `F`
with `determinedExtClass hV A = ⟦F⟧`. -/
theorem exists_gLattice_determining_ext {K : Type u} {G : Type v} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) :
    ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module K V) (hV : 3 ≤ Module.rank K V)
      (A : GroupLatticeAction G (Submodule K V)),
      DeterminesExt A F ∧
        determinedExtClass hV A = Quotient.mk (RingFactorSet.equivSetoid K G) F :=
  ⟨Fin 3 → TwistedGroupRing F, inferInstance, inferInstance,
    three_le_rank_fin_three_twistedGroupRing F,
    (TwistedGroupRing.diagLeftRegRep F).submoduleLatticeAction,
    determinesExt_diagLeftRegRep F, determinedExtClass_diagLeftRegRep F⟩

end CorrespondenceTheoremFour

/-! ### Equivariant linear isomorphisms and induced $G$-lattice equivalences -/

section EquivariantLinearIso

/-- Order isomorphism `Submodule K V₁ ≃o Submodule K V₂` induced by `e : V₁ ≃ₗ[K] V₂`. -/
def submoduleOrderIsoOfLinearEquiv {K V₁ V₂ : Type*} [DivisionRing K] [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] (e : V₁ ≃ₗ[K] V₂) :
    Submodule K V₁ ≃o Submodule K V₂ where
  toFun W := W.map e.toLinearMap
  invFun W := W.map e.symm.toLinearMap
  left_inv W := by ext x; simp
  right_inv W := by ext y; simp
  map_rel_iff' {W₁ W₂} := ⟨fun h x hx ↦ by
      rcases h ⟨x, hx, rfl⟩ with ⟨w, hw, hwe⟩; exact e.injective hwe ▸ hw,
    Submodule.map_mono⟩

@[simp, grind =] theorem mem_submoduleOrderIsoOfLinearEquiv_iff {K V₁ V₂ : Type*} [DivisionRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] (e : V₁ ≃ₗ[K] V₂)
    (W : Submodule K V₁) (y : V₂) :
    y ∈ submoduleOrderIsoOfLinearEquiv e W ↔ ∃ x ∈ W, e x = y := (Iff.rfl)

/-- Any equivariant $K$-linear isomorphism `e : V₁ ≃ₗ[K] V₂` intertwining two semilinear projective
representations `ρ₁` and `ρ₂` induces a $G$-lattice equivalence between their submodule $G$-lattice
actions. -/
def GroupLatticeEquiv.ofEquivariantLinearEquiv {G K V₁ V₂ : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : SemilinearProjectiveRep G K V₁} {ρ₂ : SemilinearProjectiveRep G K V₂}
    (e : V₁ ≃ₗ[K] V₂) (heq : ∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v)) :
    GroupLatticeEquiv ρ₁.submoduleLatticeAction ρ₂.submoduleLatticeAction where
  toOrderIso := submoduleOrderIsoOfLinearEquiv e
  map_smul' g W := by
    ext y; simp only [mem_submoduleOrderIsoOfLinearEquiv_iff,
      SemilinearProjectiveRep.submoduleLatticeAction_smul, SemilinearAut.mem_mapSubmodule_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨e w, ⟨w, hw, rfl⟩, (heq g w).symm⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨ρ₁ g w, ⟨w, hw, rfl⟩, heq g w⟩

@[simp, grind =] theorem GroupLatticeEquiv.mem_ofEquivariantLinearEquiv_iff {G K V₁ V₂ : Type*}
    [Group G] [DivisionRing K] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    {ρ₁ : SemilinearProjectiveRep G K V₁} {ρ₂ : SemilinearProjectiveRep G K V₂}
    (e : V₁ ≃ₗ[K] V₂) (heq : ∀ (g : G) (v : V₁), e (ρ₁ g v) = ρ₂ g (e v))
    (W : Submodule K V₁) (y : V₂) :
    y ∈ GroupLatticeEquiv.ofEquivariantLinearEquiv e heq W ↔ ∃ x ∈ W, e x = y := (Iff.rfl)

end EquivariantLinearIso

/-! ### Cyclic-shift $C_3$-lattice on $\mathbb{R}^3$ and hyperplane discrepancy -/

section ExampleFour

/-- Cyclic group $C_3$ of order $3$, realized multiplicatively on `ZMod 3`. -/
abbrev C3 : Type := Multiplicative (ZMod 3)
/-- Chosen generator $a$ of $C_3$ corresponding to `1 : ZMod 3`. -/
def genC3 : C3 := Multiplicative.ofAdd (1 : ZMod 3)
/-- Coordinate vector space $\mathbb{R}^3$ (`Fin 3 → ℝ`). -/
abbrev R3 : Type := Fin 3 → ℝ
/-- Coordinate index in `Fin 3` corresponding to `g : C3`. -/
def c3Idx (g : C3) : Fin 3 := ⟨(Multiplicative.toAdd g).val, (Multiplicative.toAdd g).val_lt⟩

private lemma c3Idx_one : c3Idx 1 = 0 := rfl
private lemma c3Idx_mul (g h : C3) : c3Idx (g * h) = c3Idx g + c3Idx h := by
  ext; exact ZMod.val_add (Multiplicative.toAdd g) (Multiplicative.toAdd h)

/-- Right-cyclic coordinate shift linear representation `C3 →* ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K))`
over an arbitrary division ring `K`, sending `genC3` to `(x, y, z) ↦ (z, x, y)`. -/
def c3ShiftLinearEquivHom (K : Type*) [DivisionRing K] :
    C3 →* ((Fin 3 → K) ≃ₗ[K] (Fin 3 → K)) where
  toFun g :=
    { toFun := fun v i ↦ v (i - c3Idx g)
      invFun := fun v i ↦ v (i + c3Idx g)
      left_inv := fun v ↦ funext fun i ↦ by dsimp only; rw [add_sub_cancel_right]
      right_inv := fun v ↦ funext fun i ↦ by dsimp only; rw [sub_add_cancel]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; change v (i - c3Idx 1) = v i; rw [c3Idx_one, sub_zero]
  map_mul' g h := by
    ext v i; change v (i - c3Idx (g * h)) = v (i - c3Idx g - c3Idx h); rw [c3Idx_mul, sub_sub]

/-- Right-cyclic coordinate shift linear representation `C3 →* (R3 ≃ₗ[ℝ] R3)` on $\mathbb{R}^3$. -/
noncomputable def c3ShiftLinearHom : C3 →* (R3 ≃ₗ[ℝ] R3) := c3ShiftLinearEquivHom ℝ

/-- Evaluation of `c3ShiftLinearHom 1` on `![x, y, z]`. -/
theorem c3ShiftLinearHom_one_vec3 (x y z : ℝ) :
    c3ShiftLinearHom 1 ![x, y, z] = ![x, y, z] := by ext i; fin_cases i <;> rfl

/-- Evaluation of `c3ShiftLinearHom genC3` on `![x, y, z]`: shifts one position to the right. -/
@[simp, grind =] theorem c3ShiftLinearHom_genC3_vec3 (x y z : ℝ) :
    c3ShiftLinearHom genC3 ![x, y, z] = ![z, x, y] := by ext i; fin_cases i <;> rfl

/-- Evaluation of `c3ShiftLinearHom (genC3 ^ 2)` on `![x, y, z]`: shifts two positions to the
right. -/
@[grind =] theorem c3ShiftLinearHom_genC3_sq_vec3 (x y z : ℝ) :
    c3ShiftLinearHom (genC3 ^ 2) ![x, y, z] = ![y, z, x] := by ext i; fin_cases i <;> rfl

/-- Semilinear projective representation of $C_3$ on $\mathbb{R}^3$ induced by `c3ShiftLinearHom`.
-/
noncomputable def c3ShiftRep : SemilinearProjectiveRep C3 ℝ R3 :=
  SemilinearProjectiveRep.ofLinearRepHom c3ShiftLinearHom

/-- Subspace $C_3$-lattice action on `Submodule ℝ R3` induced by `c3ShiftRep`. -/
noncomputable def c3ShiftGLattice : GroupLatticeAction C3 (Submodule ℝ R3) :=
  c3ShiftRep.submoduleLatticeAction

/-- Evaluation of `c3ShiftRep 1` on `![x, y, z]`. -/
theorem c3ShiftRep_one_vec3 (x y z : ℝ) : c3ShiftRep 1 ![x, y, z] = ![x, y, z] :=
  c3ShiftLinearHom_one_vec3 x y z

/-- Refutation of the typographical slip `(x, y, z) ↦ (x, y, x)` for `ρ(1)` at `main.tex` line 248:
such a map is not injective (hence not an automorphism of $\mathbb{R}^3$). -/
theorem not_injective_exam4_printed_one :
    ¬ Function.Injective (fun v : R3 ↦ ![v 0, v 1, v 0]) := by
  intro hinj
  have heq : (![0, 0, 0] : R3) = ![0, 0, 1] := hinj (by ext i; fin_cases i <;> rfl)
  have h2 := congrFun heq 2
  norm_num at h2
@[simp, grind =] theorem c3ShiftRep_genC3_vec3 (x y z : ℝ) :
    c3ShiftRep genC3 ![x, y, z] = ![z, x, y] := c3ShiftLinearHom_genC3_vec3 x y z
@[simp, grind =] theorem c3ShiftRep_genC3_sq_vec3 (x y z : ℝ) :
    c3ShiftRep (genC3 ^ 2) ![x, y, z] = ![y, z, x] := c3ShiftLinearHom_genC3_sq_vec3 x y z

/-- Identity action `1 • W = W` of `c3ShiftGLattice` on subspaces of $\mathbb{R}^3$. -/
theorem c3ShiftGLattice_smul_one (W : Submodule ℝ R3) : c3ShiftGLattice.smul 1 W = W :=
  c3ShiftGLattice.one_smul W

/-- Action of `genC3` on a $1$-dimensional subspace `ℝ ∙ ![x, y, z]`. -/
theorem c3ShiftGLattice_smul_genC3_span (x y z : ℝ) :
    c3ShiftGLattice.smul genC3 (ℝ ∙ ![x, y, z]) = ℝ ∙ ![z, x, y] := by
  dsimp only [c3ShiftGLattice]
  rw [SemilinearProjectiveRep.submoduleLatticeAction_smul,
    SemilinearAut.mapSubmodule_span_singleton, c3ShiftRep_genC3_vec3]

/-- Action of `genC3 ^ 2` on a $1$-dimensional subspace `ℝ ∙ ![x, y, z]`. -/
theorem c3ShiftGLattice_smul_genC3_sq_span (x y z : ℝ) :
    c3ShiftGLattice.smul (genC3 ^ 2) (ℝ ∙ ![x, y, z]) = ℝ ∙ ![y, z, x] := by
  dsimp only [c3ShiftGLattice]
  rw [SemilinearProjectiveRep.submoduleLatticeAction_smul,
    SemilinearAut.mapSubmodule_span_singleton, c3ShiftRep_genC3_sq_vec3]

/-- Reference hyperplane `{(x, y, z) ∈ ℝ³ | x + y = z}` on $\mathbb{R}^3$. -/
noncomputable def exam4Hyperplane : Submodule ℝ R3 where
  carrier := {v : R3 | v 0 + v 1 = v 2}
  zero_mem' := add_zero 0
  add_mem' {u w} hu hw := by
    change (u 0 + w 0) + (u 1 + w 1) = u 2 + w 2; rw [← hu, ← hw]; abel
  smul_mem' c {u} hu := by change c * u 0 + c * u 1 = c * u 2; rw [← mul_add, hu]

@[simp, grind =] theorem mem_exam4Hyperplane_iff {v : R3} :
    v ∈ exam4Hyperplane ↔ v 0 + v 1 = v 2 := (Iff.rfl)

/-- Hyperplane `{(x, y, z) ∈ ℝ³ | y + z = x}` obtained by shifting `exam4Hyperplane` one position
to the right. -/
noncomputable def exam4HyperplaneShiftOne : Submodule ℝ R3 where
  carrier := {v : R3 | v 1 + v 2 = v 0}
  zero_mem' := add_zero 0
  add_mem' {u w} hu hw := by
    change (u 1 + w 1) + (u 2 + w 2) = u 0 + w 0; rw [← hu, ← hw]; abel
  smul_mem' c {u} hu := by change c * u 1 + c * u 2 = c * u 0; rw [← mul_add, hu]

@[simp, grind =] theorem mem_exam4HyperplaneShiftOne_iff {v : R3} :
    v ∈ exam4HyperplaneShiftOne ↔ v 1 + v 2 = v 0 := (Iff.rfl)

/-- Hyperplane `{(x, y, z) ∈ ℝ³ | x + z = y}` obtained by shifting `exam4Hyperplane` two positions
to the right. -/
noncomputable def exam4HyperplaneShiftTwo : Submodule ℝ R3 where
  carrier := {v : R3 | v 0 + v 2 = v 1}
  zero_mem' := add_zero 0
  add_mem' {u w} hu hw := by
    change (u 0 + w 0) + (u 2 + w 2) = u 1 + w 1; rw [← hu, ← hw]; abel
  smul_mem' c {u} hu := by change c * u 0 + c * u 2 = c * u 1; rw [← mul_add, hu]

@[simp, grind =] theorem mem_exam4HyperplaneShiftTwo_iff {v : R3} :
    v ∈ exam4HyperplaneShiftTwo ↔ v 0 + v 2 = v 1 := (Iff.rfl)

private lemma vec3_eta (v : R3) : ![v 0, v 1, v 2] = v := by ext i; fin_cases i <;> rfl

/-- True shifted hyperplane under `genC3`: `a • W = {(x, y, z) ∈ ℝ³ | y + z = x}`. -/
theorem c3ShiftGLattice_smul_genC3_hyperplane :
    c3ShiftGLattice.smul genC3 exam4Hyperplane = exam4HyperplaneShiftOne := by
  ext u
  dsimp only [c3ShiftGLattice]
  rw [SemilinearProjectiveRep.submoduleLatticeAction_smul, SemilinearAut.mem_mapSubmodule_iff,
    mem_exam4HyperplaneShiftOne_iff]
  refine ⟨?_, fun hu ↦ ⟨![u 1, u 2, u 0], hu, by rw [c3ShiftRep_genC3_vec3, vec3_eta]⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hw' := c3ShiftRep_genC3_vec3 (w 0) (w 1) (w 2)
  rw [vec3_eta w] at hw'; rw [hw']; exact hw

/-- True shifted hyperplane under `genC3 ^ 2`: `a² • W = {(x, y, z) ∈ ℝ³ | x + z = y}`. -/
theorem c3ShiftGLattice_smul_genC3_sq_hyperplane :
    c3ShiftGLattice.smul (genC3 ^ 2) exam4Hyperplane = exam4HyperplaneShiftTwo := by
  ext u
  dsimp only [c3ShiftGLattice]
  rw [SemilinearProjectiveRep.submoduleLatticeAction_smul, SemilinearAut.mem_mapSubmodule_iff,
    mem_exam4HyperplaneShiftTwo_iff]
  refine ⟨?_, fun hu ↦ ⟨![u 2, u 0, u 1], by change u 2 + u 0 = u 1; rw [add_comm, hu],
      by rw [c3ShiftRep_genC3_sq_vec3, vec3_eta]⟩⟩
  rintro ⟨w, hw, rfl⟩
  have hw' := c3ShiftRep_genC3_sq_vec3 (w 0) (w 1) (w 2)
  rw [vec3_eta w] at hw'; rw [hw']; change w 1 + w 0 = w 2; rw [add_comm, hw]

/-- `exam4HyperplaneShiftOne` and `exam4HyperplaneShiftTwo` are distinct subspaces of $\mathbb{R}^3$
(witnessed by `![1, 0, 1]`). -/
theorem exam4HyperplaneShiftOne_ne_shiftTwo :
    exam4HyperplaneShiftOne ≠ exam4HyperplaneShiftTwo := by
  intro h
  have hmem : (![1, 0, 1] : R3) ∈ exam4HyperplaneShiftOne := by
    rw [mem_exam4HyperplaneShiftOne_iff]; norm_num
  rw [h, mem_exam4HyperplaneShiftTwo_iff] at hmem; norm_num at hmem

/-- Counterexample refuting `aW = {(x, y, z) | x + z = y}`. -/
theorem c3ShiftGLattice_smul_genC3_ne_shiftTwo :
    c3ShiftGLattice.smul genC3 exam4Hyperplane ≠ exam4HyperplaneShiftTwo := by
  rw [c3ShiftGLattice_smul_genC3_hyperplane]; exact exam4HyperplaneShiftOne_ne_shiftTwo

/-- Counterexample refuting `a²W = {(x, y, z) | y + z = x}`. -/
theorem c3ShiftGLattice_smul_genC3_sq_ne_shiftOne :
    c3ShiftGLattice.smul (genC3 ^ 2) exam4Hyperplane ≠ exam4HyperplaneShiftOne := by
  rw [c3ShiftGLattice_smul_genC3_sq_hyperplane]; exact exam4HyperplaneShiftOne_ne_shiftTwo.symm

/-- `c3ShiftGLattice` determines the direct factor system `directRingFactorSet ℝ C3`. -/
theorem determinesExt_c3ShiftGLattice :
    DeterminesExt c3ShiftGLattice (directRingFactorSet ℝ C3) :=
  SemilinearProjectiveRep.ofLinearRepHom_determinesExt c3ShiftLinearHom

/-- Explicit group isomorphism `ϕ : ℝˣ × C3 ≃* RingSchreierExt (directRingFactorSet ℝ C3)` sending
`(k, g)` to `k\overline{g} = ⟨k, g⟩`. -/
noncomputable def c3DirectExtMulEquiv :
    ℝˣ × C3 ≃* RingSchreierExt (directRingFactorSet ℝ C3) :=
  (isDirectExt_directRingFactorSet ℝ C3).mulEquivProd.symm

@[simp, grind =] theorem c3DirectExtMulEquiv_apply (k : ℝˣ) (g : C3) :
    c3DirectExtMulEquiv (k, g) = ⟨k, g⟩ := by
  dsimp only [c3DirectExtMulEquiv]
  exact (isDirectExt_directRingFactorSet ℝ C3).mulEquivProd.symm_apply_eq.mpr
    ((isDirectExt_directRingFactorSet ℝ C3).mulEquivProd_apply ⟨k, g⟩).symm

/-- Decomposition `c3DirectExtMulEquiv (k, g) = inl k * rep g` matching $k\overline{g}$. -/
theorem c3DirectExtMulEquiv_eq_inl_mul_rep (k : ℝˣ) (g : C3) :
    c3DirectExtMulEquiv (k, g) =
      SchreierExt.inl (directRingFactorSet ℝ C3).toSchreierFactorSet k *
        SchreierExt.rep (directRingFactorSet ℝ C3).toSchreierFactorSet g := by
  rw [c3DirectExtMulEquiv_apply, SchreierExt.inl_mul_rep]

/-- Bijection `Fin 3 ≃ C3` sending `0 ↦ 1`, `1 ↦ genC3`, `2 ↦ genC3 ^ 2`. -/
def fin3EquivC3 : Fin 3 ≃ C3 where
  toFun i := Multiplicative.ofAdd (i.val : ZMod 3)
  invFun := c3Idx
  left_inv i := by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv g := Multiplicative.toAdd.injective (ZMod.natCast_zmod_val (Multiplicative.toAdd g))

private lemma fin3EquivC3_zero : fin3EquivC3 0 = 1 := rfl
private lemma fin3EquivC3_one : fin3EquivC3 1 = genC3 := rfl
private lemma fin3EquivC3_two : fin3EquivC3 2 = genC3 ^ 2 := rfl
private lemma fin3EquivC3_mk0 : fin3EquivC3 ⟨0, by decide⟩ = 1 := rfl
private lemma fin3EquivC3_mk1 : fin3EquivC3 ⟨1, by decide⟩ = genC3 := rfl
private lemma fin3EquivC3_mk2 : fin3EquivC3 ⟨2, by decide⟩ = genC3 ^ 2 := rfl
private lemma genC3_mul_genC3 : genC3 * genC3 = genC3 ^ 2 := (sq genC3).symm
private lemma genC3_mul_genC3_sq : genC3 * genC3 ^ 2 = 1 :=
  Multiplicative.toAdd.injective (by decide)
private lemma genC3_sq_mul_genC3 : genC3 ^ 2 * genC3 = 1 :=
  Multiplicative.toAdd.injective (by decide)
private lemma genC3_sq_mul_genC3_sq : genC3 ^ 2 * genC3 ^ 2 = genC3 :=
  Multiplicative.toAdd.injective (by decide)

/-- Linear isomorphism `θ : R3 ≃ₗ[ℝ] TwistedGroupRing (directRingFactorSet ℝ C3)` sending
`(x, y, z)` to `x\overline{1} + y\overline{a} + z\overline{a^2}`. -/
noncomputable def exam4TwistedLinearEquiv :
    R3 ≃ₗ[ℝ] TwistedGroupRing (directRingFactorSet ℝ C3) :=
  (Pi.basisFun ℝ (Fin 3)).equiv (TwistedGroupRing.basis (directRingFactorSet ℝ C3)) fin3EquivC3

@[simp, grind =] theorem exam4TwistedLinearEquiv_apply (v : R3) :
    exam4TwistedLinearEquiv v =
      v 0 • TwistedGroupRing.basis (directRingFactorSet ℝ C3) 1 +
        v 1 • TwistedGroupRing.basis (directRingFactorSet ℝ C3) genC3 +
        v 2 • TwistedGroupRing.basis (directRingFactorSet ℝ C3) (genC3 ^ 2) := by
  have hv : v = v 0 • Pi.basisFun ℝ (Fin 3) 0 + v 1 • Pi.basisFun ℝ (Fin 3) 1 +
      v 2 • Pi.basisFun ℝ (Fin 3) 2 := by
    ext i; fin_cases i <;> simp [Pi.basisFun_apply]
  conv_lhs => rw [hv]
  simp only [exam4TwistedLinearEquiv, map_add, map_smul, Module.Basis.equiv_apply,
    fin3EquivC3_zero, fin3EquivC3_one, fin3EquivC3_two]

/-- Explicit left multiplication by $\overline{a}$ in
$\mathbb{R}(C_3; \mathbb{R}^\times \times C_3)$. -/
theorem exam4_basis_genC3_mul (x y z : ℝ) :
    TwistedGroupRing.basis (directRingFactorSet ℝ C3) genC3 *
        (x • TwistedGroupRing.basis (directRingFactorSet ℝ C3) 1 +
          y • TwistedGroupRing.basis (directRingFactorSet ℝ C3) genC3 +
          z • TwistedGroupRing.basis (directRingFactorSet ℝ C3) (genC3 ^ 2)) =
      z • TwistedGroupRing.basis (directRingFactorSet ℝ C3) 1 +
        x • TwistedGroupRing.basis (directRingFactorSet ℝ C3) genC3 +
        y • TwistedGroupRing.basis (directRingFactorSet ℝ C3) (genC3 ^ 2) := by
  simp only [mul_add, TwistedGroupRing.basis_mul_smul_basis, directRingFactorSet_ringAut,
    RingEquiv.refl_apply, directRingFactorSet_cocycle, Units.val_one, mul_one, mul_one genC3,
    genC3_mul_genC3, genC3_mul_genC3_sq]; abel

/-- Explicit left multiplication by $\overline{a^2}$ in
$\mathbb{R}(C_3; \mathbb{R}^\times \times C_3)$. -/
theorem exam4_basis_genC3_sq_mul (x y z : ℝ) :
    TwistedGroupRing.basis (directRingFactorSet ℝ C3) (genC3 ^ 2) *
        (x • TwistedGroupRing.basis (directRingFactorSet ℝ C3) 1 +
          y • TwistedGroupRing.basis (directRingFactorSet ℝ C3) genC3 +
          z • TwistedGroupRing.basis (directRingFactorSet ℝ C3) (genC3 ^ 2)) =
      y • TwistedGroupRing.basis (directRingFactorSet ℝ C3) 1 +
        z • TwistedGroupRing.basis (directRingFactorSet ℝ C3) genC3 +
        x • TwistedGroupRing.basis (directRingFactorSet ℝ C3) (genC3 ^ 2) := by
  simp only [mul_add, TwistedGroupRing.basis_mul_smul_basis, directRingFactorSet_ringAut,
    RingEquiv.refl_apply, directRingFactorSet_cocycle, Units.val_one, mul_one,
    mul_one (genC3 ^ 2), genC3_sq_mul_genC3, genC3_sq_mul_genC3_sq]; abel

/-- `exam4TwistedLinearEquiv` intertwines `c3ShiftRep` with the left regular representation on
`TwistedGroupRing (directRingFactorSet ℝ C3)`. -/
theorem exam4TwistedLinearEquiv_c3ShiftRep (g : C3) (v : R3) :
    exam4TwistedLinearEquiv (c3ShiftRep g v) =
      TwistedGroupRing.leftRegRep (directRingFactorSet ℝ C3) g (exam4TwistedLinearEquiv v) := by
  rw [← vec3_eta v]; obtain ⟨i, rfl⟩ := fin3EquivC3.surjective g; fin_cases i <;> dsimp only
  · rw [fin3EquivC3_mk0, c3ShiftRep_one_vec3, TwistedGroupRing.leftRegRep_apply,
      TauCeti.CrossedSystem.Algebra.basis_one, one_mul]
  · rw [fin3EquivC3_mk1, c3ShiftRep_genC3_vec3, TwistedGroupRing.leftRegRep_apply]
    simp only [exam4TwistedLinearEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (exam4_basis_genC3_mul (v 0) (v 1) (v 2)).symm
  · rw [fin3EquivC3_mk2, c3ShiftRep_genC3_sq_vec3, TwistedGroupRing.leftRegRep_apply]
    simp only [exam4TwistedLinearEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact (exam4_basis_genC3_sq_mul (v 0) (v 1) (v 2)).symm

/-- Explicit $C_3$-lattice isomorphism between $L(\mathbb{R}^3)$ (`c3ShiftGLattice`) and
$L(\mathbb{R}(C_3; \mathbb{R}^\times \times C_3))$. -/
noncomputable def exam4GroupLatticeEquiv :
    GroupLatticeEquiv c3ShiftGLattice
      (TwistedGroupRing.leftRegRep (directRingFactorSet ℝ C3)).submoduleLatticeAction :=
  GroupLatticeEquiv.ofEquivariantLinearEquiv exam4TwistedLinearEquiv
    exam4TwistedLinearEquiv_c3ShiftRep

@[simp, grind =] theorem mem_exam4GroupLatticeEquiv_iff (W : Submodule ℝ R3)
    (y : TwistedGroupRing (directRingFactorSet ℝ C3)) :
    y ∈ exam4GroupLatticeEquiv W ↔ ∃ v ∈ W, exam4TwistedLinearEquiv v = y := (Iff.rfl)

end ExampleFour

/-! ### Symmetric group $S_3$ action on $\mathbb{R}^3$ and rank non-isomorphism -/

section RemarkOne

/-- Symmetric group $S_3$ of permutations of `Fin 3`. -/
abbrev S3 : Type := Equiv.Perm (Fin 3)

/-- Coordinate permutation linear representation `S3 →* (R3 ≃ₗ[ℝ] R3)` given by
`(σ • v) i = v (σ⁻¹ i)`. -/
noncomputable def s3PermLinearHom : S3 →* (R3 ≃ₗ[ℝ] R3) where
  toFun σ :=
    { toFun := fun v i ↦ v (σ⁻¹ i)
      invFun := fun v i ↦ v (σ i)
      left_inv := fun v ↦ funext fun i ↦ by simp
      right_inv := fun v ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext v i; rfl
  map_mul' σ τ := by ext v i; simp [mul_inv_rev, Equiv.Perm.mul_apply]

@[simp, grind =] theorem s3PermLinearHom_apply (σ : S3) (v : R3) (i : Fin 3) :
    s3PermLinearHom σ v i = v (σ⁻¹ i) := by rfl

/-- Semilinear projective representation of $S_3$ on $\mathbb{R}^3$ induced by `s3PermLinearHom`. -/
noncomputable def s3PermRep : SemilinearProjectiveRep S3 ℝ R3 :=
  SemilinearProjectiveRep.ofLinearRepHom s3PermLinearHom

/-- Subspace $S_3$-lattice action on `Submodule ℝ R3` induced by `s3PermRep`. -/
noncomputable def s3PermGLattice : GroupLatticeAction S3 (Submodule ℝ R3) :=
  s3PermRep.submoduleLatticeAction

/-- `s3PermGLattice` determines the direct factor system `directRingFactorSet ℝ S3`. -/
theorem determinesExt_s3PermGLattice :
    DeterminesExt s3PermGLattice (directRingFactorSet ℝ S3) :=
  SemilinearProjectiveRep.ofLinearRepHom_determinesExt s3PermLinearHom

private lemma card_s3_eq_six : Fintype.card S3 = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

private noncomputable def s3TwistedLinearEquivFin6 :
    TwistedGroupRing (directRingFactorSet ℝ S3) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  (TwistedGroupRing.basis (directRingFactorSet ℝ S3)).repr.trans <|
    (Finsupp.linearEquivFunOnFinite ℝ ℝ S3).trans <|
      LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFinOfCardEq card_s3_eq_six).symm

/-- $\mathbb{R}(S_3; \mathbb{R}^\times \times S_3)$ is isomorphic as a real vector space to
$\mathbb{R}^6$. -/
theorem nonempty_twistedGroupRing_s3_linearEquiv_fin6 :
    Nonempty (TwistedGroupRing (directRingFactorSet ℝ S3) ≃ₗ[ℝ] (Fin 6 → ℝ)) :=
  ⟨s3TwistedLinearEquivFin6⟩

/-- $\mathbb{R}^3$ is not linearly isomorphic to $\mathbb{R}(S_3; \mathbb{R}^\times \times S_3)$,
confirming that the underlying module $V$ of a $G$-lattice need not be isomorphic to $K(G; H)$. -/
theorem isEmpty_r3_linearEquiv_twistedGroupRing_s3 :
    IsEmpty (R3 ≃ₗ[ℝ] TwistedGroupRing (directRingFactorSet ℝ S3)) := by
  refine ⟨fun e ↦ ?_⟩
  have hrank : Module.rank ℝ R3 =
      Module.rank ℝ (TwistedGroupRing (directRingFactorSet ℝ S3)) :=
    rank_eq_of_equiv_equiv id e.toAddEquiv Function.bijective_id e.map_smul
  rw [rank_fin_three_real, TwistedGroupRing.rank_eq_card, Cardinal.mk_fintype,
    card_s3_eq_six] at hrank
  norm_num at hrank

end RemarkOne

/-! ### Taxonomy of Schreier extensions versus projective, semilinear, and linear $G$-lattices -/

section ExtensionTaxonomyTheoremFive

/-- When `3 ≤ Module.rank K V` and `A` determines `F`, `F` belongs to a projective extension class
if and only if `A` is a projective linear $G$-lattice. -/
theorem determinesExt_isProjectiveClass_iff {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    F.IsProjectiveClass ↔ IsProjectiveLinearGLattice A := by
  have _ : Nontrivial V := nontrivial_of_rank_ge_three hV
  rcases hAF with ⟨ρ, rfl, hρ⟩
  rw [hρ.isProjectiveClass_iff, isProjectiveLinearGLattice_iff]
  refine exists_congr fun ρ' ↦ ?_
  rw [← SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three hV,
    eq_comm, and_comm]

/-- When `3 ≤ Module.rank K V` and `A` determines `F`, `F` belongs to a split (semidirect-product)
extension class if and only if `A` is a semilinear $G$-lattice. -/
theorem determinesExt_isSplitClass_iff {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    F.IsSplitClass ↔ IsSemilinearGLattice A := by
  have _ : Nontrivial V := nontrivial_of_rank_ge_three hV
  rcases hAF with ⟨ρ, rfl, hρ⟩
  rw [hρ.isSplitClass_iff, isSemilinearGLattice_iff]
  refine exists_congr fun ρ' ↦ ?_
  rw [← SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three hV,
    eq_comm, and_comm]

/-- When `3 ≤ Module.rank K V` and `A` determines `F`, `A` is a linear $G$-lattice if and only if
`F` belongs to the direct extension class (`F.IsDirectClass`). -/
theorem determinesExt_isLinearGLattice_iff {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    IsLinearGLattice A ↔ F.IsDirectClass := by
  have _ : Nontrivial V := nontrivial_of_rank_ge_three hV
  rcases hAF with ⟨ρ, rfl, hρ⟩
  rw [hρ.isDirectClass_iff, isLinearGLattice_iff]
  refine exists_congr fun ρ' ↦ ?_
  rw [← SemilinearProjectiveRep.submoduleLatticeAction_eq_iff_equiv_of_rank_ge_three hV,
    eq_comm, and_comm]

/-- When `3 ≤ Module.rank K V`, `A` determines `F`, and `A` is a linear $G$-lattice, the Schreier
extension `RingSchreierExt F` is isomorphic to the direct product `Kˣ × G`. -/
theorem isLinearGLattice_nonempty_mulEquiv_prod {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    IsLinearGLattice A → Nonempty (RingSchreierExt F ≃* Kˣ × G) :=
  fun hlin ↦ ((determinesExt_isLinearGLattice_iff hV hAF).mp hlin).nonempty_mulEquiv_prod

/-- Combined taxonomy of extensions determined by a $G$-lattice `A` (`3 ≤ Module.rank K V`). -/
theorem extension_taxonomy_of_determinesExt {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    (F.IsProjectiveClass ↔ IsProjectiveLinearGLattice A) ∧
      (F.IsSplitClass ↔ IsSemilinearGLattice A) ∧
      (IsLinearGLattice A ↔ F.IsDirectClass) ∧
      (IsLinearGLattice A → Nonempty (RingSchreierExt F ≃* Kˣ × G)) :=
  ⟨determinesExt_isProjectiveClass_iff hV hAF, determinesExt_isSplitClass_iff hV hAF,
    determinesExt_isLinearGLattice_iff hV hAF, isLinearGLattice_nonempty_mulEquiv_prod hV hAF⟩

end ExtensionTaxonomyTheoremFive

/-! ### Central $K$-algebra criterion for the twisted group ring -/

section CentralKAlgebraTheoremSix

/-- Over a commutative division ring `K`, inner automorphisms are trivial, so `F.IsProjectiveClass`
holds if and only if `F.IsProjectiveExt`. -/
theorem RingFactorSet.isProjectiveClass_iff_isProjectiveExt_of_comm {K G : Type*}
    [DivisionRing K] [Group G] {F : RingFactorSet K G} (hcomm : ∀ a b : K, a * b = b * a) :
    F.IsProjectiveClass ↔ F.IsProjectiveExt := by
  rw [RingFactorSet.isProjectiveClass_iff, RingFactorSet.isProjectiveExt_iff]
  refine ⟨fun ⟨F', hF', hp'⟩ g ↦ RingEquiv.ext fun a ↦ ?_, fun hp ↦ ?_⟩
  · rw [RingFactorSet.equiv_iff] at hF'
    rcases hF' with ⟨μ, hμ⟩
    rw [RingFactorSet.equivWitness_iff] at hμ
    rcases hμ with ⟨h4, _, _⟩
    rw [RingFactorSet.isProjectiveExt_iff] at hp'
    have ha := h4 g a; rw [hp' g, RingEquiv.refl_apply] at ha
    calc F.ringAut g a
        = ((↑(μ g)⁻¹ : K) * (μ g : K)) * F.ringAut g a := by rw [Units.inv_mul, one_mul]
      _ = (↑(μ g)⁻¹ : K) * ((μ g : K) * F.ringAut g a) := by rw [mul_assoc]
      _ = (↑(μ g)⁻¹ : K) * F.ringAut g a * (μ g : K) := by
          rw [hcomm (μ g : K) (F.ringAut g a), mul_assoc]
      _ = a := ha.symm
  · exact ⟨F, .refl F, RingFactorSet.isProjectiveExt_iff.mpr hp⟩

/-- Necessary and sufficient criterion for $K(G; H)$ to be a central $K$-algebra when `H` is the
extension determined by a $G$-lattice `A` (`3 ≤ Module.rank K V`): `TwistedGroupRing F` is a
central $K$-algebra if and only if `A` is a projective linear $G$-lattice and `K` is commutative. -/
theorem twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    TwistedGroupRing.IsCentralKAlgebra F ↔
      IsProjectiveLinearGLattice A ∧ ∀ a b : K, a * b = b * a := by
  rw [TwistedGroupRing.isCentralKAlgebra_iff]
  exact ⟨fun ⟨hp, hcomm⟩ ↦
      ⟨(determinesExt_isProjectiveClass_iff hV hAF).mp hp.isProjectiveClass, hcomm⟩,
    fun ⟨hprojA, hcomm⟩ ↦
      ⟨(RingFactorSet.isProjectiveClass_iff_isProjectiveExt_of_comm hcomm).mp
        ((determinesExt_isProjectiveClass_iff hV hAF).mpr hprojA), hcomm⟩⟩

/-- Field specialization: over a field `K` (`3 ≤ Module.rank K V`), for any extension `F`
determined by `A`, `TwistedGroupRing F` is a central $K$-algebra if and only if `A` is a projective
linear $G$-lattice. -/
theorem twistedGroupRing_isCentralKAlgebra_iff_over_field {G K V : Type*} [Group G]
    [Field K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G} (hAF : DeterminesExt A F) :
    TwistedGroupRing.IsCentralKAlgebra F ↔ IsProjectiveLinearGLattice A :=
  (twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt hV hAF).trans (and_iff_left mul_comm)

/-- Over a field `K` (`3 ≤ Module.rank K V`), when `A` determines `F` and is projective linear,
`TwistedGroupRing F` carries a canonical `Algebra K` structure compatible with `•`. -/
theorem exists_algebra_twistedGroupRing_of_isProjectiveLinearGLattice {G K V : Type*} [Group G]
    [Field K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F : RingFactorSet K G}
    (hAF : DeterminesExt A F) (hproj : IsProjectiveLinearGLattice A) :
    ∃ alg : Algebra K (TwistedGroupRing F),
      ∀ (a : K) (u : TwistedGroupRing F),
        @SMul.smul K (TwistedGroupRing F) alg.toSMul a u = a • u := by
  have hp : F.IsProjectiveExt :=
    (RingFactorSet.isProjectiveClass_iff_isProjectiveExt_of_comm mul_comm).mp
      ((determinesExt_isProjectiveClass_iff hV hAF).mpr hproj)
  exact ⟨hp.twistedGroupRingAlgebra, fun a u ↦ hp.twistedGroupRingAlgebra_smul a u⟩

end CentralKAlgebraTheoremSix

/-! ### Concluding module–$G$-lattice correspondence summary -/

section ConcludingModuleSummary

/-- Given any division-ring factor system `F : RingFactorSet K G` and any left
`TwistedGroupRing F`-module `M`, the induced representation `TwistedGroupRing.repOfModule F M` on
the restricted `K`-module `M` induces a submodule $G$-lattice determining `F`. -/
theorem determinesExt_repOfModule {K G : Type*} [DivisionRing K] [Group G]
    (F : RingFactorSet K G) (M : Type*) [AddCommGroup M] [Module (TwistedGroupRing F) M] :
    @DeterminesExt G K M _ _ _ (TwistedGroupRing.restrictModule F M)
      (@SemilinearProjectiveRep.submoduleLatticeAction G K M _ _ _
        (TwistedGroupRing.restrictModule F M) (TwistedGroupRing.repOfModule F M)) F :=
  ⟨TwistedGroupRing.repOfModule F M, rfl, TwistedGroupRing.repOfModule_isAssociatedWith F M⟩

/-- Conversely, given any $G$-lattice action `A` on `Submodule K V` with `3 ≤ Module.rank K V`,
`A` induces a division-ring factor system `F`, an associated representation `ρ` inducing `A`, and a
left `TwistedGroupRing F`-module structure `hρ.twistedGroupRingModule` on `V` whose extracted
module representation determines `F` and acts identically to `A` on every submodule `W`. -/
theorem exists_ext_and_twistedModule_of_gLattice {G K V : Type*} [Group G] [DivisionRing K]
    [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    (A : GroupLatticeAction G (Submodule K V)) :
    ∃ (F : RingFactorSet K G) (ρ : SemilinearProjectiveRep G K V) (hρ : ρ.IsAssociatedWith F),
      DeterminesExt A F ∧
        ρ.submoduleLatticeAction = A ∧
        @DeterminesExt G K V _ _ _
          (@TwistedGroupRing.restrictModule K G _ _ F V _ hρ.twistedGroupRingModule)
          (@SemilinearProjectiveRep.submoduleLatticeAction G K V _ _ _
            (@TwistedGroupRing.restrictModule K G _ _ F V _ hρ.twistedGroupRingModule)
            (@TwistedGroupRing.repOfModule K G _ _ F V _ hρ.twistedGroupRingModule)) F ∧
        ∀ (g : G) (W : Submodule K V),
          {y : V | ∃ w ∈ W, hρ.twistedSmul (TwistedGroupRing.basis F g) w = y} =
            (A.smul g W : Set V) := by
  obtain ⟨F, ρ, hA, hρ⟩ := exists_determinesExt_of_rank_ge_three hV A
  refine ⟨F, ρ, hρ, ⟨ρ, hA, hρ⟩, hA,
    @determinesExt_repOfModule K G _ _ F V _ hρ.twistedGroupRingModule, fun g W ↦ ?_⟩
  rw [← hA]; ext y; simp [hρ.twistedSmul_basis]

/-- Equivalence-invariance of the induced twisted group ring and $K(G; H)$-module action: when
`3 ≤ Module.rank K V` and `A` determines both `F₁` and `F₂`, `RingSchreierExt F₁` and
`RingSchreierExt F₂` are equivalent extensions, `TwistedGroupRing F₁` and `TwistedGroupRing F₂` are
isomorphic rings via `hμ.toTwistedGroupRingEquiv`, and pulling back the corresponding
`TwistedGroupRing F₂`-module structure on `V` along that ring isomorphism yields the identical
action on `V` inducing `A`. -/
theorem determinesExt_equiv_twistedGroupRing_compatibility {G K V : Type*} [Group G]
    [DivisionRing K] [AddCommGroup V] [Module K V] (hV : 3 ≤ Module.rank K V)
    {A : GroupLatticeAction G (Submodule K V)} {F₁ F₂ : RingFactorSet K G}
    (h₁ : DeterminesExt A F₁) (h₂ : DeterminesExt A F₂) :
    Nonempty (RingSchreierExtEquiv F₁ F₂) ∧
      ∃ (μ : G → Kˣ) (hμ : F₁.EquivWitness F₂ μ)
        (ρ₁ ρ₂ : SemilinearProjectiveRep G K V)
        (hρ₁ : ρ₁.IsAssociatedWith F₁) (hρ₂ : ρ₂.IsAssociatedWith F₂),
        ρ₁.submoduleLatticeAction = A ∧ ρ₂.submoduleLatticeAction = A ∧
          ∀ (s : TwistedGroupRing F₁) (v : V),
            hρ₂.twistedSmul (hμ.toTwistedGroupRingEquiv s) v = hρ₁.twistedSmul s v := by
  have hF : F₁.Equiv F₂ := determinesExt_equiv_of_rank_ge_three hV h₁ h₂
  refine ⟨RingFactorSet.equiv_iff_nonempty_ringSchreierExtEquiv.mp hF, ?_⟩
  rcases h₁ with ⟨ρ₁, hA₁, hρ₁⟩
  rw [RingFactorSet.equiv_iff] at hF
  rcases hF with ⟨μ, hμ⟩
  let ρ₂ : SemilinearProjectiveRep G K V := ρ₁.twist (fun g ↦ (μ g)⁻¹)
  have hρ₂ : ρ₂.IsAssociatedWith F₂ := hρ₁.twist_of_equivWitness hμ.symm
  have hA₂ : ρ₂.submoduleLatticeAction = A :=
    (ρ₁.submoduleLatticeAction_twist (fun g ↦ (μ g)⁻¹)).trans hA₁
  have hρμ : ∀ g : G, ρ₁ g = μ g • ρ₂ g := fun g ↦ by
    simp only [ρ₂, SemilinearProjectiveRep.twist_apply, smul_inv_smul]
  exact ⟨μ, hμ, ρ₁, ρ₂, hρ₁, hρ₂, hA₁, hA₂,
    fun s v ↦ hρ₁.twistedSmul_toTwistedGroupRingEquiv hμ hρ₂ hρμ s v⟩

end ConcludingModuleSummary

/-! ### Intended-domain joint non-vacuity and sharpness witnesses -/

section NoncommutativeQuaternionWitness

/-- Explicit noncommutativity of `Quaternion ℝ`: $i j = k \neq -k = j i$. -/
theorem exists_mul_ne_comm_quaternion : ∃ a b : Quaternion ℝ, a * b ≠ b * a := by
  refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, fun h ↦ ?_⟩
  have him := congrArg QuaternionAlgebra.imK h
  simp at him; norm_num at him

/-- Cyclic-shift linear representation of $C_3$ on `Fin 3 → Quaternion ℝ` ($\mathbb{H}^3$). -/
noncomputable def quatC3ShiftRep :
    SemilinearProjectiveRep C3 (Quaternion ℝ) (Fin 3 → Quaternion ℝ) :=
  SemilinearProjectiveRep.ofLinearRepHom (c3ShiftLinearEquivHom (Quaternion ℝ))

/-- Submodule $C_3$-lattice action on `Submodule (Quaternion ℝ) (Fin 3 → Quaternion ℝ)`. -/
noncomputable def quatC3ShiftGLattice :
    GroupLatticeAction C3 (Submodule (Quaternion ℝ) (Fin 3 → Quaternion ℝ)) :=
  quatC3ShiftRep.submoduleLatticeAction

/-- Left rank of $\mathbb{H}^3$ (`Fin 3 → Quaternion ℝ`) over `Quaternion ℝ` is at least `3`. -/
theorem three_le_rank_quatC3 : 3 ≤ Module.rank (Quaternion ℝ) (Fin 3 → Quaternion ℝ) :=
  three_le_rank_fin_three (Quaternion ℝ)
/-- `quatC3ShiftGLattice` is a linear $C_3$-lattice over `Quaternion ℝ`. -/
theorem isLinearGLattice_quatC3ShiftGLattice : IsLinearGLattice quatC3ShiftGLattice := by
  rw [isLinearGLattice_iff]
  exact ⟨quatC3ShiftRep,
    SemilinearProjectiveRep.ofLinearRepHom_isLinearRep (c3ShiftLinearEquivHom (Quaternion ℝ)), rfl⟩
/-- `quatC3ShiftGLattice` is a projective linear $C_3$-lattice over `Quaternion ℝ`. -/
theorem isProjectiveLinearGLattice_quatC3ShiftGLattice :
    IsProjectiveLinearGLattice quatC3ShiftGLattice :=
  isLinearGLattice_quatC3ShiftGLattice.isProjectiveLinearGLattice
/-- `quatC3ShiftGLattice` determines `directRingFactorSet (Quaternion ℝ) C3`. -/
theorem determinesExt_quatC3ShiftGLattice :
    DeterminesExt quatC3ShiftGLattice (directRingFactorSet (Quaternion ℝ) C3) :=
  SemilinearProjectiveRep.ofLinearRepHom_determinesExt (c3ShiftLinearEquivHom (Quaternion ℝ))

/-- Sharpness of the commutativity hypothesis on `K` in the central $K$-algebra criterion: although
`quatC3ShiftGLattice` has rank $\ge 3$ and is linear (hence projective linear), the twisted group
ring over `Quaternion ℝ` is not a central `Quaternion ℝ`-algebra. -/
theorem not_isCentralKAlgebra_quatC3 :
    ¬ TwistedGroupRing.IsCentralKAlgebra (directRingFactorSet (Quaternion ℝ) C3) := by
  rw [twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt three_le_rank_quatC3
    determinesExt_quatC3ShiftGLattice]
  rintro ⟨_, hcomm⟩; rcases exists_mul_ne_comm_quaternion with ⟨a, b, hab⟩; exact hab (hcomm a b)

/-- No factor system `F` determined by `quatC3ShiftGLattice` yields a central
`Quaternion ℝ`-algebra. -/
theorem not_isCentralKAlgebra_of_determinesExt_quatC3ShiftGLattice
    {F : RingFactorSet (Quaternion ℝ) C3} (hF : DeterminesExt quatC3ShiftGLattice F) :
    ¬ TwistedGroupRing.IsCentralKAlgebra F := by
  rw [twistedGroupRing_isCentralKAlgebra_iff_of_determinesExt three_le_rank_quatC3 hF]
  rintro ⟨_, hcomm⟩; rcases exists_mul_ne_comm_quaternion with ⟨a, b, hab⟩; exact hab (hcomm a b)

end NoncommutativeQuaternionWitness

section SemilinearComplexConjugationWitness

/-- Cyclic group $C_2$ of order $2$, realized multiplicatively on `ZMod 2`. -/
abbrev C2 : Type := Multiplicative (ZMod 2)
/-- Nontrivial generator of $C_2$ corresponding to `1 : ZMod 2`. -/
def genC2 : C2 := Multiplicative.ofAdd (1 : ZMod 2)

/-- Coordinatewise complex-conjugation semilinear automorphism on `Fin 3 → ℂ`. -/
noncomputable def conjSemilinearAut : SemilinearAut ℂ (Fin 3 → ℂ) :=
  SemilinearAut.mk'
    { toFun := fun v i ↦ starRingEnd ℂ (v i)
      invFun := fun v i ↦ starRingEnd ℂ (v i)
      left_inv := fun v ↦ funext fun i ↦ starRingEnd_self_apply (v i)
      right_inv := fun v ↦ funext fun i ↦ starRingEnd_self_apply (v i)
      map_add' := fun u w ↦ funext fun i ↦ map_add (starRingEnd ℂ) (u i) (w i) }
    starRingAut (fun a v ↦ funext fun i ↦ map_mul (starRingEnd ℂ) a (v i))
@[simp, grind =] theorem conjSemilinearAut_apply (v : Fin 3 → ℂ) (i : Fin 3) :
    conjSemilinearAut v i = starRingEnd ℂ (v i) := by rfl
private lemma conjSemilinearAut_mul_self : conjSemilinearAut * conjSemilinearAut = 1 := by
  ext v i; exact starRingEnd_self_apply (v i)

/-- Genuine semilinear group action homomorphism `C2 →* SemilinearAut ℂ (Fin 3 → ℂ)` sending the
generator `genC2` to coordinatewise complex conjugation. -/
noncomputable def conjC2Hom : C2 →* SemilinearAut ℂ (Fin 3 → ℂ) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else conjSemilinearAut
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective g
    obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective h
    change (if a + b = 0 then 1 else conjSemilinearAut) =
      (if a = 0 then 1 else conjSemilinearAut) * (if b = 0 then 1 else conjSemilinearAut)
    fin_cases a <;> fin_cases b
    · rfl
    · rfl
    · rfl
    · exact conjSemilinearAut_mul_self.symm

/-- Semilinear projective representation of $C_2$ on $\mathbb{C}^3$ (`Fin 3 → ℂ`) acting via
coordinatewise `starRingEnd ℂ` at the generator `genC2`. -/
noncomputable def conjC2Rep : SemilinearProjectiveRep (Multiplicative (ZMod 2)) ℂ (Fin 3 → ℂ) :=
  SemilinearProjectiveRep.ofMonoidHom conjC2Hom

private lemma conjC2Rep_genC2_eq : conjC2Rep genC2 = conjSemilinearAut := rfl

@[simp, grind =] theorem conjC2Rep_genC2_apply (v : Fin 3 → ℂ) (i : Fin 3) :
    conjC2Rep genC2 v i = starRingEnd ℂ (v i) := by
  rw [conjC2Rep_genC2_eq, conjSemilinearAut_apply]

/-- Subspace $C_2$-lattice action on `Submodule ℂ (Fin 3 → ℂ)` induced by complex conjugation. -/
noncomputable def conjC2GLattice :
    GroupLatticeAction (Multiplicative (ZMod 2)) (Submodule ℂ (Fin 3 → ℂ)) :=
  conjC2Rep.submoduleLatticeAction

/-- Rank of `Fin 3 → ℂ` over `ℂ` is at least `3`. -/
theorem three_le_rank_complex_fin3 : 3 ≤ Module.rank ℂ (Fin 3 → ℂ) := three_le_rank_fin_three ℂ

/-- `conjC2GLattice` is a genuine semilinear $C_2$-lattice over `ℂ`. -/
theorem isSemilinearGLattice_conjC2GLattice : IsSemilinearGLattice conjC2GLattice := by
  rw [isSemilinearGLattice_iff]
  exact ⟨conjC2Rep, SemilinearProjectiveRep.ofMonoidHom_isSemilinearRep conjC2Hom, rfl⟩

/-- Factor system for `(ℂ, C2)` induced by `conjC2Rep`. -/
noncomputable def conjC2FactorSet : RingFactorSet ℂ (Multiplicative (ZMod 2)) :=
  have _ : Nontrivial (Fin 3 → ℂ) := nontrivial_of_rank_ge_three three_le_rank_complex_fin3
  conjC2Rep.toRingFactorSet
    (SemilinearProjectiveRep.ofMonoidHom_isSemilinearRep conjC2Hom).isNormalized

/-- `conjC2GLattice` determines `conjC2FactorSet`. -/
theorem determinesExt_conjC2GLattice : DeterminesExt conjC2GLattice conjC2FactorSet := by
  have _ : Nontrivial (Fin 3 → ℂ) := nontrivial_of_rank_ge_three three_le_rank_complex_fin3
  exact ⟨conjC2Rep, rfl, conjC2Rep.toRingFactorSet_isAssociatedWith
    (SemilinearProjectiveRep.ofMonoidHom_isSemilinearRep conjC2Hom).isNormalized⟩

/-- `conjC2FactorSet` is a split (semidirect-product) factor system. -/
theorem conjC2FactorSet_isSplitExt : conjC2FactorSet.IsSplitExt := by
  have _ : Nontrivial (Fin 3 → ℂ) := nontrivial_of_rank_ge_three three_le_rank_complex_fin3
  have hsem := SemilinearProjectiveRep.ofMonoidHom_isSemilinearRep conjC2Hom
  exact (conjC2Rep.toRingFactorSet_isAssociatedWith hsem.isNormalized).isSemilinearRep_iff.mp hsem

/-- `conjC2FactorSet` is not a projective extension (`star Complex.I = -Complex.I ≠ Complex.I`). -/
theorem not_isProjectiveExt_conjC2FactorSet : ¬ conjC2FactorSet.IsProjectiveExt := by
  have _ : Nontrivial (Fin 3 → ℂ) := nontrivial_of_rank_ge_three three_le_rank_complex_fin3
  intro hp
  rw [RingFactorSet.isProjectiveExt_iff] at hp
  have haut : conjC2FactorSet.ringAut genC2 = starRingAut := by
    have hnorm : conjC2Rep.IsNormalized :=
      (SemilinearProjectiveRep.ofMonoidHom_isSemilinearRep conjC2Hom).isNormalized
    have hring : conjC2FactorSet.ringAut genC2 = (conjC2Rep genC2).ringAut :=
      SemilinearProjectiveRep.toRingFactorSet_ringAut conjC2Rep hnorm genC2
    rw [hring, conjC2Rep_genC2_eq, conjSemilinearAut, SemilinearAut.ringAut_mk']
  have hI : starRingAut Complex.I = (RingEquiv.refl ℂ) Complex.I := by rw [← haut, hp genC2]
  have him : (star Complex.I).im = Complex.I.im := congrArg Complex.im hI
  simp at him; norm_num at him

/-- Sharpness of `IsProjectiveLinearGLattice` over a field: `conjC2GLattice` is a rank-$\ge 3$
semilinear $C_2$-lattice over `ℂ` that is not projective linear. -/
theorem not_isProjectiveLinearGLattice_conjC2GLattice :
    ¬ IsProjectiveLinearGLattice conjC2GLattice :=
  fun hproj ↦ not_isProjectiveExt_conjC2FactorSet <|
    (RingFactorSet.isProjectiveClass_iff_isProjectiveExt_of_comm mul_comm).mp <|
      (determinesExt_isProjectiveClass_iff three_le_rank_complex_fin3
        determinesExt_conjC2GLattice).mpr hproj

/-- `conjC2GLattice` is not a linear $C_2$-lattice over `ℂ`. -/
theorem not_isLinearGLattice_conjC2GLattice : ¬ IsLinearGLattice conjC2GLattice :=
  fun hlin ↦ not_isProjectiveLinearGLattice_conjC2GLattice hlin.isProjectiveLinearGLattice

/-- Over the field `ℂ`, the twisted group ring of `conjC2FactorSet` is not a central `ℂ`-algebra,
confirming sharpness of projective linearity in the central $K$-algebra criterion. -/
theorem not_isCentralKAlgebra_conjC2FactorSet :
    ¬ TwistedGroupRing.IsCentralKAlgebra conjC2FactorSet :=
  fun halg ↦ not_isProjectiveLinearGLattice_conjC2GLattice <|
    (twistedGroupRing_isCentralKAlgebra_iff_over_field three_le_rank_complex_fin3
      determinesExt_conjC2GLattice).mp halg

/-- No factor system `F` determined by `conjC2GLattice` yields a central `ℂ`-algebra. -/
theorem not_isCentralKAlgebra_of_determinesExt_conjC2GLattice
    {F : RingFactorSet ℂ (Multiplicative (ZMod 2))} (hF : DeterminesExt conjC2GLattice F) :
    ¬ TwistedGroupRing.IsCentralKAlgebra F :=
  fun halg ↦ not_isProjectiveLinearGLattice_conjC2GLattice <|
    (twistedGroupRing_isCentralKAlgebra_iff_over_field three_le_rank_complex_fin3 hF).mp halg

/-- Concrete witness for the `|G| < 3` gap in the Theorem 4 converse (`main.tex` lines 235–237):
for `C2` (`|C2| = 2 < 3`), the twisted group ring `TwistedGroupRing (directRingFactorSet ℝ C2)`
has left `ℝ`-rank `2`. -/
theorem rank_twistedGroupRing_c2_eq_two :
    Module.rank ℝ (TwistedGroupRing (directRingFactorSet ℝ C2)) = 2 := by
  rw [TwistedGroupRing.rank_eq_card]
  have hcard : Fintype.card C2 = 2 := by
    rw [Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 2
  simp [hcard]

/-- Consequently `Submodule ℝ (TwistedGroupRing (directRingFactorSet ℝ C2))` is not an arguesian
geomodular lattice over `ℝ`, whereas `Fin 3 → TwistedGroupRing (directRingFactorSet ℝ C2)` has
rank `≥ 3` and determines `directRingFactorSet ℝ C2`. -/
theorem not_isArguesianGeomodularLattice_twistedGroupRing_c2 :
    ¬ IsArguesianGeomodularLattice ℝ (TwistedGroupRing (directRingFactorSet ℝ C2))
        (Submodule ℝ (TwistedGroupRing (directRingFactorSet ℝ C2))) :=
  not_isArguesianGeomodularLattice_twistedGroupRing_of_card_lt_three
    (directRingFactorSet ℝ C2) (by
      have hcard : Fintype.card C2 = 2 := by
        rw [Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 2
      rw [Cardinal.mk_fintype, hcard]; norm_num)

end SemilinearComplexConjugationWitness

end Papers.arxiv_2201_08764
