module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.AffineSpace.SubspaceCardinality
public import PaperLib.LinearAlgebra.FiniteDimensional.AffineFlat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.IntermediateField.Basic

import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Shared Definitions and Canonical Subspace Bridges (`arXiv:2206.14980v1`)

This module introduces the shared Section 1 and Section 3 definitions and canonical Mathlib/Horizon
bridges used throughout the formalization of Nikolay Kolomeec and Denis Bykov, *On the image of an
affine subspace under the inverse function within a finite field* (`arXiv:2206.14980v1`):

1. **Totalized finite-field inversion** `sigmaInv` ($\sigma(x) = x^{-1}$ with $\sigma(0) = 0$),
   its involution and bijectivity properties, and interaction with pointwise set scaling $q \cdot S$
   and subfields.
2. **Canonical linear and affine $\mathbb{F}_p$-subspace bridges**:
   - The order isomorphism `addSubgroupOrderIsoSubmodule` between additive subgroups of $F$ and
     $(\mathrm{ZMod}\ p)$-submodules (`Submodule (ZMod p) F`), matching Section 1 (line 146).
   - Pointwise bridges between `AffineSubspace.mk' a W`, `Submodule (ZMod p) F`, pointwise
     translation $a +ᵥ S$, and pointwise scaling $q \cdot S$, plus image preservation under linear
     and affine equivalences.
   - Verification that every subset $S \subseteq F$ of cardinality $1$, cardinality $2$ (when
     $p = 2$), or cardinality $|F|$ is an affine $\mathbb{F}_p$-subspace (Section 1, line 152).
3. **Affine equivalence and $\sigma_{A,b}$**:
   `AreAffinelyEquivalent` over $\mathbb{F}_p$ (in terms of `AffineEquiv (ZMod p) F F` and
   equivalently `LinearEquiv (ZMod p) F F` plus translations) and the affine-inversion family
   `sigmaAffine A b x = A (sigmaInv x) + b`.

## Main declarations

* `Papers.arxiv_2206_14980.sigmaInv`: totalized inversion $\sigma(x) = x^{-1}$ with
  $\sigma(0) = 0$.
* `Papers.arxiv_2206_14980.addSubgroupToSubmodule`,
  `Papers.arxiv_2206_14980.addSubgroupOrderIsoSubmodule`: canonical identification of additive
  subgroups of $F$ with $\mathbb{F}_p$-linear subspaces.
* `Papers.arxiv_2206_14980.isFlatOfDim_zero_of_natCard_eq_one`,
  `Papers.arxiv_2206_14980.isFlatOfDim_one_of_natCard_eq_two`,
  `Papers.arxiv_2206_14980.affineSpan_eq_top_of_natCard_eq`: subsets of size $1$, $2$ (for
  $p = 2$), or $|F|$ are affine subspaces.
* `Papers.arxiv_2206_14980.AreAffinelyEquivalent`,
  `Papers.arxiv_2206_14980.sigmaAffine`: affine equivalence over $\mathbb{F}_p$ and
  $\sigma_{A,b}(x) = A(\sigma(x)) + b$.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`):
  * Section 1 (lines 138–156): `sigmaInv`, `addSubgroupToSubmodule`,
    `addSubgroupOrderIsoSubmodule`, `coe_mk'_eq_vaddSet`,
    `isFlatOfDim_zero_of_natCard_eq_one`, `isFlatOfDim_one_of_natCard_eq_two`,
    `affineSpan_eq_top_of_natCard_eq`, `pair_isAffineSubspace_iff_char_two`,
    `AreAffinelyEquivalent`, `areAffinelyEquivalent_iff_linearEquiv`.
  * Section 3 (line 277): `sigmaAffine`, `areAffinelyEquivalent_sigmaInv_sigmaAffine`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

public section

namespace Papers.arxiv_2206_14980

open scoped Pointwise

/-! ### 1. Totalized Field Inversion $\sigma$ and Pointwise Scaling -/

section SigmaInv

/-- The totalized inversion map $\sigma : F \to F$ defined by $\sigma(x) = x^{-1}$ for $x \neq 0$
and $\sigma(0) = 0$. -/
def sigmaInv {F : Type*} [Inv F] (x : F) : F := x⁻¹

/-- Definitional unfolding of `sigmaInv`. -/
theorem sigmaInv_def {F : Type*} [Inv F] (x : F) : sigmaInv x = x⁻¹ := by rfl

/-- Pointwise evaluation of `sigmaInv`. -/
@[simp, grind =]
theorem sigmaInv_apply {F : Type*} [Inv F] (x : F) : sigmaInv x = x⁻¹ := by rfl

variable {F : Type*} [DivisionRing F]

/-- At zero, $\sigma(0) = 0$. -/
theorem sigmaInv_zero : sigmaInv (0 : F) = 0 := inv_zero

/-- At one, $\sigma(1) = 1$. -/
theorem sigmaInv_one : sigmaInv (1 : F) = 1 := inv_one

/-- For $x \in F$, $\sigma(x) = 0$ if and only if $x = 0$. -/
theorem sigmaInv_eq_zero {x : F} : sigmaInv x = 0 ↔ x = 0 := inv_eq_zero

/-- For $x \neq 0$, $\sigma(x) \neq 0$. -/
theorem sigmaInv_ne_zero {x : F} (hx : x ≠ 0) : sigmaInv x ≠ 0 := inv_ne_zero hx

/-- Applying $\sigma$ twice yields the identity: $\sigma(\sigma(x)) = x$. -/
theorem sigmaInv_sigmaInv (x : F) : sigmaInv (sigmaInv x) = x := inv_inv x

/-- The totalized inversion map $\sigma : F \to F$ is an involution. -/
theorem sigmaInv_involutive : Function.Involutive (sigmaInv : F → F) := inv_inv

/-- The totalized inversion map $\sigma : F \to F$ is injective. -/
theorem sigmaInv_injective : Function.Injective (sigmaInv : F → F) :=
  sigmaInv_involutive.injective

/-- The totalized inversion map $\sigma : F \to F$ is surjective. -/
theorem sigmaInv_surjective : Function.Surjective (sigmaInv : F → F) :=
  sigmaInv_involutive.surjective

/-- The totalized inversion map $\sigma : F \to F$ is bijective. -/
theorem sigmaInv_bijective : Function.Bijective (sigmaInv : F → F) :=
  sigmaInv_involutive.bijective

/-- Applying $\sigma$ twice to a set $S \subseteq F$ recovers $S$: $\sigma(\sigma(S)) = S$. -/
theorem image_sigmaInv_image_sigmaInv (S : Set F) :
    sigmaInv '' (sigmaInv '' S) = S := by
  rw [← Set.image_comp]
  have hcomp : (sigmaInv ∘ sigmaInv : F → F) = id := funext sigmaInv_sigmaInv
  rw [hcomp, Set.image_id]

/-- The image $\sigma(S)$ has the same cardinality as $S$. -/
theorem natCard_image_sigmaInv (S : Set F) :
    Nat.card (sigmaInv '' S) = Nat.card S :=
  Nat.card_image_of_injective sigmaInv_injective S

/-- Over a commutative field $K$, $\sigma(a \cdot S) = a^{-1} \cdot \sigma(S)$ for any $a \in K$.
-/
theorem image_sigmaInv_smul_set {K : Type*} [Field K] (a : K) (S : Set K) :
    sigmaInv '' (a • S) = a⁻¹ • (sigmaInv '' S) := by
  ext x
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, sigmaInv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s⁻¹, ⟨s, hs, rfl⟩, by rw [mul_inv, mul_comm]⟩
  · rintro ⟨u, ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨a * s, ⟨s, hs, rfl⟩, by rw [mul_inv, mul_comm]⟩

/-- For any subfield $K$ of $F$, $\sigma(K) = K$. -/
theorem image_sigmaInv_subfield (K : Subfield F) :
    sigmaInv '' (K : Set F) = (K : Set F) := by
  ext x
  simp only [Set.mem_image, SetLike.mem_coe, sigmaInv_apply]
  refine ⟨fun ⟨y, hy, h⟩ ↦ h ▸ K.inv_mem hy, fun hx ↦ ⟨x⁻¹, K.inv_mem hx, inv_inv x⟩⟩

end SigmaInv

/-- For any intermediate field $E$ of $F / k$, $\sigma(E) = E$. -/
theorem image_sigmaInv_intermediateField {k F : Type*} [Field k] [Field F] [Algebra k F]
    (E : IntermediateField k F) :
    sigmaInv '' (E : Set F) = (E : Set F) :=
  image_sigmaInv_subfield E.toSubfield

/-! ### 2. Canonical Pointwise, Additive-Subgroup, and Affine-Subspace Bridges -/

section SubspaceBridges

/-- Scaling a subset $S \subseteq F$ by $a \neq 0$ preserves `Nat.card`. -/
theorem natCard_smul_set_of_ne_zero {F : Type*} [DivisionRing F] {a : F} (ha : a ≠ 0)
    (S : Set F) :
    Nat.card ↥(a • S) = Nat.card S := by
  change Nat.card ((a * ·) '' S) = Nat.card S
  exact Nat.card_image_of_injective (mul_right_injective₀ ha) S

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- Every additive subgroup of $F$ is canonically a $(\mathrm{ZMod}\ p)$-submodule of $F$. -/
def addSubgroupToSubmodule (A : AddSubgroup F) : Submodule (ZMod p) F where
  toAddSubmonoid := A.toAddSubmonoid
  smul_mem' c x hx := by
    have hc : ((c.val : ℕ) : ZMod p) = c := ZMod.natCast_zmod_val c
    rw [← hc, Nat.cast_smul_eq_nsmul (ZMod p) c.val x]
    exact A.nsmul_mem hx c.val

/-- Carrier coercion of `addSubgroupToSubmodule`. -/
@[simp]
theorem coe_addSubgroupToSubmodule (A : AddSubgroup F) :
    ((addSubgroupToSubmodule p A : Submodule (ZMod p) F) : Set F) = (A : Set F) := by rfl

variable (F) in
/-- Order isomorphism between additive subgroups of $F$ and $(\mathrm{ZMod}\ p)$-subspaces of $F$
(Section 1: linear $\mathbb{F}_p$-subspaces of $\mathbb{F}_{p^n}$ coincide with additive
subgroups). -/
def addSubgroupOrderIsoSubmodule : AddSubgroup F ≃o Submodule (ZMod p) F where
  toFun := addSubgroupToSubmodule p
  invFun W := W.toAddSubgroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable {p}

/-- The carrier of `AffineSubspace.mk' a W` equals the pointwise translate $a +ᵥ W$. -/
theorem coe_mk'_eq_vaddSet (a : F) (W : Submodule (ZMod p) F) :
    (AffineSubspace.mk' a W : Set F) = a +ᵥ (W : Set F) := by
  ext x
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Set.mem_vadd_set]
  refine ⟨fun h ↦ ⟨x - a, h, by simp⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  simpa using hw

/-- Any nonempty affine subspace $U$ with $a \in U$ has carrier $a +ᵥ U.\mathrm{direction}$. -/
theorem coe_affineSubspace_eq_vaddSet {U : AffineSubspace (ZMod p) F} {a : F} (ha : a ∈ U) :
    (U : Set F) = a +ᵥ (U.direction : Set F) := by
  rw [← AffineSubspace.mk'_eq ha, coe_mk'_eq_vaddSet]
  simp

/-- The carrier of `W.map (LinearMap.mulLeft (ZMod p) q)` equals the pointwise scaling
$q \cdot W$. -/
theorem coe_map_mulLeft (q : F) (W : Submodule (ZMod p) F) :
    (W.map (LinearMap.mulLeft (ZMod p) q) : Set F) = q • (W : Set F) := by
  ext x
  simp [Set.mem_smul_set]

/-- Scaling a $(\mathrm{ZMod}\ p)$-submodule $W$ by $q \in F$ produces a
$(\mathrm{ZMod}\ p)$-submodule with carrier $q \cdot W$. -/
theorem exists_submodule_smul_set (q : F) (W : Submodule (ZMod p) F) :
    ∃ L : Submodule (ZMod p) F, (L : Set F) = q • (W : Set F) :=
  ⟨W.map (LinearMap.mulLeft (ZMod p) q), coe_map_mulLeft q W⟩

/-- Every subfield $K \le F$ is the carrier of a $(\mathrm{ZMod}\ p)$-submodule of $F$. -/
theorem exists_submodule_subfield (K : Subfield F) :
    ∃ L : Submodule (ZMod p) F, (L : Set F) = (K : Set F) :=
  ⟨addSubgroupToSubmodule p K.toAddSubgroup, rfl⟩

/-- Every subfield $K \le F$ scaled by $q \in F$ is the carrier of a $(\mathrm{ZMod}\ p)$-submodule
of $F$. -/
theorem exists_submodule_smul_subfield (q : F) (K : Subfield F) :
    ∃ L : Submodule (ZMod p) F, (L : Set F) = q • (K : Set F) := by
  rcases exists_submodule_subfield (p := p) K with ⟨W, hW⟩
  rw [← hW]
  exact exists_submodule_smul_set q W

/-- A subset $S \subseteq F$ is the carrier of an `AffineSubspace (ZMod p) F` if and only if
$S$ equals its own affine span over $\mathrm{ZMod}\ p$. -/
theorem exists_affineSubspace_coe_eq_iff_affineSpan (S : Set F) :
    (∃ U : AffineSubspace (ZMod p) F, (U : Set F) = S) ↔
      (affineSpan (ZMod p) S : Set F) = S := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun h ↦ ⟨affineSpan (ZMod p) S, h⟩⟩
  rw [← hU, AffineSubspace.affineSpan_coe]

/-- A subset $S \subseteq F$ is the carrier of a `Submodule (ZMod p) F` if and only if $S$ is the
carrier of an `AffineSubspace (ZMod p) F` containing $0$. -/
theorem exists_submodule_coe_eq_iff_affineSubspace (S : Set F) :
    (∃ L : Submodule (ZMod p) F, (L : Set F) = S) ↔
      (∃ U : AffineSubspace (ZMod p) F, (U : Set F) = S) ∧ (0 : F) ∈ S := by
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨⟨L.toAffineSubspace, hL⟩, hL ▸ L.zero_mem⟩, fun ⟨⟨U, hU⟩, h0⟩ ↦ ?_⟩
  have h0U : (0 : F) ∈ U := by
    rw [← SetLike.mem_coe, hU]
    exact h0
  exact ⟨Submodule.ofAffineSubspace U h0U, hU⟩

/-- Translating an affine subspace carrier by $b \in F$ yields an affine subspace carrier. -/
theorem exists_affineSubspace_vaddSet (b : F) (U : AffineSubspace (ZMod p) F) :
    ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = b +ᵥ (U : Set F) := by
  refine ⟨U.map (AffineEquiv.vaddConst (ZMod p) b).toAffineMap, ?_⟩
  ext x
  simp only [AffineSubspace.coe_map, AffineEquiv.coe_toAffineMap,
    AffineEquiv.vaddConst_apply, Set.mem_image, SetLike.mem_coe, Set.mem_vadd_set, vadd_eq_add]
  exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [add_comm y b, add_comm b y]

/-- Translating a set $S \subseteq F$ by $b \in F$ yields an affine subspace carrier if and only if
$S$ is an affine subspace carrier. -/
theorem exists_affineSubspace_vaddSet_iff (b : F) (S : Set F) :
    (∃ V : AffineSubspace (ZMod p) F, (V : Set F) = b +ᵥ S) ↔
      ∃ U : AffineSubspace (ZMod p) F, (U : Set F) = S := by
  refine ⟨fun ⟨V, hV⟩ ↦ ?_, fun ⟨U, hU⟩ ↦ hU ▸ exists_affineSubspace_vaddSet b U⟩
  rcases exists_affineSubspace_vaddSet (-b) V with ⟨U, hU⟩
  refine ⟨U, ?_⟩
  rw [hU, hV, vadd_vadd, neg_add_cancel, zero_vadd]

/-- An invertible $\mathbb{F}_p$-linear transformation preserves the property of being an affine
subspace carrier. -/
theorem exists_affineSubspace_image_linearEquiv_iff (A : F ≃ₗ[ZMod p] F) (S : Set F) :
    (∃ V : AffineSubspace (ZMod p) F, (V : Set F) = A '' S) ↔
      ∃ U : AffineSubspace (ZMod p) F, (U : Set F) = S := by
  refine ⟨fun ⟨V, hV⟩ ↦ ⟨V.map A.symm.toAffineMap, ?_⟩,
    fun ⟨U, hU⟩ ↦ ⟨U.map A.toAffineMap, ?_⟩⟩
  · ext x
    simp [hV]
  · ext x
    simp [hU]

/-- Scaling an affine subspace carrier by $q \in F$ yields an affine subspace carrier. -/
theorem exists_affineSubspace_smulSet (q : F) (U : AffineSubspace (ZMod p) F) :
    ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = q • (U : Set F) := by
  refine ⟨U.map (LinearMap.mulLeft (ZMod p) q).toAffineMap, ?_⟩
  ext x
  simp [Set.mem_smul_set]

/-- An invertible $\mathbb{F}_p$-linear transformation preserves linear subspace carriers. -/
theorem exists_submodule_image_linearEquiv_iff (A : F ≃ₗ[ZMod p] F) (S : Set F) :
    (∃ L' : Submodule (ZMod p) F, (L' : Set F) = A '' S) ↔
      ∃ L : Submodule (ZMod p) F, (L : Set F) = S := by
  refine ⟨fun ⟨L', hL'⟩ ↦ ⟨L'.map A.symm.toLinearMap, ?_⟩,
    fun ⟨L, hL⟩ ↦ ⟨L.map A.toLinearMap, ?_⟩⟩
  · ext x
    simp [hL']
  · ext x
    simp [hL]

/-- If $w_1 +ᵥ W_1 = w_2 +ᵥ W_2$ for submodules $W_1, W_2$, then $W_1 = W_2$. -/
theorem submodule_eq_of_vaddSet_eq {w₁ w₂ : F} {W₁ W₂ : Submodule (ZMod p) F}
    (h : w₁ +ᵥ (W₁ : Set F) = w₂ +ᵥ (W₂ : Set F)) :
    W₁ = W₂ := by
  have hmk : AffineSubspace.mk' w₁ W₁ = AffineSubspace.mk' w₂ W₂ := by
    apply AffineSubspace.coe_injective
    rwa [coe_mk'_eq_vaddSet, coe_mk'_eq_vaddSet]
  simpa using congrArg AffineSubspace.direction hmk

end SubspaceBridges

/-! ### 3. Small and Full Subsets as Affine Subspaces (Section 1, Line 152) -/

section SmallAndFullAffineSets

/-- Every subset $S \subseteq F$ of cardinality $1$ is a $0$-dimensional affine
$\mathbb{F}_p$-subspace (`IsFlatOfDim 0`). -/
theorem isFlatOfDim_zero_of_natCard_eq_one (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {S : Set F} (hcard : Nat.card S = 1) :
    (affineSpan (ZMod p) S : Set F) = S ∧ (affineSpan (ZMod p) S).IsFlatOfDim 0 := by
  have hfin : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have hne : S.Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦ by simp [he] at hcard
  rcases hne with ⟨a, ha⟩
  have hsub : S = {a} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ ha⟩
    by_contra hxa
    have h2 : 2 ≤ Nat.card S := by
      let f : Fin 2 → S := ![⟨a, ha⟩, ⟨x, hx⟩]
      have hinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact False.elim (hxa (Subtype.ext_iff.mp hij).symm)
        · exact False.elim (hxa (Subtype.ext_iff.mp hij))
        · rfl
      simpa using Nat.card_le_card_of_injective f hinj
    omega
  subst hsub
  let A : AffineSubspace (ZMod p) F := AffineSubspace.mk' a ⊥
  have hA : (A : Set F) = {a} := by
    ext x
    simp [A, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]
  have hspan : affineSpan (ZMod p) ({a} : Set F) = A := by
    rw [← hA, AffineSubspace.affineSpan_coe]
  refine ⟨by rw [hspan, hA], ?_⟩
  rw [hspan, AffineSubspace.isFlatOfDim_mk', finrank_bot]

/-- In characteristic $2$, every pair $\{u, v\} \subseteq F$ ($u \neq v$) is a $1$-dimensional
affine $\mathbb{F}_2$-subspace (`IsFlatOfDim 1`). -/
theorem isFlatOfDim_one_pair_char_two {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {u v : F} (huv : u ≠ v) :
    (affineSpan (ZMod 2) ({u, v} : Set F) : Set F) = {u, v} ∧
      (affineSpan (ZMod 2) ({u, v} : Set F)).IsFlatOfDim 1 := by
  let W : Submodule (ZMod 2) F := Submodule.span (ZMod 2) {v - u}
  let A : AffineSubspace (ZMod 2) F := AffineSubspace.mk' u W
  have hA : (A : Set F) = {u, v} := by
    ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hlt : c.val < 2 := ZMod.val_lt c
      rcases (by omega : c.val = 0 ∨ c.val = 1) with h0 | h1
      · have hc0 : c = 0 := by rw [← ZMod.natCast_zmod_val c, h0, Nat.cast_zero]
        rw [hc0, zero_smul] at hc
        exact Or.inl (sub_eq_zero.mp hc.symm)
      · have hc1 : c = 1 := by rw [← ZMod.natCast_zmod_val c, h1, Nat.cast_one]
        rw [hc1, one_smul] at hc
        exact Or.inr (by linear_combination -hc)
    · rcases h with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have hspan : affineSpan (ZMod 2) ({u, v} : Set F) = A := by
    rw [← hA, AffineSubspace.affineSpan_coe]
  refine ⟨by rw [hspan, hA], ?_⟩
  rw [hspan, AffineSubspace.isFlatOfDim_mk']
  exact finrank_span_singleton (sub_ne_zero.mpr huv.symm)

/-- In characteristic $2$, every subset $S \subseteq F$ of cardinality $2$ is a $1$-dimensional
affine $\mathbb{F}_2$-subspace (`IsFlatOfDim 1`). -/
theorem isFlatOfDim_one_of_natCard_eq_two {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {S : Set F} (hcard : Nat.card S = 2) :
    (affineSpan (ZMod 2) S : Set F) = S ∧ (affineSpan (ZMod 2) S).IsFlatOfDim 1 := by
  have hfin : Finite S := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  rcases hnt with ⟨⟨u, hu⟩, ⟨v, hv⟩, huv_sub⟩
  have huv : u ≠ v := fun h ↦ huv_sub (Subtype.ext h)
  have hS : S = {u, v} := by
    ext x
    refine ⟨fun hx ↦ ?_, ?_⟩
    · by_contra hnot
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot
      have h3 : 3 ≤ Nat.card S := by
        let f : Fin 3 → S := ![⟨u, hu⟩, ⟨v, hv⟩, ⟨x, hx⟩]
        have hinj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (huv (Subtype.ext_iff.mp hij))
          · exact False.elim (hnot.1 (Subtype.ext_iff.mp hij).symm)
          · exact False.elim (huv (Subtype.ext_iff.mp hij).symm)
          · rfl
          · exact False.elim (hnot.2 (Subtype.ext_iff.mp hij).symm)
          · exact False.elim (hnot.1 (Subtype.ext_iff.mp hij))
          · exact False.elim (hnot.2 (Subtype.ext_iff.mp hij))
          · rfl
        simpa using Nat.card_le_card_of_injective f hinj
      omega
    · rintro (rfl | rfl) <;> assumption
  subst hS
  exact isFlatOfDim_one_pair_char_two huv

/-- A two-element subset $\{u, v\} \subseteq F$ ($u \neq v$) is the carrier of an
`AffineSubspace (ZMod p) F` if and only if $p = 2$. -/
theorem pair_isAffineSubspace_iff_char_two (p : ℕ) [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {u v : F} (huv : u ≠ v) :
    (∃ U : AffineSubspace (ZMod p) F, (U : Set F) = {u, v}) ↔ p = 2 := by
  refine ⟨fun ⟨U, hU⟩ ↦ ?_, fun hp2 ↦ ?_⟩
  · have hu : u ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact Set.mem_insert u {v}
    have hv : v ∈ U := by
      rw [← SetLike.mem_coe, hU]
      exact Set.mem_insert_of_mem u rfl
    have hvdir : v - u ∈ U.direction := by
      simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hv hu
    have h2v : (2 : ZMod p) • (v - u) ∈ U.direction := U.direction.smul_mem 2 hvdir
    have hmem : (2 : ZMod p) • (v - u) +ᵥ u ∈ ({u, v} : Set F) := by
      rw [← hU]
      exact AffineSubspace.vadd_mem_of_mem_direction h2v hu
    rcases Set.mem_insert_iff.mp hmem with h1 | h2
    · have h2zero : (2 : F) * (v - u) = 0 := by
        have h1' : (2 : F) * (v - u) + u = u := by
          simpa [vadd_eq_add, Algebra.smul_def, map_ofNat] using h1
        linear_combination h1'
      have h2F : (2 : F) = 0 := (mul_eq_zero.mp h2zero).resolve_right (sub_ne_zero.mpr huv.symm)
      have h2z : ((2 : ℕ) : ZMod p) = 0 :=
        (algebraMap (ZMod p) F).injective (by rw [map_natCast, Nat.cast_two, h2F, map_zero])
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
      have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    · rw [Set.mem_singleton_iff] at h2
      have h2' : (2 : F) * (v - u) + u = v := by
        simpa [vadd_eq_add, Algebra.smul_def, map_ofNat] using h2
      exact False.elim (huv (by linear_combination -h2'))
  · subst hp2
    exact ⟨affineSpan (ZMod 2) {u, v}, (isFlatOfDim_one_pair_char_two huv).1⟩

/-- Every subset $S \subseteq F$ of a finite field $F$ with $|S| = |F|$ equals `Set.univ` and
its affine span is `⊤`. -/
theorem affineSpan_eq_top_of_natCard_eq (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] {S : Set F} (hcard : Nat.card S = Nat.card F) :
    S = Set.univ ∧ affineSpan (ZMod p) S = ⊤ := by
  let _ := Fintype.ofFinite F
  classical
  have hfin : (Set.toFinite S).toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Set.Finite.card_toFinset, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    omega
  have hS : S = Set.univ := by
    ext x
    simpa only [Set.Finite.mem_toFinset, Finset.mem_univ, Set.mem_univ] using
      Finset.ext_iff.mp hfin x
  exact ⟨hS, by rw [hS, AffineSubspace.span_univ]⟩

end SmallAndFullAffineSets

/-! ### 4. Affine Equivalence and $\sigma_{A,b}$ -/

section AffineEquivAndSigmaAffine

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- Two functions $f, g : F \to F$ on a field $F$ of characteristic $p$ are affinely equivalent
over $\mathbb{F}_p$ if $g = A \circ f \circ B$ for invertible $\mathbb{F}_p$-affine
transformations $A, B : F \simeq_{\mathbb{F}_p} F$. -/
def AreAffinelyEquivalent (f g : F → F) : Prop :=
  ∃ (A B : F ≃ᵃ[ZMod p] F), ∀ x, g x = A (f (B x))

/-- Definitional unfolding of `AreAffinelyEquivalent`. -/
theorem areAffinelyEquivalent_def (f g : F → F) :
    AreAffinelyEquivalent p f g ↔
      ∃ (A B : F ≃ᵃ[ZMod p] F), ∀ x, g x = A (f (B x)) := by rfl

/-- Characterization of `AreAffinelyEquivalent` in terms of invertible $\mathbb{F}_p$-linear
transformations and translations: $g(x) = A(f(B(x) + b)) + a$ (Section 1, line 155). -/
@[simp, grind =]
theorem areAffinelyEquivalent_iff_linearEquiv {f g : F → F} :
    AreAffinelyEquivalent p f g ↔
      ∃ (A B : F ≃ₗ[ZMod p] F) (a b : F), ∀ x, g x = A (f (B x + b)) + a := by
  rw [areAffinelyEquivalent_def]
  refine ⟨fun ⟨A, B, hfg⟩ ↦ ?_, fun ⟨A, B, a, b, hfg⟩ ↦ ?_⟩
  · refine ⟨A.linear, B.linear, A 0, B 0, fun x ↦ ?_⟩
    have hBx : B x = B.linear x + B 0 := by
      simpa [vadd_eq_add] using B.map_vadd 0 x
    have hAy : ∀ y : F, A y = A.linear y + A 0 := fun y ↦ by
      simpa [vadd_eq_add] using A.map_vadd 0 y
    rw [hfg x, hBx, hAy]
  · refine ⟨A.toAffineEquiv.trans (AffineEquiv.vaddConst (ZMod p) a),
      B.toAffineEquiv.trans (AffineEquiv.vaddConst (ZMod p) b), fun x ↦ ?_⟩
    simpa [vadd_eq_add] using hfg x

variable {p}

/-- Affine equivalence of functions is reflexive. -/
theorem areAffinelyEquivalent_refl (f : F → F) : AreAffinelyEquivalent p f f :=
  ⟨AffineEquiv.refl (ZMod p) F, AffineEquiv.refl (ZMod p) F, fun _ ↦ rfl⟩

/-- Affine equivalence of functions is symmetric. -/
theorem areAffinelyEquivalent_symm {f g : F → F} (h : AreAffinelyEquivalent p f g) :
    AreAffinelyEquivalent p g f := by
  rw [areAffinelyEquivalent_def] at h ⊢
  rcases h with ⟨A, B, hfg⟩
  refine ⟨A.symm, B.symm, fun y ↦ ?_⟩
  have hy := hfg (B.symm y)
  rw [B.apply_symm_apply] at hy
  rw [hy, A.symm_apply_apply]

/-- Affine equivalence of functions is transitive. -/
theorem areAffinelyEquivalent_trans {f g h : F → F}
    (hfg : AreAffinelyEquivalent p f g) (hgh : AreAffinelyEquivalent p g h) :
    AreAffinelyEquivalent p f h := by
  rw [areAffinelyEquivalent_def] at hfg hgh ⊢
  rcases hfg with ⟨A₁, B₁, h1⟩
  rcases hgh with ⟨A₂, B₂, h2⟩
  refine ⟨A₁.trans A₂, B₂.trans B₁, fun x ↦ ?_⟩
  rw [h2 x, h1 (B₂ x)]
  rfl

/-- The affine-inversion map $\sigma_{A,b}(x) = A(\sigma(x)) + b = A(x^{-1}) + b$. -/
def sigmaAffine {K : Type*} [Inv K] [Add K] (A : K → K) (b : K) (x : K) : K :=
  A (sigmaInv x) + b

/-- Definitional unfolding of `sigmaAffine`. -/
theorem sigmaAffine_def {K : Type*} [Inv K] [Add K] (A : K → K) (b x : K) :
    sigmaAffine A b x = A (sigmaInv x) + b := by rfl

/-- Pointwise evaluation of `sigmaAffine`. -/
@[simp, grind =]
theorem sigmaAffine_apply {K : Type*} [Inv K] [Add K] (A : K → K) (b x : K) :
    sigmaAffine A b x = A x⁻¹ + b := by
  rw [sigmaAffine_def, sigmaInv_apply]

/-- The image of a set $S$ under $\sigma_{A,b}$ decomposes as $b +ᵥ A(\sigma(S))$. -/
theorem image_sigmaAffine (A : F → F) (b : F) (S : Set F) :
    sigmaAffine A b '' S = b +ᵥ (A '' (sigmaInv '' S)) := by
  ext y
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add, exists_exists_and_eq_and,
    sigmaAffine_apply, sigmaInv_apply, add_comm b]

/-- For every invertible $\mathbb{F}_p$-linear transformation $A$ and $b \in F$, $\sigma_{A,b}$ is
affinely equivalent to $\sigma$. -/
theorem areAffinelyEquivalent_sigmaInv_sigmaAffine (A : F ≃ₗ[ZMod p] F) (b : F) :
    AreAffinelyEquivalent p (sigmaInv : F → F) (sigmaAffine A b) := by
  rw [areAffinelyEquivalent_iff_linearEquiv]
  exact ⟨A, LinearEquiv.refl (ZMod p) F, b, 0, fun x ↦ by simp⟩

/-- For an injective map $A : F \to F$, $\sigma_{A,b}$ is injective. -/
theorem sigmaAffine_injective_of_injective {A : F → F} (hA : Function.Injective A) (b : F) :
    Function.Injective (sigmaAffine A b) := by
  intro x y hxy
  simp only [sigmaAffine_apply] at hxy
  exact inv_injective (hA (add_right_cancel hxy))

/-- For an invertible $\mathbb{F}_p$-linear transformation $A$, $\sigma_{A,b}$ is injective. -/
theorem sigmaAffine_injective (A : F ≃ₗ[ZMod p] F) (b : F) :
    Function.Injective (sigmaAffine A b) :=
  sigmaAffine_injective_of_injective A.injective b

/-- For a surjective map $A : F \to F$, $\sigma_{A,b}$ is surjective. -/
theorem sigmaAffine_surjective_of_surjective {A : F → F} (hA : Function.Surjective A) (b : F) :
    Function.Surjective (sigmaAffine A b) := by
  intro y
  rcases hA (y - b) with ⟨z, hz⟩
  exact ⟨z⁻¹, by simp [hz]⟩

/-- For an invertible $\mathbb{F}_p$-linear transformation $A$, $\sigma_{A,b}$ is surjective. -/
theorem sigmaAffine_surjective (A : F ≃ₗ[ZMod p] F) (b : F) :
    Function.Surjective (sigmaAffine A b) :=
  sigmaAffine_surjective_of_surjective A.surjective b

/-- For an invertible $\mathbb{F}_p$-linear transformation $A$, $\sigma_{A,b}$ is bijective. -/
theorem sigmaAffine_bijective (A : F ≃ₗ[ZMod p] F) (b : F) :
    Function.Bijective (sigmaAffine A b) :=
  ⟨sigmaAffine_injective A b, sigmaAffine_surjective A b⟩

end AffineEquivAndSigmaAffine

end Papers.arxiv_2206_14980
