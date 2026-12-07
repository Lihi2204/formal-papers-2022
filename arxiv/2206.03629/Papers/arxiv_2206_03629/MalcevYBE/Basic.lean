module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03629.Defs
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Sagle Identity, Madariaga Theorem, and Operator MYBE Equivalence

Core theory for Sections 1 and 2 of Harrathi, Mabrouk, Ncib, and Silvestrov (`arXiv:2206.03629v1`):

1. **Sagle identity, adjoint representation, and Madariaga pre-Malcev theorem**:
   - `sagle_eq_malcev`, `sagle_eq_malcev_of_isAddTorsionFree`, `MalcevRing.ofSagle`.
   - `isMalcevRep_adRep_iff_satisfiesSagle`, `adRep_isMalcevRep`.
   - `RotaBaxterPreMalcev`, `PreMalcevRing.ofRotaBaxter`, `PreMalcevAlgebra.ofRotaBaxter`.
2. **Dual representations, skew-symmetric $r$-matrices, and MYBE**:
   - `dualRep_isMalcevRep`, `isMalcevRep_dualRep_iff_of_free`.
   - `malcevTensorSwap`, `IsSkewSymmRMatrix`, `pairDualEval`, `tripleDualEval`, `rToLinearMap`.
   - `mybeBracket1213`, `mybeBracket1223`, `mybeBracket1323`, `malcevYBETensor`,
     `SatisfiesMalcevYBE`.
3. **Operator and Rota–Baxter characterizations of skew-symmetric MYBE solutions**:
   - `satisfiesMalcevYBE_iff_oOp_dualRep`, `exists_not_isSkewSymmRMatrix_and_oOp_dualRep`.
   - `dualRep_adRep_bilinForm_eq`, `satisfiesMalcevYBE_iff_isMalcevRotaBaxterOp_of_bilinForm`,
     `isMalcevRotaBaxterOp_zero_iff_isMalcevOOp`.

## Main declarations

- `Papers.arxiv_2206_03629.sagle_eq_malcev`, `Papers.arxiv_2206_03629.adRep_isMalcevRep`,
  `Papers.arxiv_2206_03629.RotaBaxterPreMalcev`,
  `Papers.arxiv_2206_03629.PreMalcevRing.ofRotaBaxter`,
  `Papers.arxiv_2206_03629.PreMalcevAlgebra.ofRotaBaxter`
- `Papers.arxiv_2206_03629.dualRep_isMalcevRep`,
  `Papers.arxiv_2206_03629.malcevTensorSwap`, `Papers.arxiv_2206_03629.IsSkewSymmRMatrix`,
  `Papers.arxiv_2206_03629.rToLinearMap`, `Papers.arxiv_2206_03629.malcevYBETensor`,
  `Papers.arxiv_2206_03629.SatisfiesMalcevYBE`
- `Papers.arxiv_2206_03629.satisfiesMalcevYBE_iff_oOp_dualRep`,
  `Papers.arxiv_2206_03629.exists_not_isSkewSymmRMatrix_and_oOp_dualRep`,
  `Papers.arxiv_2206_03629.satisfiesMalcevYBE_iff_isMalcevRotaBaxterOp_of_bilinForm`

## Source correspondence

- `main.tex`:
  - Section 1, Definition 1.1 (lines 257–268) — `sagle_eq_malcev`,
    `sagle_eq_malcev_of_isAddTorsionFree`
  - Section 1, Theorem 1.1 (lines 284–288) — `RotaBaxterPreMalcev`,
    `PreMalcevRing.ofRotaBaxter`, `PreMalcevAlgebra.ofRotaBaxter`
  - Section 2, lines 567–571 and Proposition 2.1 — `adRep_isMalcevRep`,
    `dualRep_isMalcevRep`
  - Section 1 notation (c) and Section 2, Definition 2.2 (Eq. (2.2)) — `malcevTensorSwap`,
    `IsSkewSymmRMatrix`, `rToLinearMap`, `malcevYBETensor`, `SatisfiesMalcevYBE`
  - Section 2, Theorem 2.1 (Eq. (2.3)) — `satisfiesMalcevYBE_iff_oOp_dualRep`
  - Section 2, Corollary 2.1 and Example 2.1 — `dualRep_adRep_bilinForm_eq`,
    `satisfiesMalcevYBE_iff_isMalcevRotaBaxterOp_of_bilinForm`,
    `isMalcevRotaBaxterOp_zero_iff_isMalcevOOp`, `isMalcevOOp_dualRep_iff_of_isSkewSymmRMatrix`
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2206_03629

universe u v

/-! ### 1. Sagle's Identity, Adjoint Representation, and Madariaga's Theorem -/

section SagleAndAdjoint

/-- On an anticommutative bi-additive `R`-bilinear bracket module with `2` invertible in `R`,
Sagle's four-variable identity is equivalent to Malcev's identity. -/
theorem sagle_eq_malcev {R : Type u} {M : Type v} [CommRing R] [Invertible (2 : R)]
    [AddCommGroup M] [Module R M] [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hsmulL : ∀ (r : R) (x y : M), ⁅r • x, y⁆ = r • ⁅x, y⁆)
    (hsmulR : ∀ (r : R) (x y : M), ⁅x, r • y⁆ = r • ⁅x, y⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) :
    SatisfiesSagle M ↔
      ∀ x y z : M, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ := by
  refine ⟨fun hs ↦ (MalcevRing.ofSagle haddL haddR hself hs).malcev_jacobi, fun hm ↦ ?_⟩
  let instR : MalcevRing M :=
    { add_lie := haddL, lie_add := haddR, lie_self := hself, malcev_jacobi := hm }
  let instA : MalcevAlgebra R M :=
    { toModule := inferInstance, smul_lie := hsmulL, lie_smul := hsmulR }
  exact @MalcevAlgebra.satisfiesSagle_of_invertible_two R M _ _ instR instA

/-- On an additive-torsion-free anticommutative bi-additive bracket group, Sagle's four-variable
identity is equivalent to Malcev's identity. -/
theorem sagle_eq_malcev_of_isAddTorsionFree {M : Type v} [AddCommGroup M] [IsAddTorsionFree M]
    [Bracket M M]
    (haddL : ∀ x y z : M, ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆)
    (haddR : ∀ x y z : M, ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆)
    (hself : ∀ x : M, ⁅x, x⁆ = 0) :
    SatisfiesSagle M ↔
      ∀ x y z : M, malcevJacobian x y ⁅x, z⁆ = ⁅malcevJacobian x y z, x⁆ := by
  refine ⟨fun hs ↦ (MalcevRing.ofSagle haddL haddR hself hs).malcev_jacobi, fun hm ↦ ?_⟩
  let instR : MalcevRing M :=
    { add_lie := haddL, lie_add := haddR, lie_self := hself, malcev_jacobi := hm }
  exact @MalcevRing.satisfiesSagle_of_isAddTorsionFree M instR _

/-- Exact identity relating the adjoint Malcev representation defect on `(x, y, z, v)` to Sagle's
four-variable defect `sagleDefect x z v y`. -/
theorem adRep_defect_eq_sagleDefect (R : Type u) {A : Type v} [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] (x y z v : A) :
    adRep R A ⁅⁅x, y⁆, z⁆ v -
        (adRep R A x (adRep R A y (adRep R A z v)) - adRep R A z (adRep R A x (adRep R A y v)) +
          adRep R A y (adRep R A ⁅z, x⁆ v) - adRep R A ⁅y, z⁆ (adRep R A x v)) =
      sagleDefect x z v y := by
  simp only [adRep_apply, sagleDefect_apply]
  have h1 : ⁅x, ⁅y, ⁅z, v⁆⁆⁆ = ⁅⁅⁅z, v⁆, y⁆, x⁆ := by
    rw [MalcevRing.lie_skew x ⁅y, ⁅z, v⁆⁆, MalcevRing.lie_skew y ⁅z, v⁆,
      MalcevRing.neg_lie, neg_neg]
  have h2 : ⁅z, ⁅x, ⁅y, v⁆⁆⁆ = -⁅⁅⁅v, y⁆, x⁆, z⁆ := by
    rw [MalcevRing.lie_skew z ⁅x, ⁅y, v⁆⁆, MalcevRing.lie_skew x ⁅y, v⁆,
      MalcevRing.lie_skew y v, MalcevRing.neg_lie, MalcevRing.neg_lie, MalcevRing.neg_lie,
      neg_neg]
  have h3 : ⁅y, ⁅⁅z, x⁆, v⁆⁆ = ⁅⁅⁅x, z⁆, v⁆, y⁆ := by
    rw [MalcevRing.lie_skew y ⁅⁅z, x⁆, v⁆, MalcevRing.lie_skew z x,
      MalcevRing.neg_lie, MalcevRing.neg_lie, neg_neg]
  have h4 : ⁅⁅y, z⁆, ⁅x, v⁆⁆ = ⁅⁅x, v⁆, ⁅z, y⁆⁆ := by
    rw [MalcevRing.lie_skew ⁅y, z⁆ ⁅x, v⁆, MalcevRing.lie_skew y z,
      MalcevRing.lie_neg, neg_neg]
  have h5 : ⁅⁅⁅x, y⁆, z⁆, v⁆ = -⁅⁅⁅y, x⁆, z⁆, v⁆ := by
    rw [MalcevRing.lie_skew x y, MalcevRing.neg_lie, MalcevRing.neg_lie]
  rw [h1, h2, h3, h4, h5]
  abel

/-- Over any commutative ring `R`, `adRep R A` is a Malcev representation of `A` if and only if
`A` satisfies Sagle's four-variable identity `SatisfiesSagle A`. -/
theorem isMalcevRep_adRep_iff_satisfiesSagle (R : Type u) (A : Type v) [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] : IsMalcevRep R (adRep R A) ↔ SatisfiesSagle A := by
  rw [isMalcevRep_iff_apply, satisfiesSagle_iff]
  refine ⟨fun h x z v y ↦ ?_, fun h x y z v ↦ ?_⟩
  · rw [← adRep_defect_eq_sagleDefect R x y z v, h x y z v, sub_self]
  · refine sub_eq_zero.mp ?_
    rw [adRep_defect_eq_sagleDefect R x y z v, h x z v y]

/-- The adjoint representation `adRep R A` is a Malcev representation whenever `SatisfiesSagle A`
holds. -/
theorem adRep_isMalcevRep_of_sagle (R : Type u) (A : Type v) [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] (hA : SatisfiesSagle A) : IsMalcevRep R (adRep R A) :=
  (isMalcevRep_adRep_iff_satisfiesSagle R A).mpr hA

/-- Over any commutative ring `R` with `2` invertible, the adjoint map `adRep R A` is a Malcev
representation of `A`. -/
theorem adRep_isMalcevRep (R : Type u) (A : Type v) [CommRing R] [Invertible (2 : R)]
    [MalcevRing A] [MalcevAlgebra R A] : IsMalcevRep R (adRep R A) :=
  adRep_isMalcevRep_of_sagle R A (MalcevAlgebra.satisfiesSagle_of_invertible_two R)

/-- For any additive-torsion-free Malcev `R`-algebra `A`, `adRep R A` is a Malcev
representation of `A`. -/
theorem adRep_isMalcevRep_of_isAddTorsionFree (R : Type u) (A : Type v) [CommRing R] [MalcevRing A]
    [MalcevAlgebra R A] [IsAddTorsionFree A] : IsMalcevRep R (adRep R A) :=
  adRep_isMalcevRep_of_sagle R A MalcevRing.satisfiesSagle_of_isAddTorsionFree

end SagleAndAdjoint

section Madariaga

/-- Any unweighted $\mathcal{O}$-operator `T : V →ₗ[R] A` for a Malcev representation `ρ` induces
the pre-Malcev identity for `u ▷ v := ρ (T u) v`. -/
theorem oOp_preMalcev_id {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
    [AddCommGroup V] [Module R V] {ρ : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    (hρ : IsMalcevRep R ρ) (hT : IsMalcevOOp ρ T) (x y z t : V) :
    let tri := fun u v : V ↦ ρ (T u) v
    let c := fun u v : V ↦ tri u v - tri v u
    tri (c y z) (tri x t) + tri (c (c x y) z) t + tri y (tri (c x z) t) -
      tri x (tri y (tri z t)) + tri z (tri x (tri y t)) = 0 := by
  dsimp only
  have hO : ∀ u v : V, T (ρ (T u) v - ρ (T v) u) = ⁅T u, T v⁆ := fun u v ↦ (hT u v).symm
  rw [hO y z, hO (ρ (T x) y - ρ (T y) x) z, hO x y]
  have hx : T (ρ (T x) z - ρ (T z) x) = -⁅T z, T x⁆ := by
    rw [hO x z, MalcevRing.lie_skew]
  rw [hx, map_neg, LinearMap.neg_apply, map_neg]
  have hm := hρ.apply_eq (T x) (T y) (T z) t
  rw [hm]
  abel

/-- Type wrapper equipping an `R`-module `A` with the Madariaga pre-Malcev product
`x ▷ y = ⁅P x, y⁆` induced by a weight-0 Rota–Baxter operator `P : A →ₗ[R] A`. -/
@[expose]
def RotaBaxterPreMalcev {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
    (_P : A →ₗ[R] A) : Type v := A

namespace RotaBaxterPreMalcev

section Wrapper

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]
variable {P : A →ₗ[R] A}

/-- Wraps an element of `A` into `RotaBaxterPreMalcev P`. -/
@[expose] def of (P : A →ₗ[R] A) (x : A) : RotaBaxterPreMalcev P := x

/-- Extracts the underlying element of `A` from `RotaBaxterPreMalcev P`. -/
@[expose] def toMalcev (x : RotaBaxterPreMalcev P) : A := x

@[simp] theorem toMalcev_of (x : A) : (of P x).toMalcev = x := rfl
@[simp] theorem of_toMalcev (x : RotaBaxterPreMalcev P) : of P x.toMalcev = x := rfl

/-- `Nonempty` instance on `RotaBaxterPreMalcev P`. -/
instance instNonempty [Nonempty A] : Nonempty (RotaBaxterPreMalcev P) := ‹Nonempty A›
/-- `Nontrivial` instance on `RotaBaxterPreMalcev P`. -/
instance instNontrivial [Nontrivial A] : Nontrivial (RotaBaxterPreMalcev P) := ‹Nontrivial A›
/-- `Inhabited` instance on `RotaBaxterPreMalcev P`. -/
instance instInhabited [Inhabited A] : Inhabited (RotaBaxterPreMalcev P) := ‹Inhabited A›
/-- Underlying `AddCommGroup` structure on `RotaBaxterPreMalcev P`. -/
instance instAddCommGroup : AddCommGroup (RotaBaxterPreMalcev P) :=
  inferInstanceAs (AddCommGroup A)
/-- Underlying `Module R` structure on `RotaBaxterPreMalcev P`. -/
instance instModule : Module R (RotaBaxterPreMalcev P) :=
  inferInstanceAs (Module R A)
/-- `IsAddTorsionFree` transfers to `RotaBaxterPreMalcev P`. -/
instance instIsAddTorsionFree [IsAddTorsionFree A] :
    IsAddTorsionFree (RotaBaxterPreMalcev P) := inferInstanceAs (IsAddTorsionFree A)

@[simp] theorem of_zero : of P (0 : A) = 0 := rfl
@[simp] theorem toMalcev_zero : (0 : RotaBaxterPreMalcev P).toMalcev = 0 := rfl
@[simp] theorem of_add (x y : A) : of P (x + y) = of P x + of P y := rfl
@[simp] theorem toMalcev_add (x y : RotaBaxterPreMalcev P) :
    (x + y).toMalcev = x.toMalcev + y.toMalcev := rfl
@[simp] theorem of_neg (x : A) : of P (-x) = -of P x := rfl
@[simp] theorem toMalcev_neg (x : RotaBaxterPreMalcev P) : (-x).toMalcev = -x.toMalcev := rfl
@[simp] theorem of_sub (x y : A) : of P (x - y) = of P x - of P y := rfl
@[simp] theorem toMalcev_sub (x y : RotaBaxterPreMalcev P) :
    (x - y).toMalcev = x.toMalcev - y.toMalcev := rfl
@[simp] theorem of_smul (r : R) (x : A) : of P (r • x) = r • of P x := rfl
@[simp] theorem toMalcev_smul (r : R) (x : RotaBaxterPreMalcev P) :
    (r • x).toMalcev = r • x.toMalcev := rfl

/-- The canonical `R`-linear equivalence `A ≃ₗ[R] RotaBaxterPreMalcev P`. -/
@[expose] def linearEquiv (P : A →ₗ[R] A) : A ≃ₗ[R] RotaBaxterPreMalcev P :=
  ⟨⟨⟨of P, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, toMalcev, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] theorem linearEquiv_apply (x : A) : linearEquiv P x = of P x := rfl
@[simp] theorem linearEquiv_symm_apply (x : RotaBaxterPreMalcev P) :
    (linearEquiv P).symm x = x.toMalcev := rfl

end Wrapper

end RotaBaxterPreMalcev

section MadariagaConstructors

variable {R : Type u} {A : Type v} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]

/-- **Madariaga's theorem (ring structure)**: a weight-0 Rota–Baxter operator `P` on a Malcev
`R`-algebra `A` satisfying Sagle's identity endows `RotaBaxterPreMalcev P` with a `PreMalcevRing`
structure via `tri x y = of P ⁅P x.toMalcev, y.toMalcev⁆`. -/
@[expose, instance_reducible] def PreMalcevRing.ofRotaBaxter {P : A →ₗ[R] A} (hA : SatisfiesSagle A)
    (hP : IsMalcevRotaBaxterOp (0 : R) P) : PreMalcevRing (RotaBaxterPreMalcev P) where
  tri x y := RotaBaxterPreMalcev.of P ⁅P x.toMalcev, y.toMalcev⁆
  add_tri x y z := by
    change RotaBaxterPreMalcev.of P ⁅P (x.toMalcev + y.toMalcev), z.toMalcev⁆ =
      RotaBaxterPreMalcev.of P (⁅P x.toMalcev, z.toMalcev⁆ + ⁅P y.toMalcev, z.toMalcev⁆)
    rw [map_add, MalcevRing.add_lie]
  tri_add x y z := by
    change RotaBaxterPreMalcev.of P ⁅P x.toMalcev, y.toMalcev + z.toMalcev⁆ =
      RotaBaxterPreMalcev.of P (⁅P x.toMalcev, y.toMalcev⁆ + ⁅P x.toMalcev, z.toMalcev⁆)
    rw [MalcevRing.lie_add]
  preMalcev_id x y z t := by
    have hO : IsMalcevOOp (adRep R A) P := by
      rw [isMalcevOOp_iff]
      intro u v
      rw [adRep_apply, adRep_apply, MalcevRing.lie_skew (P v) u, sub_neg_eq_add]
      exact (isMalcevRotaBaxterOp_zero_iff.mp hP) u v
    exact oOp_preMalcev_id (adRep_isMalcevRep_of_sagle R A hA) hO
      x.toMalcev y.toMalcev z.toMalcev t.toMalcev

/-- **Madariaga's theorem (algebra structure)**: `RotaBaxterPreMalcev P` carries a
`PreMalcevAlgebra R` structure over `R`. -/
@[expose, instance_reducible]
def PreMalcevAlgebra.ofRotaBaxter {P : A →ₗ[R] A} (hA : SatisfiesSagle A)
    (hP : IsMalcevRotaBaxterOp (0 : R) P) :
    @PreMalcevAlgebra R (RotaBaxterPreMalcev P) _ (PreMalcevRing.ofRotaBaxter hA hP) :=
  let _ : PreMalcevRing (RotaBaxterPreMalcev P) := PreMalcevRing.ofRotaBaxter hA hP
  { toModule := inferInstance
    smul_tri := fun r x y ↦ by
      change RotaBaxterPreMalcev.of P ⁅P (r • x.toMalcev), y.toMalcev⁆ =
        RotaBaxterPreMalcev.of P (r • ⁅P x.toMalcev, y.toMalcev⁆)
      rw [map_smul, MalcevAlgebra.smul_lie]
    tri_smul := fun r x y ↦ by
      change RotaBaxterPreMalcev.of P ⁅P x.toMalcev, r • y.toMalcev⁆ =
        RotaBaxterPreMalcev.of P (r • ⁅P x.toMalcev, y.toMalcev⁆)
      rw [MalcevAlgebra.lie_smul] }

/-- Explicit formula for `PreMalcevRing.tri` on `RotaBaxterPreMalcev P`. -/
@[simp, grind =] theorem RotaBaxterPreMalcev.tri_ofRotaBaxter {P : A →ₗ[R] A}
    (hA : SatisfiesSagle A) (hP : IsMalcevRotaBaxterOp (0 : R) P)
    (x y : RotaBaxterPreMalcev P) :
    @PreMalcevRing.tri (RotaBaxterPreMalcev P) (PreMalcevRing.ofRotaBaxter hA hP) x y =
      RotaBaxterPreMalcev.of P ⁅P x.toMalcev, y.toMalcev⁆ := rfl

/-- Explicit formula for `PreMalcevRing.preComm` on `RotaBaxterPreMalcev P`. -/
theorem RotaBaxterPreMalcev.preComm_ofRotaBaxter {P : A →ₗ[R] A} (hA : SatisfiesSagle A)
    (hP : IsMalcevRotaBaxterOp (0 : R) P) (x y : RotaBaxterPreMalcev P) :
    @PreMalcevRing.preComm (RotaBaxterPreMalcev P) (PreMalcevRing.ofRotaBaxter hA hP) x y =
      RotaBaxterPreMalcev.of P (⁅P x.toMalcev, y.toMalcev⁆ + ⁅x.toMalcev, P y.toMalcev⁆) := by
  let _ : PreMalcevRing (RotaBaxterPreMalcev P) := PreMalcevRing.ofRotaBaxter hA hP
  rw [PreMalcevRing.preComm_def, RotaBaxterPreMalcev.tri_ofRotaBaxter,
    RotaBaxterPreMalcev.tri_ofRotaBaxter, ← RotaBaxterPreMalcev.of_sub,
    MalcevRing.lie_skew (P y.toMalcev) x.toMalcev, sub_neg_eq_add]

/-- Specialization of Madariaga's theorem when `2` is invertible in `R`. -/
@[expose, instance_reducible] def PreMalcevRing.ofRotaBaxterOfInvertibleTwo [Invertible (2 : R)]
    {P : A →ₗ[R] A} (hP : IsMalcevRotaBaxterOp (0 : R) P) :
    PreMalcevRing (RotaBaxterPreMalcev P) :=
  PreMalcevRing.ofRotaBaxter (MalcevAlgebra.satisfiesSagle_of_invertible_two R) hP

/-- Specialization of Madariaga's algebra theorem when `2` is invertible in `R`. -/
@[expose, instance_reducible] def PreMalcevAlgebra.ofRotaBaxterOfInvertibleTwo [Invertible (2 : R)]
    {P : A →ₗ[R] A} (hP : IsMalcevRotaBaxterOp (0 : R) P) :
    @PreMalcevAlgebra R (RotaBaxterPreMalcev P) _
      (PreMalcevRing.ofRotaBaxterOfInvertibleTwo hP) :=
  PreMalcevAlgebra.ofRotaBaxter (MalcevAlgebra.satisfiesSagle_of_invertible_two R) hP

/-- Specialization of Madariaga's theorem when `A` is additive-torsion-free. -/
@[expose, instance_reducible] def PreMalcevRing.ofRotaBaxterOfIsAddTorsionFree [IsAddTorsionFree A]
    {P : A →ₗ[R] A} (hP : IsMalcevRotaBaxterOp (0 : R) P) :
    PreMalcevRing (RotaBaxterPreMalcev P) :=
  PreMalcevRing.ofRotaBaxter MalcevRing.satisfiesSagle_of_isAddTorsionFree hP

/-- Specialization of Madariaga's algebra theorem when `A` is additive-torsion-free. -/
@[expose, instance_reducible]
def PreMalcevAlgebra.ofRotaBaxterOfIsAddTorsionFree [IsAddTorsionFree A]
    {P : A →ₗ[R] A} (hP : IsMalcevRotaBaxterOp (0 : R) P) :
    @PreMalcevAlgebra R (RotaBaxterPreMalcev P) _
      (PreMalcevRing.ofRotaBaxterOfIsAddTorsionFree hP) :=
  PreMalcevAlgebra.ofRotaBaxter MalcevRing.satisfiesSagle_of_isAddTorsionFree hP

end MadariagaConstructors

end Madariaga

/-! ### 2. Dual Representations and Tensor-Form Malcev Yang–Baxter Equation -/

section DualRepresentation

variable {R A V : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]
  [AddCommGroup V] [Module R V]

/-- **Dual representation of a Malcev representation**: if `ρ` is a Malcev representation of `A`
on `V`, then `dualRep ρ` is a Malcev representation of `A` on `Module.Dual R V` over any
commutative ring `R`. -/
theorem dualRep_isMalcevRep {ρ : A →ₗ[R] Module.End R V} (hρ : IsMalcevRep R ρ) :
    IsMalcevRep R (dualRep ρ) := by
  rw [isMalcevRep_iff_apply]
  intro x y z α
  ext b
  simp only [dualRep_apply, LinearMap.sub_apply, LinearMap.add_apply]
  have hyxz := hρ.apply_eq y x z b
  have hswap : ρ ⁅⁅x, y⁆, z⁆ b = -ρ ⁅⁅y, x⁆, z⁆ b := by
    rw [MalcevRing.lie_skew x y, MalcevRing.neg_lie, map_neg, LinearMap.neg_apply]
  have hzy : ρ ⁅z, y⁆ = -ρ ⁅y, z⁆ := by rw [MalcevRing.lie_skew z y, map_neg]
  have hxz : ρ ⁅x, z⁆ = -ρ ⁅z, x⁆ := by rw [MalcevRing.lie_skew x z, map_neg]
  rw [hswap, hyxz, hzy, hxz]
  simp only [map_neg, map_add, map_sub, LinearMap.neg_apply]
  ring

/-- Over a free `R`-module `V`, `dualRep ρ` is a Malcev representation if and only if `ρ` is. -/
theorem isMalcevRep_dualRep_iff_of_free [Module.Free R V] {ρ : A →ₗ[R] Module.End R V} :
    IsMalcevRep R (dualRep ρ) ↔ IsMalcevRep R ρ := by
  refine ⟨fun hdual ↦ ?_, dualRep_isMalcevRep⟩
  rw [isMalcevRep_iff_apply]
  intro x y z v
  have hb := Module.Free.chooseBasis R V
  refine hb.ext_elem fun i ↦ ?_
  have hd := congrArg (fun f : Module.Dual R V ↦ f v) (hdual.apply_eq y x z (hb.coord i))
  simp only [dualRep_apply, LinearMap.sub_apply, LinearMap.add_apply, MalcevRing.lie_skew y x,
    MalcevRing.neg_lie, map_neg, LinearMap.neg_apply, neg_neg] at hd
  simp only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply, ← Module.Basis.coord_apply]
  rw [hd, MalcevRing.lie_skew x z, MalcevRing.lie_skew z y]
  simp only [map_neg, LinearMap.neg_apply]
  ring

end DualRepresentation

section SkewSymmetryAndMaps

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A]

/-- The tensor-factor swap linear map `r ↦ σ(r)` on `A ⊗[R] A`. -/
@[expose] def malcevTensorSwap : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) :=
  (TensorProduct.comm R A A).toLinearMap

/-- Definitional unfolding of `malcevTensorSwap`. -/
theorem malcevTensorSwap_def :
    malcevTensorSwap R A = (TensorProduct.comm R A A).toLinearMap := rfl

variable {R A}

/-- Evaluation of `malcevTensorSwap` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem malcevTensorSwap_tmul (x y : A) :
    malcevTensorSwap R A (x ⊗ₜ[R] y) = y ⊗ₜ[R] x := rfl

/-- Applying `malcevTensorSwap` twice is the identity on `A ⊗[R] A`. -/
@[simp, grind =] theorem malcevTensorSwap_malcevTensorSwap (r : A ⊗[R] A) :
    malcevTensorSwap R A (malcevTensorSwap R A r) = r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- `malcevTensorSwap` is an involution on `A ⊗[R] A`. -/
theorem malcevTensorSwap_comp_self :
    (malcevTensorSwap R A).comp (malcevTensorSwap R A) = LinearMap.id := by
  ext x y; simp

/-- Predicate asserting that `r : A ⊗[R] A` is *skew-symmetric*: `σ(r) = -r`. -/
@[expose] def IsSkewSymmRMatrix (r : A ⊗[R] A) : Prop :=
  malcevTensorSwap R A r = -r

/-- Definitional unfolding of `IsSkewSymmRMatrix`. -/
theorem isSkewSymmRMatrix_def (r : A ⊗[R] A) :
    IsSkewSymmRMatrix r = (malcevTensorSwap R A r = -r) := rfl

/-- Characterization of `IsSkewSymmRMatrix` via `malcevTensorSwap R A r = -r`. -/
@[simp, grind =] theorem isSkewSymmRMatrix_iff {r : A ⊗[R] A} :
    IsSkewSymmRMatrix r ↔ malcevTensorSwap R A r = -r := Iff.rfl

/-- Equivalent sum characterization `r + σ(r) = 0` of skew-symmetry. -/
theorem isSkewSymmRMatrix_iff_add_swap_eq_zero {r : A ⊗[R] A} :
    IsSkewSymmRMatrix r ↔ r + malcevTensorSwap R A r = 0 := by
  rw [isSkewSymmRMatrix_iff, add_comm, add_eq_zero_iff_eq_neg]

/-- The zero `2`-tensor is skew-symmetric. -/
theorem isSkewSymmRMatrix_zero : IsSkewSymmRMatrix (0 : A ⊗[R] A) := by
  simp [IsSkewSymmRMatrix]

/-- Negation preserves skew-symmetry of `2`-tensors. -/
theorem IsSkewSymmRMatrix.neg {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r) :
    IsSkewSymmRMatrix (-r) := by
  rw [isSkewSymmRMatrix_iff, map_neg, hr, neg_neg]

/-- Addition preserves skew-symmetry of `2`-tensors. -/
theorem IsSkewSymmRMatrix.add {r s : A ⊗[R] A}
    (hr : IsSkewSymmRMatrix r) (hs : IsSkewSymmRMatrix s) :
    IsSkewSymmRMatrix (r + s) := by
  rw [isSkewSymmRMatrix_iff, map_add, hr, hs, neg_add]

/-- Scalar multiplication preserves skew-symmetry of `2`-tensors. -/
theorem IsSkewSymmRMatrix.smul (c : R) {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r) :
    IsSkewSymmRMatrix (c • r) := by
  rw [isSkewSymmRMatrix_iff, map_smul, hr, smul_neg]

/-- Every antisymmetrized tensor `t - σ(t)` is skew-symmetric. -/
theorem isSkewSymmRMatrix_sub_swap (t : A ⊗[R] A) :
    IsSkewSymmRMatrix (t - malcevTensorSwap R A t) := by
  rw [isSkewSymmRMatrix_iff, map_sub, malcevTensorSwap_malcevTensorSwap, neg_sub]

/-- When `2` is invertible in `R`, `r` is skew-symmetric iff `r = t - σ(t)` for some `t`. -/
theorem isSkewSymmRMatrix_iff_exists_sub_swap [Invertible (2 : R)] (r : A ⊗[R] A) :
    IsSkewSymmRMatrix r ↔ ∃ t : A ⊗[R] A, r = t - malcevTensorSwap R A t := by
  refine ⟨fun hr ↦ ⟨(⅟(2 : R)) • r, ?_⟩, ?_⟩
  · rw [map_smul, hr, smul_neg, sub_neg_eq_add, ← add_smul, invOf_two_add_invOf_two, one_smul]
  · rintro ⟨t, rfl⟩
    exact isSkewSymmRMatrix_sub_swap t

/-- Factorized scalar pairing `⟨α ⊗ β, r⟩` on `A ⊗[R] A`. -/
@[expose] def pairDualEval (α β : Module.Dual R A) : (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm β ∘ₗ α)

/-- Definitional unfolding of `pairDualEval` on pure tensors. -/
theorem pairDualEval_def (α β : Module.Dual R A) (x y : A) :
    pairDualEval α β (x ⊗ₜ[R] y) = α x * β y := by
  simp [pairDualEval]

/-- Evaluation of `pairDualEval` on a pure tensor `x ⊗ₜ y`. -/
@[simp, grind =] theorem pairDualEval_tmul (α β : Module.Dual R A) (x y : A) :
    pairDualEval α β (x ⊗ₜ[R] y) = α x * β y :=
  pairDualEval_def α β x y

/-- Pairing `α ⊗ β` with `σ(r)` equals pairing `β ⊗ α` with `r`. -/
theorem pairDualEval_malcevTensorSwap (α β : Module.Dual R A) (r : A ⊗[R] A) :
    pairDualEval α β (malcevTensorSwap R A r) = pairDualEval β α r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- Skew-symmetry of `r` implies `pairDualEval α β r = -pairDualEval β α r`. -/
theorem IsSkewSymmRMatrix.pairDualEval_swap {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r)
    (α β : Module.Dual R A) : pairDualEval α β r = -pairDualEval β α r := by
  rw [← pairDualEval_malcevTensorSwap, hr, map_neg]

/-- Factorized scalar pairing `⟨α ⊗ β ⊗ γ, Ω⟩` on `A ⊗[R] (A ⊗[R] A)`. -/
@[expose] def tripleDualEval (α β γ : Module.Dual R A) : (A ⊗[R] (A ⊗[R] A)) →ₗ[R] R :=
  TensorProduct.lift ((LinearMap.ringLmapEquivSelf R R _).symm (pairDualEval β γ) ∘ₗ α)

/-- Definitional unfolding of `tripleDualEval` on pure `3`-tensors. -/
theorem tripleDualEval_def (α β γ : Module.Dual R A) (x y z : A) :
    tripleDualEval α β γ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = α x * (β y * γ z) := by
  simp [tripleDualEval]

/-- Evaluation of `tripleDualEval` on a pure `3`-tensor `x ⊗ₜ (y ⊗ₜ z)`. -/
@[simp, grind =] theorem tripleDualEval_tmul (α β γ : Module.Dual R A) (x y z : A) :
    tripleDualEval α β γ (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = α x * (β y * γ z) :=
  tripleDualEval_def α β γ x y z

/-- Canonical `R`-linear map `(A ⊗[R] A) →ₗ[R] (Module.Dual R A →ₗ[R] A)` sending `x ⊗ₜ y` to
`β ↦ β y • x`, matching the pairing `⟨α, r(β)⟩ = ⟨α ⊗ β, r⟩`. -/
@[expose] def rToLinearMap : (A ⊗[R] A) →ₗ[R] (Module.Dual R A →ₗ[R] A) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y ↦ (LinearMap.toSpanSingleton R A x).comp (LinearMap.applyₗ y))
    (fun _ _ _ ↦ by
      ext β
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.applyₗ_apply_apply, smul_add])
    (fun _ _ _ ↦ by
      ext β
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.applyₗ_apply_apply]
      rw [smul_comm])
    (fun _ _ _ ↦ by
      ext β
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.applyₗ_apply_apply, map_add])
    (fun _ _ _ ↦ by
      ext β
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
        LinearMap.applyₗ_apply_apply, map_smul, smul_eq_mul, mul_smul])

/-- Definitional unfolding of `rToLinearMap` on a pure tensor. -/
theorem rToLinearMap_def (x y : A) (β : Module.Dual R A) :
    rToLinearMap (x ⊗ₜ[R] y) β = β y • x := by
  simp [rToLinearMap]

/-- Evaluation of `rToLinearMap` on a pure tensor `x ⊗ₜ y` and dual functional `β`. -/
@[simp, grind =] theorem rToLinearMap_tmul_apply (x y : A) (β : Module.Dual R A) :
    rToLinearMap (x ⊗ₜ[R] y) β = β y • x :=
  rToLinearMap_def x y β

/-- Fundamental pairing identity `α (rToLinearMap r β) = pairDualEval α β r`. -/
@[simp, grind =] theorem apply_rToLinearMap_eq_pairDualEval (α β : Module.Dual R A)
    (r : A ⊗[R] A) : α (rToLinearMap r β) = pairDualEval α β r := by
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [mul_comm]
  | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]

/-- For a skew-symmetric `2`-tensor `r`, `α (rToLinearMap r β) = -β (rToLinearMap r α)`. -/
theorem IsSkewSymmRMatrix.apply_rToLinearMap_swap {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r)
    (α β : Module.Dual R A) : α (rToLinearMap r β) = -β (rToLinearMap r α) := by
  rw [apply_rToLinearMap_eq_pairDualEval, apply_rToLinearMap_eq_pairDualEval, hr.pairDualEval_swap]

/-- Explicit matrix action `rToLinearMap r (b.coord j) = ∑ i, a i j • b i` for
`r = ∑ i, ∑ j, a i j • (b i ⊗ₜ b j)`. -/
theorem rToLinearMap_coord_eq_sum_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R A) (a : ι → ι → R) (j : ι) :
    rToLinearMap (∑ i : ι, ∑ k : ι, a i k • (b i ⊗ₜ[R] b k)) (b.coord j) =
      ∑ i : ι, a i j • b i := by
  classical
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, rToLinearMap_tmul_apply,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ite_smul]

end SkewSymmetryAndMaps

section MYBE

variable {R A : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]

/-- Bilinear leg bracket `(r, s) ↦ [r₁₂, s₁₃] ∈ A ⊗[R] (A ⊗[R] A)` sending
`(a ⊗ₜ b, c ⊗ₜ d)` to `⁅a, c⁆ ⊗ₜ (b ⊗ₜ d)`. -/
@[expose] def mybeBracket1213 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun c d ↦ ⁅a, c⁆ ⊗ₜ[R] (b ⊗ₜ[R] d))
      (fun _ _ _ ↦ by simp [MalcevRing.lie_add, TensorProduct.add_tmul])
      (fun _ _ _ ↦ by simp [MalcevAlgebra.lie_smul, TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ by ext; simp [MalcevRing.add_lie, TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext; simp [MalcevAlgebra.smul_lie, TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])

/-- Definitional unfolding of `mybeBracket1213` on pure tensors. -/
theorem mybeBracket1213_def (a b c d : A) :
    mybeBracket1213 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = ⁅a, c⁆ ⊗ₜ[R] (b ⊗ₜ[R] d) := rfl

/-- Evaluation of `mybeBracket1213` on pure tensors. -/
@[simp, grind =] theorem mybeBracket1213_tmul (a b c d : A) :
    mybeBracket1213 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = ⁅a, c⁆ ⊗ₜ[R] (b ⊗ₜ[R] d) := rfl

/-- Bilinear leg bracket `(r, s) ↦ [r₁₂, s₂₃] ∈ A ⊗[R] (A ⊗[R] A)` sending
`(a ⊗ₜ b, c ⊗ₜ d)` to `a ⊗ₜ (⁅b, c⁆ ⊗ₜ d)`. -/
@[expose] def mybeBracket1223 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun c d ↦ a ⊗ₜ[R] (⁅b, c⁆ ⊗ₜ[R] d))
      (fun _ _ _ ↦ by simp [MalcevRing.lie_add, TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [MalcevAlgebra.lie_smul, TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by rw [TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by ext; simp [MalcevRing.add_lie, TensorProduct.add_tmul, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext; simp [MalcevAlgebra.smul_lie, TensorProduct.smul_tmul])

/-- Definitional unfolding of `mybeBracket1223` on pure tensors. -/
theorem mybeBracket1223_def (a b c d : A) :
    mybeBracket1223 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (⁅b, c⁆ ⊗ₜ[R] d) := rfl

/-- Evaluation of `mybeBracket1223` on pure tensors. -/
@[simp, grind =] theorem mybeBracket1223_tmul (a b c d : A) :
    mybeBracket1223 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (⁅b, c⁆ ⊗ₜ[R] d) := rfl

/-- Bilinear leg bracket `(r, s) ↦ [r₁₃, s₂₃] ∈ A ⊗[R] (A ⊗[R] A)` sending
`(a ⊗ₜ b, c ⊗ₜ d)` to `a ⊗ₜ (c ⊗ₜ ⁅b, d⁆)`. -/
@[expose] def mybeBracket1323 : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] (A ⊗[R] (A ⊗[R] A)) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun a b ↦ TensorProduct.lift <| LinearMap.mk₂ R
      (fun c d ↦ a ⊗ₜ[R] (c ⊗ₜ[R] ⁅b, d⁆))
      (fun _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [TensorProduct.smul_tmul])
      (fun _ _ _ ↦ by rw [MalcevRing.lie_add, TensorProduct.tmul_add, TensorProduct.tmul_add])
      (fun _ _ _ ↦ by simp [MalcevAlgebra.lie_smul, TensorProduct.tmul_smul]))
    (fun _ _ _ ↦ by ext; simp [TensorProduct.add_tmul])
    (fun _ _ _ ↦ by ext; simp [TensorProduct.smul_tmul])
    (fun _ _ _ ↦ by ext; simp [MalcevRing.add_lie, TensorProduct.tmul_add])
    (fun _ _ _ ↦ by ext; simp [MalcevAlgebra.smul_lie, TensorProduct.tmul_smul])

/-- Definitional unfolding of `mybeBracket1323` on pure tensors. -/
theorem mybeBracket1323_def (a b c d : A) :
    mybeBracket1323 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] ⁅b, d⁆) := rfl

/-- Evaluation of `mybeBracket1323` on pure tensors. -/
@[simp, grind =] theorem mybeBracket1323_tmul (a b c d : A) :
    mybeBracket1323 (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = a ⊗ₜ[R] (c ⊗ₜ[R] ⁅b, d⁆) := rfl

/-- The Malcev Yang–Baxter $3$-tensor
`[r₁₂, r₁₃] + [r₁₂, r₂₃] + [r₁₃, r₂₃] ∈ A ⊗[R] (A ⊗[R] A)`. -/
@[expose] def malcevYBETensor (r : A ⊗[R] A) : A ⊗[R] (A ⊗[R] A) :=
  mybeBracket1213 r r + mybeBracket1223 r r + mybeBracket1323 r r

/-- Definitional unfolding of `malcevYBETensor`. -/
theorem malcevYBETensor_def (r : A ⊗[R] A) :
    malcevYBETensor r = mybeBracket1213 r r + mybeBracket1223 r r + mybeBracket1323 r r := rfl

/-- The Malcev Yang–Baxter $3$-tensor of `0` vanishes. -/
@[simp, grind =] theorem malcevYBETensor_zero : malcevYBETensor (0 : A ⊗[R] A) = 0 := by
  simp [malcevYBETensor]

/-- Quadratic homogeneity `malcevYBETensor (c • r) = (c * c) • malcevYBETensor r`. -/
theorem malcevYBETensor_smul (c : R) (r : A ⊗[R] A) :
    malcevYBETensor (c • r) = (c * c) • malcevYBETensor r := by
  simp [malcevYBETensor, smul_add, mul_smul]

/-- Negating `r` leaves `malcevYBETensor` unchanged. -/
@[simp, grind =] theorem malcevYBETensor_neg (r : A ⊗[R] A) :
    malcevYBETensor (-r) = malcevYBETensor r := by
  simp [malcevYBETensor]

/-- Explicit expansion of `malcevYBETensor` on a pure tensor `a ⊗ₜ b`. -/
theorem malcevYBETensor_tmul (a b : A) :
    malcevYBETensor (a ⊗ₜ[R] b) = a ⊗ₜ[R] (⁅b, a⁆ ⊗ₜ[R] b) := by
  simp [malcevYBETensor]

private lemma bilin_tensor_eq {M : Type*} [AddCommGroup M] [Module R M]
    (B₁ B₂ : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] M)
    (h : ∀ a b c d : A, B₁ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = B₂ (a ⊗ₜ[R] b) (c ⊗ₜ[R] d))
    (u v : A ⊗[R] A) : B₁ u v = B₂ u v := by
  have hEq : B₁ = B₂ := by ext a b c d; exact h a b c d
  rw [hEq]

/-- Functoriality of `malcevYBETensor` along a Malcev algebra homomorphism `φ : MalcevHom R A A'`.
-/
theorem map_malcevYBETensor {A' : Type*} [MalcevRing A'] [MalcevAlgebra R A']
    (φ : MalcevHom R A A') (r : A ⊗[R] A) :
    TensorProduct.map φ.toLinearMap (TensorProduct.map φ.toLinearMap φ.toLinearMap)
        (malcevYBETensor r) =
      malcevYBETensor (TensorProduct.map φ.toLinearMap φ.toLinearMap r) := by
  let Φ₂ := TensorProduct.map φ.toLinearMap φ.toLinearMap
  let Φ₃ := TensorProduct.map φ.toLinearMap Φ₂
  have h12_13 : Φ₃ (mybeBracket1213 r r) = mybeBracket1213 (Φ₂ r) (Φ₂ r) :=
    bilin_tensor_eq (LinearMap.compr₂ mybeBracket1213 Φ₃)
      ((mybeBracket1213.comp Φ₂).compl₂ Φ₂) (fun a b c d ↦ by simp [Φ₂, Φ₃]) r r
  have h12_23 : Φ₃ (mybeBracket1223 r r) = mybeBracket1223 (Φ₂ r) (Φ₂ r) :=
    bilin_tensor_eq (LinearMap.compr₂ mybeBracket1223 Φ₃)
      ((mybeBracket1223.comp Φ₂).compl₂ Φ₂) (fun a b c d ↦ by simp [Φ₂, Φ₃]) r r
  have h13_23 : Φ₃ (mybeBracket1323 r r) = mybeBracket1323 (Φ₂ r) (Φ₂ r) :=
    bilin_tensor_eq (LinearMap.compr₂ mybeBracket1323 Φ₃)
      ((mybeBracket1323.comp Φ₂).compl₂ Φ₂) (fun a b c d ↦ by simp [Φ₂, Φ₃]) r r
  simp only [malcevYBETensor, map_add, h12_13, h12_23, h13_23, Φ₂, Φ₃]

/-- Predicate asserting that `r : A ⊗[R] A` is a solution of the *Malcev Yang–Baxter equation*
(MYBE): `[r₁₂, r₁₃] + [r₁₂, r₂₃] + [r₁₃, r₂₃] = 0`. -/
@[expose] def SatisfiesMalcevYBE (r : A ⊗[R] A) : Prop :=
  malcevYBETensor r = 0

/-- Definitional unfolding of `SatisfiesMalcevYBE`. -/
theorem satisfiesMalcevYBE_def (r : A ⊗[R] A) :
    SatisfiesMalcevYBE r = (malcevYBETensor r = 0) := rfl

/-- Characterization of `SatisfiesMalcevYBE` via vanishing of `malcevYBETensor`. -/
@[simp, grind =] theorem satisfiesMalcevYBE_iff {r : A ⊗[R] A} :
    SatisfiesMalcevYBE r ↔ malcevYBETensor r = 0 := Iff.rfl

/-- The zero `2`-tensor satisfies the Malcev Yang–Baxter equation. -/
theorem satisfiesMalcevYBE_zero : SatisfiesMalcevYBE (0 : A ⊗[R] A) := by
  simp [SatisfiesMalcevYBE]

/-- Any scalar multiple of a solution of MYBE is again a solution. -/
theorem SatisfiesMalcevYBE.smul (c : R) {r : A ⊗[R] A} (hr : SatisfiesMalcevYBE r) :
    SatisfiesMalcevYBE (c • r) := by
  rw [satisfiesMalcevYBE_iff, malcevYBETensor_smul, hr, smul_zero]

/-- Negation preserves solutions of MYBE. -/
@[grind =] theorem satisfiesMalcevYBE_neg_iff {r : A ⊗[R] A} :
    SatisfiesMalcevYBE (-r) ↔ SatisfiesMalcevYBE r := by
  simp [SatisfiesMalcevYBE]

/-- Over a field, nonzero scaling preserves and reflects solutions of MYBE. -/
theorem satisfiesMalcevYBE_smul_iff {K M : Type*} [Field K] [MalcevRing M] [MalcevAlgebra K M]
    {c : K} (hc : c ≠ 0) (r : M ⊗[K] M) :
    SatisfiesMalcevYBE (c • r) ↔ SatisfiesMalcevYBE r := by
  rw [satisfiesMalcevYBE_iff, satisfiesMalcevYBE_iff, malcevYBETensor_smul, smul_eq_zero]
  simp [mul_ne_zero hc hc]

/-- Malcev algebra homomorphisms push forward solutions of MYBE. -/
theorem SatisfiesMalcevYBE.map_malcevHom {A' : Type*} [MalcevRing A'] [MalcevAlgebra R A']
    (φ : MalcevHom R A A') {r : A ⊗[R] A} (hr : SatisfiesMalcevYBE r) :
    SatisfiesMalcevYBE (TensorProduct.map φ.toLinearMap φ.toLinearMap r) := by
  rw [satisfiesMalcevYBE_iff, ← map_malcevYBETensor φ r, hr, map_zero]

end MYBE

/-! ### 3. Operator Characterization of Skew-Symmetric MYBE Solutions -/

section TheoremTwoOne

variable {R A : Type*} [CommRing R] [MalcevRing A] [MalcevAlgebra R A]

private def dualLieEval (φ : Module.Dual R A) (op₁ op₂ : (A ⊗[R] A) →ₗ[R] A) :
    (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
  LinearMap.mk₂ R (fun u v ↦ φ ⁅op₁ u, op₂ v⁆)
    (fun _ _ _ ↦ by simp [map_add, MalcevRing.add_lie])
    (fun _ _ _ ↦ by simp [map_smul, MalcevAlgebra.smul_lie])
    (fun _ _ _ ↦ by simp [map_add, MalcevRing.lie_add])
    (fun _ _ _ ↦ by simp [map_smul, MalcevAlgebra.lie_smul])

private lemma tripleDualEval_mybeBracket1213 (α β γ : Module.Dual R A) (r s : A ⊗[R] A) :
    tripleDualEval α β γ (mybeBracket1213 r s) =
      α ⁅rToLinearMap r β, rToLinearMap s γ⁆ := by
  refine bilin_tensor_eq
    ((LinearMap.llcomp R _ _ _ (tripleDualEval α β γ)).comp mybeBracket1213)
    (dualLieEval α ((LinearMap.applyₗ β).comp rToLinearMap)
      ((LinearMap.applyₗ γ).comp rToLinearMap))
    (fun a b c d ↦ ?_) r s
  simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, mybeBracket1213_tmul,
    tripleDualEval_tmul, dualLieEval, LinearMap.mk₂_apply, LinearMap.applyₗ_apply_apply,
    rToLinearMap_tmul_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul, map_smul, smul_eq_mul]
  ring

private lemma tripleDualEval_mybeBracket1223 (α β γ : Module.Dual R A) (r s : A ⊗[R] A) :
    tripleDualEval α β γ (mybeBracket1223 r s) =
      β ⁅rToLinearMap (malcevTensorSwap R A r) α, rToLinearMap s γ⁆ := by
  refine bilin_tensor_eq
    ((LinearMap.llcomp R _ _ _ (tripleDualEval α β γ)).comp mybeBracket1223)
    (dualLieEval β (((LinearMap.applyₗ α).comp rToLinearMap).comp (malcevTensorSwap R A))
      ((LinearMap.applyₗ γ).comp rToLinearMap))
    (fun a b c d ↦ ?_) r s
  simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, mybeBracket1223_tmul,
    tripleDualEval_tmul, dualLieEval, LinearMap.mk₂_apply, LinearMap.applyₗ_apply_apply,
    malcevTensorSwap_tmul, rToLinearMap_tmul_apply, MalcevAlgebra.smul_lie,
    MalcevAlgebra.lie_smul, map_smul, smul_eq_mul]
  ring

private lemma tripleDualEval_mybeBracket1323 (α β γ : Module.Dual R A) (r s : A ⊗[R] A) :
    tripleDualEval α β γ (mybeBracket1323 r s) =
      γ ⁅rToLinearMap (malcevTensorSwap R A r) α,
        rToLinearMap (malcevTensorSwap R A s) β⁆ := by
  refine bilin_tensor_eq
    ((LinearMap.llcomp R _ _ _ (tripleDualEval α β γ)).comp mybeBracket1323)
    (dualLieEval γ (((LinearMap.applyₗ α).comp rToLinearMap).comp (malcevTensorSwap R A))
      (((LinearMap.applyₗ β).comp rToLinearMap).comp (malcevTensorSwap R A)))
    (fun a b c d ↦ ?_) r s
  simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, mybeBracket1323_tmul,
    tripleDualEval_tmul, dualLieEval, LinearMap.mk₂_apply, LinearMap.applyₗ_apply_apply,
    malcevTensorSwap_tmul, rToLinearMap_tmul_apply, MalcevAlgebra.smul_lie,
    MalcevAlgebra.lie_smul, map_smul, smul_eq_mul]
  ring

/-- Exact triple-pairing formula expressing `tripleDualEval α β γ (malcevYBETensor r)` via the
coadjoint $\mathcal{O}$-operator curvature of `rToLinearMap r` when `r` is skew-symmetric. -/
theorem tripleDualEval_malcevYBETensor_eq_of_isSkewSymmRMatrix {r : A ⊗[R] A}
    (hr : IsSkewSymmRMatrix r) (α β γ : Module.Dual R A) :
    tripleDualEval α β γ (malcevYBETensor r) =
      α (⁅rToLinearMap r β, rToLinearMap r γ⁆ -
        rToLinearMap r
          (dualRep (adRep R A) (rToLinearMap r β) γ -
            dualRep (adRep R A) (rToLinearMap r γ) β)) := by
  have h1 : tripleDualEval α β γ (mybeBracket1213 r r) =
      α ⁅rToLinearMap r β, rToLinearMap r γ⁆ := tripleDualEval_mybeBracket1213 α β γ r r
  have h2 : tripleDualEval α β γ (mybeBracket1223 r r) =
      -β ⁅rToLinearMap r α, rToLinearMap r γ⁆ := by
    rw [tripleDualEval_mybeBracket1223, hr, map_neg, LinearMap.neg_apply,
      MalcevRing.neg_lie, map_neg]
  have h3 : tripleDualEval α β γ (mybeBracket1323 r r) =
      γ ⁅rToLinearMap r α, rToLinearMap r β⁆ := by
    rw [tripleDualEval_mybeBracket1323, hr, map_neg, LinearMap.neg_apply,
      LinearMap.neg_apply, MalcevRing.neg_lie, MalcevRing.lie_neg, neg_neg]
  rw [malcevYBETensor_def, map_add, map_add, h1, h2, h3]
  have hpair : α (rToLinearMap r
      (dualRep (adRep R A) (rToLinearMap r β) γ -
        dualRep (adRep R A) (rToLinearMap r γ) β)) =
      β ⁅rToLinearMap r α, rToLinearMap r γ⁆ - γ ⁅rToLinearMap r α, rToLinearMap r β⁆ := by
    rw [hr.apply_rToLinearMap_swap]
    simp only [LinearMap.sub_apply, dualRep_apply, adRep_apply,
      MalcevRing.lie_skew (rToLinearMap r β) (rToLinearMap r α),
      MalcevRing.lie_skew (rToLinearMap r γ) (rToLinearMap r α), map_neg]
    ring
  rw [map_sub, hpair]
  ring

private lemma tripleDualEval_basis_coord {ι : Type*} (b : Module.Basis ι R A) (i j k : ι)
    (t : A ⊗[R] (A ⊗[R] A)) :
    (b.tensorProduct (b.tensorProduct b)).coord (i, (j, k)) t =
      tripleDualEval (b.coord i) (b.coord j) (b.coord k) t := by
  induction t using TensorProduct.inductionOn with
  | tmul x yz =>
    induction yz using TensorProduct.inductionOn with
    | tmul y z =>
      simp only [tripleDualEval_tmul, Module.Basis.coord_apply,
        Module.Basis.tensorProduct_repr_tmul_apply]
      ring
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢
      rw [hu, hv]
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, ht₁, ht₂]

/-- **Operator characterization of skew-symmetric MYBE solutions**: when `A` is free over `R`,
a skew-symmetric `r : A ⊗[R] A` satisfies the Malcev Yang–Baxter equation if and only if
`rToLinearMap r : Module.Dual R A →ₗ[R] A` is an $\mathcal{O}$-operator associated to
`dualRep (adRep R A)`. -/
theorem satisfiesMalcevYBE_iff_oOp_dualRep [Module.Free R A] {r : A ⊗[R] A}
    (hr : IsSkewSymmRMatrix r) :
    SatisfiesMalcevYBE r ↔ IsMalcevOOp (dualRep (adRep R A)) (rToLinearMap r) := by
  rw [satisfiesMalcevYBE_iff, isMalcevOOp_iff]
  let b := Module.Free.chooseBasis R A
  let b3 := b.tensorProduct (b.tensorProduct b)
  refine ⟨fun hybe β γ ↦ ?_, fun hoop ↦ b3.ext_elem fun ⟨i, j, k⟩ ↦ ?_⟩
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff R]
    intro α
    rw [← tripleDualEval_malcevYBETensor_eq_of_isSkewSymmRMatrix hr, hybe, map_zero]
  · simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    change b3.coord (i, (j, k)) (malcevYBETensor r) = 0
    rw [tripleDualEval_basis_coord b i j k,
      tripleDualEval_malcevYBETensor_eq_of_isSkewSymmRMatrix hr, hoop (b.coord j) (b.coord k),
      sub_self, map_zero]

/-- Field specialization of `satisfiesMalcevYBE_iff_oOp_dualRep`. -/
theorem satisfiesMalcevYBE_iff_oOp_dualRep_field {K M : Type*} [Field K] [MalcevRing M]
    [MalcevAlgebra K M] {r : M ⊗[K] M} (hr : IsSkewSymmRMatrix r) :
    SatisfiesMalcevYBE r ↔ IsMalcevOOp (dualRep (adRep K M)) (rToLinearMap r) :=
  satisfiesMalcevYBE_iff_oOp_dualRep hr

/-- Counterexample demonstrating that skew-symmetry cannot be dropped from the operator
equivalence: on the non-Lie Malcev algebra `AltMalcev (TauCeti.Octonion ℚ)`, `r = e₁ ⊗ₜ e₂`
satisfies `IsMalcevOOp (dualRep (adRep ℚ _)) (rToLinearMap r)` yet is neither skew-symmetric nor a
solution of MYBE. -/
theorem exists_not_isSkewSymmRMatrix_and_oOp_dualRep :
    ∃ r : AltMalcev (TauCeti.Octonion ℚ) ⊗[ℚ] AltMalcev (TauCeti.Octonion ℚ),
      ¬ IsSkewSymmRMatrix r ∧
      IsMalcevOOp (dualRep (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ)))) (rToLinearMap r) ∧
      ¬ SatisfiesMalcevYBE r := by
  let e₁ : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨1, -1, 0, 0⟩
  let e₂ : AltMalcev (TauCeti.Octonion ℚ) := AltMalcev.of ⟨0, 0, ![1, 0, 0], 0⟩
  have hbr : ⁅e₁, e₂⁆ = (2 : ℚ) • e₂ := by
    rw [AltMalcev.lie_def]
    change AltMalcev.of (e₁.toRing * e₂.toRing - e₂.toRing * e₁.toRing) =
      AltMalcev.of ((2 : ℚ) • e₂.toRing)
    congr 1
    refine TauCeti.Octonion.ext ?_ ?_ (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [e₁, e₂]
    · simp [e₁, e₂]
    · fin_cases i <;> simp [e₁, e₂]; norm_num
    · fin_cases i <;> simp [e₁, e₂]
  let αa : Module.Dual ℚ (AltMalcev (TauCeti.Octonion ℚ)) :=
    { toFun := fun x ↦ x.toRing.a, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let αv₀ : Module.Dual ℚ (AltMalcev (TauCeti.Octonion ℚ)) :=
    { toFun := fun x ↦ x.toRing.v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have ha1 : αa e₁ = 1 := rfl
  have ha2 : αa e₂ = 0 := rfl
  have hv1 : αv₀ e₁ = 0 := rfl
  have hv2 : αv₀ e₂ = 1 := rfl
  refine ⟨e₁ ⊗ₜ[ℚ] e₂, ?_, ?_, ?_⟩
  · intro hskew
    have hv := congrArg (pairDualEval αv₀ αa) hskew
    simp only [pairDualEval_malcevTensorSwap, map_neg, pairDualEval_tmul, ha1, ha2, hv1,
      hv2] at hv
    norm_num at hv
  · rw [isMalcevOOp_iff]
    intro α β
    simp only [rToLinearMap_tmul_apply, MalcevAlgebra.smul_lie, MalcevAlgebra.lie_smul,
      MalcevRing.lie_self, smul_zero, map_sub]
    have hact : ∀ γ δ : Module.Dual ℚ (AltMalcev (TauCeti.Octonion ℚ)),
        (dualRep (adRep ℚ (AltMalcev (TauCeti.Octonion ℚ))) (γ e₂ • e₁) δ) e₂ =
          -(2 : ℚ) * (γ e₂ * δ e₂) := by
      intro γ δ
      rw [dualRep_apply, adRep_apply, MalcevAlgebra.smul_lie, hbr, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hact, hact]
    exact (sub_eq_zero.mpr (congrArg (· • e₁) (by ring))).symm
  · intro hybe
    have hv := congrArg (tripleDualEval αa αv₀ αv₀) hybe
    have h21 : ⁅e₂, e₁⁆ = -((2 : ℚ) • e₂) := by
      rw [MalcevRing.lie_skew, hbr]
    simp only [malcevYBETensor_tmul, h21, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_neg, map_smul, tripleDualEval_tmul, map_zero, ha1, hv2] at hv
    norm_num at hv

/-- Equivariance of the linear map induced by a symmetric invariant bilinear form:
`dualRep (adRep R A) x (B y) = B (adRep R A x y)`. -/
theorem dualRep_adRep_bilinForm_eq {B : LinearMap.BilinForm R A} (hsym : B.IsSymm)
    (hinv : IsInvariantBilinForm B) (x y : A) :
    dualRep (adRep R A) x (B y) = B (adRep R A x y) := by
  ext z
  simp only [dualRep_apply, adRep_apply]
  calc
    -B y ⁅x, z⁆ = B y (-⁅x, z⁆) := (map_neg _ _).symm
    _ = B y ⁅z, x⁆ := by rw [MalcevRing.lie_skew x z, neg_neg]
    _ = B ⁅z, x⁆ y := hsym.eq y ⁅z, x⁆
    _ = B z ⁅x, y⁆ := (isInvariantBilinForm_iff.mp hinv) z x y
    _ = B ⁅x, y⁆ z := hsym.eq z ⁅x, y⁆

/-- **Corollary (forward direction)**: for a symmetric invariant bilinear form `B` and a
skew-symmetric MYBE solution `r` (when `A` is `R`-free), `rToLinearMap r ∘ₗ B` is a weight-0
Rota–Baxter operator on `A`. -/
theorem isMalcevRotaBaxterOp_zero_comp_bilinForm [Module.Free R A] {B : LinearMap.BilinForm R A}
    (hsym : B.IsSymm) (hinv : IsInvariantBilinForm B) {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r)
    (hybe : SatisfiesMalcevYBE r) :
    IsMalcevRotaBaxterOp (0 : R) (rToLinearMap r ∘ₗ B) := by
  have hoop := (satisfiesMalcevYBE_iff_oOp_dualRep hr).mp hybe
  rw [isMalcevRotaBaxterOp_zero_iff]
  intro x y
  simp only [LinearMap.comp_apply]
  have heq := hoop (B x) (B y)
  rw [dualRep_adRep_bilinForm_eq hsym hinv, dualRep_adRep_bilinForm_eq hsym hinv,
    adRep_apply, adRep_apply, ← map_sub] at heq
  rw [heq, MalcevRing.lie_skew (rToLinearMap r (B y)) x, sub_neg_eq_add]

/-- **Corollary (surjective form)**: when `B : A →ₗ[R] Module.Dual R A` is symmetric, invariant,
and surjective (over free `A`), a skew-symmetric `r : A ⊗[R] A` solves MYBE if and only if
`rToLinearMap r ∘ₗ B` is a weight-0 Rota–Baxter operator. -/
theorem satisfiesMalcevYBE_iff_isMalcevRotaBaxterOp_of_surjective_bilinForm
    [Module.Free R A] {B : LinearMap.BilinForm R A}
    (hsym : B.IsSymm) (hinv : IsInvariantBilinForm B)
    (hsurj : Function.Surjective (B : A → Module.Dual R A))
    {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r) :
    SatisfiesMalcevYBE r ↔ IsMalcevRotaBaxterOp (0 : R) (rToLinearMap r ∘ₗ B) := by
  refine ⟨fun hybe ↦ isMalcevRotaBaxterOp_zero_comp_bilinForm hsym hinv hr hybe, fun hrb ↦ ?_⟩
  rw [satisfiesMalcevYBE_iff_oOp_dualRep hr, isMalcevOOp_iff]
  intro α β
  obtain ⟨x, rfl⟩ := hsurj α
  obtain ⟨y, rfl⟩ := hsurj β
  rw [dualRep_adRep_bilinForm_eq hsym hinv, dualRep_adRep_bilinForm_eq hsym hinv,
    adRep_apply, adRep_apply, ← map_sub, MalcevRing.lie_skew (rToLinearMap r (B y)) x,
    sub_neg_eq_add]
  exact (isMalcevRotaBaxterOp_zero_iff.mp hrb) x y

/-- **Corollary (nondegenerate finite-dimensional field form)**: over a field `K` with a
nondegenerate symmetric invariant bilinear form `B` on a finite-dimensional Malcev algebra `M`, a
skew-symmetric `r : M ⊗[K] M` solves MYBE if and only if `rToLinearMap r ∘ₗ B` is a weight-0
Rota–Baxter operator. -/
theorem satisfiesMalcevYBE_iff_isMalcevRotaBaxterOp_of_bilinForm {K M : Type*} [Field K]
    [MalcevRing M] [MalcevAlgebra K M] [FiniteDimensional K M] {B : LinearMap.BilinForm K M}
    (hsym : B.IsSymm) (hinv : IsInvariantBilinForm B) (hnd : B.Nondegenerate)
    {r : M ⊗[K] M} (hr : IsSkewSymmRMatrix r) :
    SatisfiesMalcevYBE r ↔ IsMalcevRotaBaxterOp (0 : K) (rToLinearMap r ∘ₗ B) := by
  have hsurj : Function.Surjective (B : M → Module.Dual K M) := by
    intro α
    refine ⟨(B.toDual hnd).symm α, ?_⟩
    exact LinearEquiv.apply_symm_apply (B.toDual hnd) α
  exact satisfiesMalcevYBE_iff_isMalcevRotaBaxterOp_of_surjective_bilinForm hsym hinv hsurj hr

/-- A weight-0 Rota–Baxter operator on `A` is equivalently an $\mathcal{O}$-operator associated to
the adjoint representation `adRep R A`. -/
theorem isMalcevRotaBaxterOp_zero_iff_isMalcevOOp (P : A →ₗ[R] A) :
    IsMalcevRotaBaxterOp (0 : R) P ↔ IsMalcevOOp (adRep R A) P := by
  rw [isMalcevRotaBaxterOp_zero_iff, isMalcevOOp_iff]
  exact forall₂_congr fun x y ↦ by
    rw [adRep_apply, adRep_apply, MalcevRing.lie_skew (P y) x, sub_neg_eq_add]

/-- A skew-symmetric `r : A ⊗[R] A` is an $\mathcal{O}$-operator associated to
`dualRep (adRep R A)` if and only if it solves MYBE. -/
theorem isMalcevOOp_dualRep_iff_of_isSkewSymmRMatrix [Module.Free R A]
    {r : A ⊗[R] A} (hr : IsSkewSymmRMatrix r) :
    IsMalcevOOp (dualRep (adRep R A)) (rToLinearMap r) ↔ SatisfiesMalcevYBE r :=
  (satisfiesMalcevYBE_iff_oOp_dualRep hr).symm

end TheoremTwoOne

end Papers.arxiv_2206_03629
