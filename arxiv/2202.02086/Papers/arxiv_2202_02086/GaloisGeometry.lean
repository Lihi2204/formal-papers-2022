module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Iliya Bouyukliev and Stefka Bouyuklieva, "About Code Equivalence -- a Geometric Approach",
arXiv:2202.02086 (v1), https://arxiv.org/abs/2202.02086. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.InformationTheory.Coding.ProjectiveMultiset
public import PaperLib.LinearAlgebra.Projectivization.Collineation.FundamentalTheorem
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Rigidity
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Galois Geometries, Collineations, and Projective Equivalence

Formalizes the projective-geometric framework of Galois geometries $\mathrm{PG}(n, F)$ over
division rings and fields: coordinate vectors and projective independence, $m$-dimensional
subspaces and hyperplanes $\pi(u)$, collineations as subspace-lattice automorphisms, the
Fundamental Theorem of Galois Geometry (coordinate-free and matrix-semilinear forms), the groups
$\mathrm{PGL}_{n+1}(F)$ and $\mathrm{P\Gamma L}_{n+1}(F)$ acting faithfully on points, subspaces,
and point multisets, projective equivalence, and witnesses on $\mathrm{PG}(2, \mathbb{F}_3)$.

## Main declarations

* Projective spaces & coordinates: `PG`, `pgEquivOfFinrankEq`, `pgEquivOfBasis`, `mk_units_smul`,
  `independent_iff_linearIndependent`.
* Subspace dimensions & hyperplanes: `IsProjSubspaceDim`, `IsProjLine`, `IsProjPlane`,
  `IsProjSolid`, `IsProjHyperplane`, `IsProjCodim`, `exists_subspace_isProjSubspaceDim_iff`,
  `projHyperplane`, `exists_projHyperplane_eq`.
* Collineations & Fundamental Theorem: `isCollineation_iff_orderIso`,
  `fundamentalTheoremOfGaloisGeometry`, `semilinearMatrixEquiv`,
  `fundamentalTheoremOfGaloisGeometry_matrix`.
* Groups $\mathrm{PGL}_k(F)$ and $\mathrm{P\Gamma L}_k(F)$:
  `center_gl_eq_range_scalar`, `pglAutMulDistribAction`, `PGammaL`, `instMulActionPGammaL`,
  `isCollineation_pGammaL_smul`, `faithfulSMul_pGammaL`, `pGammaLMulEquivCollineation`,
  `instMulActionPGammaLSubspace`, `instMulActionPGammaLPointMultiset`.
* Projective equivalence & witness: `AreProjectivelyEquivalentSets`,
  `AreProjectivelyEquivalentPoints`, `AreProjectivelyEquivalentMultisets`, `zmodThreeHyperplane`,
  `zmodThreeShearPGammaL`, `zmodThreeShearPGammaL_witness`.

## Source correspondence

Formalizes Section 2.2 ("Galois geometries", lines 170–248) of
`main.tex` (`arXiv:2202.02086v1`, ):

* Definition 2 (lines 174–191): `PG`, `pgEquivOfFinrankEq`, `pgEquivOfBasis`, `mk_units_smul`,
  `mk_smul_of_ne_zero`, `mk_eq_mk_iff_units_smul`, `independent_iff_linearIndependent`.
* Definition 3 and hyperplanes $\pi(u)$ (lines 193–211): `IsProjSubspaceDim`, `IsProjLine`,
  `IsProjPlane`, `IsProjSolid`, `IsProjHyperplane`, `IsProjCodim`,
  `exists_subspace_isProjSubspaceDim_iff`, `projHyperplane`, `mem_projHyperplane_iff`,
  `mk_mem_projHyperplane_iff`, `isProjHyperplane_projHyperplane`,
  `isProjSubspaceDim_projHyperplane`, `exists_projHyperplane_eq`.
* Definition 4 (lines 212–215): `isCollineation_iff_orderIso`.
* Theorem 1 (lines 219–236): `fundamentalTheoremOfGaloisGeometry`, `semilinearMatrixEquiv`,
  `fundamentalTheoremOfGaloisGeometry_matrix`.
* Groups $\mathrm{PGL}_{n+1}(F)$ and $\mathrm{P\Gamma L}_{n+1}(F)$ (lines 238–241):
  `center_gl_eq_range_scalar`, `pglAutMulDistribAction`, `pglAutMulAut`, `PGammaL`,
  `instMulActionPGammaL`, `pGammaL_mk_smul`, `isCollineation_pGammaL_smul`,
  `faithfulSMul_pGammaL`, `pGammaLMulEquivCollineation`, `instMulActionPGammaLSubspace`,
  `instMulActionPGammaLPointMultiset`.
* Definition 5 (lines 243–247): `AreProjectivelyEquivalentSets`,
  `AreProjectivelyEquivalentPoints`, `AreProjectivelyEquivalentMultisets`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_02086

open Projectivization
open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

/-! ### 1. Projective spaces PG(n, F), coordinate vectors, and point independence -/

section ProjectiveSpaceBasic

/-- The `n`-dimensional projective space `PG(n, F)` over a division ring `F`, realized as the
projectivization of `Fin (n + 1) → F`. -/
abbrev PG (F : Type*) [DivisionRing F] (n : ℕ) := Projectivization F (Fin (n + 1) → F)

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Any `(n + 1)`-dimensional `F`-vector space `V` has projectivization `ℙ F V` equivalent to
`PG F n`. -/
noncomputable def pgEquivOfFinrankEq {n : ℕ} (hdim : Module.finrank F V = n + 1) : ℙ F V ≃ PG F n :=
  have : Module.Finite F V := Module.finite_of_finrank_eq_succ hdim
  mapEquiv (Module.finBasisOfFinrankEq F V hdim).equivFun

theorem pgEquivOfFinrankEq_def {n : ℕ} (hdim : Module.finrank F V = n + 1) :
    pgEquivOfFinrankEq hdim =
      (have : Module.Finite F V := Module.finite_of_finrank_eq_succ hdim
      mapEquiv (Module.finBasisOfFinrankEq F V hdim).equivFun) := rfl

/-- `pgEquivOfFinrankEq hdim` is a projective collineation. -/
theorem isCollineation_pgEquivOfFinrankEq {n : ℕ} (hdim : Module.finrank F V = n + 1) :
    IsCollineation (pgEquivOfFinrankEq hdim) := IsCollineation.mapEquiv _

/-- Coordinate equivalence `ℙ F V ≃ PG F n` induced by a basis `b : Module.Basis (Fin (n + 1)) F V`,
sending `[X]` to `[(b.repr X 0, ..., b.repr X n)]`. -/
noncomputable def pgEquivOfBasis {n : ℕ} (b : Module.Basis (Fin (n + 1)) F V) : ℙ F V ≃ PG F n :=
  mapEquiv b.equivFun

theorem pgEquivOfBasis_def {n : ℕ} (b : Module.Basis (Fin (n + 1)) F V) :
    pgEquivOfBasis b = mapEquiv b.equivFun := rfl

@[simp, grind =] theorem pgEquivOfBasis_apply {n : ℕ} (b : Module.Basis (Fin (n + 1)) F V)
    (p : ℙ F V) : pgEquivOfBasis b p = mapEquiv b.equivFun p := rfl

theorem pgEquivOfBasis_mk {n : ℕ} (b : Module.Basis (Fin (n + 1)) F V) {v : V}
    (hv : v ≠ 0) :
    pgEquivOfBasis b (mk F v hv) =
      mk F (b.equivFun v) (map_zero b.equivFun ▸ b.equivFun.injective.ne hv) := rfl

/-- `pgEquivOfBasis b` is a projective collineation. -/
theorem isCollineation_pgEquivOfBasis {n : ℕ} (b : Module.Basis (Fin (n + 1)) F V) :
    IsCollineation (pgEquivOfBasis b) := IsCollineation.mapEquiv b.equivFun

/-- Scaling a nonzero vector `v` by a unit `α : Fˣ` represents the same projective point
`[α • v] = [v]`. -/
theorem mk_units_smul (α : Fˣ) (v : V) (hv : v ≠ 0)
    (hαv : (α : F) • v ≠ 0 := smul_ne_zero α.ne_zero hv) :
    mk F ((α : F) • v) hαv = mk F v hv :=
  (mk_eq_mk_iff F ((α : F) • v) v hαv hv).mpr ⟨α, rfl⟩

/-- Scaling a nonzero vector `v` by a nonzero scalar `α : F` represents the same projective point
`[α • v] = [v]`. -/
theorem mk_smul_of_ne_zero {α : F} (hα : α ≠ 0) (v : V) (hv : v ≠ 0)
    (hαv : α • v ≠ 0 := smul_ne_zero hα hv) :
    mk F (α • v) hαv = mk F v hv :=
  (mk_eq_mk_iff' F (α • v) v hαv hv).mpr ⟨α, rfl⟩

/-- Two nonzero vectors represent the same projective point if and only if one is a unit scalar
multiple of the other. -/
theorem mk_eq_mk_iff_units_smul {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk F v hv = mk F w hw ↔ ∃ α : Fˣ, (α : F) • w = v := mk_eq_mk_iff F v w hv hw

/-- A family of projective points `[v_i]` is projectively independent if and only if the
representing vectors `v_i` are linearly independent over `F`. -/
theorem independent_iff_linearIndependent {ι : Type*} {v : ι → V} (hv : ∀ i, v i ≠ 0) :
    Projectivization.Independent (fun i ↦ mk F (v i) (hv i)) ↔ LinearIndependent F v := by
  refine ⟨fun h ↦ ?_, fun h ↦ Independent.mk v hv h⟩
  rw [independent_iff] at h
  choose a ha using fun i ↦ exists_smul_eq_mk_rep F (v i) (hv i)
  have heq :
      v = fun i ↦ (a⁻¹ i : Fˣ) • (Projectivization.rep ∘ fun j ↦ mk F (v j) (hv j)) i := by
    ext i; simp only [Function.comp_apply, Pi.inv_apply, ← ha i, inv_smul_smul]
  rw [heq]; exact h.units_smul a⁻¹

end ProjectiveSpaceBasic

/-! ### 2. Projective subspace dimensions and hyperplanes π(u) -/

section SubspaceDimension

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- A projective subspace `S : Projectivization.Subspace F V` is an `m`-dimensional projective
subspace (`m`-space) if its underlying `F`-submodule `S.submodule` has vector-space dimension
`m + 1`. -/
def IsProjSubspaceDim (m : ℕ) (S : Projectivization.Subspace F V) : Prop :=
  Module.finrank F S.submodule = m + 1

theorem isProjSubspaceDim_def (m : ℕ) (S : Projectivization.Subspace F V) :
    IsProjSubspaceDim m S = (Module.finrank F S.submodule = m + 1) := rfl

@[simp, grind =] theorem isProjSubspaceDim_iff (m : ℕ) (S : Projectivization.Subspace F V) :
    IsProjSubspaceDim m S ↔ Module.finrank F S.submodule = m + 1 := Iff.rfl

/-- A projective line is a `1`-dimensional projective subspace. -/
def IsProjLine (S : Projectivization.Subspace F V) : Prop := IsProjSubspaceDim 1 S

theorem isProjLine_def (S : Projectivization.Subspace F V) :
    IsProjLine S = IsProjSubspaceDim 1 S := rfl
@[simp, grind =] theorem isProjLine_iff (S : Projectivization.Subspace F V) :
    IsProjLine S ↔ IsProjSubspaceDim 1 S := Iff.rfl

/-- A projective plane is a `2`-dimensional projective subspace. -/
def IsProjPlane (S : Projectivization.Subspace F V) : Prop := IsProjSubspaceDim 2 S
theorem isProjPlane_def (S : Projectivization.Subspace F V) :
    IsProjPlane S = IsProjSubspaceDim 2 S := rfl
@[simp, grind =] theorem isProjPlane_iff (S : Projectivization.Subspace F V) :
    IsProjPlane S ↔ IsProjSubspaceDim 2 S := Iff.rfl

/-- A projective solid is a `3`-dimensional projective subspace. -/
def IsProjSolid (S : Projectivization.Subspace F V) : Prop := IsProjSubspaceDim 3 S
theorem isProjSolid_def (S : Projectivization.Subspace F V) :
    IsProjSolid S = IsProjSubspaceDim 3 S := rfl
@[simp, grind =] theorem isProjSolid_iff (S : Projectivization.Subspace F V) :
    IsProjSolid S ↔ IsProjSubspaceDim 3 S := Iff.rfl

/-- A projective hyperplane is a projective subspace whose underlying `F`-submodule has
codimension `1` in `V`. -/
def IsProjHyperplane (S : Projectivization.Subspace F V) : Prop :=
  Module.finrank F S.submodule + 1 = Module.finrank F V
theorem isProjHyperplane_def (S : Projectivization.Subspace F V) :
    IsProjHyperplane S = (Module.finrank F S.submodule + 1 = Module.finrank F V) := rfl
@[simp, grind =] theorem isProjHyperplane_iff (S : Projectivization.Subspace F V) :
    IsProjHyperplane S ↔ Module.finrank F S.submodule + 1 = Module.finrank F V := Iff.rfl

/-- A projective subspace of codimension `r` has underlying `F`-submodule of codimension `r` in
`V`. -/
def IsProjCodim (r : ℕ) (S : Projectivization.Subspace F V) : Prop :=
  Module.finrank F S.submodule + r = Module.finrank F V
theorem isProjCodim_def (r : ℕ) (S : Projectivization.Subspace F V) :
    IsProjCodim r S = (Module.finrank F S.submodule + r = Module.finrank F V) := rfl
@[simp, grind =] theorem isProjCodim_iff (r : ℕ) (S : Projectivization.Subspace F V) :
    IsProjCodim r S ↔ Module.finrank F S.submodule + r = Module.finrank F V := Iff.rfl

/-- A projective hyperplane is a subspace of codimension `1`. -/
theorem isProjHyperplane_iff_isProjCodim (S : Projectivization.Subspace F V) :
    IsProjHyperplane S ↔ IsProjCodim 1 S := Iff.rfl

/-- In an `(n + 1)`-dimensional vector space with `1 ≤ n`, a hyperplane is an `(n - 1)`-space. -/
theorem isProjHyperplane_iff_isProjSubspaceDim {n : ℕ} (hn : 1 ≤ n)
    (hdim : Module.finrank F V = n + 1) (S : Projectivization.Subspace F V) :
    IsProjHyperplane S ↔ IsProjSubspaceDim (n - 1) S := by
  rw [isProjHyperplane_iff, isProjSubspaceDim_iff, hdim]; omega

/-- In an `(n + 1)`-dimensional vector space with `r ≤ n`, a subspace of codimension `r` is an
`(n - r)`-space. -/
theorem isProjCodim_iff_isProjSubspaceDim {n r : ℕ} (hr : r ≤ n)
    (hdim : Module.finrank F V = n + 1) (S : Projectivization.Subspace F V) :
    IsProjCodim r S ↔ IsProjSubspaceDim (n - r) S := by
  rw [isProjCodim_iff, isProjSubspaceDim_iff, hdim]; omega

/-- A set of points `P : Set (ℙ F V)` is an `m`-dimensional projective subspace if and only if
the union of all representing vectors of points in `P` together with `0` forms an
`(m + 1)`-dimensional linear subspace of `V`. -/
theorem exists_subspace_isProjSubspaceDim_iff (m : ℕ) (P : Set (ℙ F V)) :
    (∃ S : Projectivization.Subspace F V, (S : Set (ℙ F V)) = P ∧ IsProjSubspaceDim m S) ↔
      ∃ W : Submodule F V,
        (W : Set V) = {0} ∪ {v : V | ∃ hv : v ≠ 0, mk F v hv ∈ P} ∧
          Module.finrank F W = m + 1 := by
  constructor
  · rintro ⟨S, rfl, hdim⟩
    refine ⟨S.submodule, ?_, hdim⟩
    ext v
    by_cases hv : v = 0
    · subst hv; simp
    · simp only [SetLike.mem_coe, Projectivization.Subspace.mem_submodule_iff S hv, Set.mem_union,
        Set.mem_singleton_iff, hv, false_or, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨hv, h⟩, fun ⟨_, h⟩ ↦ h⟩
  · rintro ⟨W, hW, hdim⟩
    refine ⟨W.projectivization, ?_, ?_⟩
    · ext p; induction p using ind with | h v hv =>
      change v ∈ W ↔ mk F v hv ∈ P
      rw [← SetLike.mem_coe, hW]
      simp only [Set.mem_union, Set.mem_singleton_iff, hv, false_or, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hv, h⟩⟩
    · rw [isProjSubspaceDim_iff, Projectivization.Subspace.submodule.apply_symm_apply]; exact hdim

end SubspaceDimension

section Hyperplanes

/-- The hyperplane `π(u)` in `PG(n, F)` cut out by `u ⬝ᵥ x = 0` for a nonzero vector
`u : Fin (n + 1) → F`. -/
def projHyperplane {F : Type*} [Field F] {n : ℕ} (u : Fin (n + 1) → F) (hu : u ≠ 0) :
    Projectivization.Subspace F (Fin (n + 1) → F) :=
  (⟨TauCeti.orthHyperplane u, TauCeti.finrank_orthHyperplane_add_one hu⟩ :
    { H : Submodule F (Fin (n + 1) → F) // Module.finrank F H + 1 = n + 1 }).1.projectivization

theorem projHyperplane_def {F : Type*} [Field F] {n : ℕ} (u : Fin (n + 1) → F) (hu : u ≠ 0) :
    projHyperplane u hu = (TauCeti.orthHyperplane u).projectivization := rfl

@[grind =] theorem mem_projHyperplane_iff {F : Type*} [Field F] {n : ℕ}
    (u : Fin (n + 1) → F) (hu : u ≠ 0) (p : PG F n) :
    p ∈ projHyperplane u hu ↔ u ⬝ᵥ p.rep = 0 := by
  rw [projHyperplane_def, Submodule.mem_projectivization_iff_submodule_le,
    ← TauCeti.rep_mem_iff_submodule_le, TauCeti.mem_orthHyperplane]

@[simp, grind =] theorem mk_mem_projHyperplane_iff {F : Type*} [Field F] {n : ℕ}
    (u : Fin (n + 1) → F) (hu : u ≠ 0) {x : Fin (n + 1) → F} (hx : x ≠ 0) :
    mk F x hx ∈ projHyperplane u hu ↔ u ⬝ᵥ x = 0 := by
  rw [projHyperplane_def, Submodule.mk_mem_projectivization_iff, TauCeti.mem_orthHyperplane]

/-- For every nonzero `u : Fin (n + 1) → F`, `projHyperplane u hu` is a projective hyperplane. -/
theorem isProjHyperplane_projHyperplane {F : Type*} [Field F] {n : ℕ}
    (u : Fin (n + 1) → F) (hu : u ≠ 0) : IsProjHyperplane (projHyperplane u hu) := by
  rw [isProjHyperplane_iff, projHyperplane_def,
    Projectivization.Subspace.submodule.apply_symm_apply, Module.finrank_fin_fun]
  exact TauCeti.finrank_orthHyperplane_add_one hu

/-- For `1 ≤ n` and nonzero `u : Fin (n + 1) → F`, `projHyperplane u hu` is an
`(n - 1)`-dimensional projective subspace. -/
theorem isProjSubspaceDim_projHyperplane {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (u : Fin (n + 1) → F) (hu : u ≠ 0) : IsProjSubspaceDim (n - 1) (projHyperplane u hu) := by
  have h := isProjHyperplane_projHyperplane u hu
  rw [isProjHyperplane_iff, Module.finrank_fin_fun] at h
  rw [isProjSubspaceDim_iff]; omega

/-- Every hyperplane of `PG(n, F)` is equal to `projHyperplane u hu` for some nonzero
`u : Fin (n + 1) → F`. -/
theorem exists_projHyperplane_eq {F : Type*} [Field F] {n : ℕ}
    {H : Projectivization.Subspace F (Fin (n + 1) → F)} (hH : IsProjHyperplane H) :
    ∃ (u : Fin (n + 1) → F) (hu : u ≠ 0), H = projHyperplane u hu := by
  rw [isProjHyperplane_iff, Module.finrank_fin_fun] at hH
  obtain ⟨u, hu, horth⟩ := TauCeti.exists_orthHyperplane_eq hH
  exact ⟨u, hu, by
    rw [projHyperplane_def, horth, Projectivization.Subspace.submodule.symm_apply_apply]⟩

end Hyperplanes

/-! ### 3. Collineations and the Fundamental Theorem of Galois Geometry -/

section CollineationsAndFTPG

/-- A bijection `α : ℙ F V ≃ ℙ F V` is a collineation if and only if there exists an order
isomorphism `Φ : Projectivization.Subspace F V ≃o Projectivization.Subspace F V` preserving and
reflecting point-subspace incidence. -/
theorem isCollineation_iff_orderIso {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    (α : ℙ F V ≃ ℙ F V) :
    IsCollineation α ↔
      ∃ Φ : Projectivization.Subspace F V ≃o Projectivization.Subspace F V,
        ∀ p S, p ∈ S ↔ α p ∈ Φ S := by
  constructor
  · intro hα; exact ⟨hα.subspaceOrderIso, fun p S ↦ (hα.apply_mem_subspaceOrderIso_iff S).symm⟩
  · rintro ⟨Φ, hΦ⟩ p q r
    have hjoin : Φ (joinLine p q) = joinLine (α p) (α q) := by
      refine le_antisymm ?_ (joinLine_le_iff.mpr
        ⟨(hΦ p _).mp (mem_joinLine_left p q), (hΦ q _).mp (mem_joinLine_right p q)⟩)
      rw [← Φ.le_symm_apply, joinLine_le_iff]
      refine ⟨(hΦ p _).mpr ?_, (hΦ q _).mpr ?_⟩
      · simpa only [Φ.apply_symm_apply] using mem_joinLine_left (α p) (α q)
      · simpa only [Φ.apply_symm_apply] using mem_joinLine_right (α p) (α q)
    rw [hΦ r (joinLine p q), hjoin]

/-- Coordinate-free Fundamental Theorem of Galois Geometry: when `3 ≤ Module.rank F V`, every
collineation `α : ℙ F V ≃ ℙ F V` is induced by a `ρ`-semilinear equivalence `f : V ≃ₛₗ[ρ] V`
for some field automorphism `ρ : F ≃+* F`. -/
theorem fundamentalTheoremOfGaloisGeometry {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (hV : 3 ≤ Module.rank F V) {α : ℙ F V ≃ ℙ F V} (hα : IsCollineation α) :
    ∃ (ρ : F ≃+* F) (f : V ≃ₛₗ[ρ.toRingHom] V), α = semilinearMapEquiv f :=
  hα.exists_semilinearEquiv hV

/-- Pointwise coordinate-free Fundamental Theorem of Galois Geometry. -/
theorem fundamentalTheoremOfGaloisGeometry_apply {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (hV : 3 ≤ Module.rank F V) {α : ℙ F V ≃ ℙ F V} (hα : IsCollineation α) :
    ∃ (ρ : F ≃+* F) (f : V ≃ₛₗ[ρ.toRingHom] V), ∀ p : ℙ F V, α p = semilinearMapEquiv f p :=
  hα.exists_semilinearEquiv_apply hV

/-- Coordinatewise `ρ`-semilinear equivalence `x ↦ ρ ∘ x` on `Fin k → F` induced by a field
automorphism `ρ : F ≃+* F`. -/
def fieldAutPiEquiv (F : Type*) [Field F] (k : ℕ) (ρ : F ≃+* F) :
    (Fin k → F) ≃ₛₗ[ρ.toRingHom] (Fin k → F) where
  toFun x := ρ ∘ x
  invFun y := ρ.symm ∘ y
  left_inv x := by ext i; simp
  right_inv y := by ext i; simp
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

/-- Semilinear equivalence on `Fin k → F` induced by an invertible matrix `A : GL_k(F)` and a
field automorphism `ρ : F ≃+* F`, mapping `x` to `A *ᵥ (ρ ∘ x)`. -/
def semilinearMatrixLinearEquiv {F : Type*} [Field F] {k : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) :
    (Fin k → F) ≃ₛₗ[ρ.toRingHom] (Fin k → F) where
  toFun x := A.1 *ᵥ (ρ ∘ x)
  invFun y := ρ.symm ∘ (A⁻¹.1 *ᵥ y)
  left_inv x := by
    change ρ.symm ∘ (A⁻¹.1 *ᵥ (A.1 *ᵥ (ρ ∘ x))) = x
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    ext i; simp
  right_inv y := by
    change A.1 *ᵥ (ρ ∘ (ρ.symm ∘ (A⁻¹.1 *ᵥ y))) = y
    have hcomp : ρ ∘ (ρ.symm ∘ (A⁻¹.1 *ᵥ y)) = A⁻¹.1 *ᵥ y := by ext j; simp
    rw [hcomp, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mulVec]
  map_add' x y := by
    have hcomp : ρ ∘ (x + y) = (ρ ∘ x) + (ρ ∘ y) := by ext i; simp
    rw [hcomp, Matrix.mulVec_add]
  map_smul' c x := by
    have hcomp : ρ ∘ (c • x) = ρ c • (ρ ∘ x) := by ext i; simp
    rw [hcomp, Matrix.mulVec_smul, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]

/-- Applying `A *ᵥ (ρ ∘ x)` to a nonzero vector `x` yields a nonzero vector. -/
theorem mulVec_comp_ringEquiv_ne_zero {F : Type*} [Field F] {k : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) :
    A.1 *ᵥ (ρ ∘ x) ≠ 0 := by
  intro h; apply hx; apply (semilinearMatrixLinearEquiv A ρ).injective; rw [map_zero]; exact h

/-- Projective bijection on `ℙ F (Fin k → F)` induced by `(A, ρ) : GL_k(F) × Aut(F)`, sending
`[x]` to `[A *ᵥ (ρ ∘ x)]`. -/
def semilinearMatrixEquiv {F : Type*} [Field F] {k : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) :
    ℙ F (Fin k → F) ≃ ℙ F (Fin k → F) :=
  semilinearMapEquiv (semilinearMatrixLinearEquiv A ρ)

theorem semilinearMatrixEquiv_def {F : Type*} [Field F] {k : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) :
    semilinearMatrixEquiv A ρ = semilinearMapEquiv (semilinearMatrixLinearEquiv A ρ) := rfl

@[simp, grind =] theorem semilinearMatrixEquiv_mk {F : Type*} [Field F] {k : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) :
    semilinearMatrixEquiv A ρ (mk F x hx) =
      mk F (A.1 *ᵥ (ρ ∘ x)) (mulVec_comp_ringEquiv_ne_zero A ρ hx) := rfl

/-- Every pair `(A, ρ) : GL_k(F) × Aut(F)` induces a collineation of `ℙ F (Fin k → F)`. -/
theorem isCollineation_semilinearMatrixEquiv {F : Type*} [Field F] {k : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) :
    IsCollineation (semilinearMatrixEquiv A ρ) :=
  IsCollineation.semilinearMapEquiv (semilinearMatrixLinearEquiv A ρ)

private lemma exists_matrix_aut_of_semilinearEquiv {F : Type*} [Field F] {k : ℕ}
    (ρ : F ≃+* F) (f : (Fin k → F) ≃ₛₗ[ρ.toRingHom] (Fin k → F)) :
    ∃ A : Matrix.GeneralLinearGroup (Fin k) F,
      semilinearMapEquiv f = semilinearMatrixEquiv A ρ := by
  let g : (Fin k → F) ≃ₗ[F] (Fin k → F) := (fieldAutPiEquiv F k ρ.symm).trans f
  let A : Matrix.GeneralLinearGroup (Fin k) F :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv g)
  refine ⟨A, Equiv.ext fun p ↦ ?_⟩
  induction p using ind with | h x hx =>
  rw [semilinearMapEquiv_mk, semilinearMatrixEquiv_mk]
  have hvec : A.1 *ᵥ (ρ ∘ x) = f x := by
    have hlin : (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv (ρ ∘ x) = g (ρ ∘ x) := by
      simp [A]
    have hmul : (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv (ρ ∘ x) = A.1 *ᵥ (ρ ∘ x) := by
      simp [Matrix.GeneralLinearGroup.toLin]
    have hg : g (ρ ∘ x) = f x := by change f (ρ.symm ∘ (ρ ∘ x)) = f x; congr 1; ext i; simp
    exact hmul.symm.trans (hlin.trans hg)
  rw [mk_eq_mk_iff]; exact ⟨1, by simp [hvec]⟩

/-- Matrix-equivalence form of the Fundamental Theorem of Galois Geometry: for `2 ≤ n`, every
collineation `α` of `PG(n, F)` equals `semilinearMatrixEquiv A ρ` for some `A : GL_{n+1}(F)`
and `ρ : F ≃+* F`. -/
theorem fundamentalTheoremOfGaloisGeometry_matrix_equiv {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) {α : PG F n ≃ PG F n} (hα : IsCollineation α) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin (n + 1)) F) (ρ : F ≃+* F),
      α = semilinearMatrixEquiv A ρ := by
  have hrank : 3 ≤ Module.rank F (Fin (n + 1) → F) := by
    rw [rank_fun', Fintype.card_fin]; exact_mod_cast (by omega : 3 ≤ n + 1)
  obtain ⟨ρ, f, rfl⟩ := fundamentalTheoremOfGaloisGeometry hrank hα
  obtain ⟨A, hA⟩ := exists_matrix_aut_of_semilinearEquiv ρ f
  exact ⟨A, ρ, hA⟩

/-- Matrix-coordinate form of the Fundamental Theorem of Galois Geometry: for `2 ≤ n`, every
collineation `α` of `PG(n, F)` acts on `[x]` as `[x] ↦ [A *ᵥ (ρ ∘ x)]` for some nonsingular
`(n + 1) × (n + 1)` matrix `A : GL_{n+1}(F)` and field automorphism `ρ : F ≃+* F`. -/
theorem fundamentalTheoremOfGaloisGeometry_matrix {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) {α : PG F n ≃ PG F n} (hα : IsCollineation α) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin (n + 1)) F) (ρ : F ≃+* F),
      ∀ (x : Fin (n + 1) → F) (hx : x ≠ 0),
        α (mk F x hx) = mk F (A.1 *ᵥ (ρ ∘ x)) (mulVec_comp_ringEquiv_ne_zero A ρ hx) := by
  obtain ⟨A, ρ, rfl⟩ := fundamentalTheoremOfGaloisGeometry_matrix_equiv hn hα
  exact ⟨A, ρ, fun x hx ↦ semilinearMatrixEquiv_mk A ρ hx⟩

end CollineationsAndFTPG

/-! ### 4. The groups PGL_k(F) and PΓL_k(F) -/

section ProjectiveSemilinearGroup

/-- The center of `GL_k(F)` equals the range of the scalar matrix homomorphism `Fˣ →* GL_k(F)`. -/
theorem center_gl_eq_range_scalar (F : Type*) [Field F] (k : ℕ) :
    Subgroup.center (Matrix.GeneralLinearGroup (Fin k) F) =
      (Matrix.GeneralLinearGroup.scalar (Fin k)).range :=
  Matrix.GeneralLinearGroup.center_eq_range_scalar

/-- Distributing multiplicative action of `F ≃+* F` on `PGL_k(F)` induced by
`Matrix.ProjGenLinGroup.map ρ.toRingHom`. -/
scoped instance pglAutMulDistribAction (F : Type*) [Field F] (k : ℕ) :
    MulDistribMulAction (F ≃+* F) (Matrix.ProjGenLinGroup (Fin k) F) where
  smul ρ g := Matrix.ProjGenLinGroup.map ρ.toRingHom g
  one_smul g := by induction g using Matrix.ProjGenLinGroup.induction_on with | mk A => rfl
  mul_smul ρ₁ ρ₂ g := by induction g using Matrix.ProjGenLinGroup.induction_on with | mk A => rfl
  smul_one ρ := map_one (Matrix.ProjGenLinGroup.map ρ.toRingHom)
  smul_mul ρ g₁ g₂ := map_mul (Matrix.ProjGenLinGroup.map ρ.toRingHom) g₁ g₂

theorem pglAut_smul_def (F : Type*) [Field F] (k : ℕ) (ρ : F ≃+* F)
    (g : Matrix.ProjGenLinGroup (Fin k) F) :
    ρ • g = Matrix.ProjGenLinGroup.map ρ.toRingHom g := rfl

@[scoped simp] theorem pglAut_smul_mk (F : Type*) [Field F] (k : ℕ) (ρ : F ≃+* F)
    (A : Matrix.GeneralLinearGroup (Fin k) F) :
    ρ • Matrix.ProjGenLinGroup.mk A =
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map ρ.toRingHom A) := rfl

/-- Group homomorphism `(F ≃+* F) →* MulAut (PGL_k(F))` associated to `pglAutMulDistribAction`. -/
noncomputable def pglAutMulAut (F : Type*) [Field F] (k : ℕ) :
    (F ≃+* F) →* MulAut (Matrix.ProjGenLinGroup (Fin k) F) :=
  MulDistribMulAction.toMulAut (F ≃+* F) (Matrix.ProjGenLinGroup (Fin k) F)

@[simp] theorem pglAutMulAut_apply (F : Type*) [Field F] (k : ℕ) (ρ : F ≃+* F)
    (g : Matrix.ProjGenLinGroup (Fin k) F) :
    pglAutMulAut F k ρ g = Matrix.ProjGenLinGroup.map ρ.toRingHom g := rfl

/-- The projective semilinear group `PΓL_k(F) = PGL_k(F) ⋊ Aut(F)`. -/
abbrev PGammaL (k : ℕ) (F : Type*) [Field F] :=
  Matrix.ProjGenLinGroup (Fin k) F ⋊[pglAutMulAut F k] (F ≃+* F)

/-- Projective bijection on `ℙ F (Fin k → F)` induced by a field automorphism `ρ : F ≃+* F`,
acting coordinatewise by `[x] ↦ [ρ ∘ x]`. -/
def fieldAutProjEquiv (F : Type*) [Field F] (k : ℕ) (ρ : F ≃+* F) :
    ℙ F (Fin k → F) ≃ ℙ F (Fin k → F) :=
  semilinearMapEquiv (fieldAutPiEquiv F k ρ)

private lemma comp_ringEquiv_ne_zero {F : Type*} [Field F] {k : ℕ}
    (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) : ρ ∘ x ≠ 0 :=
  map_zero (fieldAutPiEquiv F k ρ) ▸ (fieldAutPiEquiv F k ρ).injective.ne hx

@[simp] private lemma fieldAutProjEquiv_mk {F : Type*} [Field F] {k : ℕ}
    (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) :
    fieldAutProjEquiv F k ρ (mk F x hx) = mk F (ρ ∘ x) (comp_ringEquiv_ne_zero ρ hx) := rfl

@[simp] private lemma fieldAutProjEquiv_one (F : Type*) [Field F] (k : ℕ) :
    fieldAutProjEquiv F k 1 = Equiv.refl _ := by
  ext p; induction p using ind with | h x hx =>
  rw [fieldAutProjEquiv_mk, Equiv.refl_apply, mk_eq_mk_iff]; exact ⟨1, by ext i; simp⟩

private lemma fieldAutProjEquiv_mul (F : Type*) [Field F] (k : ℕ) (ρ₁ ρ₂ : F ≃+* F) :
    fieldAutProjEquiv F k (ρ₁ * ρ₂) =
      (fieldAutProjEquiv F k ρ₂).trans (fieldAutProjEquiv F k ρ₁) := by
  ext p; induction p using ind with | h x hx =>
  rw [fieldAutProjEquiv_mk, Equiv.trans_apply, fieldAutProjEquiv_mk, fieldAutProjEquiv_mk,
    mk_eq_mk_iff]
  exact ⟨1, by ext i; simp⟩

private lemma pgl_smul_fieldAutProjEquiv {F : Type*} [Field F] {k : ℕ}
    (ρ : F ≃+* F) (g : Matrix.ProjGenLinGroup (Fin k) F) (p : ℙ F (Fin k → F)) :
    (ρ • g) • fieldAutProjEquiv F k ρ p = fieldAutProjEquiv F k ρ (g • p) := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  induction p using ind with | h x hx =>
  rw [pglAut_smul_mk, fieldAutProjEquiv_mk, PGL.mk_smul_mk, PGL.mk_smul_mk, fieldAutProjEquiv_mk]
  have hvec : (Matrix.GeneralLinearGroup.map ρ.toRingHom A) • (ρ ∘ x) = ρ ∘ (A • x) := by
    ext i; change ((Matrix.GeneralLinearGroup.map ρ.toRingHom A : Matrix (Fin k) (Fin k) F) *ᵥ
      (ρ ∘ x)) i = ρ ((A.1 *ᵥ x) i); simp [Matrix.mulVec, dotProduct]
  rw [mk_eq_mk_iff]; exact ⟨1, by rw [one_smul, hvec]⟩

/-- Left action of `PGammaL k F` on `ℙ F (Fin k → F)`, where `⟨g, ρ⟩ • p = g • (ρ ∘ p)`. -/
instance instMulActionPGammaL (k : ℕ) (F : Type*) [Field F] :
    MulAction (PGammaL k F) (ℙ F (Fin k → F)) where
  smul γ p := γ.left • fieldAutProjEquiv F k γ.right p
  one_smul p := by
    change (1 : Matrix.ProjGenLinGroup (Fin k) F) • fieldAutProjEquiv F k 1 p = p
    rw [fieldAutProjEquiv_one, Equiv.refl_apply, one_smul]
  mul_smul γ₁ γ₂ p := by
    change (γ₁.left * pglAutMulAut F k γ₁.right γ₂.left) •
        fieldAutProjEquiv F k (γ₁.right * γ₂.right) p =
      γ₁.left • fieldAutProjEquiv F k γ₁.right (γ₂.left • fieldAutProjEquiv F k γ₂.right p)
    rw [fieldAutProjEquiv_mul, Equiv.trans_apply, mul_smul]
    congr 1; exact pgl_smul_fieldAutProjEquiv γ₁.right γ₂.left (fieldAutProjEquiv F k γ₂.right p)

theorem pGammaL_smul_def {k : ℕ} {F : Type*} [Field F] (γ : PGammaL k F) (p : ℙ F (Fin k → F)) :
    γ • p = γ.left • fieldAutProjEquiv F k γ.right p := rfl

theorem pGammaL_smul_eq_semilinearMatrixEquiv {k : ℕ} {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) (p : ℙ F (Fin k → F)) :
    (⟨Matrix.ProjGenLinGroup.mk A, ρ⟩ : PGammaL k F) • p = semilinearMatrixEquiv A ρ p := by
  induction p using ind with | h x hx =>
  rw [pGammaL_smul_def, fieldAutProjEquiv_mk, PGL.mk_smul_mk, semilinearMatrixEquiv_mk,
    mk_eq_mk_iff]
  exact ⟨1, one_smul _ _⟩

/-- Evaluating `(⟨Matrix.ProjGenLinGroup.mk A, ρ⟩ : PGammaL k F) • mk F x hx` in homogeneous
coordinates. -/
@[grind =] theorem pGammaL_mk_smul {k : ℕ} {F : Type*} [Field F]
    (A : Matrix.GeneralLinearGroup (Fin k) F) (ρ : F ≃+* F) {x : Fin k → F} (hx : x ≠ 0) :
    (⟨Matrix.ProjGenLinGroup.mk A, ρ⟩ : PGammaL k F) • mk F x hx =
      mk F (A.1 *ᵥ (ρ ∘ x)) (mulVec_comp_ringEquiv_ne_zero A ρ hx) := by
  rw [pGammaL_smul_eq_semilinearMatrixEquiv, semilinearMatrixEquiv_mk]

/-- Every element `γ : PGammaL k F` acts on `ℙ F (Fin k → F)` as a projective collineation. -/
theorem isCollineation_pGammaL_smul {k : ℕ} {F : Type*} [Field F] (γ : PGammaL k F) :
    IsCollineation (MulAction.toPerm γ : ℙ F (Fin k → F) ≃ ℙ F (Fin k → F)) := by
  rcases γ with ⟨g, ρ⟩; induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  have heq : (MulAction.toPerm (⟨Matrix.ProjGenLinGroup.mk A, ρ⟩ : PGammaL k F) :
      ℙ F (Fin k → F) ≃ ℙ F (Fin k → F)) = semilinearMatrixEquiv A ρ :=
    Equiv.ext fun p ↦ pGammaL_smul_eq_semilinearMatrixEquiv A ρ p
  rw [heq]; exact isCollineation_semilinearMatrixEquiv A ρ

/-- For `2 ≤ k`, two elements of `PGammaL k F` that induce the same permutation of
`ℙ F (Fin k → F)` are equal. -/
theorem eq_of_pGammaL_smul_eq {k : ℕ} (hk : 2 ≤ k) {F : Type*} [Field F]
    {γ₁ γ₂ : PGammaL k F} (h : ∀ p : ℙ F (Fin k → F), γ₁ • p = γ₂ • p) : γ₁ = γ₂ := by
  rcases γ₁ with ⟨g₁, ρ₁⟩; rcases γ₂ with ⟨g₂, ρ₂⟩
  induction g₁ using Matrix.ProjGenLinGroup.induction_on with | mk A₁ =>
  induction g₂ using Matrix.ProjGenLinGroup.induction_on with | mk A₂ =>
  have hrank : 2 ≤ Module.rank F (Fin k → F) := by
    rw [rank_fun', Fintype.card_fin]; exact_mod_cast hk
  have hsemi : ∀ p : ℙ F (Fin k → F),
      semilinearMapEquiv (semilinearMatrixLinearEquiv A₁ ρ₁) p =
        semilinearMapEquiv (semilinearMatrixLinearEquiv A₂ ρ₂) p := fun p ↦ by
    simpa only [← semilinearMatrixEquiv_def, ← pGammaL_smul_eq_semilinearMatrixEquiv] using h p
  obtain ⟨hρ_hom, _⟩ := eq_units_smul_of_semilinearMapEquiv_eq hrank hsemi
  obtain rfl : ρ₁ = ρ₂ := RingEquiv.ext (RingHom.congr_fun hρ_hom)
  have hg : Matrix.ProjGenLinGroup.mk A₁ = Matrix.ProjGenLinGroup.mk A₂ := by
    apply eq_of_smul_eq_smul (α := ℙ F (Fin k → F))
    intro q; obtain ⟨p, rfl⟩ := (fieldAutProjEquiv F k ρ₁).surjective q
    simpa only [pGammaL_smul_def] using h p
  rw [hg]

/-- For `2 ≤ k`, the action of `PGammaL k F` on `ℙ F (Fin k → F)` is faithful. -/
theorem faithfulSMul_pGammaL {k : ℕ} (hk : 2 ≤ k) (F : Type*) [Field F] :
    FaithfulSMul (PGammaL k F) (ℙ F (Fin k → F)) := ⟨fun h ↦ eq_of_pGammaL_smul_eq hk h⟩

/-- Typeclass instance for faithfulness of `PGammaL k F` on `ℙ F (Fin k → F)` when
`Fact (2 ≤ k)`. -/
instance instFaithfulSMulPGammaL (k : ℕ) (F : Type*) [Field F] [Fact (2 ≤ k)] :
    FaithfulSMul (PGammaL k F) (ℙ F (Fin k → F)) :=
  faithfulSMul_pGammaL Fact.out F

/-- Group structure on the subtype `{ α : Equiv.Perm (ℙ F V) // IsCollineation α }` of
collineations of `ℙ F V`. -/
scoped instance instGroupSubtypeIsCollineation (F V : Type*) [DivisionRing F] [AddCommGroup V]
    [Module F V] : Group { α : Equiv.Perm (ℙ F V) // IsCollineation α } where
  one := ⟨1, IsCollineation.refl⟩
  mul α β := ⟨α.1 * β.1,
    (show ((α.1 * β.1 : Equiv.Perm (ℙ F V)) : ℙ F V ≃ ℙ F V) =
      (β.1 : ℙ F V ≃ ℙ F V).trans (α.1 : ℙ F V ≃ ℙ F V) from Equiv.ext fun _ ↦ rfl) ▸
      β.2.trans α.2⟩
  inv α := ⟨α.1⁻¹,
    (show ((α.1⁻¹ : Equiv.Perm (ℙ F V)) : ℙ F V ≃ ℙ F V) =
      (α.1 : ℙ F V ≃ ℙ F V).symm from Equiv.ext fun _ ↦ rfl) ▸ α.2.symm⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel _)

/-- Group homomorphism embedding `PGammaL k F` into the collineation group
`{ α : Equiv.Perm (ℙ F (Fin k → F)) // IsCollineation α }`. -/
noncomputable def pGammaLToCollineation (k : ℕ) (F : Type*) [Field F] :
    PGammaL k F →* { α : Equiv.Perm (ℙ F (Fin k → F)) // IsCollineation α } where
  toFun γ := ⟨MulAction.toPerm γ, isCollineation_pGammaL_smul γ⟩
  map_one' := Subtype.ext (map_one (MulAction.toPermHom (PGammaL k F) (ℙ F (Fin k → F))))
  map_mul' γ₁ γ₂ :=
    Subtype.ext (map_mul (MulAction.toPermHom (PGammaL k F) (ℙ F (Fin k → F))) γ₁ γ₂)

@[simp] theorem pGammaLToCollineation_apply (k : ℕ) (F : Type*) [Field F] (γ : PGammaL k F)
    (p : ℙ F (Fin k → F)) :
    (pGammaLToCollineation k F γ : Equiv.Perm (ℙ F (Fin k → F))) p = γ • p := rfl

/-- For `2 ≤ k`, `pGammaLToCollineation k F` is injective. -/
theorem pGammaLToCollineation_injective {k : ℕ} (hk : 2 ≤ k) (F : Type*) [Field F] :
    Function.Injective (pGammaLToCollineation k F) := fun _ _ h ↦
  eq_of_pGammaL_smul_eq hk fun p ↦ DFunLike.congr_fun (congrArg Subtype.val h) p

/-- For `3 ≤ k`, `pGammaLToCollineation k F` is surjective onto the full collineation group. -/
theorem pGammaLToCollineation_surjective {k : ℕ} (hk : 3 ≤ k) (F : Type*) [Field F] :
    Function.Surjective (pGammaLToCollineation k F) := by
  rintro ⟨α, hα⟩
  have hrank : 3 ≤ Module.rank F (Fin k → F) := by
    rw [rank_fun', Fintype.card_fin]; exact_mod_cast hk
  obtain ⟨ρ, f, hf⟩ := fundamentalTheoremOfGaloisGeometry hrank (α := α) hα
  obtain ⟨A, hA⟩ := exists_matrix_aut_of_semilinearEquiv ρ f
  refine ⟨⟨Matrix.ProjGenLinGroup.mk A, ρ⟩, Subtype.ext (Equiv.ext fun p ↦ ?_)⟩
  rw [pGammaLToCollineation_apply, pGammaL_smul_eq_semilinearMatrixEquiv, ← hA, ← hf]

/-- For `3 ≤ k`, `PGammaL k F` is isomorphic as a group to the full collineation group
`{ α : Equiv.Perm (ℙ F (Fin k → F)) // IsCollineation α }`. -/
noncomputable def pGammaLMulEquivCollineation {k : ℕ} (hk : 3 ≤ k) (F : Type*) [Field F] :
    PGammaL k F ≃* { α : Equiv.Perm (ℙ F (Fin k → F)) // IsCollineation α } :=
  MulEquiv.ofBijective (pGammaLToCollineation k F)
    ⟨pGammaLToCollineation_injective (by omega) F, pGammaLToCollineation_surjective hk F⟩

@[simp] theorem pGammaLMulEquivCollineation_apply {k : ℕ} (hk : 3 ≤ k) (F : Type*) [Field F]
    (γ : PGammaL k F) (p : ℙ F (Fin k → F)) :
    ((pGammaLMulEquivCollineation hk F γ : Equiv.Perm (ℙ F (Fin k → F)))) p = γ • p := rfl

/-! #### Induced actions on projective subspaces and point multisets -/

private lemma toPerm_symm_apply {G α : Type*} [Group G] [MulAction G α] (g : G) (x : α) :
    (MulAction.toPerm g).symm x = g⁻¹ • x :=
  (MulAction.toPerm g).symm_apply_eq.mpr (by simp)

/-- Induced left action of `PGammaL k F` on projective subspaces
`Projectivization.Subspace F (Fin k → F)`, mapping `S` to `(MulAction.toPerm γ) '' S`. -/
noncomputable instance instMulActionPGammaLSubspace (k : ℕ) (F : Type*) [Field F] :
    MulAction (PGammaL k F) (Projectivization.Subspace F (Fin k → F)) where
  smul γ S := (isCollineation_pGammaL_smul γ).mapSubspace S
  one_smul S := by
    ext p; change p ∈ (isCollineation_pGammaL_smul (1 : PGammaL k F)).mapSubspace S ↔ p ∈ S
    rw [IsCollineation.mem_mapSubspace_iff, toPerm_symm_apply, inv_one, one_smul]
  mul_smul γ₁ γ₂ S := by
    ext p
    change p ∈ (isCollineation_pGammaL_smul (γ₁ * γ₂)).mapSubspace S ↔
      p ∈ (isCollineation_pGammaL_smul γ₁).mapSubspace
        ((isCollineation_pGammaL_smul γ₂).mapSubspace S)
    simp only [IsCollineation.mem_mapSubspace_iff, toPerm_symm_apply, mul_inv_rev, mul_smul]

@[simp, grind =] theorem coe_pGammaL_smul_subspace {k : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (S : Projectivization.Subspace F (Fin k → F)) :
    ((γ • S : Projectivization.Subspace F (Fin k → F)) : Set (ℙ F (Fin k → F))) =
      (fun p ↦ γ • p) '' (S : Set (ℙ F (Fin k → F))) := rfl

@[simp, grind =] theorem mem_pGammaL_smul_subspace_iff {k : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (S : Projectivization.Subspace F (Fin k → F)) (p : ℙ F (Fin k → F)) :
    p ∈ γ • S ↔ γ⁻¹ • p ∈ S := by
  change p ∈ (isCollineation_pGammaL_smul γ).mapSubspace S ↔ γ⁻¹ • p ∈ S
  rw [IsCollineation.mem_mapSubspace_iff, toPerm_symm_apply]

@[grind =] theorem pGammaL_smul_mem_pGammaL_smul_subspace_iff {k : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (S : Projectivization.Subspace F (Fin k → F)) (p : ℙ F (Fin k → F)) :
    γ • p ∈ γ • S ↔ p ∈ S := by simp

/-- The action of `PGammaL k F` preserves projective subspace dimension. -/
theorem isProjSubspaceDim_pGammaL_smul {k m : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (S : Projectivization.Subspace F (Fin k → F)) :
    IsProjSubspaceDim m (γ • S) ↔ IsProjSubspaceDim m S := by
  have h := (isCollineation_pGammaL_smul γ).finrank_subspaceOrderIso S
  exact (show γ • S = (isCollineation_pGammaL_smul γ).subspaceOrderIso S from rfl) ▸
    by rw [isProjSubspaceDim_iff, isProjSubspaceDim_iff, h]

/-- The action of `PGammaL k F` preserves projective hyperplanes. -/
theorem isProjHyperplane_pGammaL_smul {k : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (S : Projectivization.Subspace F (Fin k → F)) :
    IsProjHyperplane (γ • S) ↔ IsProjHyperplane S := by
  have h := (isCollineation_pGammaL_smul γ).finrank_subspaceOrderIso S
  exact (show γ • S = (isCollineation_pGammaL_smul γ).subspaceOrderIso S from rfl) ▸
    by rw [isProjHyperplane_iff, isProjHyperplane_iff, h]

/-- Induced left action of `PGammaL k F` on `TauCeti.PointMultiset F (Fin k → F)`, defined by
`(γ • M) p = M (γ⁻¹ • p)`. -/
noncomputable instance instMulActionPGammaLPointMultiset (k : ℕ) (F : Type*) [Field F] :
    MulAction (PGammaL k F) (TauCeti.PointMultiset F (Fin k → F)) where
  smul γ M p := M (γ⁻¹ • p)
  one_smul M := by ext p; change M ((1 : PGammaL k F)⁻¹ • p) = M p; simp
  mul_smul γ₁ γ₂ M := by
    ext p; change M ((γ₁ * γ₂)⁻¹ • p) = M (γ₂⁻¹ • (γ₁⁻¹ • p)); simp [mul_inv_rev, mul_smul]

@[simp, grind =] theorem pGammaL_smul_pointMultiset_apply {k : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (M : TauCeti.PointMultiset F (Fin k → F)) (p : ℙ F (Fin k → F)) :
    (γ • M) p = M (γ⁻¹ • p) := rfl

@[grind =] theorem pGammaL_smul_pointMultiset_smul_apply {k : ℕ} {F : Type*} [Field F]
    (γ : PGammaL k F) (M : TauCeti.PointMultiset F (Fin k → F)) (p : ℙ F (Fin k → F)) :
    (γ • M) (γ • p) = M p := by rw [pGammaL_smul_pointMultiset_apply, inv_smul_smul]

private lemma submodule_le_iff_mem_subspace {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] (P : ℙ K V) (A : Projectivization.Subspace K V) :
    P.submodule ≤ A.submodule ↔ P ∈ A := by
  rw [← Submodule.mem_projectivization_iff_submodule_le,
    Projectivization.Subspace.submodule.symm_apply_apply]

/-- Evaluating `γ • M` on `(γ • S).submodule` equals evaluating `M` on `S.submodule`. -/
theorem evalSubspace_pGammaL_smul {k : ℕ} {F : Type*} [Field F] (γ : PGammaL k F)
    [Fintype (ℙ F (Fin k → F))] (M : TauCeti.PointMultiset F (Fin k → F))
    (S : Projectivization.Subspace F (Fin k → F)) :
    (γ • M).evalSubspace (γ • S).submodule = M.evalSubspace S.submodule := by
  classical
  rw [TauCeti.PointMultiset.evalSubspace_def, TauCeti.PointMultiset.evalSubspace_def]
  refine Fintype.sum_equiv (MulAction.toPerm γ⁻¹) _ _ fun P ↦ ?_
  have hcond :
      P.submodule ≤ (γ • S).submodule ↔ (MulAction.toPerm γ⁻¹ P).submodule ≤ S.submodule := by
    rw [submodule_le_iff_mem_subspace, submodule_le_iff_mem_subspace, mem_pGammaL_smul_subspace_iff]
    rfl
  exact if_congr hcond rfl rfl

/-- The action of `PGammaL k F` preserves the total cardinality of a `PointMultiset`. -/
theorem card_pGammaL_smul {k : ℕ} {F : Type*} [Field F] (γ : PGammaL k F)
    [Fintype (ℙ F (Fin k → F))] (M : TauCeti.PointMultiset F (Fin k → F)) :
    (γ • M).card = M.card := by
  have htop : γ • (⊤ : Projectivization.Subspace F (Fin k → F)) = ⊤ := by
    ext p
    change p ∈ γ • (⊤ : Projectivization.Subspace F (Fin k → F)) ↔
      p ∈ (⊤ : Projectivization.Subspace F (Fin k → F))
    rw [mem_pGammaL_smul_subspace_iff, ← SetLike.mem_coe, ← SetLike.mem_coe,
      Projectivization.Subspace.coe_top]
    simp
  have hev := evalSubspace_pGammaL_smul γ M ⊤
  rw [htop, Projectivization.Subspace.submodule.map_top] at hev
  rw [TauCeti.PointMultiset.card_def, TauCeti.PointMultiset.card_def, hev]

end ProjectiveSemilinearGroup

/-! ### 5. Projective equivalence of subspace sets, point sets, and multisets -/

section ProjectiveEquivalence

/-- Two sets `S₁, S₂` of projective subspaces of `PG(n, F)` are projectively equivalent if there
exists `γ ∈ PΓL_{n+1}(F)` mapping `S₁` onto `S₂`. -/
def AreProjectivelyEquivalentSets {F : Type*} [Field F] {n : ℕ}
    (S₁ S₂ : Set (Projectivization.Subspace F (Fin (n + 1) → F))) : Prop :=
  ∃ γ : PGammaL (n + 1) F, (fun A ↦ γ • A) '' S₁ = S₂
theorem areProjectivelyEquivalentSets_def {F : Type*} [Field F] {n : ℕ}
    (S₁ S₂ : Set (Projectivization.Subspace F (Fin (n + 1) → F))) :
    AreProjectivelyEquivalentSets S₁ S₂ =
      ∃ γ : PGammaL (n + 1) F, (fun A ↦ γ • A) '' S₁ = S₂ := rfl
@[simp, grind =] theorem areProjectivelyEquivalentSets_iff {F : Type*} [Field F] {n : ℕ}
    (S₁ S₂ : Set (Projectivization.Subspace F (Fin (n + 1) → F))) :
    AreProjectivelyEquivalentSets S₁ S₂ ↔
      ∃ γ : PGammaL (n + 1) F, (fun A ↦ γ • A) '' S₁ = S₂ := Iff.rfl

/-- Reflexivity of `AreProjectivelyEquivalentSets`. -/
theorem AreProjectivelyEquivalentSets.refl {F : Type*} [Field F] {n : ℕ}
    (S : Set (Projectivization.Subspace F (Fin (n + 1) → F))) :
    AreProjectivelyEquivalentSets S S := ⟨1, by simp⟩

/-- Symmetry of `AreProjectivelyEquivalentSets`. -/
theorem AreProjectivelyEquivalentSets.symm {F : Type*} [Field F] {n : ℕ}
    {S₁ S₂ : Set (Projectivization.Subspace F (Fin (n + 1) → F))}
    (h : AreProjectivelyEquivalentSets S₁ S₂) :
    AreProjectivelyEquivalentSets S₂ S₁ :=
  let ⟨γ, hγ⟩ := h; ⟨γ⁻¹, hγ ▸ by rw [Set.image_image]; simp⟩

/-- Transitivity of `AreProjectivelyEquivalentSets`. -/
theorem AreProjectivelyEquivalentSets.trans {F : Type*} [Field F] {n : ℕ}
    {S₁ S₂ S₃ : Set (Projectivization.Subspace F (Fin (n + 1) → F))}
    (h₁ : AreProjectivelyEquivalentSets S₁ S₂) (h₂ : AreProjectivelyEquivalentSets S₂ S₃) :
    AreProjectivelyEquivalentSets S₁ S₃ :=
  let ⟨γ₁, hγ₁⟩ := h₁; let ⟨γ₂, hγ₂⟩ := h₂
  ⟨γ₂ * γ₁, hγ₂ ▸ hγ₁ ▸ by rw [Set.image_image]; simp [mul_smul]⟩

/-- For `2 ≤ n` (dimension `3 ≤ n + 1`), two sets of subspaces in `PG(n, F)` are projectively
equivalent if and only if one is the image of the other under a collineation of `PG(n, F)`. -/
theorem areProjectivelyEquivalentSets_iff_exists_collineation {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) (S₁ S₂ : Set (Projectivization.Subspace F (Fin (n + 1) → F))) :
    AreProjectivelyEquivalentSets S₁ S₂ ↔
      ∃ (α : PG F n ≃ PG F n) (hα : IsCollineation α), hα.mapSubspace '' S₁ = S₂ := by
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨MulAction.toPerm γ, isCollineation_pGammaL_smul γ, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨γ, hγ⟩ := pGammaLToCollineation_surjective (by omega : 3 ≤ n + 1) F ⟨α, hα⟩
    refine ⟨γ, ?_⟩
    congr 1; ext A p
    have hperm : MulAction.toPerm γ = α := congrArg Subtype.val hγ
    change p ∈ γ • A ↔ p ∈ hα.mapSubspace A
    rw [mem_pGammaL_smul_subspace_iff, hα.mem_mapSubspace_iff, ← hperm, toPerm_symm_apply]

/-- Two sets `P₁, P₂` of points of `PG(n, F)` are projectively equivalent if there exists
`γ ∈ PΓL_{n+1}(F)` mapping `P₁` onto `P₂`. -/
def AreProjectivelyEquivalentPoints {F : Type*} [Field F] {n : ℕ} (P₁ P₂ : Set (PG F n)) : Prop :=
  ∃ γ : PGammaL (n + 1) F, (fun p ↦ γ • p) '' P₁ = P₂
theorem areProjectivelyEquivalentPoints_def {F : Type*} [Field F] {n : ℕ}
    (P₁ P₂ : Set (PG F n)) :
    AreProjectivelyEquivalentPoints P₁ P₂ =
      ∃ γ : PGammaL (n + 1) F, (fun p ↦ γ • p) '' P₁ = P₂ := rfl
@[simp, grind =] theorem areProjectivelyEquivalentPoints_iff {F : Type*} [Field F] {n : ℕ}
    (P₁ P₂ : Set (PG F n)) :
    AreProjectivelyEquivalentPoints P₁ P₂ ↔
      ∃ γ : PGammaL (n + 1) F, (fun p ↦ γ • p) '' P₁ = P₂ := Iff.rfl

/-- Reflexivity of `AreProjectivelyEquivalentPoints`. -/
theorem AreProjectivelyEquivalentPoints.refl {F : Type*} [Field F] {n : ℕ} (P : Set (PG F n)) :
    AreProjectivelyEquivalentPoints P P := ⟨1, by simp⟩

/-- Symmetry of `AreProjectivelyEquivalentPoints`. -/
theorem AreProjectivelyEquivalentPoints.symm {F : Type*} [Field F] {n : ℕ}
    {P₁ P₂ : Set (PG F n)} (h : AreProjectivelyEquivalentPoints P₁ P₂) :
    AreProjectivelyEquivalentPoints P₂ P₁ :=
  let ⟨γ, hγ⟩ := h; ⟨γ⁻¹, hγ ▸ by rw [Set.image_image]; simp⟩

/-- Transitivity of `AreProjectivelyEquivalentPoints`. -/
theorem AreProjectivelyEquivalentPoints.trans {F : Type*} [Field F] {n : ℕ}
    {P₁ P₂ P₃ : Set (PG F n)}
    (h₁ : AreProjectivelyEquivalentPoints P₁ P₂) (h₂ : AreProjectivelyEquivalentPoints P₂ P₃) :
    AreProjectivelyEquivalentPoints P₁ P₃ :=
  let ⟨γ₁, hγ₁⟩ := h₁; let ⟨γ₂, hγ₂⟩ := h₂
  ⟨γ₂ * γ₁, hγ₂ ▸ hγ₁ ▸ by rw [Set.image_image]; simp [mul_smul]⟩

/-- For `2 ≤ n` (dimension `3 ≤ n + 1`), two sets of points in `PG(n, F)` are projectively
equivalent if and only if one is the image of the other under a collineation of `PG(n, F)`. -/
theorem areProjectivelyEquivalentPoints_iff_exists_collineation {F : Type*} [Field F] {n : ℕ}
    (hn : 2 ≤ n) (P₁ P₂ : Set (PG F n)) :
    AreProjectivelyEquivalentPoints P₁ P₂ ↔
      ∃ α : PG F n ≃ PG F n, IsCollineation α ∧ α '' P₁ = P₂ := by
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨MulAction.toPerm γ, isCollineation_pGammaL_smul γ, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨γ, hγ⟩ := pGammaLToCollineation_surjective (by omega : 3 ≤ n + 1) F ⟨α, hα⟩
    refine ⟨γ, ?_⟩
    congr 1; ext p; exact DFunLike.congr_fun (congrArg Subtype.val hγ) p

/-- Two point multisets `M₁, M₂ : TauCeti.PointMultiset F (Fin k → F)` are projectively equivalent
if there exists `γ ∈ PΓL_k(F)` such that `γ • M₁ = M₂`. -/
def AreProjectivelyEquivalentMultisets {F : Type*} [Field F] {k : ℕ}
    (M₁ M₂ : TauCeti.PointMultiset F (Fin k → F)) : Prop :=
  ∃ γ : PGammaL k F, γ • M₁ = M₂
theorem areProjectivelyEquivalentMultisets_def {F : Type*} [Field F] {k : ℕ}
    (M₁ M₂ : TauCeti.PointMultiset F (Fin k → F)) :
    AreProjectivelyEquivalentMultisets M₁ M₂ = ∃ γ : PGammaL k F, γ • M₁ = M₂ := rfl
@[simp, grind =] theorem areProjectivelyEquivalentMultisets_iff {F : Type*} [Field F] {k : ℕ}
    (M₁ M₂ : TauCeti.PointMultiset F (Fin k → F)) :
    AreProjectivelyEquivalentMultisets M₁ M₂ ↔ ∃ γ : PGammaL k F, γ • M₁ = M₂ := Iff.rfl

/-- Reflexivity of `AreProjectivelyEquivalentMultisets`. -/
theorem AreProjectivelyEquivalentMultisets.refl {F : Type*} [Field F] {k : ℕ}
    (M : TauCeti.PointMultiset F (Fin k → F)) : AreProjectivelyEquivalentMultisets M M :=
  ⟨1, one_smul _ M⟩

/-- Symmetry of `AreProjectivelyEquivalentMultisets`. -/
theorem AreProjectivelyEquivalentMultisets.symm {F : Type*} [Field F] {k : ℕ}
    {M₁ M₂ : TauCeti.PointMultiset F (Fin k → F)} (h : AreProjectivelyEquivalentMultisets M₁ M₂) :
    AreProjectivelyEquivalentMultisets M₂ M₁ :=
  let ⟨γ, hγ⟩ := h; ⟨γ⁻¹, hγ ▸ inv_smul_smul γ M₁⟩

/-- Transitivity of `AreProjectivelyEquivalentMultisets`. -/
theorem AreProjectivelyEquivalentMultisets.trans {F : Type*} [Field F] {k : ℕ}
    {M₁ M₂ M₃ : TauCeti.PointMultiset F (Fin k → F)}
    (h₁ : AreProjectivelyEquivalentMultisets M₁ M₂)
    (h₂ : AreProjectivelyEquivalentMultisets M₂ M₃) :
    AreProjectivelyEquivalentMultisets M₁ M₃ :=
  let ⟨γ₁, hγ₁⟩ := h₁; let ⟨γ₂, hγ₂⟩ := h₂; ⟨γ₂ * γ₁, hγ₂ ▸ hγ₁ ▸ mul_smul γ₂ γ₁ M₁⟩

/-- For `3 ≤ k`, two point multisets in `ℙ F (Fin k → F)` are projectively equivalent if and only
if one is the pushforward of the other under a collineation of `ℙ F (Fin k → F)`. -/
theorem areProjectivelyEquivalentMultisets_iff_exists_collineation {F : Type*} [Field F] {k : ℕ}
    (hk : 3 ≤ k) (M₁ M₂ : TauCeti.PointMultiset F (Fin k → F)) :
    AreProjectivelyEquivalentMultisets M₁ M₂ ↔
      ∃ α : ℙ F (Fin k → F) ≃ ℙ F (Fin k → F),
        IsCollineation α ∧ (fun p ↦ M₁ (α.symm p)) = M₂ := by
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨MulAction.toPerm γ, isCollineation_pGammaL_smul γ, funext fun _ ↦ rfl⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨γ, hγ⟩ := pGammaLToCollineation_surjective hk F ⟨α, hα⟩
    refine ⟨γ, funext fun p ↦ ?_⟩
    have hperm : MulAction.toPerm γ = α := congrArg Subtype.val hγ
    have hinv : γ⁻¹ • p = α.symm p := by rw [← hperm, toPerm_symm_apply]
    rw [pGammaL_smul_pointMultiset_apply, hinv]

end ProjectiveEquivalence

/-! ### 6. Non-vacuity witness on PG(2, F_3) -/

section ZModThreeWitness

private lemma zmodThreeVec010_ne_zero : (![0, 1, 0] : Fin 3 → ZMod 3) ≠ 0 := by decide
private lemma zmodThreeVec120_ne_zero : (![1, 2, 0] : Fin 3 → ZMod 3) ≠ 0 := by decide

/-- Concrete hyperplane `π(1, 1, 1)` in `PG (ZMod 3) 2` (`x₀ + x₁ + x₂ = 0`). -/
def zmodThreeHyperplane : Projectivization.Subspace (ZMod 3) (Fin 3 → ZMod 3) :=
  projHyperplane ![1, 1, 1] (by decide)

/-- `zmodThreeHyperplane` is both a hyperplane and a projective line in `PG (ZMod 3) 2`. -/
theorem zmodThreeHyperplane_spec :
    IsProjHyperplane zmodThreeHyperplane ∧ IsProjLine zmodThreeHyperplane :=
  ⟨isProjHyperplane_projHyperplane ![1, 1, 1] (by decide),
    isProjSubspaceDim_projHyperplane (by decide) ![1, 1, 1] (by decide)⟩

/-- Concrete invertible matrix in `GL_3(F_3)` inducing the shear
`(x₀, x₁, x₂) ↦ (x₀ + x₁, x₁, x₂)`. -/
def zmodThreeShearGL : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0) (by decide)

/-- Concrete element of `PGammaL 3 (ZMod 3)` induced by `zmodThreeShearGL` and the identity
automorphism of `F_3`. -/
def zmodThreeShearPGammaL : PGammaL 3 (ZMod 3) :=
  ⟨Matrix.ProjGenLinGroup.mk zmodThreeShearGL, RingEquiv.refl (ZMod 3)⟩

private lemma zmodThreeShear_smul_p010_ne :
    zmodThreeShearPGammaL • mk (ZMod 3) ![0, 1, 0] zmodThreeVec010_ne_zero ≠
      mk (ZMod 3) ![0, 1, 0] zmodThreeVec010_ne_zero := by
  intro hp; dsimp only [zmodThreeShearPGammaL] at hp; rw [pGammaL_mk_smul, mk_eq_mk_iff] at hp
  obtain ⟨u, hu⟩ := hp
  have h0 : (0 : ZMod 3) = (zmodThreeShearGL.1 *ᵥ ![0, 1, 0]) 0 := by
    simpa using congrFun hu 0
  exact absurd h0 (by decide)

private lemma zmodThreeQ120_mem :
    mk (ZMod 3) ![1, 2, 0] zmodThreeVec120_ne_zero ∈ zmodThreeHyperplane := by
  rw [zmodThreeHyperplane, mk_mem_projHyperplane_iff]; decide

private lemma zmodThreeShear_smul_q120_notMem :
    zmodThreeShearPGammaL • mk (ZMod 3) ![1, 2, 0] zmodThreeVec120_ne_zero ∉
      zmodThreeHyperplane := by
  dsimp only [zmodThreeShearPGammaL, zmodThreeHyperplane]
  rw [pGammaL_mk_smul, mk_mem_projHyperplane_iff]; decide

/-- `zmodThreeShearPGammaL` acts nontrivially on `PG (ZMod 3) 2` and hence is not the identity
element of `PGammaL 3 (ZMod 3)`. -/
theorem zmodThreeShearPGammaL_ne_one : zmodThreeShearPGammaL ≠ 1 := fun h ↦
  zmodThreeShear_smul_p010_ne (by rw [h, one_smul])

/-- Non-vacuity witness on `PG (ZMod 3) 2`: `zmodThreeShearPGammaL` induces a non-identity
collineation represented via the Fundamental Theorem of Galois Geometry and witnesses nontrivial
projective equivalences of subspace sets, point sets, and point multisets. -/
theorem zmodThreeShearPGammaL_witness :
    IsCollineation (MulAction.toPerm zmodThreeShearPGammaL : PG (ZMod 3) 2 ≃ PG (ZMod 3) 2) ∧
      (∃ (A : Matrix.GeneralLinearGroup (Fin 3) (ZMod 3)) (ρ : ZMod 3 ≃+* ZMod 3),
        ∀ (x : Fin 3 → ZMod 3) (hx : x ≠ 0),
          zmodThreeShearPGammaL • mk (ZMod 3) x hx =
            mk (ZMod 3) (A.1 *ᵥ (ρ ∘ x)) (mulVec_comp_ringEquiv_ne_zero A ρ hx)) ∧
      (AreProjectivelyEquivalentSets {zmodThreeHyperplane}
        {zmodThreeShearPGammaL • zmodThreeHyperplane} ∧
        zmodThreeShearPGammaL • zmodThreeHyperplane ≠ zmodThreeHyperplane) ∧
      (let p : PG (ZMod 3) 2 := mk (ZMod 3) ![0, 1, 0] (by decide);
        AreProjectivelyEquivalentPoints {p} {zmodThreeShearPGammaL • p} ∧
          zmodThreeShearPGammaL • p ≠ p) ∧
      (let M : TauCeti.PointMultiset (ZMod 3) (Fin 3 → ZMod 3) :=
          TauCeti.subspaceIndicator zmodThreeHyperplane.submodule;
        AreProjectivelyEquivalentMultisets M (zmodThreeShearPGammaL • M) ∧
          zmodThreeShearPGammaL • M ≠ M) := by
  have hcol := isCollineation_pGammaL_smul zmodThreeShearPGammaL
  refine ⟨hcol, fundamentalTheoremOfGaloisGeometry_matrix (by decide : 2 ≤ 2) hcol,
    ⟨⟨zmodThreeShearPGammaL, by simp⟩, fun hH ↦ zmodThreeShear_smul_q120_notMem (hH ▸
      (pGammaL_smul_mem_pGammaL_smul_subspace_iff zmodThreeShearPGammaL zmodThreeHyperplane _).mpr
        zmodThreeQ120_mem)⟩,
    ⟨⟨zmodThreeShearPGammaL, by simp⟩, zmodThreeShear_smul_p010_ne⟩,
    ⟨⟨zmodThreeShearPGammaL, rfl⟩, fun hM ↦ ?_⟩⟩
  let q : PG (ZMod 3) 2 := mk (ZMod 3) ![1, 2, 0] zmodThreeVec120_ne_zero
  have hval := congrFun hM (zmodThreeShearPGammaL • q)
  rw [pGammaL_smul_pointMultiset_smul_apply] at hval
  have hq_le : q.submodule ≤ zmodThreeHyperplane.submodule :=
    (submodule_le_iff_mem_subspace q zmodThreeHyperplane).mpr zmodThreeQ120_mem
  have hq_nle : ¬ (zmodThreeShearPGammaL • q).submodule ≤ zmodThreeHyperplane.submodule := by
    rw [submodule_le_iff_mem_subspace]; exact zmodThreeShear_smul_q120_notMem
  classical
  simp only [TauCeti.subspaceIndicator_apply, hq_le, ↓reduceIte, hq_nle] at hval
  exact absurd hval (by decide)

end ZModThreeWitness

end Papers.arxiv_2202_02086
