module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Follow the Math!: The
   mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert)
   vector spaces", arXiv:2208.00384 (v1), https://arxiv.org/abs/2208.00384v1, DOI:
   https://doi.org/10.1007/s10701-022-00608-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Subrepresentation
public import Papers.arxiv_2208_00384.Partitions
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RingTheory.Semisimple.Schur

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Group Representations, Orbit Partitions, and Schur's Lemma

Formalization of the partitional and linearized theory of group representations: set representations
(group actions), orbit partitions, diagonal commutativity with permutation matrices, set-level
Schur's lemma, linearization to vector-space representations, invariance of eigenspaces of
commuting operators, vector-space Schur's lemma over algebraically closed fields, and the worked
Klein four-group (`ZMod 2 × ZMod 2`) Cayley group space decomposition into four 1-dimensional
irreducible representations.

## Main declarations

- `Papers.arxiv_2208_00384.orbitPartition`,
  `Papers.arxiv_2208_00384.mem_part_orbitPartition_iff`:
  the orbit partition of a finite `G`-set `U` and its block characterization via `MulAction.orbit`.
- `Papers.arxiv_2208_00384.diagonal_mul_eq_mul_diagonal_imp_eq_zero`,
  `Papers.arxiv_2208_00384.IsCommutingAttribute`,
  `Papers.arxiv_2208_00384.orbitPartition_le_ker_of_commuting`,
  `Papers.arxiv_2208_00384.permMatrix_commute_diagonal_of_commuting`,
  `Papers.arxiv_2208_00384.commutingAttribute_const_on_orbit`:
  diagonal commutativity on distinction pairs, orbit refinement of `Finpartition.ker f` for a
  commuting attribute `f`, permutation-matrix commutativity, and set-level Schur's lemma.
- `Papers.arxiv_2208_00384.linearizeAction`,
  `Papers.arxiv_2208_00384.linearizeAction_apply_basis`,
  `Papers.arxiv_2208_00384.commute_attrOperator_linearizeAction`,
  `Papers.arxiv_2208_00384.eigenspace_invt_of_commute`,
  `Papers.arxiv_2208_00384.schur_scalar_of_isIrreducible`,
  `Papers.arxiv_2208_00384.schur_scalar_of_isSimpleSubrepresentation`,
  `Papers.arxiv_2208_00384.schur_scalar_subrepresentation_counterexample`:
  linearization of a `G`-action on a basis `b` to `Representation k G V`, operator commutativity,
  `G`-invariance of eigenspaces, intrinsic and subrepresentation forms of Schur's lemma over an
  algebraically closed field, and the necessity of `F`-invariance when an irreducible
  subrepresentation has multiplicity greater than `1`.
- `Papers.arxiv_2208_00384.KleinFour`,
  `Papers.arxiv_2208_00384.kleinRegularRep`,
  `Papers.arxiv_2208_00384.kleinKet11`, `Papers.arxiv_2208_00384.kleinKetM11`,
  `Papers.arxiv_2208_00384.kleinKet1M1`, `Papers.arxiv_2208_00384.kleinKetM1M1`,
  `Papers.arxiv_2208_00384.kleinIrrepSubspace`,
  `Papers.arxiv_2208_00384.kleinIrrep_isIrreducible`,
  `Papers.arxiv_2208_00384.klein_isInternal_irrepSubspace`:
  regular representation of `Multiplicative (ZMod 2 × ZMod 2)` on `KleinFour → ℂ`, explicit
  `4 × 4` generator matrices, simultaneous eigenkets, and internal direct-sum decomposition into
  four 1-dimensional irreducible subspaces.

## Source correspondence

- `FollowTheMathPaper2.tex` (`arXiv:2208.00384v1`):
  - Section 7.6 (`\subsection{Group representation theory}`, lines 2326–2841) and Table 11:
    set representations, orbit partitions, diagonal commutativity, set and vector-space Schur's
    lemma, and the Klein four-group Cayley group space example.

## Formalization Notes

- Section 7.6, Schur's Lemma (vector space case, `FollowTheMathPaper2.tex`, lines 2543–2544):
  the source paper states that a commuting operator `F` restricted (`F\upharpoonright`) to an
  irreducible subspace `W` is a constant operator. Treating `F\upharpoonright W` as an operator
  `W → W` requires `W` to be `F`-invariant (`∀ v ∈ W, F v ∈ W`), since when `W` has multiplicity
  greater than `1` in `V`, an ambient commuting operator `F : V →ₗ[k] V` need not map `W` into
  `W` (formalized in `schur_scalar_subrepresentation_counterexample`). Both the intrinsic
  irreducible-representation form (`schur_scalar_of_isIrreducible`, for `F : W →ₗ[k] W` without a
  separate invariance hypothesis) and the `F`-invariant subrepresentation form
  (`schur_scalar_of_isSimpleSubrepresentation`) are formalized.
-/

public section

open Finset

namespace Papers.arxiv_2208_00384

/-! ### 1. Set representations, orbit partitions, and set-level Schur's lemma -/

section SetRepresentations

/-- The orbit partition of a finite `G`-set `U`, whose blocks are the `G`-orbits
(equivalence classes of `MulAction.orbitRel G U`). -/
noncomputable def orbitPartition (G U : Type*) [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] : Finpartition (univ : Finset U) :=
  @Finpartition.ofSetoid U _ _ (MulAction.orbitRel G U) (Classical.decRel _)

/-- Definitional unfolding of `orbitPartition`. -/
theorem orbitPartition_def (G U : Type*) [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] :
    orbitPartition G U =
      @Finpartition.ofSetoid U _ _ (MulAction.orbitRel G U) (Classical.decRel _) := by
  unfold orbitPartition; rfl

/-- `y` lies in the block `(orbitPartition G U).part x` iff `y ∈ MulAction.orbit G x`. -/
@[simp, grind =]
theorem mem_part_orbitPartition_iff {G U : Type*} [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] {x y : U} :
    y ∈ (orbitPartition G U).part x ↔ y ∈ MulAction.orbit G x := by
  classical
  have hdec : @Finpartition.ofSetoid U _ _ (MulAction.orbitRel G U) (Classical.decRel _) =
      @Finpartition.ofSetoid U _ _ (MulAction.orbitRel G U) inferInstance := by
    cases Subsingleton.elim (Classical.decRel (MulAction.orbitRel G U).r) inferInstance
    rfl
  rw [orbitPartition_def, hdec, Finpartition.mem_part_ofSetoid_iff_rel, MulAction.orbitRel_apply]
  exact MulAction.mem_orbit_symm

/-- Every orbit `MulAction.orbit G x` is `G`-invariant. -/
theorem orbit_invt {G U : Type*} [Group G] [MulAction G U] (x : U) (g : G) {y : U}
    (hy : y ∈ MulAction.orbit G x) :
    g • y ∈ MulAction.orbit G x := by
  obtain ⟨h, rfl⟩ := hy
  exact ⟨g * h, mul_smul g h x⟩

/-- If a matrix `M : Matrix U U R` commutes with `Matrix.diagonal f` over a domain `R`, then
`M u v = 0` for every distinction pair `(u, v) ∈ ditSet (Finpartition.ker f)`. -/
theorem diagonal_mul_eq_mul_diagonal_imp_eq_zero {U R : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq R] [CommRing R] [IsDomain R] {f : U → R} {M : Matrix U U R}
    (hcomm : Matrix.diagonal f * M = M * Matrix.diagonal f) {u v : U}
    (hdit : (u, v) ∈ ditSet (Finpartition.ker f)) :
    M u v = 0 := by
  have hentry := congr_fun (congr_fun hcomm u) v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hentry
  have hsub : (f u - f v) * M u v = 0 := by
    rw [sub_mul, hentry, mul_comm (M u v) (f v), sub_self]
  have hne : f u - f v ≠ 0 := sub_ne_zero.mpr ((mem_ditSet_ker_iff f).mp hdit)
  exact (mul_eq_zero.mp hsub).resolve_left hne

/-- An attribute `f : U → Y` commutes with a `G`-action on `U` if `f (g • u) = f u` for all
`g : G` and `u : U`. -/
def IsCommutingAttribute (G : Type*) {U Y : Type*} [Group G] [MulAction G U] (f : U → Y) : Prop :=
  ∀ (g : G) (u : U), f (g • u) = f u

/-- Definitional unfolding of `IsCommutingAttribute`. -/
theorem isCommutingAttribute_def (G : Type*) {U Y : Type*} [Group G] [MulAction G U] (f : U → Y) :
    IsCommutingAttribute G f = (∀ (g : G) (u : U), f (g • u) = f u) := by
  unfold IsCommutingAttribute; rfl

/-- `IsCommutingAttribute G f` holds iff `f (g • u) = f u` for all `g : G` and `u : U`. -/
@[simp, grind =]
theorem isCommutingAttribute_iff (G : Type*) {U Y : Type*} [Group G] [MulAction G U] {f : U → Y} :
    IsCommutingAttribute G f ↔ ∀ (g : G) (u : U), f (g • u) = f u :=
  Iff.rfl

/-- For a commuting attribute `f : U → Y`, every fiber block `B ∈ (Finpartition.ker f).parts` is
`G`-invariant. -/
theorem ker_block_invt_of_commuting {G U Y : Type*} [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] [DecidableEq Y] {f : U → Y} (hf : IsCommutingAttribute G f)
    {B : Finset U} (hB : B ∈ (Finpartition.ker f).parts) (g : G) {u : U} (hu : u ∈ B) :
    g • u ∈ B := by
  obtain ⟨a, rfl⟩ := Finpartition.mem_parts_ker_iff.mp hB
  simp only [mem_filter, mem_univ, true_and] at hu ⊢
  exact hu.trans (hf g u).symm

/-- If `f : U → Y` commutes with the `G`-action on `U`, then
`orbitPartition G U ≤ Finpartition.ker f` (the orbit partition refines `Finpartition.ker f`). -/
theorem orbitPartition_le_ker_of_commuting {G U Y : Type*} [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] [DecidableEq Y] {f : U → Y} (hf : IsCommutingAttribute G f) :
    orbitPartition G U ≤ Finpartition.ker f := by
  refine Finpartition.le_iff_forall_part_subset.mpr fun x y hy ↦ ?_
  rw [mem_part_orbitPartition_iff, MulAction.mem_orbit_iff] at hy
  obtain ⟨g, rfl⟩ := hy
  exact Finpartition.mem_part_ker_iff.mpr (hf g x).symm

/-- If `f : U → R` commutes with the `G`-action on `U`, then `Matrix.diagonal f` commutes with the
permutation matrix `(MulAction.toPerm g).permMatrix R` for every `g : G`. -/
theorem permMatrix_commute_diagonal_of_commuting {G U R : Type*} [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] [CommRing R] {f : U → R} (hf : IsCommutingAttribute G f) (g : G) :
    Matrix.diagonal f * (MulAction.toPerm g).permMatrix R =
      (MulAction.toPerm g).permMatrix R * Matrix.diagonal f := by
  ext u v
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  simp only [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, PEquiv.toMatrix_apply,
    MulAction.toPerm_apply, Option.mem_def, Option.some.injEq]
  by_cases huv : g • u = v
  · subst huv
    simp [hf g u]
  · simp [huv]

/-- For a commuting attribute `f : U → R` over a domain `R`, the permutation matrix of every
`g : G` has zero `(u, v)`-entry whenever `(u, v) ∈ ditSet (Finpartition.ker f)`. -/
theorem permMatrix_eq_zero_of_ditSet_ker {G U R : Type*} [Group G] [MulAction G U]
    [Fintype U] [DecidableEq U] [DecidableEq R] [CommRing R] [IsDomain R]
    {f : U → R} (hf : IsCommutingAttribute G f) (g : G) {u v : U}
    (hdit : (u, v) ∈ ditSet (Finpartition.ker f)) :
    (MulAction.toPerm g).permMatrix R u v = 0 :=
  diagonal_mul_eq_mul_diagonal_imp_eq_zero (permMatrix_commute_diagonal_of_commuting hf g) hdit

/-- **Schur's Lemma (set case)**: a commuting attribute `f : U → Y` restricted to any `G`-orbit is
constant. -/
theorem commutingAttribute_const_on_orbit {G U Y : Type*} [Group G] [MulAction G U] {f : U → Y}
    (hf : IsCommutingAttribute G f) (u : U) :
    ∀ x ∈ MulAction.orbit G u, f x = f u := by
  rintro x ⟨g, rfl⟩
  exact hf g u

/-- Corollary of set-level Schur's lemma: if `G` acts transitively on `U`
(`MulAction.IsPretransitive`), every commuting attribute `f : U → Y` is constant on `U`. -/
theorem commutingAttribute_const_of_isPretransitive {G U Y : Type*} [Group G] [MulAction G U]
    [MulAction.IsPretransitive G U] {f : U → Y} (hf : IsCommutingAttribute G f) (u v : U) :
    f u = f v := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G v u
  exact hf g v

end SetRepresentations

/-! ### 2. Linearization to vector-space representations and Schur's Lemma -/

section VectorSpaceRepresentations

/-- Linearization of a set representation (`MulAction G U`) on a basis `b : Module.Basis U k V`
to a `k`-linear group representation `G →* (V →ₗ[k] V)`, mapping `g : G` to the linear map
sending `b u ↦ b (g • u)`. -/
noncomputable def linearizeAction (k : Type*) {G U V : Type*} [CommRing k] [Group G]
    [MulAction G U] [AddCommGroup V] [Module k V] (b : Module.Basis U k V) :
    Representation k G V where
  toFun g := b.constr k fun u ↦ b (g • u)
  map_one' := b.ext fun u ↦ by simp
  map_mul' g₁ g₂ := b.ext fun u ↦ by simp [mul_smul]

/-- On basis elements, `linearizeAction k b g` acts via the underlying set action:
`linearizeAction k b g (b u) = b (g • u)`. -/
@[simp]
theorem linearizeAction_apply_basis (k : Type*) {G U V : Type*} [CommRing k] [Group G]
    [MulAction G U] [AddCommGroup V] [Module k V] (b : Module.Basis U k V) (g : G) (u : U) :
    linearizeAction k b g (b u) = b (g • u) := by
  simp [linearizeAction]

/-- If `f : U → k` commutes with the `G`-action on `U`, then the diagonal operator
`b.constr k (fun u ↦ f u • b u)` commutes with `linearizeAction k b g` for every `g : G`. -/
theorem commute_attrOperator_linearizeAction {k G U V : Type*} [CommRing k] [Group G]
    [MulAction G U] [AddCommGroup V] [Module k V] (b : Module.Basis U k V)
    {f : U → k} (hf : IsCommutingAttribute G f) (g : G) :
    (b.constr k fun u ↦ f u • b u) ∘ₗ linearizeAction k b g =
      linearizeAction k b g ∘ₗ (b.constr k fun u ↦ f u • b u) := by
  refine b.ext fun u ↦ ?_
  simp [hf g u]

/-- If a linear operator `F : V →ₗ[k] V` commutes with `ρ g` for every `g : G`, then every
eigenspace `Module.End.eigenspace F lam` is `G`-invariant. -/
theorem eigenspace_invt_of_commute {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (F : V →ₗ[k] V)
    (hcomm : ∀ g : G, F ∘ₗ ρ g = ρ g ∘ₗ F)
    (lam : k) (g : G) {v : V} (hv : v ∈ Module.End.eigenspace F lam) :
    ρ g v ∈ Module.End.eigenspace F lam := by
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  have h1 : F (ρ g v) = ρ g (F v) := LinearMap.congr_fun (hcomm g) v
  rw [h1, hv, map_smul]

/-- An eigenspace of an operator `F` commuting with `ρ` packaged as a `Subrepresentation ρ`. -/
def eigenspaceSubrepresentation {k G V : Type*} [CommRing k] [Monoid G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (F : V →ₗ[k] V)
    (hcomm : ∀ g : G, F ∘ₗ ρ g = ρ g ∘ₗ F)
    (lam : k) : Subrepresentation ρ where
  toSubmodule := Module.End.eigenspace F lam
  apply_mem_toSubmodule g _ hv := eigenspace_invt_of_commute ρ F hcomm lam g hv

/-- **Schur's Lemma (vector space case, intrinsic form)**: over an algebraically closed field `k`,
any linear operator `F : W →ₗ[k] W` commuting with `ρ g` for all `g : G` on a finite-dimensional
irreducible representation `ρ : Representation k G W` acts as multiplication by a scalar `c : k`. -/
theorem schur_scalar_of_isIrreducible {k G W : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k G W) (hirr : ρ.IsIrreducible)
    (F : W →ₗ[k] W) (hcomm : ∀ g : G, F ∘ₗ ρ g = ρ g ∘ₗ F) :
    ∃ c : k, ∀ w : W, F w = c • w := by
  have : Representation.IsIrreducible ρ := hirr
  let F_end : Module.End (MonoidAlgebra k G) ρ.asModule :=
    { toFun := fun x ↦ ρ.asModuleEquiv.symm (F (ρ.asModuleEquiv x))
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        induction r using MonoidAlgebra.induction_on with
        | of g =>
          apply ρ.asModuleEquiv.injective
          simp only [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of,
            LinearEquiv.apply_symm_apply]
          exact LinearMap.congr_fun (hcomm g) (ρ.asModuleEquiv x)
        | add r₁ r₂ hr₁ hr₂ =>
          simp only [add_smul, map_add, hr₁, hr₂]
        | smul a r hr =>
          simp only [smul_assoc, map_smul, hr] }
  let c : k :=
    TauCeti.endAlgEquivSelfOfIsSimpleModule (k := k) (A := MonoidAlgebra k G)
      (S := ρ.asModule) F_end
  refine ⟨c, fun w ↦ ?_⟩
  let x : ρ.asModule := ρ.asModuleEquiv.symm w
  have hsmul : c • x = F_end x :=
    TauCeti.endAlgEquivSelfOfIsSimpleModule_smul (k := k) (A := MonoidAlgebra k G)
      (S := ρ.asModule) F_end x
  exact (congrArg ρ.asModuleEquiv hsmul).symm

/-- **Schur's Lemma (vector space case, subrepresentation form)**: over an algebraically closed
field `k`, if `W ≤ V` is a finite-dimensional `G`-invariant subspace on which `ρ` is irreducible
(`Representation.IsIrreducible`) and `F : V →ₗ[k] V` commutes with `ρ g` for all `g : G` and
preserves `W` (so `F\upharpoonright W` defines an operator `W → W`), then `F` acts on `W` as
multiplication by a scalar `c : k`. -/
theorem schur_scalar_of_isSimpleSubrepresentation {k G V : Type*} [Field k] [IsAlgClosed k]
    [Monoid G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (W : Submodule k V)
    (hW : ∀ g : G, ∀ v ∈ W, ρ g v ∈ W)
    (hirr : Representation.IsIrreducible (ρ.subrepresentation W fun g v hv ↦ hW g v hv))
    (F : V →ₗ[k] V) (hcomm : ∀ g : G, F ∘ₗ ρ g = ρ g ∘ₗ F)
    (hFW : ∀ v ∈ W, F v ∈ W) :
    ∃ c : k, ∀ v ∈ W, F v = c • v := by
  let ρW : Representation k G W := ρ.subrepresentation W fun g v hv ↦ hW g v hv
  let FW : W →ₗ[k] W := F.restrict hFW
  have hcommW : ∀ g : G, FW ∘ₗ ρW g = ρW g ∘ₗ FW := by
    intro g
    ext ⟨v, hv⟩
    simpa [FW, ρW] using LinearMap.congr_fun (hcomm g) v
  obtain ⟨c, hc⟩ := schur_scalar_of_isIrreducible ρW hirr FW hcommW
  exact ⟨c, fun v hv ↦ congrArg Subtype.val (hc ⟨v, hv⟩)⟩

/-- Counterexample showing the necessity of `hFW : ∀ v ∈ W, F v ∈ W` in
`schur_scalar_of_isSimpleSubrepresentation` when `W` has multiplicity greater than `1`: for the
trivial representation `ρ = 1` of `Multiplicative (ZMod 2)` on `Fin 2 → ℂ`, the 1-dimensional
subspace `W = span {![1, 0]}` is irreducible and `F(x₀, x₁) = (x₁, x₀)` commutes with every
`ρ g`, yet `F` does not act on `W` as a scalar (nor preserve `W`). -/
theorem schur_scalar_subrepresentation_counterexample :
    ∃ (ρ : Representation ℂ (Multiplicative (ZMod 2)) (Fin 2 → ℂ))
      (W : Submodule ℂ (Fin 2 → ℂ))
      (hW : ∀ g : Multiplicative (ZMod 2), ∀ v ∈ W, ρ g v ∈ W),
      Representation.IsIrreducible (ρ.subrepresentation W fun g v hv ↦ hW g v hv) ∧
        ∃ F : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
          (∀ g : Multiplicative (ZMod 2), F ∘ₗ ρ g = ρ g ∘ₗ F) ∧
            ¬ ∃ c : ℂ, ∀ v ∈ W, F v = c • v := by
  let ρ : Representation ℂ (Multiplicative (ZMod 2)) (Fin 2 → ℂ) := 1
  let W : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ ({![(1 : ℂ), 0]} : Set (Fin 2 → ℂ))
  have hW : ∀ g : Multiplicative (ZMod 2), ∀ v ∈ W, ρ g v ∈ W := fun _ _ hv ↦ hv
  have hfin : Module.finrank ℂ W = 1 := finrank_span_singleton (by simp)
  have hirr : Representation.IsIrreducible (ρ.subrepresentation W fun g v hv ↦ hW g v hv) :=
    Representation.isIrreducible_of_finrank_eq_one _ hfin
  let F : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v ↦ ![v 1, v 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp }
  refine ⟨ρ, W, hW, hirr, F, fun _ ↦ rfl, ?_⟩
  rintro ⟨c, hc⟩
  have hmem : (![(1 : ℂ), 0] : Fin 2 → ℂ) ∈ W := Submodule.subset_span (Set.mem_singleton _)
  have heq := hc ![1, 0] hmem
  have h1 := congrFun heq 1
  simp [F] at h1

end VectorSpaceRepresentations

/-! ### 3. Worked example: the Klein four-group `ZMod 2 × ZMod 2` -/

section KleinFourExample

/-- The Klein four-group `ℤ₂ × ℤ₂` written multiplicatively so `[CommGroup KleinFour]` and
`Representation ℂ KleinFour V` apply directly. -/
abbrev KleinFour := Multiplicative (ZMod 2 × ZMod 2)

/-- Enumeration of `KleinFour` in the order `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def kleinToElem : Fin 4 → KleinFour
  | 0 => Multiplicative.ofAdd (0, 0)
  | 1 => Multiplicative.ofAdd (1, 0)
  | 2 => Multiplicative.ofAdd (0, 1)
  | 3 => Multiplicative.ofAdd (1, 1)

/-- Index of an element of `KleinFour` in the order `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def kleinOfElem (g : KleinFour) : Fin 4 :=
  match Multiplicative.toAdd g with
  | (0, 0) => 0
  | (1, 0) => 1
  | (0, 1) => 2
  | (1, 1) => 3

/-- Equivalence `Fin 4 ≃ KleinFour` ordering `KleinFour` as `(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def kleinIndexEquiv : Fin 4 ≃ KleinFour where
  toFun := kleinToElem
  invFun := kleinOfElem
  left_inv i := by fin_cases i <;> rfl
  right_inv g := by
    rw [← ofAdd_toAdd g]
    obtain ⟨a, b⟩ := Multiplicative.toAdd g
    fin_cases a <;> fin_cases b <;> rfl

/-- Ordered basis of the Cayley group space `KleinFour → ℂ` indexed by `Fin 4`. -/
noncomputable def kleinOrderedBasis : Module.Basis (Fin 4) ℂ (KleinFour → ℂ) :=
  (Pi.basisFun ℂ KleinFour).reindex kleinIndexEquiv.symm

/-- Regular representation of `KleinFour` on the Cayley group space `KleinFour → ℂ`, acting by
`kleinRegularRep g ψ x = ψ (g⁻¹ * x)` (so `R_g |g'⟩ = |g * g'⟩`). -/
def kleinRegularRep : Representation ℂ KleinFour (KleinFour → ℂ) where
  toFun g :=
    { toFun := fun ψ x ↦ ψ (g⁻¹ * x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext ψ x; simp
  map_mul' g₁ g₂ := by ext ψ x; simp [mul_assoc]

@[simp]
theorem kleinRegularRep_apply (g : KleinFour) (ψ : KleinFour → ℂ) (x : KleinFour) :
    kleinRegularRep g ψ x = ψ (g⁻¹ * x) := by
  unfold kleinRegularRep; rfl

/-- Since `KleinFour` is Abelian, all regular representation operators `kleinRegularRep g` commute
with one another. -/
theorem kleinRegularRep_comm (g₁ g₂ : KleinFour) :
    kleinRegularRep g₁ ∘ₗ kleinRegularRep g₂ = kleinRegularRep g₂ ∘ₗ kleinRegularRep g₁ := by
  rw [← Module.End.mul_eq_comp, ← map_mul, mul_comm, map_mul, Module.End.mul_eq_comp]

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Matrix of `kleinRegularRep (Multiplicative.ofAdd (1, 0))` in `kleinOrderedBasis`. -/
theorem kleinRegularRep_matrix_10 :
    LinearMap.toMatrix kleinOrderedBasis kleinOrderedBasis
        (kleinRegularRep (Multiplicative.ofAdd (1, 0))) =
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kleinOrderedBasis, LinearMap.toMatrix_apply, kleinIndexEquiv, kleinToElem,
      ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

/-- Matrix of `kleinRegularRep (Multiplicative.ofAdd (0, 1))` in `kleinOrderedBasis`. -/
theorem kleinRegularRep_matrix_01 :
    LinearMap.toMatrix kleinOrderedBasis kleinOrderedBasis
        (kleinRegularRep (Multiplicative.ofAdd (0, 1))) =
      !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kleinOrderedBasis, LinearMap.toMatrix_apply, kleinIndexEquiv, kleinToElem,
      ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

/-- Matrix of `kleinRegularRep (Multiplicative.ofAdd (1, 1))` in `kleinOrderedBasis`. -/
theorem kleinRegularRep_matrix_11 :
    LinearMap.toMatrix kleinOrderedBasis kleinOrderedBasis
        (kleinRegularRep (Multiplicative.ofAdd (1, 1))) =
      !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kleinOrderedBasis, LinearMap.toMatrix_apply, kleinIndexEquiv, kleinToElem,
      ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

/-- State vector in `KleinFour → ℂ` with coordinates `c : Fin 4 → ℂ` in the ordered basis
`(0, 0), (1, 0), (0, 1), (1, 1)`. -/
def kleinVec (c : Fin 4 → ℂ) : KleinFour → ℂ :=
  fun x ↦ c (kleinIndexEquiv.symm x)

@[simp]
theorem kleinVec_apply (c : Fin 4 → ℂ) (x : KleinFour) :
    kleinVec c x = c (kleinIndexEquiv.symm x) := by
  unfold kleinVec; rfl

/-- Simultaneous eigenket `|1, 1⟩ = [1, 1, 1, 1]ᵀ`. -/
def kleinKet11 : KleinFour → ℂ := kleinVec ![1, 1, 1, 1]

/-- Simultaneous eigenket `|-1, 1⟩ = [1, -1, 1, -1]ᵀ`. -/
def kleinKetM11 : KleinFour → ℂ := kleinVec ![1, -1, 1, -1]

/-- Simultaneous eigenket `|1, -1⟩ = [1, 1, -1, -1]ᵀ`. -/
def kleinKet1M1 : KleinFour → ℂ := kleinVec ![1, 1, -1, -1]

/-- Simultaneous eigenket `|-1, -1⟩ = [1, -1, -1, 1]ᵀ`. -/
def kleinKetM1M1 : KleinFour → ℂ := kleinVec ![1, -1, -1, 1]

private theorem kleinFour_cases (x : KleinFour) :
    x = Multiplicative.ofAdd (0, 0) ∨ x = Multiplicative.ofAdd (1, 0) ∨
      x = Multiplicative.ofAdd (0, 1) ∨ x = Multiplicative.ofAdd (1, 1) := by
  rw [← ofAdd_toAdd x]
  obtain ⟨a, b⟩ := Multiplicative.toAdd x
  fin_cases a <;> fin_cases b
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem kleinRegularRep_10_kleinKet11 :
    kleinRegularRep (Multiplicative.ofAdd (1, 0)) kleinKet11 = (1 : ℂ) • kleinKet11 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKet11, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_01_kleinKet11 :
    kleinRegularRep (Multiplicative.ofAdd (0, 1)) kleinKet11 = (1 : ℂ) • kleinKet11 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKet11, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_10_kleinKetM11 :
    kleinRegularRep (Multiplicative.ofAdd (1, 0)) kleinKetM11 = (-1 : ℂ) • kleinKetM11 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKetM11, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_01_kleinKetM11 :
    kleinRegularRep (Multiplicative.ofAdd (0, 1)) kleinKetM11 = (1 : ℂ) • kleinKetM11 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKetM11, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_10_kleinKet1M1 :
    kleinRegularRep (Multiplicative.ofAdd (1, 0)) kleinKet1M1 = (1 : ℂ) • kleinKet1M1 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKet1M1, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_01_kleinKet1M1 :
    kleinRegularRep (Multiplicative.ofAdd (0, 1)) kleinKet1M1 = (-1 : ℂ) • kleinKet1M1 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKet1M1, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_10_kleinKetM1M1 :
    kleinRegularRep (Multiplicative.ofAdd (1, 0)) kleinKetM1M1 = (-1 : ℂ) • kleinKetM1M1 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKetM1M1, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

theorem kleinRegularRep_01_kleinKetM1M1 :
    kleinRegularRep (Multiplicative.ofAdd (0, 1)) kleinKetM1M1 = (-1 : ℂ) • kleinKetM1M1 := by
  ext x
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKetM1M1, kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

/-- The four simultaneous eigenkets indexed by `Fin 4`. -/
def kleinKet : Fin 4 → (KleinFour → ℂ)
  | 0 => kleinKet11
  | 1 => kleinKetM11
  | 2 => kleinKet1M1
  | 3 => kleinKetM1M1

/-- Characters (eigenvalue homomorphisms) corresponding to the four 1-dimensional irreps. -/
def kleinChar (i : Fin 4) (g : KleinFour) : ℂ :=
  kleinKet i g

theorem kleinRegularRep_kleinKet (i : Fin 4) (g : KleinFour) :
    kleinRegularRep g (kleinKet i) = kleinChar i g • kleinKet i := by
  fin_cases i <;> rcases kleinFour_cases g with rfl | rfl | rfl | rfl <;>
    ext x <;> rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinKet, kleinChar, kleinKet11, kleinKetM11, kleinKet1M1, kleinKetM1M1,
      kleinIndexEquiv, kleinOfElem, ← ofAdd_neg, ← ofAdd_add, zmod2_one_add_one]

/-- The four 1-dimensional `KleinFour`-invariant irreducible subspaces of `KleinFour → ℂ`. -/
def kleinIrrepSubspace (i : Fin 4) : Submodule ℂ (KleinFour → ℂ) :=
  Submodule.span ℂ {kleinKet i}

theorem kleinKet_ne_zero (i : Fin 4) : kleinKet i ≠ 0 := by
  intro h
  have h0 := congr_fun h (Multiplicative.ofAdd (0, 0))
  fin_cases i <;>
    simp [kleinKet, kleinKet11, kleinKetM11, kleinKet1M1, kleinKetM1M1,
      kleinIndexEquiv, kleinOfElem] at h0

theorem finrank_kleinIrrepSubspace (i : Fin 4) :
    Module.finrank ℂ (kleinIrrepSubspace i) = 1 :=
  finrank_span_singleton (kleinKet_ne_zero i)

theorem kleinIrrepSubspace_invt (i : Fin 4) (g : KleinFour) {v : KleinFour → ℂ}
    (hv : v ∈ kleinIrrepSubspace i) :
    kleinRegularRep g v ∈ kleinIrrepSubspace i := by
  rw [kleinIrrepSubspace, Submodule.mem_span_singleton] at hv ⊢
  obtain ⟨c, rfl⟩ := hv
  refine ⟨c * kleinChar i g, ?_⟩
  rw [map_smul, kleinRegularRep_kleinKet, smul_smul]

/-- Restriction of `kleinRegularRep` to the `i`-th 1-dimensional irreducible subspace. -/
def kleinIrrep (i : Fin 4) : Representation ℂ KleinFour (kleinIrrepSubspace i) :=
  kleinRegularRep.subrepresentation (kleinIrrepSubspace i)
    fun g _ hv ↦ kleinIrrepSubspace_invt i g hv

/-- Each of the four 1-dimensional subrepresentations `kleinIrrep i` is irreducible. -/
theorem kleinIrrep_isIrreducible (i : Fin 4) : (kleinIrrep i).IsIrreducible :=
  Representation.isIrreducible_of_finrank_eq_one (kleinIrrep i) (finrank_kleinIrrepSubspace i)

/-- Equivalently, each `(kleinIrrep i).asModule` is a simple `MonoidAlgebra ℂ KleinFour`-module. -/
theorem kleinIrrep_isSimpleModule (i : Fin 4) :
    IsSimpleModule (MonoidAlgebra ℂ KleinFour) (kleinIrrep i).asModule :=
  (Representation.irreducible_iff_isSimpleModule_asModule (kleinIrrep i)).mp
    (kleinIrrep_isIrreducible i)

/-- Simultaneous eigenspace memberships of the four eigenkets under `R_{(1,0)}` and `R_{(0,1)}`. -/
theorem kleinKet_mem_eigenspaces :
    (kleinKet11 ∈ Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (1, 0))) 1 ∧
     kleinKet11 ∈ Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (0, 1))) 1) ∧
    (kleinKetM11 ∈ Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (1, 0))) (-1) ∧
     kleinKetM11 ∈ Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (0, 1))) 1) ∧
    (kleinKet1M1 ∈ Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (1, 0))) 1 ∧
     kleinKet1M1 ∈ Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (0, 1))) (-1)) ∧
    (kleinKetM1M1 ∈
      Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (1, 0))) (-1) ∧
     kleinKetM1M1 ∈
      Module.End.eigenspace (kleinRegularRep (Multiplicative.ofAdd (0, 1))) (-1)) := by
  simp only [Module.End.mem_eigenspace_iff]
  exact ⟨⟨kleinRegularRep_10_kleinKet11, kleinRegularRep_01_kleinKet11⟩,
    ⟨kleinRegularRep_10_kleinKetM11, kleinRegularRep_01_kleinKetM11⟩,
    ⟨kleinRegularRep_10_kleinKet1M1, kleinRegularRep_01_kleinKet1M1⟩,
    ⟨kleinRegularRep_10_kleinKetM1M1, kleinRegularRep_01_kleinKetM1M1⟩⟩

private noncomputable def kleinDecompCoeff (ψ : KleinFour → ℂ) : Fin 4 → ℂ
  | 0 => (ψ (Multiplicative.ofAdd (0, 0)) + ψ (Multiplicative.ofAdd (1, 0)) +
          ψ (Multiplicative.ofAdd (0, 1)) + ψ (Multiplicative.ofAdd (1, 1))) / 4
  | 1 => (ψ (Multiplicative.ofAdd (0, 0)) - ψ (Multiplicative.ofAdd (1, 0)) +
          ψ (Multiplicative.ofAdd (0, 1)) - ψ (Multiplicative.ofAdd (1, 1))) / 4
  | 2 => (ψ (Multiplicative.ofAdd (0, 0)) + ψ (Multiplicative.ofAdd (1, 0)) -
          ψ (Multiplicative.ofAdd (0, 1)) - ψ (Multiplicative.ofAdd (1, 1))) / 4
  | 3 => (ψ (Multiplicative.ofAdd (0, 0)) - ψ (Multiplicative.ofAdd (1, 0)) -
          ψ (Multiplicative.ofAdd (0, 1)) + ψ (Multiplicative.ofAdd (1, 1))) / 4

private theorem klein_sum_decomp (ψ : KleinFour → ℂ) :
    ∑ i : Fin 4, kleinDecompCoeff ψ i • kleinKet i = ψ := by
  ext x
  rw [Fin.sum_univ_four]
  rcases kleinFour_cases x with rfl | rfl | rfl | rfl <;>
    simp [kleinDecompCoeff, kleinKet, kleinKet11, kleinKetM11, kleinKet1M1, kleinKetM1M1,
      kleinIndexEquiv, kleinOfElem] <;>
    ring

private theorem klein_coeff_unique (c : Fin 4 → ℂ)
    (h : ∑ i : Fin 4, c i • kleinKet i = 0) (i : Fin 4) :
    c i = 0 := by
  have h00 := congr_fun h (Multiplicative.ofAdd (0, 0))
  have h10 := congr_fun h (Multiplicative.ofAdd (1, 0))
  have h01 := congr_fun h (Multiplicative.ofAdd (0, 1))
  have h11 := congr_fun h (Multiplicative.ofAdd (1, 1))
  rw [Fin.sum_univ_four] at h00 h10 h01 h11
  simp [kleinKet, kleinKet11, kleinKetM11, kleinKet1M1, kleinKetM1M1,
    kleinIndexEquiv, kleinOfElem] at h00 h10 h01 h11
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · linear_combination (h00 + h10 + h01 + h11) / 4
  · linear_combination (h00 - h10 + h01 - h11) / 4
  · linear_combination (h00 + h10 - h01 - h11) / 4
  · linear_combination (h00 - h10 - h01 + h11) / 4

/-- The Cayley group space `KleinFour → ℂ` decomposes as the internal direct sum of the four
1-dimensional irreducible subspaces `kleinIrrepSubspace i`. -/
theorem klein_isInternal_irrepSubspace :
    DirectSum.IsInternal kleinIrrepSubspace := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [show kleinIrrepSubspace = fun i ↦ Submodule.span ℂ {kleinKet i} from rfl,
      iSupIndep_iff_linearIndependent_of_ne_zero kleinKet_ne_zero]
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    exact klein_coeff_unique c hc i
  · rw [eq_top_iff]
    intro ψ _
    rw [← klein_sum_decomp ψ]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

end KleinFourExample

end Papers.arxiv_2208_00384
