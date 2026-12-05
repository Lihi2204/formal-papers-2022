module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Template Polyhedra, Faces, and Configuration Domains

Foundational definitions and conic polyhedrality results for template polyhedra
$P(Y, y) = \{x \in \mathbb{R}^n \mid Y x \le y\}$, built directly on the canonical carrier
`Matrix.halfspacePolyhedron` and `PointedCone.DualFG` / `TauCeti.IsConvexPolyhedron`.

## Main declarations

- `naturalDomain`: the natural parameter domain $\mathbb{Y} = \{y \mid P(Y, y) \neq \emptyset\}$.
- `nonneg_subset_naturalDomain`: $\mathbb{R}_+^m \subseteq \mathbb{Y}$ (`prop::nonempty`).
- `submatrixRows`, `subvec`, `face`: row submatrix $Y_I$, subvector $y_I$, and face
  $\mathcal{F}_I(y)$ (`eq::defF`).
- `IsEntirelySimple`: entire simplicity of $P(Y, y)$ (`def::simple`).
- `faceConfig`, `IsPartialFaceConfig`, `IsLocallyConfigStable`: face configurations and local
  configuration stability.
- `configDomain`, `IsRegularConfigDomain`: configuration domains $\mathbb{Y}_{\mathcal{I}}$
  (`def::configuration-domain`) and regularity.
- `IsPolyhedralCone`: pointed cone cut out by finitely many homogeneous linear inequalities.
- `configDomain_isPolyhedralCone`: every configuration domain $\mathbb{Y}_{\mathcal{I}}$ is a
  polyhedral cone (`lem::cone`).
- `naturalDomain_isPolyhedralCone_and_nonempty_interior`: $\mathbb{Y}$ is a convex polyhedral cone
  with nonempty interior (`cor::nonempty`).

## Source correspondence

Formalizes Section 3.1–3.4 (definitions, Proposition 1 `prop::nonempty`, Lemma 1 `lem::cone`, and
Corollary 1 `cor::nonempty`) of Villanueva, Müller, and Houska, *Configuration-Constrained Tube
MPC*, `arXiv:2208.12554`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

section PolyhedronDefs

variable {m n : ℕ}

/-- The natural domain $\mathbb{Y} = \{y \in \mathbb{R}^m \mid P(Y, y) \neq \emptyset\}$ of a
template matrix $Y \in \mathbb{R}^{m \times n}$. -/
def naturalDomain (Y : Matrix (Fin m) (Fin n) ℝ) : Set (Fin m → ℝ) :=
  {y | (Y.halfspacePolyhedron y).Nonempty}

theorem naturalDomain_def (Y : Matrix (Fin m) (Fin n) ℝ) :
    naturalDomain Y = {y | (Y.halfspacePolyhedron y).Nonempty} := by rfl

@[simp]
theorem mem_naturalDomain_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} :
    y ∈ naturalDomain Y ↔ (Y.halfspacePolyhedron y).Nonempty := by rfl

/-- Every componentwise nonnegative vector $y \in \mathbb{R}_+^m$ lies in the natural domain
$\mathbb{Y}$, since $x = 0$ satisfies $Y \cdot 0 = 0 \le y$. -/
theorem nonneg_subset_naturalDomain (Y : Matrix (Fin m) (Fin n) ℝ) :
    {y : Fin m → ℝ | 0 ≤ y} ⊆ naturalDomain Y := by
  intro y hy
  refine ⟨0, ?_⟩
  rw [Matrix.mem_halfspacePolyhedron_iff, Matrix.mulVec_zero]
  exact hy

/-- Row submatrix $Y_I \in \mathbb{R}^{I \times n}$ obtained by collecting the rows of $Y$ indexed
by $I \subseteq \{1, \dots, m\}$. -/
def submatrixRows (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    Matrix {i // i ∈ I} (Fin n) ℝ :=
  Y.submatrix Subtype.val id

theorem submatrixRows_def (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    submatrixRows Y I = Y.submatrix Subtype.val id := by rfl

@[simp]
theorem submatrixRows_apply (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
    (i : {i // i ∈ I}) (j : Fin n) :
    submatrixRows Y I i j = Y i.1 j := by rfl

/-- Subvector $y_I \in \mathbb{R}^I$ collecting the entries of $y$ indexed by $I$. -/
def subvec (y : Fin m → ℝ) (I : Finset (Fin m)) : {i // i ∈ I} → ℝ :=
  fun i ↦ y i.1

theorem subvec_def (y : Fin m → ℝ) (I : Finset (Fin m)) :
    subvec y I = fun i ↦ y i.1 := by rfl

@[simp]
theorem subvec_apply (y : Fin m → ℝ) (I : Finset (Fin m)) (i : {i // i ∈ I}) :
    subvec y I i = y i.1 := by rfl

@[simp]
theorem submatrixRows_mulVec_apply (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m))
    (x : Fin n → ℝ) (i : {i // i ∈ I}) :
    (submatrixRows Y I *ᵥ x) i = (Y *ᵥ x) i.1 := by
  simp [Matrix.mulVec, dotProduct]

/-- The face $\mathcal{F}_I(y) = \{x \in P(Y, y) \mid Y_I x \ge y_I\}$ of the template polyhedron
$P(Y, y)$ associated with index subset $I$. -/
def face (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (I : Finset (Fin m)) :
    Set (Fin n → ℝ) :=
  {x ∈ Y.halfspacePolyhedron y | subvec y I ≤ submatrixRows Y I *ᵥ x}

theorem face_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (I : Finset (Fin m)) :
    face Y y I = {x ∈ Y.halfspacePolyhedron y | subvec y I ≤ submatrixRows Y I *ᵥ x} := by rfl

@[simp]
theorem mem_face_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {I : Finset (Fin m)}
    {x : Fin n → ℝ} :
    x ∈ face Y y I ↔ Y *ᵥ x ≤ y ∧ ∀ i ∈ I, y i ≤ (Y *ᵥ x) i := by
  simp only [face_def, Set.mem_ofPred_eq, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def,
    subvec_apply, submatrixRows_mulVec_apply, Subtype.forall]

theorem mem_face_iff_eq {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} {I : Finset (Fin m)}
    {x : Fin n → ℝ} :
    x ∈ face Y y I ↔ Y *ᵥ x ≤ y ∧ ∀ i ∈ I, (Y *ᵥ x) i = y i := by
  rw [mem_face_iff]
  constructor
  · rintro ⟨hle, hge⟩
    exact ⟨hle, fun i hi ↦ le_antisymm (hle i) (hge i hi)⟩
  · rintro ⟨hle, heq⟩
    exact ⟨hle, fun i hi ↦ (heq i hi).ge⟩

theorem face_subset_polyhedron (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (I : Finset (Fin m)) : face Y y I ⊆ Y.halfspacePolyhedron y :=
  fun _ hx ↦ (mem_face_iff.mp hx).1

@[simp]
theorem face_empty (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    face Y y ∅ = Y.halfspacePolyhedron y := by
  ext x
  simp [Matrix.mem_halfspacePolyhedron_iff]

theorem face_inter (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (I J : Finset (Fin m)) :
    face Y y I ∩ face Y y J = face Y y (I ∪ J) := by
  classical
  ext x
  simp only [Set.mem_inter_iff, mem_face_iff, Finset.mem_union]
  constructor
  · rintro ⟨⟨hle, hI⟩, ⟨_, hJ⟩⟩
    exact ⟨hle, fun i hi ↦ hi.elim (hI i) (hJ i)⟩
  · rintro ⟨hle, hIJ⟩
    exact ⟨⟨hle, fun i hi ↦ hIJ i (Or.inl hi)⟩, ⟨hle, fun i hi ↦ hIJ i (Or.inr hi)⟩⟩

theorem face_anti (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    {I J : Finset (Fin m)} (hIJ : I ⊆ J) : face Y y J ⊆ face Y y I := by
  intro x hx
  rw [mem_face_iff] at hx ⊢
  exact ⟨hx.1, fun i hi ↦ hx.2 i (hIJ hi)⟩

theorem convex_face (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (I : Finset (Fin m)) :
    Convex ℝ (face Y y I) := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_face_iff_eq] at hx₁ hx₂ ⊢
  refine ⟨?_, ?_⟩
  · have hP : Convex ℝ (Y.halfspacePolyhedron y) := Matrix.convex_halfspacePolyhedron Y y
    exact hP hx₁.1 hx₂.1 ha hb hab
  · intro i hi
    have h1 := hx₁.2 i hi
    have h2 := hx₂.2 i hi
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, h1, h2, ← add_mul, hab, one_mul]

theorem isClosed_face (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) (I : Finset (Fin m)) :
    IsClosed (face Y y I) := by
  have heq : face Y y I =
      Y.halfspacePolyhedron y ∩ ⋂ i ∈ I, {x : Fin n → ℝ | y i ≤ (Y *ᵥ x) i} := by
    ext x
    simp [mem_face_iff, Matrix.mem_halfspacePolyhedron_iff]
  rw [heq]
  refine (Matrix.isClosed_halfspacePolyhedron Y y).inter ?_
  refine isClosed_biInter fun i _ ↦ ?_
  have hcont : Continuous (fun x : Fin n → ℝ ↦ (Y *ᵥ x) i) :=
    (continuous_apply i).comp (LinearMap.continuous_of_finiteDimensional Y.mulVecLin)
  exact isClosed_le continuous_const hcont

/-- A template polyhedron $P(Y, y)$ is *entirely simple* if every nonempty face $\mathcal{F}_I(y)$
satisfies $\mathrm{rank}(Y_I) = |I|$. -/
def IsEntirelySimple (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ I : Finset (Fin m), (face Y y I).Nonempty → (submatrixRows Y I).rank = I.card

theorem isEntirelySimple_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsEntirelySimple Y y =
      ∀ I : Finset (Fin m), (face Y y I).Nonempty → (submatrixRows Y I).rank = I.card := by rfl

@[simp]
theorem isEntirelySimple_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} :
    IsEntirelySimple Y y ↔
      ∀ I : Finset (Fin m), (face Y y I).Nonempty → (submatrixRows Y I).rank = I.card := by rfl

theorem IsEntirelySimple.card_le {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    (h : IsEntirelySimple Y y) {I : Finset (Fin m)} (hI : (face Y y I).Nonempty) :
    I.card ≤ n := by
  rw [← h I hI]
  simpa using Matrix.rank_le_card_width (submatrixRows Y I)

/-- The face configuration $\mathcal{C}(y) = \{I \subseteq \{1, \dots, m\} \mid
\mathcal{F}_I(y) \neq \emptyset\}$ of $P(Y, y)$. -/
def faceConfig (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Set (Finset (Fin m)) :=
  {I | (face Y y I).Nonempty}

theorem faceConfig_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    faceConfig Y y = {I | (face Y y I).Nonempty} := by rfl

@[simp]
theorem mem_faceConfig_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {I : Finset (Fin m)} : I ∈ faceConfig Y y ↔ (face Y y I).Nonempty := by rfl

/-- A collection $\mathcal{I}$ of index subsets is a partial face configuration of $P(Y, y)$ if
$\mathcal{I} \subseteq \mathcal{C}(y)$. -/
def IsPartialFaceConfig (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ℐ : Set (Finset (Fin m))) : Prop :=
  ℐ ⊆ faceConfig Y y

theorem isPartialFaceConfig_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ)
    (ℐ : Set (Finset (Fin m))) :
    IsPartialFaceConfig Y y ℐ = (ℐ ⊆ faceConfig Y y) := by rfl

@[simp]
theorem isPartialFaceConfig_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ}
    {ℐ : Set (Finset (Fin m))} :
    IsPartialFaceConfig Y y ℐ ↔ ℐ ⊆ faceConfig Y y := by rfl

/-- A polyhedron $P(Y, y)$ is *locally configuration stable* if $\mathcal{C}(y') = \mathcal{C}(y)$
for all $y'$ in a neighborhood of $y$. -/
def IsLocallyConfigStable (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ᶠ y' in nhds y, faceConfig Y y' = faceConfig Y y

theorem isLocallyConfigStable_def (Y : Matrix (Fin m) (Fin n) ℝ) (y : Fin m → ℝ) :
    IsLocallyConfigStable Y y = (∀ᶠ y' in nhds y, faceConfig Y y' = faceConfig Y y) := by rfl

@[simp]
theorem isLocallyConfigStable_iff {Y : Matrix (Fin m) (Fin n) ℝ} {y : Fin m → ℝ} :
    IsLocallyConfigStable Y y ↔ ∀ᶠ y' in nhds y, faceConfig Y y' = faceConfig Y y := by rfl

/-- The configuration domain $\mathbb{Y}_{\mathcal{I}} = \{y \in \mathbb{R}^m \mid
\forall I \in \mathcal{I}, \mathcal{F}_I(y) \neq \emptyset\}$ of a collection $\mathcal{I}$ of
index subsets. -/
def configDomain (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) :
    Set (Fin m → ℝ) :=
  {y | ∀ I ∈ ℐ, (face Y y I).Nonempty}

theorem configDomain_def (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) :
    configDomain Y ℐ = {y | ∀ I ∈ ℐ, (face Y y I).Nonempty} := by rfl

@[simp]
theorem mem_configDomain_iff {Y : Matrix (Fin m) (Fin n) ℝ} {ℐ : Set (Finset (Fin m))}
    {y : Fin m → ℝ} :
    y ∈ configDomain Y ℐ ↔ ∀ I ∈ ℐ, (face Y y I).Nonempty := by rfl

theorem configDomain_singleton_empty (Y : Matrix (Fin m) (Fin n) ℝ) :
    configDomain Y {∅} = naturalDomain Y := by
  ext y
  simp

theorem configDomain_eq_biInter (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) :
    configDomain Y ℐ = ⋂ I ∈ ℐ, configDomain Y {I} := by
  ext y
  simp

theorem configDomain_anti (Y : Matrix (Fin m) (Fin n) ℝ)
    {ℐ 𝒥 : Set (Finset (Fin m))} (h : ℐ ⊆ 𝒥) :
    configDomain Y 𝒥 ⊆ configDomain Y ℐ :=
  fun _ hy I hI ↦ hy I (h hI)

/-- A configuration domain $\mathbb{Y}_{\mathcal{I}}$ is *regular* if its interior in
$\mathbb{R}^m$ is nonempty. -/
def IsRegularConfigDomain (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) : Prop :=
  (interior (configDomain Y ℐ)).Nonempty

theorem isRegularConfigDomain_def (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) :
    IsRegularConfigDomain Y ℐ = (interior (configDomain Y ℐ)).Nonempty := by rfl

@[simp]
theorem isRegularConfigDomain_iff {Y : Matrix (Fin m) (Fin n) ℝ} {ℐ : Set (Finset (Fin m))} :
    IsRegularConfigDomain Y ℐ ↔ (interior (configDomain Y ℐ)).Nonempty := by rfl

end PolyhedronDefs

section PolyhedralCones

/-- A subset $C \subseteq \mathbb{R}^d$ is a *polyhedral cone* if it is the underlying set of a
pointed cone cut out by finitely many homogeneous linear inequalities (`PointedCone.DualFG`). -/
def IsPolyhedralCone {d : Type*} (C : Set (d → ℝ)) : Prop :=
  ∃ K : PointedCone ℝ (d → ℝ),
    (K : Set (d → ℝ)) = C ∧
    K.DualFG (LinearMap.id : Module.Dual ℝ (d → ℝ) →ₗ[ℝ] Module.Dual ℝ (d → ℝ))

theorem isPolyhedralCone_def {d : Type*} (C : Set (d → ℝ)) :
    IsPolyhedralCone C =
      (∃ K : PointedCone ℝ (d → ℝ),
        (K : Set (d → ℝ)) = C ∧
        K.DualFG (LinearMap.id : Module.Dual ℝ (d → ℝ) →ₗ[ℝ] Module.Dual ℝ (d → ℝ))) := by rfl

theorem IsPolyhedralCone.convex {d : Type*} {C : Set (d → ℝ)}
    (hC : IsPolyhedralCone C) : Convex ℝ C := by
  rcases hC with ⟨K, rfl, _⟩
  exact K.convex

theorem IsPolyhedralCone.zero_mem {d : Type*} {C : Set (d → ℝ)}
    (hC : IsPolyhedralCone C) : (0 : d → ℝ) ∈ C := by
  rcases hC with ⟨K, rfl, _⟩
  exact K.zero_mem

theorem IsPolyhedralCone.add_mem {d : Type*} {C : Set (d → ℝ)}
    (hC : IsPolyhedralCone C) {x y : d → ℝ} (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ C := by
  rcases hC with ⟨K, rfl, _⟩
  exact K.add_mem hx hy

theorem IsPolyhedralCone.smul_mem {d : Type*} {C : Set (d → ℝ)}
    (hC : IsPolyhedralCone C) {c : ℝ} (hc : 0 ≤ c) {x : d → ℝ} (hx : x ∈ C) : c • x ∈ C := by
  rcases hC with ⟨K, rfl, _⟩
  exact K.smul_mem hc hx

/-- Every polyhedral cone is a convex polyhedron in the sense of `TauCeti.IsConvexPolyhedron`. -/
theorem IsPolyhedralCone.isConvexPolyhedron {d : Type*} [Finite d] {C : Set (d → ℝ)}
    (hC : IsPolyhedralCone C) : TauCeti.IsConvexPolyhedron C := by
  have _ : Fintype d := Fintype.ofFinite d
  rcases hC with ⟨K, rfl, S, hK⟩
  have hEq : (K : Set (d → ℝ)) =
      {x : d → ℝ | ∀ φ : S,
        ((ContinuousLinearMap.toContinuousAffineMap
          (LinearMap.toContinuousLinearMap (-φ.1))) x) ≤ 0} := by
    ext x
    rw [← hK]
    simp only [Set.mem_ofPred_eq, Subtype.forall, ContinuousLinearMap.coe_toContinuousAffineMap,
      LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply, neg_nonpos]
    rfl
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall _

theorem IsPolyhedralCone.isClosed {d : Type*} [Finite d] {C : Set (d → ℝ)}
    (hC : IsPolyhedralCone C) : IsClosed C :=
  hC.isConvexPolyhedron.isClosed

private lemma dualFG_inf {V : Type*} [AddCommGroup V] [Module ℝ V]
    {K₁ K₂ : PointedCone ℝ V}
    (h₁ : K₁.DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V))
    (h₂ : K₂.DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)) :
    (K₁ ⊓ K₂).DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) := by
  classical
  rcases h₁ with ⟨S₁, hS₁⟩
  rcases h₂ with ⟨S₂, hS₂⟩
  refine ⟨S₁ ∪ S₂, ?_⟩
  ext x
  simp only [Submodule.mem_inf, ← hS₁, ← hS₂, PointedCone.mem_dual, Finset.coe_union,
    Set.mem_union]
  constructor
  · intro h
    exact ⟨fun _ hφ ↦ h (Or.inl hφ), fun _ hφ ↦ h (Or.inr hφ)⟩
  · rintro ⟨h1, h2⟩ _ (hφ | hφ)
    · exact h1 hφ
    · exact h2 hφ

private lemma dualFG_top {V : Type*} [AddCommGroup V] [Module ℝ V] :
    (⊤ : PointedCone ℝ V).DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) := by
  refine ⟨∅, ?_⟩
  ext x
  simp

private lemma dualFG_finset_iInf {ι V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (K : ι → PointedCone ℝ V)
    (hK : ∀ i ∈ s, (K i).DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V)) :
    (s.inf K).DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.inf_empty]
    exact dualFG_top (V := V)
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact dualFG_inf (hK a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hK i (Finset.mem_insert_of_mem hi))

private lemma configDomain_singleton_isPolyhedralCone {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (I : Finset (Fin m)) :
    IsPolyhedralCone (configDomain Y {I}) := by
  classical
  -- Construct the stacked polyhedral cone K_I = {(x, y) | Y x ≤ y ∧ ∀ i ∈ I, y i ≤ (Y x) i}.
  let φ_le : Fin m → Module.Dual ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := fun i ↦
    (LinearMap.proj i).comp (LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)) -
      (LinearMap.proj i).comp (Y.mulVecLin.comp (LinearMap.fst ℝ (Fin n → ℝ) (Fin m → ℝ)))
  let φ_ge : Fin m → Module.Dual ℝ ((Fin n → ℝ) × (Fin m → ℝ)) := fun i ↦ -φ_le i
  let S : Finset (Module.Dual ℝ ((Fin n → ℝ) × (Fin m → ℝ))) :=
    Finset.univ.image φ_le ∪ I.image φ_ge
  let K_I : PointedCone ℝ ((Fin n → ℝ) × (Fin m → ℝ)) :=
    PointedCone.dual (LinearMap.id : Module.Dual ℝ _ →ₗ[ℝ] Module.Dual ℝ _) (S : Set _)
  have hDualFG : K_I.DualFG (LinearMap.id : Module.Dual ℝ _ →ₗ[ℝ] Module.Dual ℝ _) := ⟨S, rfl⟩
  have hFG : K_I.FG := PointedCone.DualFG.fg hDualFG
  -- Project K_I onto the second factor (y-coordinates).
  let projY : ((Fin n → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)
  let C_I : PointedCone ℝ (Fin m → ℝ) := K_I.map projY
  have hCFG : C_I.FG := by
    have hmap : C_I = Submodule.map (projY.restrictScalars {c : ℝ // 0 ≤ c}) K_I := rfl
    rw [hmap]
    exact hFG.map (projY.restrictScalars {c : ℝ // 0 ≤ c})
  have hCDualFG : C_I.DualFG (LinearMap.id : Module.Dual ℝ (Fin m → ℝ) →ₗ[ℝ] Module.Dual ℝ _) :=
    PointedCone.fg_iff_dualFG.mp hCFG
  refine ⟨C_I, ?_, hCDualFG⟩
  ext y
  simp only [SetLike.mem_coe, C_I, K_I, mem_configDomain_iff, Set.mem_singleton_iff, forall_eq,
    Set.Nonempty, mem_face_iff]
  constructor
  · rintro ⟨⟨x, y'⟩, hmem, hy'⟩
    have hy_eq : y' = y := hy'
    subst hy_eq
    refine ⟨x, ?_, ?_⟩
    · intro i
      have h1 := hmem (Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      simpa [φ_le, sub_nonneg] using h1
    · intro i hi
      have h2 := hmem (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
      simpa [φ_ge, φ_le, sub_nonneg] using h2
  · rintro ⟨x, hle, hge⟩
    refine ⟨(x, y), ?_, rfl⟩
    intro ψ hψ
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hψ) with hψ₁ | hψ₂
    · rcases Finset.mem_image.mp hψ₁ with ⟨i, _, rfl⟩
      simpa [φ_le, sub_nonneg] using hle i
    · rcases Finset.mem_image.mp hψ₂ with ⟨i, hi, rfl⟩
      simpa [φ_ge, φ_le, sub_nonneg] using hge i hi

/-- For any template matrix $Y \in \mathbb{R}^{m \times n}$ and any collection
$\mathcal{I} \subseteq 2^{\{1, \dots, m\}}$, the configuration domain $\mathbb{Y}_{\mathcal{I}}$
is a polyhedral cone. -/
theorem configDomain_isPolyhedralCone {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) (ℐ : Set (Finset (Fin m))) :
    IsPolyhedralCone (configDomain Y ℐ) := by
  classical
  let s : Finset (Finset (Fin m)) := ℐ.toFinite.toFinset
  have hsingle : ∀ I : Finset (Fin m), ∃ K : PointedCone ℝ (Fin m → ℝ),
      (K : Set (Fin m → ℝ)) = configDomain Y {I} ∧
      K.DualFG (LinearMap.id : Module.Dual ℝ (Fin m → ℝ) →ₗ[ℝ] Module.Dual ℝ _) :=
    fun I ↦ configDomain_singleton_isPolyhedralCone Y I
  choose K hK_eq hK_dual using hsingle
  refine ⟨s.inf K, ?_, dualFG_finset_iInf s K (fun I _ ↦ hK_dual I)⟩
  ext y
  simp only [SetLike.mem_coe, mem_configDomain_iff]
  have hmem_inf : y ∈ s.inf K ↔ ∀ I ∈ s, y ∈ K I := by
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.inf_insert, Submodule.mem_inf, ih]
      simp
  rw [hmem_inf]
  constructor
  · intro hy I hI
    have hIs : I ∈ s := (Set.Finite.mem_toFinset _).mpr hI
    have := hy I hIs
    rw [← SetLike.mem_coe, hK_eq I, mem_configDomain_iff] at this
    exact this I (Set.mem_singleton I)
  · intro hy I hIs
    have hI : I ∈ ℐ := (Set.Finite.mem_toFinset _).mp hIs
    rw [← SetLike.mem_coe, hK_eq I, mem_configDomain_iff]
    intro J hJ
    rw [Set.mem_singleton_iff.mp hJ]
    exact hy I hI

theorem isClosed_configDomain {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (ℐ : Set (Finset (Fin m))) : IsClosed (configDomain Y ℐ) :=
  (configDomain_isPolyhedralCone Y ℐ).isClosed

theorem convex_configDomain {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ)
    (ℐ : Set (Finset (Fin m))) : Convex ℝ (configDomain Y ℐ) :=
  (configDomain_isPolyhedralCone Y ℐ).convex

/-- The natural domain $\mathbb{Y}$ of any template matrix $Y \in \mathbb{R}^{m \times n}$ is a
convex polyhedral cone with nonempty interior in $\mathbb{R}^m$. -/
theorem naturalDomain_isPolyhedralCone_and_nonempty_interior {m n : ℕ}
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    IsPolyhedralCone (naturalDomain Y) ∧
      Convex ℝ (naturalDomain Y) ∧
      (interior (naturalDomain Y)).Nonempty := by
  have hcone : IsPolyhedralCone (naturalDomain Y) := by
    rw [← configDomain_singleton_empty]
    exact configDomain_isPolyhedralCone Y {∅}
  refine ⟨hcone, hcone.convex, ?_⟩
  let posOrthant : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Ioi (0 : ℝ)
  have hopen : IsOpen posOrthant := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  have hsub : posOrthant ⊆ naturalDomain Y := by
    intro y hy
    exact nonneg_subset_naturalDomain Y fun i ↦ le_of_lt (hy i (Set.mem_univ i))
  refine ⟨fun _ ↦ (1 : ℝ), ?_⟩
  exact interior_maximal hsub hopen (fun _ _ ↦ zero_lt_one)

end PolyhedralCones

end Papers.arxiv_2208_12554
