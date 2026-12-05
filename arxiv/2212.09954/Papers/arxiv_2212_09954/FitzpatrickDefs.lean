module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Singularities of Fitzpatrick and convex functions: Pseudo-Euclidean Definitions

Core definitions and API lemmas for Section 4 of Kramkov and Sîrbu, *Singularities of Fitzpatrick
and convex functions* (`arXiv:2212.09954`).

## Main declarations

* `IsPseudoEuclideanMatrix` (`𝒮^d_m`), `sProd`, `fitzpatrickS` (`ψ_G`), `sProj` (`P_G`),
  `IsSMonotoneSet` (`ℳ(S)`), `sSubdiff` (`∂^S`), `sClarkeSubdiff` (`\overline{∂}^S`),
  `IsSRegularNormal`, `IsSNormal`, `IsSIsotropicSet` (`ℐ(S)`), and the singular strata
  `isoSingSet`, `posSingSet`, `posCoordSingSet`, `barZeroCoordSingSet`, `barZeroSingSet`.
* `stdFormMatrix`, `canonDiagMatrix`: standard and canonical pseudo-Euclidean matrices.

## Source correspondence

Definitions correspond to Section 4 (`main.tex` lines 1022–1354) of `arXiv:2212.09954`.

## Formalization Notes

None in definitions.
-/

namespace Papers.arxiv_2212_09954

open scoped InnerProductSpace

public section

/-! ### Pseudo-Euclidean spaces, Fitzpatrick functions, and projections -/

/-- Family `𝒮^d_m` of symmetric invertible `d × d` real matrices with `m` positive
eigenvalues. -/
noncomputable def IsPseudoEuclideanMatrix (d m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  S.IsSymm ∧ IsUnit S.det ∧ _root_.sigPos S.toQuadraticForm' = m

/-- Definitional unfolding of `IsPseudoEuclideanMatrix`. -/
theorem isPseudoEuclideanMatrix_def (d m : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsPseudoEuclideanMatrix d m S ↔
      S.IsSymm ∧ IsUnit S.det ∧ _root_.sigPos S.toQuadraticForm' = m := by rfl

/-- Bilinear form `S(x, y) = ⟪x, S y⟫_ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def sProd {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪x, Matrix.toEuclideanLin S y⟫_ℝ

/-- Definitional unfolding of `sProd`. -/
theorem sProd_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S x y = ⟪x, Matrix.toEuclideanLin S y⟫_ℝ := by rfl

theorem sProd_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S x y = ∑ i : Fin d, ∑ j : Fin d, x i * S i j * y j := by
  rw [sProd_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    PiLp.toLp_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Symmetry of the `S`-bilinear form when `S` is symmetric. -/
theorem sProd_comm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S x y = sProd S y x := by
  rw [sProd_apply, sProd_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : S i j = S j i := congr_fun (congr_fun hS j) i
  rw [hij]
  ring

/-- Agreement of `sProd S x x` with `Matrix.toQuadraticForm' S x.ofLp`. -/
theorem sProd_self_eq_toQuadraticForm' {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    sProd S x x = S.toQuadraticForm' x.ofLp := by
  rw [sProd_apply, Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Polarization expansion of `S(x - y, x - y)` for symmetric `S`. -/
theorem sProd_sub_self_eq {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S (x - y) (x - y) = sProd S x x - 2 * sProd S x y + sProd S y y := by
  have h1 : sProd S (x - y) (x - y) =
      sProd S x x - sProd S x y - sProd S y x + sProd S y y := by
    simp only [sProd_def, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h1, sProd_comm hS y x]
  ring

/-- Left additivity of `sProd S`. -/
theorem sProd_add_left {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    sProd S (x + y) z = sProd S x z + sProd S y z := by
  simp [sProd_def, inner_add_left]

/-- Left linearity under subtraction for `sProd S`. -/
theorem sProd_sub_left {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    sProd S (x - y) z = sProd S x z - sProd S y z := by
  simp [sProd_def, inner_sub_left]

/-- Right additivity of `sProd S`. -/
theorem sProd_add_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    sProd S x (y + z) = sProd S x y + sProd S x z := by
  simp [sProd_def, map_add, inner_add_right]

/-- Right linearity under subtraction for `sProd S`. -/
theorem sProd_sub_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y z : EuclideanSpace ℝ (Fin d)) :
    sProd S x (y - z) = sProd S x y - sProd S x z := by
  simp [sProd_def, map_sub, inner_sub_right]

/-- Left homogeneity of `sProd S` under scalar multiplication. -/
theorem sProd_smul_left {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S (c • x) y = c * sProd S x y := by
  simp [sProd_def, real_inner_smul_left]

/-- Right homogeneity of `sProd S` under scalar multiplication. -/
theorem sProd_smul_right {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    sProd S x (c • y) = c * sProd S x y := by
  simp [sProd_def, map_smul, real_inner_smul_right]

/-- Fitzpatrick-type function `ψ_G(x) = sup_{y ∈ G} (S(x, y) - (1/2) S(y, y))`. -/
noncomputable def fitzpatrickS {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : EReal :=
  ⨆ y ∈ G, ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal)

/-- Definitional unfolding of `fitzpatrickS`. -/
theorem fitzpatrickS_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    fitzpatrickS S G x = ⨆ y ∈ G, ((sProd S x y - (1 / 2 : ℝ) * sProd S y y : ℝ) : EReal) := by
  rfl

/-- Projection multi-function `P_G(x) = argmin_{y ∈ G} S(x - y, x - y)`. -/
noncomputable def sProj {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y ∈ G | ∀ z ∈ G, sProd S (x - y) (x - y) ≤ sProd S (x - z) (x - z)}

/-- Definitional unfolding of `sProj`. -/
theorem sProj_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    sProj S G x = {y ∈ G | ∀ z ∈ G, sProd S (x - y) (x - y) ≤ sProd S (x - z) (x - z)} := by rfl

@[simp]
theorem mem_sProj_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ sProj S G x ↔ y ∈ G ∧ ∀ z ∈ G, sProd S (x - y) (x - y) ≤ sProd S (x - z) (x - z) := by
  rfl

/-- Family `ℳ(S)` of closed nonempty `S`-monotone (`S`-positive) subsets of `ℝ^d`. -/
def IsSMonotoneSet {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsClosed G ∧ G.Nonempty ∧ ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y)

/-- Definitional unfolding of `IsSMonotoneSet`. -/
theorem isSMonotoneSet_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    IsSMonotoneSet S G ↔
      IsClosed G ∧ G.Nonempty ∧ ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y) := by rfl

/-- `S`-subdifferential `∂^S f(x) = S⁻¹ ∂f(x)`. -/
noncomputable def sSubdiff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | Matrix.toEuclideanLin S y ∈ TauCeti.subdifferential (innerₗ _) f x}

/-- Definitional unfolding of `sSubdiff`. -/
theorem sSubdiff_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    sSubdiff S f x = {y | Matrix.toEuclideanLin S y ∈ TauCeti.subdifferential (innerₗ _) f x} := by
  rfl

@[simp]
theorem mem_sSubdiff_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ sSubdiff S f x ↔
      Matrix.toEuclideanLin S y ∈ TauCeti.subdifferential (innerₗ _) f x := by rfl

/-- `S`-Clarke subdifferential `\overline{∂}^S f(x) = S⁻¹ \overline{∂} f(x)`. -/
noncomputable def sClarkeSubdiff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {y | Matrix.toEuclideanLin S y ∈ clarkeConvexSubdiff f x}

/-- Definitional unfolding of `sClarkeSubdiff`. -/
theorem sClarkeSubdiff_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → EReal) (x : EuclideanSpace ℝ (Fin d)) :
    sClarkeSubdiff S f x = {y | Matrix.toEuclideanLin S y ∈ clarkeConvexSubdiff f x} := by rfl

@[simp]
theorem mem_sClarkeSubdiff_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EReal} {x y : EuclideanSpace ℝ (Fin d)} :
    y ∈ sClarkeSubdiff S f x ↔ Matrix.toEuclideanLin S y ∈ clarkeConvexSubdiff f x := by rfl

/-- `S`-regular normal vector: `w` is `S`-regular normal to `H` at `x` iff `S w` is regular
normal to `H` at `x`. -/
noncomputable def IsSRegularNormal {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsRegularNormal H x (Matrix.toEuclideanLin S w)

/-- Definitional unfolding of `IsSRegularNormal`. -/
theorem isSRegularNormal_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) :
    IsSRegularNormal S H x w ↔ IsRegularNormal H x (Matrix.toEuclideanLin S w) := by rfl

/-- `S`-normal vector: `w` is `S`-normal to `H` at `x` iff `S w` is normal to `H` at `x`. -/
noncomputable def IsSNormal {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsNormal H x (Matrix.toEuclideanLin S w)

/-- Definitional unfolding of `IsSNormal`. -/
theorem isSNormal_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (H : Set (EuclideanSpace ℝ (Fin d))) (x w : EuclideanSpace ℝ (Fin d)) :
    IsSNormal S H x w ↔ IsNormal H x (Matrix.toEuclideanLin S w) := by rfl

/-- Family `ℐ(S)` of closed `S`-isotropic subsets of `ℝ^d`. -/
def IsSIsotropicSet {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsClosed A ∧ ∀ x ∈ A, ∀ y ∈ A, sProd S (x - y) (x - y) = 0

/-- Definitional unfolding of `IsSIsotropicSet`. -/
theorem isSIsotropicSet_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsSIsotropicSet S A ↔ IsClosed A ∧ ∀ x ∈ A, ∀ y ∈ A, sProd S (x - y) (x - y) = 0 := by rfl

/-- Zero-order singular set `Σ_0(P_G) = {x ∈ Σ(P_G) | P_G(x) ∈ ℐ(S)}`. -/
noncomputable def isoSingSet {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ singSet (sProj S G) | IsSIsotropicSet S (sProj S G x)}

/-- Definitional unfolding of `isoSingSet`. -/
theorem isoSingSet_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    isoSingSet S G = {x ∈ singSet (sProj S G) | IsSIsotropicSet S (sProj S G x)} := by rfl

@[simp]
theorem mem_isoSingSet_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ isoSingSet S G ↔ x ∈ singSet (sProj S G) ∧ IsSIsotropicSet S (sProj S G x) := by rfl

/-- Strictly positive singular set `Σ_1(P_G)` of points where `P_G(x)` has a pair with
`S(y₁ - y₂, y₁ - y₂) > 0`. -/
noncomputable def posSingSet {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ singSet (sProj S G) |
    ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x, 0 < sProd S (y₁ - y₂) (y₁ - y₂)}

/-- Definitional unfolding of `posSingSet`. -/
theorem posSingSet_def {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin d))) :
    posSingSet S G = {x ∈ singSet (sProj S G) |
      ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x, 0 < sProd S (y₁ - y₂) (y₁ - y₂)} := by rfl

@[simp]
theorem mem_posSingSet_iff {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    {G : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ posSingSet S G ↔ x ∈ singSet (sProj S G) ∧
      ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x, 0 < sProd S (y₁ - y₂) (y₁ - y₂) := by rfl

/-- Coordinate strictly positive singular set `Σ_1^j(P_G)`. -/
noncomputable def posCoordSingSet {n : ℕ} (j : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x ∈ singSet (sProj S G) |
    ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x,
      0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ j ≠ y₂ j}

/-- Definitional unfolding of `posCoordSingSet`. -/
theorem posCoordSingSet_def {n : ℕ} (j : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    posCoordSingSet j S G = {x ∈ singSet (sProj S G) |
      ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x,
        0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ j ≠ y₂ j} := by rfl

@[simp]
theorem mem_posCoordSingSet_iff {n : ℕ} {j : Fin (n + 1)}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ posCoordSingSet j S G ↔ x ∈ singSet (sProj S G) ∧
      ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x,
        0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ j ≠ y₂ j := by rfl

/-- Coordinate isotropic singular set `\overline{Σ}^j_0(P_G)`. -/
noncomputable def barZeroCoordSingSet {n : ℕ} (j : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {x ∈ multivaluedDom (sProj S G) |
    ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x,
      sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∧ y₁ j ≠ y₂ j}

/-- Definitional unfolding of `barZeroCoordSingSet`. -/
theorem barZeroCoordSingSet_def {n : ℕ} (j : Fin (n + 1))
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    barZeroCoordSingSet j S G = {x ∈ multivaluedDom (sProj S G) |
      ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x,
        sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∧ y₁ j ≠ y₂ j} := by rfl

@[simp]
theorem mem_barZeroCoordSingSet_iff {n : ℕ} {j : Fin (n + 1)}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {G : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ barZeroCoordSingSet j S G ↔ x ∈ multivaluedDom (sProj S G) ∧
      ∃ y₁ ∈ sProj S G x, ∃ y₂ ∈ sProj S G x,
        sProd S (y₁ - y₂) (y₁ - y₂) = 0 ∧ y₁ j ≠ y₂ j := by rfl

/-- Union `\overline{Σ}_0(P_G) = ⋃ j, \overline{Σ}^j_0(P_G)`. -/
noncomputable def barZeroSingSet {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  ⋃ j : Fin (n + 1), barZeroCoordSingSet j S G

/-- Definitional unfolding of `barZeroSingSet`. -/
theorem barZeroSingSet_def {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    barZeroSingSet S G = ⋃ j : Fin (n + 1), barZeroCoordSingSet j S G := by rfl

/-! ### Standard and canonical pseudo-Euclidean matrices -/

/-- Standard `(2m) × (2m)` matrix pairing coordinate `i` with `m + i`. -/
def stdFormMatrix (m : ℕ) : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  Matrix.of fun p q : Fin (2 * m) ↦
    if (p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ) then 1 else 0

/-- Definitional unfolding of `stdFormMatrix`. -/
theorem stdFormMatrix_apply (m : ℕ) (p q : Fin (2 * m)) :
    stdFormMatrix m p q =
      if (p : ℕ) + m = (q : ℕ) ∨ (q : ℕ) + m = (p : ℕ) then 1 else 0 := by rfl

/-- Canonical `d × d` diagonal matrix `Λ` with `m` entries `+1` followed by `-1`. -/
def canonDiagMatrix (d m : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i : Fin d ↦ if (i : ℕ) < m then 1 else -1

/-- Definitional unfolding of `canonDiagMatrix`. -/
theorem canonDiagMatrix_apply (d m : ℕ) (i j : Fin d) :
    canonDiagMatrix d m i j =
      if i = j then (if (i : ℕ) < m then 1 else -1) else 0 := by
  simp [canonDiagMatrix, Matrix.diagonal_apply]

end

end Papers.arxiv_2212_09954
